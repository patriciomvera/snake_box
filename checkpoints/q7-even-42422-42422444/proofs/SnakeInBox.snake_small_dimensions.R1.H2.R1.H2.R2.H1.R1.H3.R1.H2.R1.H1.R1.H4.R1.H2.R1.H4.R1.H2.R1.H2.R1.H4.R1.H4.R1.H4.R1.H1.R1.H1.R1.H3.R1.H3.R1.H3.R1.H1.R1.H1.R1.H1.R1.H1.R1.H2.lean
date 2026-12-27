import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s25738 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1116976278525280280) (lf 57349) (lf 57349)) (node (lf 11611185315) (lf 868436) (lf 11611185315) (lf 11611185315)) (node (lf 44535388921925) (lf 1130534358689366042) (lf 44535388921925) (lf 44535388921925)) (node (lf 2105589) (lf 111057654382666) (lf 2105589) (lf 2105589))) (node (node (lf 1400971) (lf 1008892084881031196) (lf 1400971) (lf 1400971)) (node (lf 8707709976289488486564) (lf 1117002666804412488) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 16711950489) (lf 134703328591940) (lf 16711950489) (lf 16711950489)) (lf 3178785)) (node (node (lf 46732801155093) (lf 12080218164) (lf 46732801155093) (lf 46732801155093)) (node (lf 1482805) (lf 119855223881812) (lf 1482805) (lf 1482805)) (node (lf 15369789603) (lf 9395896332) (lf 15369789603) (lf 15369789603)) (lf 3457383)) (node (node (lf 88521223397525) (lf 100061195894838) (lf 88521223397525) (lf 88521223397525)) (node (lf 5033730115) (lf 16845438984) (lf 5033730115) (lf 5033730115)) (node (lf 131407076245678) (lf 7453277327278972731424) (lf 131407076245678) (lf 131407076245678)) (lf 125351037075467))) (node (node (node (lf 1597579) (lf 8855473066865280729112) (lf 1597579) (lf 1597579)) (node (lf 10847144907794593103878) (lf 15301689444) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1827023) (lf 1130514568150859812) (lf 1827023) (lf 1827023)) (lf 17248821441)) (node (node (lf 253969) (lf 8855401011470265925660) (lf 253969) (lf 253969)) (node (lf 11879702699) (lf 9150666034429723279432) (lf 11879702699) (lf 11879702699)) (node (lf 1126021967331803290) (lf 81372987424776) (lf 1126021967331803290) (lf 1126021967331803290)) (lf 3391789)) (node (node (lf 1237015) (lf 9150485879449511854132) (lf 1237015) (lf 1237015)) (node (lf 105015642841255) (lf 8456585300) (lf 105015642841255) (lf 105015642841255)) (node (lf 1892455) (lf 7453250299084138692628) (lf 1892455) (lf 1892455)) (lf 3375481)) (node (node (lf 6375612447) (lf 100064014532662) (lf 6375612447) (lf 6375612447)) (node (lf 55531042086981) (lf 1130496974353940492) (lf 55531042086981) (lf 55531042086981)) (node (lf 974947) (lf 7453277330577507614758) (lf 974947) (lf 974947)) (lf 1080989264223535204))) (node (node (node (lf 9463472261) (lf 100066027552796) (lf 9463472261) (lf 9463472261)) (node (lf 11812520100) (lf 105558754033728) (lf 11812520100) (lf 11812520100)) (node (lf 1728595) (lf 1130507971483648042) (lf 1728595) (lf 1728595)) (lf 3178761)) (node (node (lf 2214731785) (lf 7084369473998944649260) (lf 2214731785) (lf 2214731785)) (node (lf 62126769446929) (lf 1026940568519524428) (lf 62126769446929) (lf 62126769446929)) (node (lf 69825498701915) (lf 107761266884616) (lf 69825498701915) (lf 69825498701915)) (lf 3440961)) (node (node (lf 18143619768329) (lf 8855401024664405458996) (lf 18143619768329) (lf 18143619768329)) (node (lf 1564735) (lf 8486529217773582450784) (lf 1564735) (lf 1564735)) (node (lf 66528037642341) (lf 7453277321781414592534) (lf 66528037642341) (lf 66528037642341)) (lf 10469212167)) (node (node (lf 123705863938201) (lf 117660629778496) (lf 123705863938201) (lf 123705863938201)) (node (lf 15503909065) (lf 16845537300) (lf 15503909065) (lf 15503909065)) (node (lf 1728691) (lf 882798992432857130) (lf 1728691) (lf 1728691)) (lf 774702704428941336))) (node (node (node (lf 9740205138888510980100) (lf 131951865233436) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1417261) (lf 1035933475868033088) (lf 1417261) (lf 1417261)) (node (lf 1540295950055694418) (lf 16443326538) (lf 1540295950055694418) (lf 1540295950055694418)) (lf 3293455)) (node (node (lf 5570207763) (lf 1008900880974053420) (lf 5570207763) (lf 5570207763)) (node (lf 12953460881) (lf 126450951569484) (lf 12953460881) (lf 12953460881)) (node (lf 1843297) (lf 7010429357724455305228) (lf 1843297) (lf 1843297)) (lf 3277139)) (node (node (lf 1269787) (lf 117659958689846) (lf 1269787) (lf 1269787)) (node (lf 1581121) (lf 126452293779558) (lf 1581121) (lf 1581121)) (node (lf 69826572574827) (lf 104463939911706) (lf 69826572574827) (lf 69826572574827)) (lf 1138772)) (node (node (lf 11476967587) (lf 13422805064) (lf 11476967587) (lf 11476967587)) (node (lf 1646789) (lf 137998776270870) (lf 1646789) (lf 1646789)) (node (lf 16712130775) (lf 130855440597066) (lf 16712130775) (lf 16712130775)) (lf 136349643374616)))) (node (node (node (node (lf 548869) (lf 1035911484024717336) (lf 548869) (lf 548869)) (node (lf 12148121765) (lf 119861129461846) (lf 12148121765) (lf 12148121765)) (node (lf 44535388872717) (lf 16442982432) (lf 44535388872717) (lf 44535388872717)) (lf 2007229)) (node (node (lf 42334217805837) (lf 1080949679992700956) (lf 42334217805837) (lf 42334217805837)) (node (lf 8707709976289488437388) (lf 8855419050058031251528) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 136353804779672) (lf 134703731245130) (lf 136353804779672) (lf 136353804779672)) (lf 3326241)) (node (node (lf 99516071190675) (lf 131953475846196) (lf 99516071190675) (lf 99516071190675)) (node (lf 169328347742228) (lf 1117015860944044116) (lf 169328347742228) (lf 169328347742228)) (node (lf 1876069) (lf 7453367388276404027404) (lf 1876069) (lf 1876069)) (lf 3391851)) (node (node (lf 103914386186389) (lf 1026920777310109750) (lf 103914386186389) (lf 103914386186389)) (node (lf 14161584323) (lf 134699301863432) (lf 14161584323) (lf 14161584323)) (node (lf 62129856716849) (lf 8191264183819008819232) (lf 62129856716849) (lf 62129856716849)) (lf 125351037141003))) (node (node (node (lf 873787397950750852) (lf 6715389547731715719196) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 15503515811) (lf 15435907174) (lf 15503515811) (lf 15503515811)) (node (lf 62127843434573) (lf 1130496976098770982) (lf 62127843434573) (lf 62127843434573)) (lf 3219847)) (node (node (lf 1187979) (lf 981870489130188828) (lf 1187979) (lf 1187979)) (node (lf 11745452199) (lf 123151745450060) (lf 11745452199) (lf 11745452199)) (node (lf 745557) (lf 7453160220494521352200) (lf 745557) (lf 745557)) (lf 3260721)) (node (node (lf 84023517546408279781031942) (lf 1008905279020564532) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1107989974220161190) (lf 1080981566769725526) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 16040911075) (lf 7453340371076686266388) (lf 16040911075) (lf 16040911075)) (lf 3473785)) (node (node (lf 4228112407) (lf 8412724203990356328502) (lf 4228112407) (lf 4228112407)) (node (lf 97926681115943860034904068) (lf 1130507969470382092) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 1666396739890462770) (lf 11140726822) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 131948912394251))) (node (node (node (lf 10000375941) (lf 8264961085922410414108) (lf 10000375941) (lf 10000375941)) (node (lf 11812503688) (lf 1008911876090396736) (lf 11812503688) (lf 11812503688)) (node (lf 5839151123) (lf 1130525563669954602) (lf 5839151123) (lf 5839151123)) (lf 3293449)) (node (node (lf 5436088337) (lf 819749698637578284) (lf 5436088337) (lf 5436088337)) (node (lf 91882494649641645491191824) (lf 1117012562409111628) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 69825364418639) (lf 130851011411976) (lf 69825364418639) (lf 69825364418639)) (lf 3227973)) (node (node (lf 1261025489527668744) (lf 8855464075059188760628) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 69823350956079) (lf 1035951066711900256) (lf 69823350956079) (lf 69823350956079)) (node (lf 13282196226605860044872) (lf 130851950936086) (lf 13282196226605860044872) (lf 13282196226605860044872)) (lf 98965375254580)) (node (node (lf 123708011454617) (lf 126456722931776) (lf 123708011454617) (lf 123708011454617)) (node (lf 15503909071) (lf 1130525562193559572) (lf 15503909071) (lf 15503909071)) (node (lf 2007221) (lf 107764890763326) (lf 2007221) (lf 2007221)) (lf 8855247886883911794712))) (node (node (node (lf 13490004101) (lf 8412580074508629049372) (lf 13490004101) (lf 13490004101)) (node (lf 26941055082509) (lf 981894675969966152) (lf 26941055082509) (lf 26941055082509)) (node (lf 1827031) (lf 16846143582) (lf 1827031) (lf 1827031)) (lf 3277077)) (node (node (lf 12013707411) (lf 94565114216492) (lf 12013707411) (lf 12013707411)) (node (lf 8855301943827497320592) (lf 131948912394316) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 17248821471) (lf 7010456379322219577356) (lf 17248821471) (lf 17248821471)) (lf 3490135)) (node (node (lf 10404368998033136959498) (lf 126456051843126) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 1441187619047604256) (lf 1117024657037197418) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 62129856897103) (lf 7453367395972985421850) (lf 62129856897103) (lf 62129856897103)) (lf 15301640203)) (node (node (lf 12013854883) (lf 15033172044) (lf 12013854883) (lf 12013854883)) (node (lf 1663051) (lf 1130493676758532122) (lf 1663051) (lf 1663051)) (node (lf 16577650871) (lf 15972810856) (lf 16577650871) (lf 16577650871)) (lf 8265006119719660945432)))) (node (node (node (node (lf 548899) (lf 8412679151501408124952) (lf 548899) (lf 548899)) (node (lf 15369412773) (lf 14630600794) (lf 15369412773) (lf 15369412773)) (node (lf 6376005711) (lf 137999447359520) (lf 6376005711) (lf 6376005711)) (lf 1720444884563640414)) (node (node (lf 81000834017453136398098442) (lf 1008892084881096732) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 4228259887) (lf 8855446071655795523656) (lf 4228259887) (lf 4228259887)) (node (lf 6376087579) (lf 16442523728) (lf 6376087579) (lf 6376087579)) (lf 3227943)) (node (node (lf 99516071190661) (lf 8043645206227906461748) (lf 99516071190661) (lf 99516071190661)) (node (lf 1098977826827436180) (lf 1080989262411497556) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1603336999258325028) (lf 84672327663636) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3285391)) (node (node (lf 720662262378037388) (lf 100064014467126) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1859779) (lf 137997836943368) (lf 1859779) (lf 1859779)) (node (lf 1657386792259289136) (lf 104464611000356) (lf 1657386792259289136) (lf 1657386792259289136)) (lf 119853881704455))) (node (node (node (lf 2483101701) (lf 7084360458003596869660) (lf 2483101701) (lf 2483101701)) (node (lf 127005875298467) (lf 1032298) (lf 127005875298467) (lf 127005875298467)) (node (lf 62127843418185) (lf 1130507971215212582) (lf 62127843418185) (lf 62127843418185)) (lf 3293443)) (node (node (lf 1695883) (lf 1026906484061798428) (lf 1695883) (lf 1695883)) (node (lf 16040452263) (lf 131948912214092) (lf 16040452263) (lf 16040452263)) (node (lf 794701) (lf 693629114774667272) (lf 794701) (lf 794701)) (lf 3359031)) (node (node (lf 100065759912082) (lf 1080962874132234292) (lf 100065759912082) (lf 100065759912082)) (node (lf 9076653868811560468630) (lf 1008926171754922074) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 16577781927) (lf 7453178242589612261398) (lf 16577781927) (lf 16577781927)) (lf 3219847)) (node (node (lf 35736342732825) (lf 1035927976967716918) (lf 35736342732825) (lf 35736342732825)) (node (lf 109964384813188) (lf 1130534357749841932) (lf 109964384813188) (lf 109964384813188)) (node (lf 2056439) (lf 7453340380972290916390) (lf 2056439) (lf 2056439)) (lf 7895909108658213191704))) (node (node (node (lf 13221666949) (lf 105563585773596) (lf 13221666949) (lf 13221666949)) (node (lf 90068884478223274941366282) (lf 105561572671552) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14430134419) (lf 16845766704) (lf 14430134419) (lf 14430134419)) (lf 3244301)) (node (node (lf 11879456909) (lf 119858310889516) (lf 11879456909) (lf 11879456909)) (node (lf 12953460911) (lf 123152416637004) (lf 12953460911) (lf 12953460911)) (node (lf 123710025195727) (lf 8191237149027105013768) (lf 123710025195727) (lf 123710025195727)) (lf 3195211)) (node (node (lf 88520954929289) (lf 9150620987438333214772) (lf 88520954929289) (lf 88520954929289)) (node (lf 11732417495893667069982) (lf 123153758896224) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 1630363545428901930) (lf 87971265249306) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 12214951990)) (node (node (lf 1008911880453062808) (lf 12885934144) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 126458200178888) (lf 1130493676490096662) (lf 126458200178888) (lf 126458200178888)) (node (lf 8121147447) (lf 12751536190) (lf 8121147447) (lf 8121147447)) (lf 105563317338136))) (node (node (node (lf 13490135177) (lf 8043681221830785957916) (lf 13490135177) (lf 13490135177)) (node (lf 130304007577771) (lf 109958276939848) (lf 130304007577771) (lf 130304007577771)) (node (lf 14967038103) (lf 16846274670) (lf 14967038103) (lf 14967038103)) (lf 3293463)) (node (node (lf 14161207443) (lf 8855473077860397006892) (lf 14161207443) (lf 14161207443)) (node (lf 3691405347) (lf 1035945568885194836) (lf 3691405347) (lf 3691405347)) (node (lf 1859683) (lf 738667311682322444) (lf 1859683) (lf 1859683)) (lf 3318163)) (node (node (lf 981870491076804746) (lf 12214845494) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 141300197630113) (lf 1130484879457419272) (lf 141300197630113) (lf 141300197630113)) (node (lf 110620845065368920025317422) (lf 8191264180520473935898) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 105558753935367)) (node (node (lf 8338730055520019054755) (lf 16107044940) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 99739700883462732043010058) (lf 16442933274) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 206716307161192) (lf 909831583702794302) (lf 206716307161192) (lf 206716307161192)) (lf 8855337958876459368472)))) (node (node (node (node (lf 1335429) (lf 1026904285038542872) (lf 1335429) (lf 1335429)) (node (lf 125906229436549) (lf 15033253984) (lf 125906229436549) (lf 125906229436549)) (node (lf 7449862223) (lf 1130496975964553252) (lf 7449862223) (lf 7449862223)) (lf 17249018081)) (node (node (lf 702640716170477700) (lf 1080949679992766492) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 7449468971) (lf 1026930674659786824) (lf 7449468971) (lf 7449468971)) (node (lf 122610245066955) (lf 1130534363252768862) (lf 122610245066955) (lf 122610245066955)) (lf 3195179)) (node (node (lf 810733705035423890) (lf 900818886621462580) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 34638307581975) (lf 1080990361923141716) (lf 34638307581975) (lf 34638307581975)) (node (lf 1099008066820260004) (lf 7010483405318030360596) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3482023)) (node (node (lf 846764701413179532) (lf 1026920777310175286) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 55531042021443) (lf 1130488178260787212) (lf 55531042021443) (lf 55531042021443)) (node (lf 132507124990128) (lf 7453367401470543560740) (lf 132507124990128) (lf 132507124990128)) (lf 1035951068926492768))) (node (node (node (lf 4630618117) (lf 8412526031313100505116) (lf 4630618117) (lf 4630618117)) (node (lf 11208532105) (lf 900825484228100160) (lf 11208532105) (lf 11208532105)) (node (lf 101553310987325458780586000) (lf 137999850209318) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 3482023)) (node (node (lf 1140957193) (lf 85770363551772) (lf 1140957193) (lf 1140957193)) (node (lf 62125695688749) (lf 1035945568885194828) (lf 62125695688749) (lf 62125695688749)) (node (lf 630813) (lf 91268592222216) (lf 630813) (lf 630813)) (lf 3277119)) (node (node (lf 117659959222418) (lf 1035926877187506228) (lf 117659959222418) (lf 117659959222418)) (node (lf 12685058221) (lf 1035947769519194202) (lf 12685058221) (lf 12685058221)) (node (lf 57731273498697) (lf 7453223278585886048278) (lf 57731273498697) (lf 57731273498697)) (lf 3506559)) (node (node (lf 87046201075363972919820304) (lf 1080963974583681078) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 14430052547) (lf 1130494775867523092) (lf 14430052547) (lf 14430052547)) (node (lf 2056419) (lf 111062083518506) (lf 2056419) (lf 2056419)) (lf 8855139800492854706200))) (node (node (node (lf 319495) (lf 119857237147676) (lf 319495) (lf 319495)) (node (lf 783720904639398026) (lf 8412724209487914467392) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 5704933397) (lf 1130534360165761072) (lf 5704933397) (lf 5704933397)) (lf 3162383)) (node (node (lf 792721505079361672) (lf 864785692092792876) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 11879686289) (lf 125351439925324) (lf 11879686289) (lf 11879686289)) (node (lf 123160269373654) (lf 8781559980984648679432) (lf 123160269373654) (lf 123160269373654)) (lf 3211601)) (node (node (lf 10805780629) (lf 105565330604086) (lf 10805780629) (lf 10805780629)) (node (lf 12886466742) (lf 1035953267077333092) (lf 12886466742) (lf 12886466742)) (node (lf 15906676909) (lf 91269800181786) (lf 15906676909) (lf 15906676909)) (lf 622603)) (node (node (lf 2885984291) (lf 125357748158536) (lf 2885984291) (lf 2885984291)) (node (lf 44535120437257) (lf 16442900502) (lf 44535120437257) (lf 44535120437257)) (node (lf 7986798679) (lf 13154189380) (lf 7986798679) (lf 7986798679)) (lf 119856968712216))) (node (node (node (lf 352267) (lf 900805695837372444) (lf 352267) (lf 352267)) (node (lf 130304007577741) (lf 1008916274136907848) (lf 130304007577741) (lf 130304007577741)) (node (lf 16711868617) (lf 138001460822078) (lf 16711868617) (lf 16711868617)) (lf 3244315)) (node (node (lf 29138736029715) (lf 819754093328646196) (lf 29138736029715) (lf 29138736029715)) (node (lf 12148170899) (lf 1026940568519524436) (lf 12148170899) (lf 12148170899)) (node (lf 6913024067) (lf 792710507210866700) (lf 6913024067) (lf 6913024067)) (lf 3391845)) (node (node (lf 18143888236557) (lf 8412580088802280210486) (lf 18143888236557) (lf 18143888236557)) (node (lf 9445602264933595480224) (lf 1130494775062216712) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 131957436235982) (lf 91270202834976) (lf 131957436235982) (lf 131957436235982)) (lf 9328820300)) (node (node (lf 55528894275589) (lf 14630469716) (lf 55528894275589) (lf 55528894275589)) (node (lf 113263322349706) (lf 1130514567479771162) (lf 113263322349706) (lf 113263322349706)) (node (lf 2056411) (lf 909834883848290372) (lf 2056411) (lf 2056411)) (lf 1008889885857775640))))) (node (node (node (node (node (lf 90117) (lf 83571340050456) (lf 90117) (lf 90117)) (node (lf 12148056227) (lf 16107044948) (lf 12148056227) (lf 12148056227)) (node (lf 5436448843) (lf 1130494776672829472) (lf 5436448843) (lf 5436448843)) (node (lf 2105581) (lf 122052770775120) (lf 2105581) (lf 2105581))) (node (node (lf 1663115) (lf 1026906483658948636) (lf 1663115) (lf 1663115)) (node (lf 8707655931444491223180) (lf 109959619182664) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 136354475983048) (lf 1130534361507938372) (lf 136354475983048) (lf 136354475983048)) (lf 3211553)) (node (node (lf 46732801187861) (lf 12080283700) (lf 46732801187861) (lf 46732801187861)) (node (lf 29140480991253) (lf 1026943867054456916) (lf 29140480991253) (lf 29140480991253)) (node (lf 15504007363) (lf 9396092940) (lf 15504007363) (lf 15504007363)) (lf 3228009)) (node (node (lf 88521223397517) (lf 963870381587398710) (lf 88521223397517) (lf 88521223397517)) (node (lf 5570601027) (lf 1130507969201946632) (lf 5570601027) (lf 5570601027)) (node (lf 1974385) (lf 111061412429856) (lf 1974385) (lf 1974385)) (lf 126450682920971))) (node (node (node (lf 1335443) (lf 1035911485635477528) (lf 1335443) (lf 1335443)) (node (lf 10847144912193109417990) (lf 131956697071716) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 1958095) (lf 137999715794980) (lf 1958095) (lf 1958095)) (lf 1157561459784024256)) (node (node (lf 385041) (lf 963856090620674076) (lf 385041) (lf 385041)) (node (lf 11879702695) (lf 1080973870188331080) (lf 11879702695) (lf 11879702695)) (node (lf 1126020317460381850) (lf 7453151213295266594824) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 3178801)) (node (node (lf 47832447000599) (lf 900818889976905780) (lf 47832447000599) (lf 47832447000599)) (node (lf 105015642841239) (lf 1117024657037197396) (lf 105015642841239) (lf 105015642841239)) (node (lf 61029942616103) (lf 104463537258516) (lf 61029942616103) (lf 61029942616103)) (lf 3408249)) (node (node (lf 2080595991) (lf 963870384271835190) (lf 2080595991) (lf 2080595991)) (node (lf 55531042021381) (lf 1130500272888872972) (lf 55531042021381) (lf 55531042021381)) (node (lf 974899) (lf 104464745218086) (lf 974899) (lf 974899)) (lf 126453166194790))) (node (node (node (lf 10000343173) (lf 7084369465202851627036) (lf 10000343173) (lf 10000343173)) (node (lf 96768164659336) (lf 963875879145537600) (lf 96768164659336) (lf 96768164659336)) (node (lf 5839167571) (lf 1130511270018580522) (lf 5839167571) (lf 5839167571)) (lf 3211529)) (node (node (lf 3288473609) (lf 819749695282135084) (lf 3288473609) (lf 3288473609)) (node (lf 11215908654132681342992) (lf 1035947767908483148) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 53332690034719) (lf 111059801817096) (lf 53332690034719) (lf 53332690034719)) (lf 3522881)) (node (node (lf 18143619751945) (lf 981883681927544884) (lf 18143619751945) (lf 18143619751945)) (node (lf 35738356211759) (lf 8855464099248444571744) (lf 35738356211759) (lf 35738356211759)) (node (lf 62129454227529) (lf 104463671476246) (lf 62129454227529) (lf 62129454227529)) (lf 10470121500)) (node (node (lf 106113677893777) (lf 119859653066816) (lf 106113677893777) (lf 106113677893777)) (node (lf 14430101699) (lf 1130507970007253012) (lf 14430101699) (lf 14430101699)) (node (lf 9224480056518695862450) (lf 111062486171696) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 810731500911099928))) (node (node (node (lf 9740205143286557491204) (lf 7379562406379015110684) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 26941055131685) (lf 105561572851776) (lf 26941055131685) (lf 26941055131685)) (node (lf 12618104422856248672278) (lf 16845979722) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 3326223)) (node (node (lf 1812127763) (lf 94566456328236) (lf 1812127763) (lf 1812127763)) (node (lf 16174817457) (lf 1080990361923141708) (lf 16174817457) (lf 16174817457)) (node (lf 6510338081) (lf 7453151215494289850380) (lf 6510338081) (lf 6510338081)) (lf 3391829)) (node (node (lf 10404098780955983101962) (lf 119858981978166) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 35738356162593) (lf 9150666050922397696102) (lf 35738356162593) (lf 35738356162593)) (node (lf 62129856929871) (lf 111061009776666) (lf 62129856929871) (lf 62129856929871)) (lf 14630871130)) (node (node (lf 12013838499) (lf 688204) (lf 12013838499) (lf 12013838499)) (node (lf 13490495625) (lf 1130525562327777302) (lf 13490495625) (lf 13490495625)) (node (lf 16712130743) (lf 852048) (lf 16712130743) (lf 16712130743)) (lf 10201579544)))) (node (node (node (node (lf 286727) (lf 1080947480969510936) (lf 286727) (lf 286727)) (node (lf 11611185285) (lf 125358687682646) (lf 11611185285) (lf 11611185285)) (node (lf 5436448781) (lf 16845635616) (lf 5436448781) (lf 5436448781)) (lf 1941693)) (node (node (lf 80999653353768227677749252) (lf 1116978477548535836) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1433647) (lf 9150566955237920948296) (lf 1433647) (lf 1433647)) (node (lf 136354475868312) (lf 138002266128458) (lf 136354475868312) (lf 136354475868312)) (lf 3227941)) (node (node (lf 99516339626131) (lf 12080627764) (lf 99516339626131) (lf 99516339626131)) (node (lf 99517816152213) (lf 123153758814292) (lf 99517816152213) (lf 99517816152213)) (node (lf 57731139018789) (lf 909804095912099852) (lf 57731139018789) (lf 57731139018789)) (lf 3441003)) (node (node (lf 88521223348365) (lf 1035927976699068470) (lf 88521223348365) (lf 88521223348365)) (node (lf 15235326147) (lf 137997836746760) (lf 15235326147) (lf 15235326147)) (node (lf 62129454063665) (lf 91270471270436) (lf 62129454063665) (lf 62129454063665)) (lf 125353654517844))) (node (node (node (lf 1089541) (lf 774704902915325980) (lf 1089541) (lf 1089541)) (node (lf 12282355879) (lf 131956831289446) (lf 12282355879) (lf 12282355879)) (node (lf 62127843434569) (lf 1130500274633703462) (lf 62127843434569) (lf 62127843434569)) (lf 3227907)) (node (node (lf 1433745) (lf 8412724189696705167388) (lf 1433745) (lf 1433745)) (node (lf 12819226795) (lf 125351037141068) (lf 12819226795) (lf 12819226795)) (node (lf 745549) (lf 7010456377123196321800) (lf 745549) (lf 745549)) (lf 3309873)) (node (node (lf 100615582834835) (lf 1026919677798481972) (lf 100615582834835) (lf 100615582834835)) (node (lf 1107989974220161174) (lf 1008926170412744794) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 15504007335) (lf 8781559987581718446100) (lf 15504007335) (lf 15504007335)) (lf 3506553)) (node (node (lf 6375596055) (lf 8486529194683838267446) (lf 6375596055) (lf 6375596055)) (node (lf 125907571876035) (lf 137998105182220) (lf 125907571876035) (lf 125907571876035)) (node (lf 2023669) (lf 122056931524646) (lf 2023669) (lf 2023669)) (lf 6346382606463792283672))) (node (node (node (lf 11074117765) (lf 8412535038512355262492) (lf 11074117765) (lf 11074117765)) (node (lf 1400875) (lf 1026926274868314176) (lf 1400875) (lf 1400875)) (node (lf 102157552558725185994768402) (lf 138000118644778) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (lf 3326217)) (node (node (lf 5436219409) (lf 105564659515436) (lf 5436219409) (lf 5436219409)) (node (lf 11216124835161333678096) (lf 119855223881804) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 105784551419033653416149022) (lf 7453340364479616499720) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3342661)) (node (node (lf 88520954929301) (lf 9150611980239078457396) (lf 88520954929301) (lf 88520954929301)) (node (lf 69823350956063) (lf 8855473106447699329120) (lf 69823350956063) (lf 69823350956063)) (node (lf 61030076604459) (lf 7453340372176197894166) (lf 61030076604459) (lf 61030076604459)) (lf 1026919677798285319)) (node (node (lf 123708011454609) (lf 12885770304) (lf 123708011454609) (lf 123708011454609)) (node (lf 117661570236610) (lf 1130534358286712852) (lf 117661570236610) (lf 117661570236610)) (node (lf 8523817079) (lf 111063425695806) (lf 8523817079) (lf 8523817079)) (lf 810731504266543128))) (node (node (node (lf 10268844169) (lf 864776898818342940) (lf 10268844169) (lf 10268844169)) (node (lf 1351106279510458380) (lf 1008916274136842312) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 16577716439) (lf 2007144) (lf 16577716439) (lf 16577716439)) (lf 3162391)) (node (node (lf 14161191059) (lf 94566456393772) (lf 14161191059) (lf 14161191059)) (node (lf 1466419) (lf 1117024657037197388) (lf 1466419) (lf 1466419)) (node (lf 15101321377) (lf 7453178237092054122508) (lf 15101321377) (lf 15101321377)) (lf 3162463)) (node (node (lf 120407060603027) (lf 12214681654) (lf 120407060603027) (lf 120407060603027)) (node (lf 175926222913568) (lf 136347898544234) (lf 175926222913568) (lf 175926222913568)) (node (lf 69826438324327) (lf 882790194729222170) (lf 69826438324327) (lf 69826438324327)) (lf 1138794)) (node (node (lf 15235080355) (lf 15301640268) (lf 15235080355) (lf 15235080355)) (node (lf 58829979623499) (lf 1130494776270176282) (lf 58829979623499) (lf 58829979623499)) (node (lf 1117028512710705334) (lf 7453367415764194721854) (lf 1117028512710705334) (lf 1117028512710705334)) (lf 8412580072309605793816)))) (node (node (node (node (lf 77978150488493595035746308) (lf 8855401009271242670104) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15369281669) (lf 131956025983066) (lf 15369281669) (lf 15369281669)) (node (lf 7449747535) (lf 1130525562998865952) (lf 7449747535) (lf 7449747535)) (lf 1720444884563640382)) (node (node (lf 95118293082253) (lf 1026906483659014172) (lf 95118293082253) (lf 95118293082253)) (node (lf 7449485359) (lf 8486529204579442917448) (lf 7449485359) (lf 7449485359)) (node (lf 6107586635) (lf 16845176912) (lf 6107586635) (lf 6107586635)) (lf 3260711)) (node (node (lf 99516339626117) (lf 8265006135112823734324) (lf 99516339626117) (lf 99516339626117)) (node (lf 9002857884217955877012) (lf 1117018059967332436) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1603338648727093284) (lf 7010456383720266088468) (lf 1603338648727093284) (lf 1603338648727093284)) (lf 3309935)) (node (node (lf 846764701413228692) (lf 963870381587464246) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 14161633475) (lf 1130534357481406472) (lf 14161633475) (lf 14161633475)) (node (lf 141303419363505) (lf 111061680865316) (lf 141303419363505) (lf 141303419363505)) (lf 119856096428122))) (node (node (node (lf 4630585349) (lf 810733699934355484) (lf 4630585349) (lf 4630585349)) (node (lf 127005875364007) (lf 16107159664) (lf 127005875364007) (lf 127005875364007)) (node (lf 62128917192781) (lf 1130514568285077542) (lf 62128917192781) (lf 62128917192781)) (lf 3318163)) (node (node (lf 1695919) (lf 8855464061865049227292) (lf 1695919) (lf 1695919)) (node (lf 16040583343) (lf 136347495596108) (lf 16040583343) (lf 16040583343)) (node (lf 794653) (lf 693629116385280008) (lf 794653) (lf 794653)) (lf 3522871)) (node (node (lf 117657945956498) (lf 98964502839348) (lf 117657945956498) (lf 117657945956498)) (node (lf 12953559221) (lf 1026940568922259546) (lf 12953559221) (lf 12953559221)) (node (lf 1108016365720846502) (lf 8191048005539336503318) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3416479)) (node (node (lf 35736342700049) (lf 1035927978309894198) (lf 35736342700049) (lf 35736342700049)) (node (lf 1026930679425286276) (lf 1130485979774369812) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 2023651) (lf 8191264187117543702566) (lf 2023651) (lf 2023651)) (lf 8412417942723020161048))) (node (node (node (lf 13221798021) (lf 109961632350236) (lf 13221798021) (lf 13221798021)) (node (lf 10994736874783114616842) (lf 8412679173491640680512) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 14698569923) (lf 1130507971886301232) (lf 14698569923) (lf 14698569923)) (lf 3260685)) (node (node (lf 10805715081) (lf 125355869110316) (lf 10805715081) (lf 10805715081)) (node (lf 16174686383) (lf 1117015860944044108) (lf 16174686383) (lf 16174686383)) (node (lf 123710025162959) (lf 909801896888844296) (lf 123710025162959) (lf 123710025162959)) (lf 3244363)) (node (node (lf 10805780631) (lf 1035926878798266420) (lf 10805780631) (lf 10805780631)) (node (lf 11732696719070564040734) (lf 1080987064327864416) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 1630361895557480490) (lf 7010483408616565243930) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 100064886882358)) (node (node (lf 1008911880453030032) (lf 13422395464) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 126458200178882) (lf 1130494776001740822) (lf 126458200178882) (lf 126458200178882)) (node (lf 8523800679) (lf 130854635290686) (lf 8523800679) (lf 8523800679)) (lf 109961363914776))) (node (node (node (lf 900803498022609028) (lf 8265042150715703230492) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 95119232770189) (lf 1080973869248512072) (lf 95119232770189) (lf 95119232770189)) (node (lf 15101255881) (lf 1130514569895690302) (lf 15101255881) (lf 15101255881)) (lf 3490073)) (node (node (lf 12013756563) (lf 1080958476085968940) (lf 12013756563) (lf 12013756563)) (node (lf 3691405331) (lf 1080981565829988436) (lf 3691405331) (lf 3691405331)) (node (lf 6913040483) (lf 91268860657676) (lf 6913040483) (lf 6913040483)) (lf 3342687)) (node (node (lf 119857170497674) (lf 864791189114060854) (lf 119857170497674) (lf 119857170497674)) (node (lf 869299194305052832) (lf 1130485978969063432) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 110621361578709332299202606) (lf 909811794104107034) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (lf 1008911876090232843)) (node (node (lf 1351717) (lf 16643981388) (lf 1351717) (lf 1351717)) (node (lf 99740291233317385855918090) (lf 16845586458) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 25233924214) (lf 909831585313407038) (lf 25233924214) (lf 25233924214)) (lf 900803496814116888)))) (node (node (node (node (lf 1597573) (lf 8855464059666025971736) (lf 1597573) (lf 1597573)) (node (lf 8412526040113556504708) (lf 131956428636256) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1695947) (lf 16443015204) (lf 1695947) (lf 1695947)) (lf 17249018049)) (node (node (lf 774698310208405636) (lf 1116978477548601372) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 4228243495) (lf 8855473093253559795784) (lf 4228243495) (lf 4228243495)) (node (lf 122610245001371) (lf 138004682096744) (lf 122610245001371) (lf 122610245001371)) (lf 3244331)) (node (node (lf 810731505810817156) (lf 900818887158333492) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 11437512784544503578662) (lf 1117019159478976596) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1099004218327990436) (lf 7453205263087864905748) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3359091)) (node (node (lf 2214846491) (lf 1035927976699134006) (lf 2214846491) (lf 2214846491)) (node (lf 46734412161093) (lf 1130491476795719692) (lf 46734412161093) (lf 46734412161093)) (node (lf 1153054011731837104) (lf 93469628776486) (lf 1153054011731837104) (lf 1153054011731837104)) (lf 1080987065200279648))) (node (node (node (lf 2483200005) (lf 8486313007608072929308) (lf 2483200005) (lf 2483200005)) (node (lf 11879637129) (lf 7896107289032050409536) (lf 11879637129) (lf 11879637129)) (node (lf 101553901283135817486237712) (lf 1130534359494672422) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 3514795)) (node (node (lf 2214731789) (lf 810742496564248620) (lf 2214731789) (lf 2214731789)) (node (lf 62126769446959) (lf 117654858416204) (lf 62126769446959) (lf 62126769446959)) (node (lf 1826911) (lf 7453232278088559411208) (lf 1826911) (lf 1826911)) (lf 3309887)) (node (node (lf 1253401) (lf 98963160727604) (lf 1253401) (lf 1253401)) (node (lf 12685058205) (lf 1080983764853407834) (lf 12685058205) (lf 12685058205)) (node (lf 66528037642343) (lf 91269531746326) (lf 66528037642343) (lf 66528037642343)) (lf 3539327)) (node (node (lf 87046201075363972919787536) (lf 109964048269376) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 15503794371) (lf 1130496974890811412) (lf 15503794371) (lf 15503794371)) (node (lf 2056371) (lf 11409358890) (lf 2056371) (lf 2056371)) (lf 702645113209454616))) (node (node (node (lf 1122313) (lf 125354795368476) (lf 1122313) (lf 1122313)) (node (lf 95669055742090) (lf 1026926275271098432) (lf 95669055742090) (lf 95669055742090)) (node (lf 5704818709) (lf 16443228222) (lf 5704818709) (lf 5704818709)) (lf 3211535)) (node (node (lf 1204243) (lf 900814491930394668) (lf 1204243) (lf 1204243)) (node (lf 16174686381) (lf 1080989262411497548) (lf 16174686381) (lf 16174686381)) (node (lf 123160269373646) (lf 999873890375827464) (lf 123160269373646) (lf 123160269373646)) (lf 3244369)) (node (node (lf 10268876937) (lf 109963377180726) (lf 10268876937) (lf 10268876937)) (node (lf 12886466734) (lf 1080989262411546724) (lf 12886466734) (lf 12886466734)) (node (lf 131957302001836) (lf 7453232287984164061210) (lf 131957302001836) (lf 131957302001836)) (lf 1138764)) (node (node (lf 3422855203) (lf 126457259802696) (lf 3422855203) (lf 3422855203)) (node (lf 57729259970569) (lf 16845553686) (lf 57729259970569) (lf 57729259970569)) (node (lf 7986798647) (lf 13556645962) (lf 7986798647) (lf 7986798647)) (lf 123155503644696))) (node (node (node (lf 614411) (lf 85767544733724) (lf 614411) (lf 614411)) (node (lf 103915460010125) (lf 1026930672914825288) (lf 103915460010125) (lf 103915460010125)) (node (lf 14430052505) (lf 1103512763341062206) (lf 14430052505) (lf 14430052505)) (lf 3277083)) (node (node (lf 29139004465171) (lf 8412535051706494795828) (lf 29139004465171) (lf 29139004465171)) (node (lf 12282388643) (lf 1035947767908483156) (lf 12282388643) (lf 12282388643)) (node (lf 7181459523) (lf 104463000387596) (lf 7181459523) (lf 7181459523)) (lf 3457381)) (node (node (lf 15944730714125) (lf 900819986133090358) (lf 15944730714125) (lf 15944730714125)) (node (lf 1153027620231053472) (lf 1130496974085505032) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 131957436235950) (lf 7453232291282698944544) (lf 131957436235950) (lf 131957436235950)) (lf 119856096297036)) (node (node (lf 10773132750418740527108) (lf 15033172052) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 119860593516682) (lf 137999044706330) (lf 119860593516682) (lf 119860593516682)) (node (lf 2105595) (lf 999906875724660804) (lf 2105595) (lf 2105595)) (lf 1026904284635693080))))) (node (node (node (node (node (lf 155653) (lf 981868287690965016) (lf 155653) (lf 155653)) (node (lf 15369281699) (lf 16643981396) (lf 15369281699) (lf 15369281699)) (node (lf 44535388921869) (lf 1130496975696117792) (lf 44535388921869) (lf 44535388921869)) (lf 2105533)) (node (node (lf 1155085) (lf 1035913683047907356) (lf 1155085) (lf 1155085)) (node (lf 8707709976289488486540) (lf 8855401035659521736776) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 123159665246360) (lf 138002265931850) (lf 123159665246360) (lf 123159665246360)) (lf 3244321)) (node (node (lf 83418980732527781374738436) (lf 123157382692916) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 169328347856932) (lf 1035951066443415636) (lf 169328347856932) (lf 169328347856932)) (node (lf 15504007331) (lf 130851279847436) (lf 15504007331) (lf 15504007331)) (lf 3342697)) (node (node (lf 103914654638235) (lf 981884780365316150) (lf 103914654638235) (lf 103914654638235)) (node (lf 1614019) (lf 1103489669972656136) (lf 1614019) (lf 1614019)) (node (lf 62129856913489) (lf 130852622024736) (lf 62129856913489) (lf 62129856913489)) (lf 119856096297044))) (node (node (node (lf 1597587) (lf 9150666008041444212760) (lf 1597587) (lf 1597587)) (node (lf 88859811120685952352403462) (lf 136354743648356) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 16040845519) (lf 1130525563267301412) (lf 16040845519) (lf 16040845519)) (lf 3187075)) (node (node (lf 385055) (lf 8486484144393913319452) (lf 385055) (lf 385055)) (node (lf 12819243183) (lf 1117002667207360584) (lf 12819243183) (lf 12819243183)) (node (lf 9224371956382669815962) (lf 82472499068936) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3211569)) (node (node (lf 84022336846697872777953286) (lf 98961684267060) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 105015642742935) (lf 131949851967572) (lf 105015642742935) (lf 105015642742935)) (node (lf 13208400242012188368994) (lf 111060607123476) (lf 13208400242012188368994) (lf 13208400242012188368994)) (lf 3424633)) (node (node (lf 4228112411) (lf 8486484158687564480566) (lf 4228112411) (lf 4228112411)) (node (lf 97926090784102505085681668) (lf 16442818572) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 811059) (lf 107763280150566) (lf 811059) (lf 811059)) (lf 1080990361923141639))) (node (node (node (lf 11074084997) (lf 819740899189112860) (lf 11074084997) (lf 11074084997)) (node (lf 11141415048) (lf 1008911876090331200) (lf 11141415048) (lf 11141415048)) (node (lf 6107619411) (lf 1130514568553513002) (lf 6107619411) (lf 6107619411)) (lf 3227913)) (node (node (lf 5435957257) (lf 819749695819005996) (lf 5435957257) (lf 5435957257)) (node (lf 11216124835161333678124) (lf 119853881704524) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 69825498701911) (lf 9127460872) (lf 69825498701911) (lf 69825498701911)) (lf 3547567)) (node (node (lf 1261025489527685140) (lf 8412724202890844700724) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 35738356211743) (lf 9150612004428334268512) (lf 35738356211743) (lf 35738356211743)) (node (lf 66527500738633) (lf 111060741341206) (lf 66527500738633) (lf 66527500738633)) (lf 11543863340)) (node (node (lf 123705863938193) (lf 123158187999296) (lf 123705863938193) (lf 123705863938193)) (node (lf 15503843523) (lf 1130514567077117972) (lf 15503843523) (lf 15503843523)) (node (lf 2040053) (lf 11812012080) (lf 2040053) (lf 2040053)) (lf 8412526029114077249560))) (node (node (node (lf 9740205143287027277830) (lf 864776895999770652) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 26941055131661) (lf 109956800544840) (lf 26941055131661) (lf 26941055131661)) (node (lf 1540295949585891350) (lf 2007120) (lf 1540295949585891350) (lf 1540295949585891350)) (lf 3195157)) (node (node (lf 10134659219) (lf 1008900880974118956) (lf 10134659219) (lf 10134659219)) (node (lf 16174686353) (lf 1117019159478976588) (lf 16174686353) (lf 16174686353)) (node (lf 53332689952801) (lf 7453160222693544607756) (lf 53332689952801) (lf 53332689952801)) (lf 3490133)) (node (node (lf 85232590831888008332066826) (lf 123157516910646) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 175926223028272) (lf 1080990362862747750) (lf 175926223028272) (lf 175926223028272)) (node (lf 62129856929839) (lf 7453340374375221149722) (lf 62129856929839) (lf 62129856929839)) (lf 15033524320)) (node (node (lf 15235063971) (lf 14362001484) (lf 15235063971) (lf 15235063971)) (node (lf 1646729) (lf 1130534358420930582) (lf 1646729) (lf 1646729)) (node (lf 16577781975) (lf 15972810832) (lf 16577781975) (lf 16577781975)) (lf 864774696976515096)))) (node (node (node (node (lf 286739) (lf 1116976278525345816) (lf 286739) (lf 286739)) (node (lf 15369347237) (lf 14362329174) (lf 15369347237) (lf 15369347237)) (node (lf 1695823) (lf 1130507970812559392) (lf 1695823) (lf 1695823)) (lf 1153058959936815292)) (node (node (lf 81000833945388945089052676) (lf 85770363306012) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 3288719403) (lf 981894678385999944) (lf 3288719403) (lf 3288719403)) (node (lf 1794139) (lf 1130534361910591562) (lf 1794139) (lf 1794139)) (lf 3162407)) (node (node (lf 86321931657349) (lf 864790089602433076) (lf 86321931657349) (lf 86321931657349)) (node (lf 1098981675319574692) (lf 1035953265466703956) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 1603338648727339076) (lf 8781559983183671934988) (lf 1603338648727339076) (lf 1603338648727339076)) (lf 3457387)) (node (node (lf 103914654638229) (lf 100062672289846) (lf 103914654638229) (lf 103914654638229)) (node (lf 1663171) (lf 1130525561388253192) (lf 1663171) (lf 1663171)) (node (lf 1657386792662138960) (lf 765702103586127908) (lf 1657386792662138960) (lf 1657386792662138960)) (lf 126450682986507))) (node (node (node (lf 872488965) (lf 774704903452196892) (lf 872488965) (lf 872488965)) (node (lf 15503581351) (lf 15436071014) (lf 15503581351) (lf 15503581351)) (node (lf 62128917192783) (lf 16443031590) (lf 62128917192783) (lf 62128917192783)) (lf 3252619)) (node (node (lf 1695889) (lf 8486511165991677591580) (lf 1695889) (lf 1695889)) (node (lf 16040452267) (lf 126450682986572) (lf 16040452267) (lf 16040452267)) (node (lf 745501) (lf 7231817306008113594376) (lf 745501) (lf 745501)) (lf 3391797)) (node (node (lf 118209782161559) (lf 1035926877187440692) (lf 118209782161559) (lf 118209782161559)) (node (lf 1107986125593821334) (lf 8855446081551400173658) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 16577847527) (lf 1071938082557460500) (lf 16577847527) (lf 16577847527)) (lf 3539321)) (node (node (lf 6375858207) (lf 8855464076158700388406) (lf 6375858207) (lf 6375858207)) (node (lf 125907571875973) (lf 1130525561656688652) (lf 125907571875973) (lf 125907571875973)) (node (lf 2007267) (lf 11140923430) (lf 2007267) (lf 2007267)) (lf 7084252369413516525592))) (node (node (node (lf 13221601413) (lf 8486322014807327686684) (lf 13221601413) (lf 13221601413)) (node (lf 58827026571307) (lf 1035933474257272896) (lf 58827026571307) (lf 58827026571307)) (node (lf 14698602707) (lf 1130534359763107882) (lf 14698602707) (lf 14698602707)) (lf 3178765)) (node (node (lf 9731940489) (lf 11543347244) (lf 9731940489) (lf 9731940489)) (node (lf 11879702701) (lf 1026943867054456908) (lf 11879702701) (lf 11879702701)) (node (lf 105785658228184424664121374) (lf 855758701360300040) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3457353)) (node (node (lf 84122774184073) (lf 1026919679543509044) (lf 84122774184073) (lf 84122774184073)) (node (lf 69823216672815) (lf 1035951068054077536) (lf 69823216672815) (lf 69823216672815)) (node (lf 1630363545429098570) (lf 8191210135125922136086) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 1026919677798285323)) (node (node (lf 864779649611399312) (lf 131954281152576) (lf 864779649611399312) (lf 864779649611399312)) (node (lf 126457663258818) (lf 1130488178931875862) (lf 126457663258818) (lf 126457663258818)) (node (lf 8121147495) (lf 12751339582) (lf 8121147495) (lf 8121147495)) (lf 100065759117336))) (node (node (node (lf 110511187435657) (lf 900805692481929244) (lf 110511187435657) (lf 110511187435657)) (node (lf 97318390292645) (lf 1026930672914759752) (lf 97318390292645) (lf 97318390292645)) (node (lf 14967038103) (lf 2056296) (lf 14967038103) (lf 14967038103)) (lf 3227927)) (node (node (lf 10403111059) (lf 981879285223211052) (lf 10403111059) (lf 10403111059)) (node (lf 3691421747) (lf 131949851967564) (lf 3691421747) (lf 3691421747)) (node (lf 17248821409) (lf 7010483400919983849484) (lf 17248821409) (lf 17248821409)) (lf 3244383)) (node (node (lf 85772310036618) (lf 131953610063926) (lf 85772310036618) (lf 85772310036618)) (node (lf 106115691323553) (lf 1117024657439916144) (lf 106115691323553) (lf 106115691323553)) (node (lf 69826438324303) (lf 882790196339834906) (lf 69826438324303) (lf 69826438324303)) (lf 16107044871)) (node (node (lf 12013887651) (lf 15435874380) (lf 12013887651) (lf 12013887651)) (node (lf 58829979639883) (lf 1130496975293464602) (lf 58829979639883) (lf 58829979639883)) (node (lf 2039929) (lf 882809985938522174) (lf 2039929) (lf 2039929)) (lf 864774699795087384)))) (node (node (node (node (lf 1138821) (lf 8412724187497681911832) (lf 1138821) (lf 1138821)) (node (lf 125906229502117) (lf 14630764634) (lf 125906229502117) (lf 125906229502117)) (node (lf 6375989323) (lf 137999447556128) (lf 6375989323) (lf 6375989323)) (lf 1720444884563509310)) (node (node (lf 95118293049477) (lf 1035913683047972892) (lf 95118293049477) (lf 95118293049477)) (node (lf 3154468903) (lf 8855464086054305038408) (lf 3154468903) (lf 3154468903)) (node (lf 6107521051) (lf 138004682096720) (lf 6107521051) (lf 6107521051)) (lf 3309863)) (node (node (lf 6641530511650192507012) (lf 8412580087702768582708) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1098981675319459988) (lf 125352782102612) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 125909316706469) (lf 7453178241490100633620) (lf 125909316706469) (lf 125909316706469)) (lf 3408241)) (node (node (lf 846764701413228684) (lf 981884780365381686) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 15235375299) (lf 1130484879725854732) (lf 15235375299) (lf 15235375299)) (node (lf 140753663541484) (lf 11006705700) (lf 140753663541484) (lf 140753663541484)) (lf 119856096591962))) (node (node (node (lf 1409392645) (lf 810733700471226396) (lf 1409392645) (lf 1409392645)) (node (lf 1035927981531652258) (lf 16644030584) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 62128917192777) (lf 137999850012710) (lf 62128917192777) (lf 62128917192777)) (lf 3350935)) (node (node (lf 113261375783050) (lf 1026906485403975708) (lf 113261375783050) (lf 113261375783050)) (node (lf 1450033) (lf 8456405068) (lf 1450033) (lf 1450033)) (node (lf 696397) (lf 87970057289736) (lf 696397) (lf 696397)) (lf 3211583)) (node (node (lf 963870386017198226) (lf 981883680853753908) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 12953559213) (lf 1035947768177016922) (lf 12953559213) (lf 12953559213)) (node (lf 62129454243941) (lf 87970996813846) (lf 62129454243941) (lf 62129454243941)) (lf 3359103)) (node (node (lf 87045020344130017658339344) (lf 1080963973644107830) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 125357748953220) (lf 1130488178797658132) (lf 125357748953220) (lf 125357748953220)) (node (lf 2023635) (lf 7453277332776530870314) (lf 2023635) (lf 2023635)) (lf 8486204919017992585240))) (node (node (node (lf 73735) (lf 10469605404) (lf 73735) (lf 73735)) (node (lf 10994736874783047434250) (lf 963875881829974080) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 14698569875) (lf 134701986218032) (lf 14698569875) (lf 14698569875)) (lf 3293453)) (node (node (lf 11879456905) (lf 11543593004) (lf 11879456905) (lf 11879456905)) (node (lf 132504104607919) (lf 123153758814284) (lf 132504104607919) (lf 132504104607919)) (node (lf 122610245099727) (lf 8191264170624869285896) (lf 122610245099727) (lf 122610245099727)) (lf 3342667)) (node (node (lf 10268893321) (lf 9150666023434607001652) (lf 10268893321) (lf 10268893321)) (node (lf 106115691372719) (lf 8855473108646722584676) (lf 106115691372719) (lf 106115691372719)) (node (lf 16175177957) (lf 7453205266386399789082) (lf 16175177957) (lf 16175177957)) (lf 12885426183)) (node (node (lf 1335331) (lf 13422461000) (lf 1335331) (lf 1335331)) (node (lf 1646665) (lf 1130496975025029142) (lf 1646665) (lf 1646665)) (node (lf 8523800663) (lf 111063828348996) (lf 8523800663) (lf 8523800663)) (lf 10201169944))) (node (node (node (lf 106507) (lf 8855337961075482624028) (lf 106507) (lf 106507)) (node (lf 97318390243469) (lf 1117002666804346952) (lf 97318390243469) (lf 97318390243469)) (node (lf 16711950551) (lf 138001460625470) (lf 16711950551) (lf 16711950551)) (lf 3162395)) (node (node (lf 14161240211) (lf 94566456573996) (lf 14161240211) (lf 14161240211)) (node (lf 12282405043) (lf 117656200593492) (lf 12282405043) (lf 12282405043)) (node (lf 7181475939) (lf 7453232280287582666764) (lf 7181475939) (lf 7181475939)) (lf 3514795)) (node (node (lf 1286173) (lf 864791189650931766) (lf 1286173) (lf 1286173)) (node (lf 1153027620231151792) (lf 1130488177992351752) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 132507192058063) (lf 84669375315994) (lf 132507192058063) (lf 132507192058063)) (lf 105560230330375)) (node (node (lf 55528894275619) (lf 1032268) (lf 55528894275619) (lf 55528894275619)) (node (lf 99740291233317385788735498) (lf 1130507970409906202) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 25233924200) (lf 1071961172301643838) (lf 25233924200) (lf 25233924200)) (lf 83568521478168)))) (node (node (node (node (lf 1204363) (lf 9150611964845915668504) (lf 1204363) (lf 1204363)) (node (lf 1368103) (lf 15033417824) (lf 1368103) (lf 1368103)) (node (lf 14966972619) (lf 16845668388) (lf 14966972619) (lf 14966972619)) (lf 17248952545)) (node (node (lf 774704907479523466) (lf 85770363371548) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 7449468967) (lf 9150620998433449492552) (lf 7449468967) (lf 7449468967)) (node (lf 1126021967331868874) (lf 7010393326728413020168) (lf 1126021967331868874) (lf 1126021967331868874)) (lf 3260715)) (node (node (lf 810733704834072708) (lf 8412616116499787612212) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 11437512784544503578646) (lf 126452293746772) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 9003074083391570215076) (lf 91269397528596) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3391859)) (node (node (lf 2214846487) (lf 100062672355382) (lf 2214846487) (lf 2214846487)) (node (lf 55530505183301) (lf 1130493675819008012) (lf 55530505183301) (lf 55530505183301)) (node (lf 140753663541424) (lf 7453250308979743342630) (lf 140753663541424) (lf 140753663541424)) (lf 123154631475296))) (node (node (node (lf 4630683653) (lf 8855247889082935050268) (lf 4630683653) (lf 4630683653)) (node (lf 11879620745) (lf 8043681241621995257920) (lf 11879620745) (lf 11879620745)) (node (lf 101553901350691461298487312) (lf 1130500274902138922) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (lf 3547567)) (node (node (lf 3288473613) (lf 810742499382820908) (lf 3288473613) (lf 3288473613)) (node (lf 62126769446957) (lf 117656200593484) (lf 62126769446957) (lf 62126769446957)) (node (lf 53332690034775) (lf 7453250292487068925960) (lf 53332690034775) (lf 53332690034775)) (lf 3350935)) (node (node (lf 18143619768341) (lf 1080962874132299828) (lf 18143619768341) (lf 18143619768341)) (node (lf 12684992669) (lf 119855224012890) (lf 12684992669) (lf 12684992669)) (node (lf 62129454243913) (lf 7453232285785140805654) (lf 62129454243913) (lf 62129454243913)) (lf 702645114081869848)) (node (node (lf 88521223381137) (lf 12885524544) (lf 88521223381137) (lf 88521223381137)) (node (lf 14430101705) (lf 1130500273425743892) (lf 14430101705) (lf 14430101705)) (node (lf 1859795) (lf 7453340383171314171946) (lf 1859795) (lf 1859795)) (lf 6641602569237720039448))) (node (node (node (lf 9739988966106397196292) (lf 126454307012636) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 94569476931722) (lf 8855464081656258527296) (lf 94569476931722) (lf 94569476931722)) (node (lf 1531270608053633044) (lf 16845881406) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3244303)) (node (node (lf 1543675923) (lf 94563637755948) (lf 1543675923) (lf 1543675923)) (node (lf 132504104607917) (lf 1117018059967332428) (lf 132504104607917) (lf 132504104607917)) (node (lf 123160269340878) (lf 999873891047030792) (lf 123160269340878) (lf 123160269340878)) (lf 3260753)) (node (node (lf 10805780617) (lf 12214435894) (lf 10805780617) (lf 10805780617)) (node (lf 105565935550638) (lf 9150666049822886068324) (lf 105565935550638) (lf 105565935550638)) (node (lf 1957999) (lf 7453250302382673575962) (lf 1957999) (lf 1957999)) (lf 688135)) (node (node (lf 2886000675) (lf 131954818023496) (lf 2886000675) (lf 2886000675)) (node (lf 57729796874249) (lf 1130507970141470742) (lf 57729796874249) (lf 57729796874249)) (node (lf 7986667575) (lf 122059347443786) (lf 7986667575) (lf 7986667575)) (lf 125354526933016))) (node (node (node (lf 1155211) (lf 963856087936237596) (lf 1155211) (lf 1155211)) (node (lf 130303739076749) (lf 1035937872303784008) (lf 130303739076749) (lf 130303739076749)) (node (lf 16711950537) (lf 1130534361105285182) (lf 16711950537) (lf 16711950537)) (lf 3293467)) (node (node (lf 29139004497941) (lf 105565196386356) (lf 29139004497941) (lf 29139004497941)) (node (lf 12282388627) (lf 1080983764853276756) (lf 12282388627) (lf 12282388627)) (node (lf 15504023779) (lf 107761535320076) (lf 15504023779) (lf 15504023779)) (lf 3506533)) (node (node (lf 18143888187405) (lf 900819986669961270) (lf 18143888187405) (lf 18143888187405)) (node (lf 1153027620096835744) (lf 1130500272620437512) (lf 1153027620096835744) (lf 1153027620096835744)) (node (lf 131957436039342) (lf 747685504442744864) (lf 131957436039342) (lf 131957436039342)) (lf 123154631229516)) (node (node (lf 10773348923200854310916) (lf 15301640276) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 119860392116362) (lf 1130525562596212762) (lf 119860392116362) (lf 119860392116362)) (node (lf 2056429) (lf 999906876395864132) (lf 2056429) (lf 2056429)) (lf 1035911484024651800))))) (node (node (node (node (node (lf 286725) (lf 1026904284635758616) (lf 286725) (lf 286725)) (node (lf 125905692565667) (lf 1032276) (lf 125905692565667) (lf 125905692565667)) (node (lf 42336231399437) (lf 1130500274231050272) (lf 42336231399437) (lf 42336231399437)) (lf 2007277)) (node (node (lf 24740152582149) (lf 85769021128732) (lf 24740152582149) (lf 24740152582149)) (node (lf 8707709974640019669132) (lf 963880279876485192) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 136354475983000) (lf 1130525565817438282) (lf 136354475983000) (lf 136354475983000)) (lf 3277089)) (node (node (lf 86321931657363) (lf 125356405981236) (lf 86321931657363) (lf 86321931657363)) (node (lf 169328347856916) (lf 123152416637012) (lf 169328347856916) (lf 169328347856916)) (node (lf 1035953273856082082) (lf 7453340366678639755276) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 3359083)) (node (node (lf 86322065875085) (lf 1008906378532192310) (lf 86322065875085) (lf 86322065875085)) (node (lf 13624713411) (lf 1130514566271811592) (lf 13624713411) (lf 13624713411)) (node (lf 62129856913457) (lf 7453340377673756033056) (lf 62129856913457) (lf 62129856913457)) (lf 125351037140999))) (node (node (node (lf 1597603) (lf 6641602571436743295004) (lf 1597603) (lf 1597603)) (node (lf 12282290339) (lf 15301853284) (lf 12282290339) (lf 12282290339)) (node (lf 53331750412365) (lf 1130534359360454692) (lf 53331750412365) (lf 53331750412365)) (lf 3195139)) (node (node (lf 81605370723245044590002182) (lf 9150566931048665137180) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 16040468655) (lf 119852807913548) (lf 16040468655) (lf 16040468655)) (node (lf 794715) (lf 7010438362724686807048) (lf 794715) (lf 794715)) (lf 3244337)) (node (node (lf 84023517438318590189256710) (lf 981883680853688372) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 855784546461073558) (lf 1035945570495938646) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 108203214782563847118798886) (lf 9932963860) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3449251)) (node (node (lf 6375596059) (lf 981884782781349942) (lf 6375596059) (lf 6375596059)) (node (lf 97926681079912863791333380) (lf 16845471756) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 679987) (lf 111061815083046) (lf 679987) (lf 679987)) (lf 131948912394247))) (node (node (node (lf 13221568645) (lf 819740899725983772) (lf 13221568645) (lf 13221568645)) (node (lf 11812520072) (lf 1026926274868248640) (lf 11812520072) (lf 11812520072)) (node (lf 5839151171) (lf 138000118448170) (lf 5839151171) (lf 5839151171)) (lf 3260681)) (node (node (lf 3288604689) (lf 819749697295401004) (lf 3288604689) (lf 3288604689)) (node (lf 11216124826914795126800) (lf 1080983764853276748) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 69825364451415) (lf 9127657480) (lf 69825364451415) (lf 69825364451415)) (lf 3195205)) (node (node (lf 1261021641035644936) (lf 8486529193584326639668) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 69823350956087) (lf 1026943868799320160) (lf 69823350956087) (lf 69823350956087)) (node (lf 66528037642313) (lf 10067181590) (lf 66528037642313) (lf 66528037642313)) (lf 94563637493767)) (node (node (lf 123708011454621) (lf 125357211287616) (lf 123708011454621) (lf 123708011454621)) (node (lf 15503909059) (lf 137998642053140) (lf 15503909059) (lf 15503909059)) (node (lf 2007269) (lf 7453340386469849055280) (lf 2007269) (lf 2007269)) (lf 8486313005409049673752))) (node (node (node (lf 10268778629) (lf 7896071240443822080028) (lf 10268778629) (lf 10268778629)) (node (lf 24741897609229) (lf 963880277192048712) (lf 24741897609229) (lf 24741897609229)) (node (lf 1761491) (lf 2056272) (lf 1761491) (lf 1761491)) (lf 3227925)) (node (node (lf 10403094675) (lf 1035922479140995116) (lf 10403094675) (lf 10403094675)) (node (lf 132504104607889) (lf 126452293746764) (lf 132504104607889) (lf 132504104607889)) (node (lf 6510223393) (lf 84671790792716) (lf 6510223393) (lf 6510223393)) (lf 3359063)) (node (node (lf 10404368998033204142090) (lf 125356540198966) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 175926223028256) (lf 1117019159881777254) (lf 175926223028256) (lf 175926223028256)) (node (lf 69826572574823) (lf 8191210137324945391642) (lf 69826572574823) (lf 69826572574823)) (lf 15301640199)) (node (node (lf 11476983971) (lf 14630469708) (lf 11476983971) (lf 11476983971)) (node (lf 13490495625) (lf 1130491477735243802) (lf 13490495625) (lf 13490495625)) (node (lf 16577781943) (lf 130856782774366) (lf 16577781943) (lf 16577781943)) (lf 8043645190834743672856)))) (node (node (node (node (lf 548883) (lf 83571340115992) (lf 548883) (lf 548883)) (node (lf 12148056197) (lf 123159932829786) (lf 12148056197) (lf 12148056197)) (node (lf 5436465227) (lf 1130514567882424352) (lf 5436465227) (lf 5436465227)) (lf 69826438225983)) (node (node (lf 81000834017446539126980612) (lf 963856087936303132) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 3288719399) (lf 8412724213885960978504) (lf 3288719399) (lf 3288719399)) (node (lf 6376087627) (lf 138003608223824) (lf 6376087627) (lf 6376087627)) (lf 3211559)) (node (node (lf 99516339658901) (lf 864790090139303988) (lf 99516339658901) (lf 99516339658901)) (node (lf 1098981675319574676) (lf 125351439925332) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 1603338648727339044) (lf 82473304375316) (lf 1603338648727339044) (lf 1603338648727339044)) (lf 3244399)) (node (node (lf 103914654638221) (lf 1080963973643862070) (lf 103914654638221) (lf 103914654638221)) (node (lf 1728707) (lf 134699302060040) (lf 1728707) (lf 1728707)) (node (lf 1657386792662138928) (lf 792723701350400036) (lf 1657386792662138928) (lf 1657386792662138928)) (lf 1008926172627337306))) (node (node (node (lf 1409359877) (lf 8043555121041219354652) (lf 1409359877) (lf 1409359877)) (node (lf 15503646887) (lf 16107044970) (lf 15503646887) (lf 15503646887)) (node (lf 53331750395977) (lf 16845684774) (lf 53331750395977) (lf 53331750395977)) (lf 3260675)) (node (node (lf 1433739) (lf 9150593952646429409308) (lf 1433739) (lf 1433739)) (node (lf 12819226791) (lf 7114227788) (lf 12819226791) (lf 12819226791)) (node (lf 794709) (lf 7453178234893030866952) (lf 794709) (lf 794709)) (lf 3522869)) (node (node (lf 118209782145171) (lf 98963160662068) (lf 118209782145171) (lf 118209782145171)) (node (lf 1107989974220062870) (lf 9150593986731289870426) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 16040911015) (lf 7010456384819777716246) (lf 16040911015) (lf 16040911015)) (lf 3187075)) (node (node (lf 1318945) (lf 1026920779055136822) (lf 1318945) (lf 1318945)) (node (lf 125357748953282) (lf 137998105378828) (lf 125357748953282) (lf 125357748953282)) (node (lf 2007219) (lf 130853024677926) (lf 2007219) (lf 2007219)) (lf 702645110390882328))) (node (node (node (lf 11074183301) (lf 819740901202378780) (lf 11074183301) (lf 11074183301)) (node (lf 10994466657705893576714) (lf 1080969471202066496) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 14430134467) (lf 16443113520) (lf 14430134467) (lf 14430134467)) (lf 3195149)) (node (node (lf 10805715085) (lf 11543412780) (lf 10805715085) (lf 10805715085)) (node (lf 106114751783085) (lf 1035951066443415628) (lf 106114751783085) (lf 106114751783085)) (node (lf 123710025195735) (lf 7453367386077380771848) (lf 123710025195735) (lf 123710025195735)) (lf 3162443)) (node (node (lf 10268893333) (lf 8855473082258443518004) (lf 10268893333) (lf 10268893333)) (node (lf 69823216672799) (lf 1080987063388291168) (lf 69823216672799) (lf 69823216672799)) (node (lf 1630363545429098538) (lf 909809593470238742) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 12214255623)) (node (node (lf 1008894837687255184) (lf 136352327729216) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 126458200129730) (lf 1130491477466808342) (lf 126458200129730) (lf 126458200129730)) (node (lf 8121147479) (lf 122058542137406) (lf 8121147479) (lf 8121147479)) (lf 8412535036313332006936))) (node (node (node (lf 13490069641) (lf 7896107269240841109532) (lf 13490069641) (lf 13490069641)) (node (lf 97318390292621) (lf 1035937872303718472) (lf 97318390292621) (lf 97318390292621)) (node (lf 1761431) (lf 16443621486) (lf 1761431) (lf 1761431)) (lf 3277079)) (node (node (lf 12013723795) (lf 1008900881645305900) (lf 12013723795) (lf 12013723795)) (node (lf 3557187603) (lf 1026938369496236116) (lf 3557187603) (lf 3557187603)) (node (lf 140752589668512) (lf 7453205258689818394636) (lf 140752589668512) (lf 140752589668512)) (lf 3277151)) (node (node (lf 119857237680266) (lf 136351656640566) (lf 119857237680266) (lf 119857237680266)) (node (lf 141300197744801) (lf 1130480481410842632) (lf 141300197744801) (lf 141300197744801)) (node (lf 69826438324271) (lf 909811792493494298) (lf 69826438324271) (lf 69826438324271)) (lf 900825483422728203)) (node (node (lf 15235113123) (lf 868428) (lf 15235113123) (lf 15235113123)) (node (lf 58829979607107) (lf 1130500273828397082) (lf 58829979607107) (lf 58829979607107)) (node (lf 206716307161192) (lf 882809987549134910) (lf 206716307161192) (lf 206716307161192)) (lf 8043681219631762702360)))) (node (node (node (node (lf 1204357) (lf 8486529178191163850776) (lf 1204357) (lf 1204357)) (node (lf 125905692565637) (lf 125359358771296) (lf 125905692565637) (lf 125905692565637)) (node (lf 7449731147) (lf 1130534359092019232) (lf 7449731147) (lf 7449731147)) (lf 17249018097)) (node (node (lf 6346382602072256233604) (lf 85769021194268) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 4228243499) (lf 9150611991234194735176) (lf 4228243499) (lf 4228243499)) (node (lf 52232909840411) (lf 138003608305758) (lf 52232909840411) (lf 52232909840411)) (lf 3162411)) (node (node (lf 702645114753925252) (lf 8486367063997741006900) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 1499191) (lf 126450951569492) (lf 1499191) (lf 1499191)) (node (lf 1099008066820260036) (lf 87970862596116) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3457393)) (node (node (lf 846763051944411276) (lf 1008906378532257846) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1613893) (lf 1130485979237498892) (lf 1613893) (lf 1613893)) (node (lf 1153054011731837104) (lf 7453340379872779288612) (lf 1153054011731837104) (lf 1153054011731837104)) (lf 1026943869671735392))) (node (node (node (lf 2483134469) (lf 8264952078723155656732) (lf 2483134469) (lf 2483134469)) (node (lf 11879637157) (lf 900825483691229248) (lf 11879637157) (lf 11879637157)) (node (lf 62127843385361) (lf 1130525563401519142) (lf 62127843385361) (lf 62127843385361)) (lf 3449251)) (node (node (lf 1187857) (lf 1035913684658733084) (lf 1187857) (lf 1187857)) (node (lf 35737416622125) (lf 1008923970718318668) (lf 35737416622125) (lf 35737416622125)) (node (lf 696349) (lf 7453205256490795139080) (lf 696349) (lf 696349)) (lf 3244351)) (node (node (lf 117659959230615) (lf 1026919677798547508) (lf 117659959230615) (lf 117659959230615)) (node (lf 12953559197) (lf 8855473103149164445786) (lf 12953559197) (lf 12953559197)) (node (lf 66527500755045) (lf 7453205264187376533526) (lf 66527500755045) (lf 66527500755045)) (lf 3383707)) (node (node (lf 87046200935750735069642768) (lf 100064014712886) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 13893181635) (lf 1130491477332590612) (lf 13893181635) (lf 13893181635)) (node (lf 2023603) (lf 792726999885283370) (lf 2023603) (lf 2023603)) (lf 702645111867277336))) (node (node (node (lf 188423) (lf 10469670940) (lf 188423) (lf 188423)) (node (lf 783720904639398026) (lf 8412697187890150195264) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 5704933445) (lf 1130525564072607792) (lf 5704933445) (lf 5704933445)) (lf 3326221)) (node (node (lf 11879587985) (lf 11543756844) (lf 11879587985) (lf 11879587985)) (node (lf 12953460909) (lf 1035953265466703948) (lf 12953460909) (lf 12953460909)) (node (lf 1008928926708973774) (lf 909801898499457032) (lf 1008928926708973774) (lf 1008928926708973774)) (lf 3178833)) (node (node (lf 88520954912905) (lf 1080962875072053300) (lf 88520954912905) (lf 88520954912905)) (node (lf 105565935550638) (lf 9150621013826612281444) (lf 105565935550638) (lf 105565935550638)) (node (lf 16175177901) (lf 7453223280784909303834) (lf 16175177901) (lf 16175177901)) (lf 622599)) (node (node (lf 2617548835) (lf 119860189937736) (lf 2617548835) (lf 2617548835)) (node (lf 57729796874309) (lf 1130500273559961622) (lf 57729796874309) (lf 57729796874309)) (node (lf 8523800631) (lf 13153992772) (lf 8523800631) (lf 8523800631)) (lf 10201235480))) (node (node (node (lf 221195) (lf 9150485866255372320796) (lf 221195) (lf 221195)) (node (lf 103915728511117) (lf 963880277192114248) (lf 103915728511117) (lf 103915728511117)) (node (lf 15101255833) (lf 1130525565012131902) (lf 15101255833) (lf 15101255833)) (lf 3195163)) (node (node (lf 1220629) (lf 1080958477025542188) (lf 1220629) (lf 1220629)) (node (lf 12148170915) (lf 1008926169741606996) (lf 12148170915) (lf 12148170915)) (node (lf 7181492323) (lf 765688909446594572) (lf 7181492323) (lf 7181492323)) (lf 3375461)) (node (node (lf 18143888236565) (lf 8265006136212335362102) (lf 18143888236565) (lf 18143888236565)) (node (lf 1153027620231151776) (lf 1130493675550572552) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 132507192058031) (lf 7453223284083444187168) (lf 132507192058031) (lf 132507192058031)) (lf 963880277192015879)) (node (node (lf 55528894341157) (lf 14362001492) (lf 55528894341157) (lf 55528894341157)) (node (lf 120410416439491) (lf 1130511268944838682) (lf 120410416439491) (lf 120410416439491)) (node (lf 140754200477940) (lf 909834882237677636) (lf 140754200477940) (lf 140754200477940)) (lf 981868287690899480)))) (node (node (node (node (lf 1335435) (lf 1026904286380720152) (lf 1335435) (lf 1335435)) (node (lf 10846928735012479320070) (lf 126459138850916) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 16040714443) (lf 1130507971080994852) (lf 16040714443) (lf 16040714443)) (lf 17248952513)) (node (node (lf 774704907278172292) (lf 8412679153700431380508) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 7449600047) (lf 109959619362888) (lf 7449600047) (lf 7449600047)) (node (lf 1126021967331868826) (lf 7453115184498247565320) (lf 1126021967331868826) (lf 1126021967331868826)) (lf 3309867)) (node (node (lf 810733705035423876) (lf 8855337974269622157364) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 11437512780695877238806) (lf 131948912394324) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1099008066820014244) (lf 7453232284685629177876) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 3252619)) (node (node (lf 4228128799) (lf 1080963973643927606) (lf 4228128799) (lf 4228128799)) (node (lf 55531042054213) (lf 1130494775330652172) (lf 55531042054213) (lf 55531042054213)) (node (lf 140753663525040) (lf 96768163708966) (lf 140753663525040) (lf 140753663525040)) (lf 1080989262411497483))) (node (node (node (lf 4630814725) (lf 810733703289798684) (lf 4630814725) (lf 4630814725)) (node (lf 96768164659336) (lf 900825487046672448) (lf 96768164659336) (lf 96768164659336)) (node (lf 101553901350691461298454544) (lf 16845717546) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 3383707)) (node (node (lf 5435957261) (lf 100067101294636) (lf 5435957261) (lf 5435957261)) (node (lf 62125695672337) (lf 1008926169741606988) (lf 62125695672337) (lf 62125695672337)) (node (lf 53332690034767) (lf 104462731952136) (lf 53332690034767) (lf 53332690034767)) (lf 3408193)) (node (node (lf 13745439023113) (lf 98964502904884) (lf 13745439023113) (lf 13745439023113)) (node (lf 864795044384964764) (lf 1080983765792981082) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 66527500755017) (lf 7453250300183650320406) (lf 66527500755017) (lf 66527500755017)) (lf 10201686040)) (node (node (lf 106113677893785) (lf 12885590080) (lf 106113677893785) (lf 106113677893785)) (node (lf 15503843529) (lf 16442884116) (lf 15503843529) (lf 15503843529)) (node (lf 1859763) (lf 855777394668585002) (lf 1859763) (lf 1859763)) (lf 94568200896536))) (node (node (node (lf 79791760533807327459983364) (lf 10469851164) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 95668988559498) (lf 1026926276613275712) (lf 95668988559498) (lf 95668988559498)) (node (lf 1761367) (lf 16443277380) (lf 1761367) (lf 1761367)) (lf 3260687)) (node (node (lf 1812111379) (lf 981879282807177260) (lf 1812111379) (lf 1812111379)) (node (lf 132503030833297) (lf 125352782102604) (lf 132503030833297) (lf 132503030833297)) (node (lf 122610177982670) (lf 81373255860236) (lf 122610177982670) (lf 122610177982670)) (lf 3342673)) (node (node (lf 720660063086346376) (lf 12214501430) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 12819284142) (lf 1117019159479009382) (lf 12819284142) (lf 12819284142)) (node (lf 62129856929895) (lf 7453277323980437848090) (lf 62129856929895) (lf 62129856929895)) (lf 688139)) (node (node (lf 11208532131) (lf 136352864600136) (lf 11208532131) (lf 11208532131)) (node (lf 1477237857751474244) (lf 1130514567211335702) (lf 1477237857751474244) (lf 1477237857751474244)) (node (lf 16712130791) (lf 13556842570) (lf 16712130791) (lf 16712130791)) (lf 131951596797976))) (node (node (node (lf 1269899) (lf 981870486714155036) (lf 1269899) (lf 1269899)) (node (lf 6936768500368374268044) (lf 1080973869248577608) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 15101141145) (lf 134703328395332) (lf 15101141145) (lf 15101141145)) (lf 3326235)) (node (node (lf 46731190542357) (lf 109963242962996) (lf 46731190542357) (lf 46731190542357)) (node (lf 819754100241744018) (lf 1117012562409111636) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 15369789635) (lf 111060070252556) (lf 15369789635) (lf 15369789635)) (lf 3539301)) (node (node (lf 2214830101) (lf 900819989488533558) (lf 2214830101) (lf 2214830101)) (node (lf 1597507) (lf 16442785800) (lf 1597507) (lf 1597507)) (node (lf 1080995317645164718) (lf 7453250305681208459296) (lf 1080995317645164718) (lf 1080995317645164718)) (lf 125351037075463)) (node (node (lf 10773348927598900822020) (lf 15435874388) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 981897982089117834) (lf 137999044902938) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 2056381) (lf 1071964470836527172) (lf 2056381) (lf 2056381)) (lf 83569997873176))))))
set_option maxRecDepth 524288 in
private def p25738 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1a6475782c6811331c400580890c4a0aac61f854b18a217f42fd859b18ce16245174b9d84c62e72717c0431c5d26d64db89b50ace26c2387c02f00b918962dd85b1065a0d7a044c00b0e1e002c312808917fe30ca76cc7310c9d39ae73582c697ff17e471f408998e2022431285f90a4638fc6454629862e39c2312c8f30112002c638862517d6148c5ff462598e218942a58089092a17f42fd85f90c511e4670686f68c5b39bc6474629967a159c2cb8b3a8c4b23cc75e808918e23144149800b0bf230a45f680591c7e39bc3c88c451892105c0d38497014e196432d865d0c4a18a431686a30da21a4476c821f062e0d641b082cb1db7159c2af8b3c9db317e471f8c45082e17f42fd801107ea157c2b5859b167d15c60258096811323cc6388c510526002c2fc8e3f1cde15c43878c2918922fb4622841900f61e4402c8e6f1892069c04480a71cda19741b0862d06b21a4418b8222811339bc6248497034e01ec02c8089014e1e460658c468113098403d80590cb61974314862d0cee1b44348822304420c5c00680110e2e0d7c0b283f1015e05d4044809d17411c3e04082ab04b6097c10082408ae339bc4798c7118a20a4c00585710e1e152c76a8beb0f2230da76ac07900b207747628ed384a21a3c768c7310d311e46638800b18a215c4387854b0bf216e42d884970a662cd2387c0791cde17e471f88f317f230cc64381a703ba10647688ea88ae301e473785f91c7e23cc14985710b12161c15f870f17f230cc64381a700b23b1420c8e768d571aac348470f8bf2152c647870f00b23b543c8470f882e323c03c870f0c5a1a447628c388f4f071c1be470f8cba029c0d38bfa8ae339bc47982931da6105c2a585710e1e18b434887a7186e3b5e02c8ec48f4f17f42fd85970bf21e9c59d8ec51dab125c5f54ed380f239bc2fc8e3f11e60a4c5fc8c33190e01647628419034e1a44316865d014e3b460658c849cdf1084737409b8096026a1fdc08307f53b3e32c872f0c993b3603e8041012d3b2e2b088b68c6b029c31a86629d9319740534ec7883a137a762c1dd04413b0e1288e9f84c2026a737c5f911ed324e011825e980f060c60348f788e2137a479c07f1cdd23c627584da801731c4157800b1d3e3b0c1af822f18a22e9c13285fd0bf6166c47885890b0e324a478c8f111e615ac47b4ec380163a7c73a8c3e9d8338fc5fc4ebf80ba00140924eb981160b0c3278eaf8e621a9273fc71f0cd9397e33686ab8e3e1972005c2af1cbe39fc03e8eaf18e217fc2fd835b06be02d41b0837d064a060c75c8261001518ce31986aa8017002c2108ebb9d762ff40d58bcc9d77068c0d38be28017314475e840d001608e475d400b852617e41618e6d0d46002c02b862517aa1a5c71f82510a962f7a75ec07700f22fb275dc0cb01862e2a75cc04b1d6f01f404d4e7f855e01f47578c710bfe17f42fd828106b60d7c1b083251cbe0df405a81831d6e30fc5ed8c5117e60a640d18077081a01f402b8e6d018639fc5c04eb798a23ad675a8c1c9ccf01f40c58e669d6b098c61f4eb38e5e19aa734c05d014e39a43204eb18e2219ea72fc5ff0bf6033c72f4eaf83ce097a756c31706c23a8a755c2a505ae0d6a754c28f00b2029c736865d06c218b41ac8691062e087a753c07d01313a960d181248307060c7474ea3858638ec10f4ea18e5e1a3274fc5ff0bfa0a1414480810556078412f4e9d8cee3a6e398865a9d330a941b6835a9d2f1a040db4e958bfe01f403f81950e853a4e1ad80b506c21034748c1b5014e39a43404e8f8bf23a3603f816e9d171894320805c9d1303940984e878cde1c443494e85824a0174335872f0c813a0e34187310cc939d60408e749d0301f473fc041013539f633881dd043e39ee31986949cf3071c27747098e661c2273bc695014e18cc3304e6f8bf239ba73ac2ab04b539ce03f8e6e9ce3077410f4e6f81da05ca736c2c31cd7029c3518e698e5e1962733c049012d39962fc84151cc738fc646471781560d7a31cc6390e2d398625d84ee9cbf0df41ad4e0f9c1e17ba72ec5b90b6208bc2994e5b842238f272cc5f91caf01fc0b94e138b96384a359c2b306b518f62fe85fb05c6167a0f5c63d0d6507a60f481eb0b8518fe31f87349cab04b41964e538b961852728c5f3060e393e39186ad8e661ab2726c5c91c9918de39286370d820d9231fc63f0e4217ca726c2f5061d185e2e286170bed392e2e585f29c93175c30a46b18e6e1ac2373c2ed060d19ce091831c8c7718ec33942e78e6e1b9a16ac2e705aa02d212bc2ab04ad391e16081b306d539162eb83470635390e00b802507613906210846909ad38fe041841b071a0ffa71ec5c906660c32575ce3d15d614d42a08ae495d72bac29b8ae29c7b2b7456d853b15ad38ee3468e398e5e1a8a71bc42108e2135a71ac3350c1938ce05681ce9c630f342f283ca9c5f034c0ab80729c5b1c443374e2b816200a20f2c1e303ca170a714c41b0795389e06981510399389621280b49c47103c21e4e2181a605741f380728dd71cbc3754e1f81ca045a70ec72f0dad386e153857e971b2e1c24b8b8c9c330cdc3064e178be2143c70ac7230df31ccc37c4e138be238463098e0f8e42383639b87349c17173c2f94e098ba217ca703c5f30b460c122c8c2bd0b2138160f382a90469) (q (ReplayFast.packedGroup 6 0x3fe632d87310da219dc0d2840d015a02c424880771cc60fc4200840502ce320c5d88175009a02627cbcf97190e0fd46244ff78cb21cbc3208fca9feb183c50a4ff38bf613bc24885f919323fc660b84e5141d3fbe2dd85b1065204da7f6c00f02d13fae2fc84df0b7616c4152835f08da0cb27f4c5fb0bfa0acc7874fc98bf617f47e44fe782c2066c76f8c0d1fcb0c941af4fe39e8e311a7f0c5f907ff020c1ff4fdf93de27d42b589ec9fbb0c642a5896a9fb70a8c05a4fd997563d446234fd7989a3d445d84fd58bf617f42098fc91cc53f4e1ec84389fa30ac47b144919f8a12427e7c62d17c13f3602a8fa89dcf069403b8ee69f5701547d54fcb80aa00240304fc985623c3a7e3c4251929218e1b188629f8b17e47e1c4211f8311a426f4fbf881e3252613c65d0e3e1a4432c872f0c82313404081e718760d047c08055184e0a840eb8f6b04be087c09d8023062e0c640988be49f7b0a4414d8c2a9f7717ec2fe82ad1e1d3b9e07183191dcd12462488c689ea30a847a84fb984aa00340b14fb7862e0d7a7bec02d011d308602a808103ce097c619802703aa078414e8c21014e00c432c8e770e5e14847be4fb59dda1a6a7d9c41f1dc53ec62488495190d38ee1658e3b1ce13e5e02a81e704be30dc0f0829b1f2e30925d1c0c301722e8a7d7c4e50ec93eb62c182ca9df7323c03b840f1f5a312414a8efa9f5b323c20780770102096c75482d718ad3eae2c08fa98a4239da7cbc0a700623e5a7d3cbe501c605a27d2cf47187d3c6e3078f1a8cc7198c0534fa397c6125c5ef4fa19932125c7314c7d9f420a5c14c8f6318f93e867a38c411ec63d827cdcf611f35398e2fc8e629f3f17e463b8e3f092e31ca7ceceff092e31227cdcc41053231f27ccc0a71f2f1964397864100c13e5602a8141024d3e4e0b184ad02d13e4650c8f1718010fd62a583f49f1f17e4307849711513d8614b8f609f1b3bb436d4f898a963e227c5c297001e00440b483ef04a93e2624a8a10976705045d94f878cb2029a7c2cf65052231027c1cebd17da077473b4ec18bf210547604f819f020a7414f8c309f0330ec14d8c7c9eff38fc6434f7d8c823dda7bdc5f90c1e124450a4f798a96284273bce7704413dde1e683d500c11c76399871d0b513d6e2fc8f5b068e28527bac5f913853dce1c283b09ed701547b54f719dda1a9a7b7c0c100cb01540324f6d809202627b5c03100b93da60a080c1051e3a12613cc4d04da309a7b3c0551cd13d9614b828d18a53a2e02a8e8a9ec714bc2c04f1b8a96321a5cfc02d005e2e7c78d8bb89e1b17e47864f61853e31327afc36305953d76272843e9d0b015475f86f10d2a087c00680071d093afe02a86490ce23afa732c4191cc91aae35582229eb717e44b146b98e221ae2745ce8b0cb13d66152835e9eaf038c0d180790632058c79f8e7f0cf138e671c89ca9eab1bc434f4f53854e1602136c1e104d91b2638f86c89ea301f4137825a9e9f1bc433e4f4d9d9e029a7a5c65b014d3a760538e9d02c5387605384391c3a19627a4c2a70b293d1e04081e69e8b18d41b5426d810209b412e4f238b7216c47914f43827e2f027a0ceed0ca13cfe07181249e7b0a941ad4f3b80f2093a79cc8f3176a057a5d9c055018206740da81251cfe1a125cac7110d3905be2ff807f0bf205bc72c80e7033202144798b951766050c5e74f378dbe1af432b4f3581163cce34f86f10ca915c603e80d104ea15c2798ce9917dd18d639286c0855318d436f41e783ce0aa412f47278b9617c2392c7270e493cbe33080a69e5b2fd44798bdc9e572f6c39cc8f317e51ba637486f50e711b8e39986e29e5304f41834e399e5228c234bc6971c720b0a769c1dd1da639c2792cf1906b53c8e2998e67884615f250cc5bb0b6228c47928a191e322fcc4798f2306b60cb4171822f145e28a42bd8e6694333c9450c8bf29e530d1c4b54a19946216ec2d888f3065625ac50c8f29139528663b585f90bfe17ec1bb82e3145e05bc0e38a1918ce10cc4f74f259e4a3cac5f94e4f9c9e0c12795c8f3146217fc2dd85b10bf60dd419589cb12d63ca61a38c5c9e4f0b2c2c185789e4b2fcc31e8c509e4301fc7904f239e320d7a790c25d0046396278fc1d504b93c6e03f85f91e353c7603f85f9005a00bc5d48bc31e37039c0c381709e330acc15280889ccf159c638463d91e616ec2d882b501120acc1af835b0c7a0cb2729c0cf1ccd2e560a0813f176e060c5ca47358e6e1cd47294f1797da152c5fc4b8d971a2dd278ac43307d63212789c2b501123c4615985fb0bfa108c787c59f0af918f6117863d0af53c3620a8ee89e1703347664bb581ce39625cdcb9b176a2e540bb8b98976b05f40bc8bb497372edc5f3817b17353c26607819d17bd3c1e06981cc9dbf3b7c5e6819b179d3c16602819b033a2fb44798bd49e07094474dc0a71d361a62778c72f0d2d2e767788b9d17413c060a0805c9dff17e471f8c449d530204155825b04be09840ea8ea89dfb0d841654efb814e1aac7384ef98e3e1a4277bcbd517762dec77ac13f02493bce06180bd16dd3bc6134826518313bbe3428eed8e3e1912387c0590e1d3bae2a58c329dd338fc6194ee780ae029c72f8128811317e471f80889dcb032c05340898112318a771c5f907f53b8672785f09dbf06740d18be69dbb) (ReplayFast.packedGroup 6 0x196c39886d10d3219dc32c872f0c823d1c1f985fb0bfa003c2cd84910bf2108463e8b311659284e2c48a12967710843c785f90922003c1f985fb0bfa166c60f8e3f1f0202cc058807700aa31646388c730b122cec735854b04c2096c6204c598922003c1f985fb0bfa166c21080b301623ba412f825b03aa09847c58c3b18b230da7c5c07700aa029c32e871f0d221244736821f062e3d6a774c07700aa029c32d87310da21a6433b86590e5e19041f985fb0bfa003c2cd84910bf231f462c8b2d9cc631347c58b2d142610c41f84c598bf216243078b3e983f0fcc2fd85fd001e166c2488c58801f003c1f98f10801f0fcc00788f788463f22007c5f90846003c04dc1a503461e3c47b8bdc801f3eac21183f300ee01540078c311f760a3c62081dd1f9a16042bc80af0156160c735826104ca098c5d4809b183d003e1f985fb0bfa167c03b80551f560a44053865b0e621b4433b86590e5e190421184910bf215e459681691426003c00684311f9a0fc47744fab87e601dc2fd85fd18a606942118fbb1fa230f46158fbd03ba3f347d4c59f0af13e3e2c483f49ef331cc2a58b3a965b124403b8055165931662fc8c59142228547b1c56114252cde0ba809887eb17e459f8b3b0ad62cda1f9c3f505460fcc2068f791ec631c420b8ee319093de62068413081e3f447314c118842108c6018c75166231f2601c42319290fce1f98c66941f109464743f387ea0a8c24885f918060fcc0d28c111fcd0fce1f983f505460d7c19283171d32300c7a38a0f1fa231c21f9cc0307ea0fcc7e88f4709223f1463ec5f91892326471f8f79190d0fce03b805518060fd41518c7d014e196c39886d11e8e12442fc8fa91f1e0fca7d4cc031fa20fd27c7cc0307ea0a8c24885f9182212ec24885f91fea3fca78dc4050ef5304606b87630169300e1fa82a31e8e300c1a08e9906be3f9c18b8325084631c4507c07700aa30fc14c80a70cba1c7c3368bdb1e7e05046054a098bf2285450784c51411300e60184210f1d300e1fa8f4708463e6c248807700aa17e4053865b0e621b4460183f3988231c471f83f318e5300e1fa8f4708463e6c03b8055014e12442fc85fb0bfa3fe45088a150ac216545094b318bf23fd2596c169000a01823c7c1a5034e31da1fac5bb0b620fd4152835f065a1e3c5968e6f18212cb62068feb13ad1e3e6338f8f07ea0a941ad8e99092217e42fd8feb09de3c6c6018c3709ca2cc4595878f05aa15f4596856118e13c6e74c8c21054a0d6c78d8f9798e20b8c2be4f8f98ce0fd474c8f8f1f8a30827c7c3f5084631c46178fc51e373e3c152835f062e3a642fd84ef1e3631a27c7ce9918153c6e03b8055053a12442fc84e516622cac2b586ab8d56029a610c1a70336304a3cac2951ce10fd61fa8c7507ea17e43ca840d1f8230462fc8e3f191e105464247959f8a069403b83f51f2e3ea424885f91c7e32543ca8a111e3628523cac5f91c7e069403b8c8f0f2a3bfc1508c208f2b12442fc860f0f2a304405a82a1188d30460b085ff01a2035c7ec8c11032a05e47c74fa9854e15f416f8c35188e0a6c0ee8faa9f2f0fd424885f90846323c7fa8c94984f1cc436843f587ea17e46138fc09887020415080b4984f10841fac49100ee01542fc8f9713ae0fd463b8c31034e38fc6398c271f0231c405386590cb61cbc39886410da23fb41bf80111f960f546214c27854e15f42c082df0a4231e462083dd052a400a4ebc5f90822103c7bf43f59f2e12442fc89d71f020fd461b8ff518752ebe06b80b487eb17e471f8077034a0154053865b0e621b442488baf1f52309c50a83f5034a01dc248865b0e6219dc0b480db1fe63e9c7fdc1531fef11bc0994c278cbe1c44377865b0e621b440d2849100ee3ff46134fa987aa01dc0d2805506fe0044621cfa907992ebe2fc8e3f0cb61cc4368849100ee3fdc5d78a1518e20fd61fa8ffe975f17e471f865f0e221bbc32d87310da206942488077184e3fec30784cd151a2ebc1508c2105be0fc42198b3e975f3bfc1f883e10802310a4ebc1a5092201dc02a85f9054e15f42c08e3f0b06148416f9001175e30dc61c8c2907ba0a5c0538a1513ae19641e0872f14121b5c262843e975f0694248807700aa17e414d80a70cb61cc4368900307ba322c1f88405175e1d8c06880b4a007015405386590e5e190403080071ced40060d2807700aa00240079001186e30e41ee8c2920060a5c05342df8102096c16f80b4a007124403b80550cb2196c39787310c821b5c33b805f087e3d740b2813b09c2300c0ba80d7039d400600881a500ee015414d8e769f2f124403b80550bf202c4059840d1f2e31dc0d38e3f084631cc7c08c71014e196432d872f0e6219343688fed0012400462083f38a96100c1f950019ea2096c5d48261080a023a7f6c3f507e231042028f5117513e5e206849100ee01542fc81a508463e04053865b0cbe1cc438886d10dde38fc7cb8ff91fda3ff41fa8a151fff183c6434ffd8bf23fec30784cd085e2b2a7fdcc8718920fc47a8840517593fb602a84910846103403b81a51f02029c32d87310cee3fb27fcc65b0e621a6433b81a500ee398c6138f8b1ff13e5e2fc8e3f0cb61cc436884910bf617f47fb8ff91f2e183c59e8a8d077e2ce42af8595167d3e5e0d2840d016602c424880771f2d))) (q (q (ReplayFast.packedGroup 6 0x23cc00783f3141e2e841658c3317be183c18c8970974317e403f817301ce036c479800f1432015403d84170a9630a45dd8bd5027e0c64092866f0e22197c05380c1017230140c18ba0941f003c1f985f900fe05cc07380db11e601546268c991c4601e4732866f0e22197c50780a685b3198404082a104b60b6405a4a0f818202e45074bab8bfe17e45d54661801e3e422b9c00f143217e42b986611e8e300c623854b1c7e3212389cbd517663012330c00f0ae619841f980b30162275c2fc8f8117f623cc0b9802301b6039c12f8e3f03ce324a330c0b30162003c50c85f91f8e10745fd8c8502e6152c011825f188d15ce05980b113ae003c2fc842107e638ec7a38f6118ce23cc0b9802301ce308c71f85211e8e3d8400783f3018a103450c8055077e312c03c80a70cb2198439786f10c821c4c64d854b0596322c30785850ae5326e062805517ca2f2c64d802f027e0f7402f4c4b8bf617f42ca8c4d1892312c307858507ba2a8a71dc00f08420fcc4eb8f81018a02cc05885f918ce23cc0b9802301b6039c12f8e3f192710340078a1900aa324c03c80a70cba1c7c3368e230a9630cc5ef8a131789388e02a8be51796284c61d4c93881a02cc058805500b623dc6148bd500f60c640538e5f1ded319e062840d016602c40078a1900aa17e46008e3f1e2e2fe41368f5104b601ec5f48b9904c2029c01884051d9e023a60bc1a917ca2f7c608c54b17a9284e18c8ef4941f305c0c18bb093af003c2ff85f9054e284c153800f0bfe17e42118c110846283c0078c8318ce324c7e289d698cf0a9c633857c99270a9c211857d0b02148450781e7001e01542dd85b11f8a0b7c16a83f30d1a0cc44798beb05363e0a641c5f900fe01f40418b991e362fe2633c2e51fb5308e2dd85b1065608d260ac29b1851283e153800f0bfe17e45078a1397ea01fc747817301ce108c5094a0f854e003c2ff85f90846283c608cbfb175701fc747817301ce284e50980b4941f108c7e8800f143217e471f8a0f00fe2fe41f5875a941f17e40f384231c7e0a9c2be85810a42283c14b8079001e01547e280b507e6275c06b80a70cb21cbc36b8bab1866322c1ee90029757160c0f3800f14320fac711843b07ba325c2728c14967700bc596c13f00b9283e00785ff0bf2283c7a38bed00fe3a3c0b980e708463f6c509c0d101ae0662368c00f0bf22fd4620807f0da1283e50782a7001e108c2c0857d0a420b7c77f8c471852312c03d840f05360f747e283f32005283e05c80c51fb123de00785f917f23114368cc9302e50fce0d481ad17c623cc5fe400f801e079e0628c66801f0fcc00781e70111166e02a8e3a83cf0fcc0f3800f081a3fa2007c00f0b3512462ff85fb092216ec2d883288c5b05d40e6449186ea1a32007c1e7081a003c1f984910bf216ec2d88c751f9230d471f8c85082a3f3c31683190662258a346cf5b1ee90b2e2fc8f7e83cf0fcc3688089001e0fcc0f388f71869079e50981e7051a1b44159835f062e0d6c1b0800f00ee015473886950d1a1bc439786610d46029c16581a70b06283c2be41e78da20acc509800f06be0c5c1ad836100aa311c04081e71cea097c61a826103aa0a3c75146d18da2166e00783f3092217e450a8a110bf617f42cd8f6319291b460078b3b00ee015450983f30da23d1c7c280a70cb61cc434c86771fc6003c1f9849100ee17e43b1816902ce003406f8175049e09841328263178e2eac6118fc9009e02b404b46d1801e2cec03b8055165a3e0405386590cb6197439787310e3e190433b86910da21244007824b18223e042fc8a111dc6320c7758c3a9907003c59d8077092205a400280db0bf2285402a8e711d8a017418b8c83027604c47d346d1801e1b4463a4c7d8b7216c429946d1965a0fcc24885fb0bfa31f461d8fc50da230da63ec00f167601dc02a8b2d1f02284c1f9849118f9320e2fc856b142131f62fc85fb0bfa311c2cd8c9518fa148476d83f498fb020405386590e5e1a8c3558e77062e07547ad825d18b309841614c1f84ba09847354b3f80aa029c32e871f0d22196439786a31ce23f341a38f26965b003c59d807700aa0fcc5968f65014e197438f86910cb21cbc35184231426124461a8c7503ba39c47e683170af23d6c7d64b3b834a31d2596ca13001e30d46238c7505360204156825f04b606940ea82611f15284e1f98c508da3183c2cb85f9167a16e42d88b3f0abe14cc59c400f87e612442fc85bb0b62003c2068413081e275c7318fd51fd238fc7378c7318660cc45ef809b8632258a007c3f3001e02241f985fb0bfa003c2cd84910bf2307c509800f01363d1c7cd807700aa12441f985fb0bfa166c60f8c7d034a029c32d87310da21a6433b86590e5e19042fc8b2c81372cec2fc809b001e3e0460f83f30bf617f42cd849100ee015462c8c71186231f42c48f8f010214847358e7704c23c7a62cc00f183e0fcc2fd85fd0b3612442fc8a1318b202040078f8100ee015405386590e5e190460f8b3b18763ba403083d507b2320c1c283cb08be11bc7738be49dd301dc02a80a70cb61cc433b849100560014003802d02ca3e2c5d8817504c2027a62cc00f1f02307c7e28ee89677307c1f985fb0bfa003c2cd849116763d1c7cd8c7d034a316263ec5f918e231042c48e3f1ef1316603b8055014e) (ReplayFast.packedGroup 6 0xfac272877c82e70a9c61f816f1d7a108c2c08e6f0a4205cc61b8c871826323c02c81dd081e032473b41738bf639bc27782a7001605cc5c6849701aa32146078faf016905ce2fd8e6f09de11bc504416f82de0a5c14a8c3082df305462040a1862e3ec4346400f9e4615ea005c22302de0284157835b06be0d8418b83250016003c74c8edf02e610745d5400f801602840f382228017088c0ea863d0142088c007800b03aa01fc1578e8f06b617ec2ff835f06fa070c05a8425064a05bc5eb81ab18ad003e0ea822301420abc1af8325062e0d6c1b08f471d322eac0078173084a31c20eac22301420abc1af83251e8e05bc76f8ebb0cc23a6435540a197fe028416c822303aa0222126c7110cd1003e0b7800f14323c142a58f0883ab088c47982b30c4905ce2fc807f02e6036c747817511e605bc0ea8bb30356304a0eacbcf03422f8a050c2d902de02840528223001e01545f58bef049a020473a82ab04be09841ad835f03aa3ab2126c00f02de028405282230cc22fb4159835b06be0d8418b859b0b06399a0f3cfb3001505be5ff81e7044618a4157835f064a3d1c2b9816f00163c44111416f8bf2197403f817301b63a3c0ba822306be0c5c1ad8361001e286402d85fb1d322eac0b78f390e260a641268c710fb21efc21282dd09de1f543ef8f150fb51976111835b001e28643308bed051a09345f784230afa0b5416e87448ae7088c31482af06b601542ff85f90bf615cc03f8e8f02e62ed406d866b06fa070c05a840d0cba029c03c807b11ed197611182af06be0c5c02a865d0e3e19b43688f4302491b460078f2a8cd717e403f817301b63a3c0ba8223176a0abc1af8325062e0d6c1b08f4700aa3a645d5816f0e2602b420680791d26029c5db802f1d1518a611185bb0b6218a433588f3141e1a8e1968f588cd7030c0608223001e3cc45f34629844616ec2d8862905160d7c2b988f3065918a611186291e3223cc31282228c530b640078bef17f22fac314840f17f518a60078bf900f6088c02a80a71d5219743308bed0e3e0acc348862906bd0b66111800f0b7616c4152835f0e720cb2111c00f0bf2088c5fa807f02e6009416c83fd18e50b6600782231e5a2fd42fc807f02e6039c5e1813f05b2283c78e8a1900f619ac6188f471882275c2a58c710d463d9c0d58c770d5710947e446a3881a3f42335c07b001e088c7968bf50bf201fc0b980e7178604fc747817505b2283c78e870f0c861cc4327866b033a303463a818317521014046466b85b2088c629800f1e5a2fd42fc807f02e6039c5e1813f141e1c3c320872f0cd61964147807b01b601540538127081a105422f84df18ed0fce2c4843a844717e471f800f14321b441118f470cc223cc60b86d104463d1c33085f900fe05cc07382d9141e23cc7b0805507e62f7c5e28c45005e04fc03c8e8b014e10347328fc1190d0fce36882231e8e19842fc807f02e6039c16c8a0f11e63d8402a807b07e6029c2068415082e3f0464c43f3801e28647a388f100aa1964397864107e6152c59d8bba87e71964397864100aa2cec5e54223801e17e41118fc307e5088e16c86d11f021aac2fc807f02e6039c50788f3180e1b447c082d90d5623cc2dd85b106622e8411184171f7d088e790807b0bf201fc0b980e701b6283c4798055014e196432e872f0e3e19043368e231426088c5cf8bd3165a2ee2111c07b00aa029c32e871f0d22196439786a30c9a09840078a19058e39b42af8f5b1cee088c1f5800703ae0c640478bd104e62e5a509c05517ae2ef45098c2a974317e403f817301ce036c4798ba118051aae0078c010cc22fbc5fc8beb00f6105c3558b3f83520fcc7378bcc8d57030c040800f1432015405386590cba1cbc38f86410d461a4459f8bcd06321aac10f855f03aa307a59fc0c30102003c59f802304ba0984163858917f52cfe040800f00aa2cfc7b5805d17d200ac01981e100520e145fb4b3f82763fda478cc1117c91b4616c84231f92108c16c8b3f11e623c416c8423167e01fc4798a0f0bf205cc0738c23055a036c7de8055178e137c22f8ba318522f4c5dc8c3300f204fc093866b0cde1cbc38886410cbe1b440534ba388460b642fd85fd1f52108c2fc8bc709be117c16c8b3f00fe23cc507817301ce308c15680db1f7a01542908ba31d8a01e40ee86951f9a1bc432486710da22f7c18c81288da3103c3684bc785b2108c59f807f11e6283c2fc817301ce308c1568fbd00aa2f1c6148b9f17a62ee461b8079027e3c347344bc785b2108c59f807f11e6283c2fc817301ce308c1568fbd174630f45e48bc6987b15e42fd85fd0b3d2f260ee807900aa14847e68ec5082a1a545f18bc90de20c6409f8ebe984717ec2fe8f0e97472eec5d18bd4967f3ef400785f917f22fac7e0800f1f762fb40ee807b17de030c2fc83f317fa3b0459f848f1429301e6198bc797be2f145d1c319027e3a12478c00f0bf206a40cf83f311e22f3a507c0c10186301c5d149d79eca3e1461e46d183ce30d45f08bc7027e1c3a2b9c00f17e50b660078a190bf2275c16c8c710ae6152c71f8c728ae70b6436882a118810b664eb85f90ae60b647a382a317560fec33042d98bf238fc4eb8f810ae617e42dd85b105b223cc5d583311f82283a601c05517ca313461d81a9063239f47114a0f8542)) (q (ReplayFast.packedGroup 6 0x1e40ee81a91ed239c47428d550d2204fc38f8d150d36394c130825082d30a6c02c807707ea069414d807d1b6a34fc65e8f69018635fc74280cf027e34840c58f6c82530fbc0b783ef07da0fbc0b48077034a12446d08d9d197634f467a829100aa030c071802d04ca094c34d86990d3e1c7c39886f10cda1ad432a8f3f02520d441a9808b02760504263836102ea35ec6d984eb03a1124614d805900ee36e41fac1dd04aa1a6c38f86911ce10fbe6d88dc71aca36f46658d4b1a0e0164147807703ba030c0d1802d04ca094434d86990e3e1cc4322865b0d4a018405382c7085637c21f6cd5b1abe33ac6ae8059053601d41328ed287d70dcc12a437b89b6137422684a286e72e5433d41699ac6372c0b781691b4d093e37886ba844b0a6c02c81a506a208947384169853601640d280771b7235140718e7102d23d3c34a42258d221c7c35b41d586f618141b9416f9b4e058618c8d44801f00ac2dd85b1001e23cc351400f80560a941af802b054a0d6c00782d71ce9003e16f802b0b6216ec196816f02c239bc50c82a506b60a942fc85b90b620b8c11e800f0a6631c40ea8497167a0fd42b38b3483ab30dc6248bad184a325c14a82670a463b520b7c0d51d023aac01541618b6216ec1968e6f00563a642fd816117ce2ff45cc8bfb09de139420289e882c300ac74c82a506b605bc0588161180a152c7cb41618bf2058424b876282c305845d6416f80563a6416f80d5054a02d40b78c050a96108c63841838d7a1b520b7c02b054a16c41ad83170bf216e40b782e3001e14cc63883f50ac208920b7c2a51d3230841ad8497186e2eb402c80bb1df505860bc8e94810f1cbc33a402b98c63174127802b1d1e06040c1807b02c216ec2d888f3065628642fd816f0bfe0dd40ea868d07da0fac0438f4713ae2f6c02b81a907de08e45ce8c1d17822e9c01d80bd01350fbe0b78c50849f3174015816f05be01ec0b085bb0b6223cc1958a190bf617fc1ba868d07da021c7a3823913ae093c4eb8c51181606a402b80c706c63ad4736424f80f623cc5e78bd707de0d8c1274087805616ec2d888f30656021a110c71f0e621a2c34886a503fa088429a82c687df23cc5e78bd717a2067c06383631cda09841318f2117a9075603d8e8f030205d40c188f300162df45b98ef316de2dc41488057035200d41f7808b0c9e1cc432d81d517150fbe005826104ca3c845bd424f9e8e1dd412788f082df002c0b7823b170105be62e802b11e616ec2d8833118c623cc043cbdb010e0c64617402b97e631740158f470bfe16ec2d885fb0bfa0fbc24882df04720dd41408c63092a1aac737832b02dd12562fc8c5118d2125c4688263183912467d2802a87df00ac11d82df80162e020b7c16f18e10b2e74d8254849f108c7e8402b97e63174631802b092a1242112c55f1671088e02c822083cf197c05341d5881e3b920b9c041019a3ada0b7c54b1c71028602c8f56810f17e44b581e712c500ae5f981d50bf617f40158c711f8a31f47cf8c750b2a31e42c283f4805701dc0ea802b01020a8412d82611ea209b412585bb0b6217ec2fe81a51f8a05bc050833118fa16540438c8b1866323464282cb0b0a148c3078b64810f17ec2fe859502e60894111808706320fd461a85851871088e11189b50ad6157c4dc422598760c642fc8c951fae3e84202898482df002c0b78b86814300ac04082a104be3f140118f510bfe16ec2d885fb065204c40a68151032e0ddc5cd80a1108105be0058b93082e2de402c816e844717e44d289b107d6262a0eac02b08460a8416f857c82e717e47d18be1172e10144f3416f80162de45c58b7716de0a6c01b8405017e026e7a6808e805700ac04d8b3f17e9026e0d281a30f1e39bc5ee402b9d7a05cc04d8f9103aa31742dd85b1066205bc2fc802b18662f7c646805903ba038c18c897112d6183c2b58c87044a108426f869508be1bc43388128805716ec2d8833102de17e411180d50056125450888f10a960c6461d4087892e3e8c18c8c36805717e43a7875112c625ac1f6849711e2152c1f780e31876326421081dd09be117c77381290cde19b4388871f0c5e1a7433c8013049e058c015808704c205d404b8bb08447002c5bc8b731fba2e4a0eac09b1f2216ec2d88173066205bc00585f916f631046148bd5189a0164071831903aa108426f845f025219bc3888693047a30640eb821e83ab17e46248f9d0c1e269a04dc5bb0b6205cc198800b054e026c50c8bf517f22dd45f58bcd17f6035418c8423016a0754641409b82e6108c7e282a70b7616c419885f90136035405a807d044631cc7cf8c751e362ea2111c5f90ea21d8c3b5875b1f460fac18c8c3283cf0fac4ae409b8b7616c4198800b0bf22de45b98b83171a026a0eac3eb0ea505ce61f817303ce075461f81731f2239bc1118c731f3e31c42a58c77181a17e42fd84ef18ea139459542239cde3e44111859b1ef60b2a2cdc5f91f11088e7378fa1193217ec111457385a202d216cc2d30169088e27782231929075623781d4844717e45988ff083cf002c2fc8b871726152c5088e6f171905ce153817301ae108c2c080b51cde00540f380d702a207541e0807283cf002c2fc8b8d0ec507560a88fee82e70a9c00585fb02e628645fc8b7517f62f9c06a8423016a39bc64184ef17fa) (ReplayFast.packedGroup 6 0x21c33581d102c91b460ec803104a23ed402e408b806e07640458f3304a11b3e03c826303b204a21c5c38b0712170a366c1a70d3d09f613e8eb68d970acc1ae46c78d161a6a197c17b065d1b0e05e803704d21b0a129c04904a51ad612a8ed10d691b1609985e906510cbe06f83ea8133369c04c83170d8e371c6da82970d890c9e19385b7065d1b1e6dc8da7051e026418b86c583ba19843478ed104a904a614681288d8701d475c409b80ea026a1f5c29707d51af60628fd28d7710447ae46b7833a3e52357c0751ef91aae14a8ed480c30154030405d80aa0172031c05500c5017e02a805e82c701dc0b1421f80b2087a047c075011d094603c825082cb01dc0b2408b80ea022a0b3c07702cd049e02b8126824b015c09243f180f60fc2046c0750119024603a809084ab01e412a46a18e661a82315c71f0c551a8e38f87028d171c7c34546678e3e199a34fc72f1f0d1a6639786ce8d2f1b1436146958d8a1aba348c6f50dc91a3638c870c8d0f1c64380467d8e321b3233dc7190df516a639b85a88cf31cdc38346778d7a1c1233ac6bd0de519c635e86de8cdf1af4365444b8e22112a336c7110ddd19ae38886868c4f1cc431346318e621b1a2d4c71b0b51112e370844a802718c4009462f8c5e004a315c62b0025189e31380128ccb069414b83508cc301643ca465f81c6015c75242578102095a32dc4eb1c81027e03e809e8a33171c28c43118b920c42189c5c906250fe604183f887fb020c1fe425f8102097a12cc08104b1096e040825a84bb020412e449f8bf2127a250c5f90941128e2fc84a2893b17e424e409780fa025a04ec07d0139145e2e385168a3f171c28f451b8b8e146a28ec5c70a390c3e2e4830e862b172418a430d8b920c322fbc5c50bed05b603f816c82e301fc0b844a58bf21292007c3e9001d19161c68e288b37011c710456980162e1a248c00b16f90dfe0058b8286a7002c5c8425383160d4a04cc0991b9504a634b8250814f031c0cd80df028605dc017870f0c861914398871f0cca1a1408284af036d026609480990ad2370c14880a704a6356c6758d5d1aaa01d413281dd0b35094e1298db9052207741bf863d0261094e03b82911b3a32ec6bd8cf5018605e401682650921029e6dc857f052201e40538d151ab632bc675802f00b20774061826504a21a6c34c871f0e62191434886a50cd239c4161813b068a04c4012865e814f01e42bf8291034a094c0ee82550d361c7c0538131027619aa053c29100f2077412a86990e62196c34d871f0d22191402c81a5004a036c1f586590186029c762840d0a4219840178f768cc314842068ce3005a3dda32ccca302f6327a129c07919ea347c13280df02f6094c1b981628aff052c74445699b8636e404c81290cc215a46d38d6306ff0dfc0a78d248ad319b42b48caf1aaa15fc7448d148c530124753457f86c6067c061805900f20a440a1870f0c821914397871f0cb21a1435380a703763d7c2168d6e8ad30dfc744856886ff0a4403c81dd04aa1a64398865b0d361c7c34886450c56069402c80df07d605dc65b80c3005e029c762801300c21034290837f07aa0f322b4c29100f2077412a86990e621a9432d869b0e3e1a440d280591946346c0618363014e3b147af840d0a42160c2b48d2b0afe02ac31481308cdb0a4465d8d5b1af6030c0d283630cda3a2468f466d828605dc26d81b48cc301e414880990252369c0ee86610276052c335871f0d360952335c64519863494334c0c30e1d19860ee8291026204dc00b802501b6039432e8d150cc206b42368d708cc332bc01780c303ba033c03c829100fa3b0c32fc05900f21a6c34c871f0e621914348865b00c23b1405383d50a4210341e6465d819e01f459b83ea8c53036c00b8079052201f412a83eb0d3205d439880970d4a316204cc0991b8516c60a88130813304a46d380991b71088602c869b04421a6204cc29100f2077404c85b10c5233ac6aa82650b37094434c87310d4a166a314c1dd052233fc6c180bd04ca05e4314464f84ca33fa31ec0db01ca0fac316c62d02f205dc671462d99de05ec68d462980f2095434f86f10caa0fac002808a8b370a442cd45b19ac6077403c829104aa16c41f580db01be34940a681308b6303340ba8ecd04c216c2312cd8302ee34922d8c6990e621a941488d830b37031c1b182c28133077403c829101a6054409880db01ca02642cd8ceb1a2a02f4132803504a21a6434f87310de21a9432a82c301160d84316459b83ba0a441f58cff02f6349204cc1510262005c06d801d03ba0a4404c81751ac60fae03c81a507d6058a04cc0d30131136e03c86870d061c44398869d0cee3ee224aceaf0d31124679a8252825304a46e584911abe36846da8d4100ee0694071829b03ba0c6412a869b0d321a7c38f87310de219b435a867d07de0d440b1813b06c206c40ba8f071b0112466d38db903ba01e414882550d361c7c3488059052205bc73843f580823a9a1f7c1a500b20c6479f43ed8082033475341298252372a1a9c07d019e02620e8c4a7036d05a603e8e9e825304a40b48da11b3a32ec6ad8d3d00f206940718f930186015403c82910cf219ec38f87110c8a1a7412a8253000e09840e88f011af5074602a8e53165a347a0b4c12902de0a6c02c8169195e357c6ae8d310186)))) (q (q (ReplayFast.packedGroup 6 0x746162805c800f369c002829503ba001c12a829500f2016434d8ed11dda3be47a5805d00ca3b5c2068033005a0f5429086691a11001e0058da7000a001c6e5412981be00bc0bb81d0800f0a540ee807900b2001c12a81750d363b442b88eed1df23d2c7b5805d00ca3b5c206803307aa14843348d9881430774112831719fe15fc04bc32f1a49003613082750da2365a002cda7001600146b1800d01aa330a006ccc3001a025c14a82cf02f2360a04bc29506da025c7138175059d025e1b682950142022c04b828e814305d40bd81cd02ae3492006ce9919fe0a9403e80b5001a066c0d384211b110036152807d052a077402c800d02ea360c14a807900b202d420680a106c23a42050c29503ba01e402c8ec91df204a204bc36d054a0d5c18b865e801b01e403e8f0b016a09842068f02800b369c14a81dd00f2016400580a101aa034406b8caf199632dc64f86f319a605e426d809704aa00340db80051da219347a58427011902860508d6282a339ec33040a19b4e0a540ee800b02a2028437981fb0602332c65b83eb001a136c002864d0dc90c0614a82cf811608f46c9428f847a34e20fdc085052a07740ba81790c5a32dc6c3804304aa1a6c73f868b07de34dc31e814d047a04546bb8301006e099c0fd40a1852a077425f828f19960cbc0508255194632a434d82cf0afd0a3e6e5829503ba0fac12a80db0d363be40b3828f0b6112fe042829503ba05d40bd83f51996196412a869b0d3a39fc35c83ef02c632a40a581cc87eb372c14a81dd04aa1a6c34e8ef90d72059c71381631a49059e0b7866082a3369c14a81dd00f201641fa81510de61c146658cb70142136c12a8ca9036e1a7476884e11d623d2c0b3848d097e38dc66a47059b4e1bcc6e5829503ba01e402c83eb0142095406d80df0d363b4477c8f4b1a8a34940a68661062e04d4238870c82a30fd46d3829503ba05446658c9f07d6028412a80df19521a74651814b0d72062c0b181cc82a30fd46d3829503ba054468383eb0142095406d8ce50d3616c4167cef9051d05461fa8da7059e1c140a842cf87ea369c167870583161bd66e581dd0de30fac06f8d2487eb369c14a81dd00f2016437887050de60fd437a8c9e87eb33fc0ba83f48e1b37742088dda8e0f0b5c78547058de205d46d3829503ba01e402c81511996327c0d286f580fa09547688f4b081a02d20a8cda7052a077403c805900161bd468381a504aa1a6c7688e7f1e960fbc2068ce502a21cfc05a46f5852a0774785826104a21a6c73f82d71c4e372c1f78d448de3369c0058cc3054e0a540ee80590dea1bc468546f582ea1bd2379c1a50336361a332ce7f07dd0b3e005829503ba0164167800b054e01e437986f10dea332c3328cd88deb0b3478546f39be2334c713832702de25aa167c2cf19fe3c2c66146f180f2341c6868665834a104c165416386c2199418b857f02dd001e006864100ba001400383ea801b0a5c0438ef102c6003412a46c781a2012c13a8eb682c706940b14683867a155c14341fd83b2094436381fc89f3045c08f80e90619002e0058dc2885304cc01283ca851f0c5c330427b836e023476c86828017002c6dc40a787160eca04cc2b31c49002e6b18da703ba0a3c04c826504a23d5432a80bd00f20164005819b02f23cbc0488ddb085209ea04ccd6319fe002c6d3809909f2330c053813b028605046928d4502d303947fb40a7814e05a46a280e5029e3fda13eceef036d05a60b48ddb04fa377a0b4c0a7009204840b446ef88420f2a053c0a71a4913e6066800b09f2369a045c26701151b9604684b1036d1ade204808c8d5701447b94649843e190213ec0b701560a341ee858b00ca190413e864882d305a40cd80c703ba0164146807904a21aac372869b1da214846a78eed1cfe3d2c07180650d6e10341ea845f07a11b96146807904a209ec34d8ed11dda3d2c21580648d9f1a7c74b44f983ba01040b484f88d97042c101802889f3031c377427d8c663bf410f424d88da04da0c7c105049a18ba005c00b031e09f46d34373843e1904110427d818607741468ddb19fe0994016825104f61a6c7aa8eed0caa018421886ae844301740168cfe843f07747508129843e0c5c1ab400b8016360a04bc16306e60952005c18f0186369c0ee80790132033c27c813b0016394c0c58261039a0d84094400b8276033c061800b03ba0d0469280df18c208846c9804b012e1b2c13e81d28d97012c067807906c205a409441e583ca086a352ceed00c109f6276827d0c1919a61c283cc89f3077414682531a4a19a4162c6411de20952110c1dd00b20a3403c82630d9e00ec355825104421a6c3458ef90c5607f40fd821f09f20bb42ed83670d7e1be438e83830a19063e0c782c5017a33fa162c18f058a330a327c18b1d4d0b1602080b702d202646d381dd051a1aac128869b1da23be4352821f062e1b9416283611bbe148c3658de0831f369c0c7864f0de10a0e21180b484ff0a0c305827e831f063c6c1427b851a3b74128418f8de6330a04bc04b019e09ec0c780968de71bd43794703819e3ada380c02301de0c3c10d465f8cc23a1c32f46fb856602d237ac041019e05a2379cda70de30774377c28d04a23b4435282c70dcb377c2c58dda8dc33bb403246df9dda017236ac3850765074602e86410c8e) (q (ReplayFast.packedGroup 6 0x14325c0c5cd0bdd2df62f485c296f7188471a4b79873e2dde27a850c8dcb1134372849c96eb0e742a2850c859f182c0ca82cf03252dce27e851696e3146428b80530d8d2dbe2af84f70a992d961d583ad0051027e026809e967f0dd415a858e8dff177c59646b589ea143c35a86fe967b01f40408559042a0a1a59dc20904fd2a5610483148ecb2cec3b286730e872a543a14b3b895e1d8259bc4310b192cd6041807f09412cc62ef85f6965b186c2fb4a9b83920df254ac4b709721de250cc5550c19284e0808e5094230bb407e8306941f01f403f81968ce70cdc03e807f0ce5282627a850e8ce7071c0ca45dd8bba19ca478c6390b19234646888f0863b174418e48d191a234640bd8cec91e323c46a949d780fa01fc6a88ce702fa344218ec31d03d717cc0f5872c936b08f41be46598b9219624d8c08300fe269e22684a2934b0cdc0df819492c706fc1bb48f780fa01fc0e0819491e701f403f81949083007409888410e8601f403f814f02a60642420c01d026204e423b884091e3344c0be8ce891a305dc0bc8ce0908312cc3b241ed83da07bc2e147db80f20a3479747d989d61372137c0d104de3ada3dfc5d30c251e5621183d08f1f0a941abc36d06ad1e3635f86c10d5a1c947034783808a01ca3bec5450a822a6a3bac53b0a7e14dc54a47358e6a1c823b5c4f51c2d144e2a085130ec738542f8475389ea14423a8c4b515911d3e2c787458c721ca239fc4d51c111ce6016840501191cde027811a8e6714bc11a47319f1a10ea397c6df0ca11c7e0798e568e37140c2f385c2892b0a3416184951e751c66237871381da04e2388c4690e1f10841e846e588361b92386c2f506760c3a385c473076109e613c870781a23ada382c4f30a1d1bd6087830e8de7082418646f1889a127a08fc0e702d9046608f801702311bbe2b086128dcb0e341e643b58aaa167a1d7c3af00360ed2368c04d0d8f0e1c1d846b58d2a0c12135c07500f209aa34ec215062519a62f4832a8ccb0ccc10883148cc31874306465f85da0d1c18e465d8b7a146428b805307120ec232cc3330c19193e17a83108aa315842a84649838e0dda31ec60b0c0a165231ac61f05c60df2316c7230be5189630f860c8aff15fc18345b18a0213fc014457f8b4617ca2a9c07b00f2154226dc1c509dd135631a8366838b071405a426b857a09aa25fc783096a1e32238c1e104b1109e03d807907d50fd6392870a87d713d42a942cb80fa033c05a42c5870a0f841e54295809a3a9a147c29503460a3a14ac2951a5e06ac6b34295835206940d68d32851f069c0d28d4c84ef1354226849c84ab03b40b64225815a02ac2be421f81e605b20fec44d099e12720eec46d027105be073818102d9058e1c284710ddd028605f80390812023a045c16d1d1a03d424e4005800a36e2005c04d1d6d0016005821f00090036729818b009209dc05040058016001466180b707ea376c05f8cfe8017002c0458005027600340b48d83028235120b0c5290a5a170a006cd250286360a005cd63001600146d3800d1d32035c0b0813b039a05d46e581dd00b2069416583eb01b6038c6ed8d45082204cc2388ddc82c30a540ee81631b95028613a84f8801b3a640ee8dcb001a04ec6e580a103ba035c0e681750de102860ee829504aa1a7435c81a506c20d4418b81611a4a04c406f80170cb9022e0508cc3001600146d380d5011604ec0b3c043000d022e6b1823d01aa0a541fa862d0115028614780a11985058e35a81628143369c14a800b047a38bc0508d571ae60b14675803704ce07f428583e31ad102860058005027608f46d38295014205d40c5808b99fe022c6c940a19c5e08f406b82c5014212fc0b740a1852a0774050825506c21a6c7138ef902cd05be14a8d071b2e37cc01b826703fa142c1f18dea814302840b78224851f330c6b1800b000a369c14781751d321bd46d3428f8276035c213828f097f0db40e6442781ae0fd609d8041000d0fbe1c8838f0b850dce03c82971d390cbe19d830c859701e414b82ca858b0354021864e800b00146dc4251809a028e1c583b0800b0014051821f818a376a051cd63000a369c005821f01463a6467f80bb1b05028e66180b701460a940ee8e8104c2094434d8ef90cc20c5c16b8356843f087c0028d830192376a10fc21f1b4e001416280a3065e341c05f8df0865f077412a869b1df2059c33083170afd0b1607b818b07ea330a10fcda70016001405b80a3043e1bd2147cdcb03ba003210fc625198605d425f821f1c4e0d8438380a11a0d087e0ee821f19fe3c2c13082510d36372c3328d44843f332c65483190cbd07ee2d985f682530bd4186400787ca01ca002cdb91b4e002c00280071ac604a40cd82a503f6087c677802d00ba19047508fb70cc1088621083d2843f0a3c0fdc12903f6066c15282951ed6190410f836d1b0504a609482c504410c06208869e84430884323866b0c863b6467f8d83005a05e437242c582520a3e152829506da0dca094c2c5052a0a3c32081dd1de209441308d83060204a4692430181a20b3e0248eb6858b0a9414a836d0c920a3e7b581fb8d8e364a003c0071ac5074601683d90812017c04bcf410119003604b8cfe800f00146d3829503ba002c00381a5001a341c01681d0801b0694379829503ba00347298d29005e) (ReplayFast.packedGroup 6 0xf4a698c55b0c1934be05684dc9a5738442f94d298422146a692c44f0b8534862b08ca28433044c10c83129a3f17dc2f084849a370f9c12241978e0601340cb4d198ac22ee268bc2bd0b1d321e1d6851a9617321c5854b4d8abe2d323fcc1010ff12c2625784b112492b4e56984af09622aca569cb09096a2b4a68ac41d07f1344e2e585610c7d34462268c9e9a1f12c45574d0d8ac20af46514d0b89fa146a684c555176d341e2aa851e8e07064c381819699eb15842c64abf8032009c1d84aa7808e090a53ccabf154d299653284b114f133be109851e99db1ac410e831b85da174418d4ceb883a1372253c4a715f926ce2e585d10b9a26ca674c133064d339e28082050a39339620e8cbc99c713dc2af854e99c315845f04cd98152074c4794cd5815a135a661c1051d0606da65ec38707f132ee2b08bb2996f1074657cc2507f132a60e1837891e3179c11784fd0a651cee39d861288631ca4218854711e132962638bb299471d3c3934c9f8a662ec621183ca8e8b10d42a387450e4d2cae2e587271c2e1c8c2d28bb0958b2cac25884a715892cae59584ab15a12cbe59784ab094e2b4a597cb2f09622b2264dc4a709622b2a64cc2ed1ca1325e28082050a3122be64b888b096222ba64bc4b909662b4a64ac41f0b31138e1a38e090e7e1c842718e0d1c9122ae45584b10966220a455cacd097222aa649cb47125312c456f4837992624a425c8836992712c42598832984b15546124995930212ac4ca46378c6e17c257dcafb09562ab2580cb0109562ad257ccaf909562aaa57bc76316ed2aa62558ab2954f2a9c25584a715512a9e55384b115ed24d649a84ab1249323e25484b5158129c61d0839f14e1249e2548926991b12a425a8aca991715ac2e986108c5b0bb438e862c924f12d44934abf895212d42578abe990f12d456a47cb81fe1f2a642c925097220d2641c4b5111531f625a888698f30b8c2cc4c77896a12dc4194c75898a1842639c4b5125531c625a8932909312bc42445db85da176c2d44c6989ee15ac2924c6785c60dd2631cf490b3d31867a9859e98bb179c1964c3b83ee296661d8e088ea712bc52c43098be61c8c37c86ad0ea6116c1844c59895e20da16cc2e505b1315e2a28b7898a7178c2fb4c5189722aaa626c2b50b31312e0fb889185da0c122cec3930b39220627b856b0a9921ee4408c4910f612c44484c49896612e45544881896a12bc25b8880988f226c25c8ab2988b0b6c61e4c41872a141a61fc38d08360fe261ec20d050130ee1768e4e98730c1c1768966976b2ed42f9491f8a82151448f48758a82151443a4c3785b6166239fc3470e7d30d62e286190c1930ce227802898630ad41b54c2b9e8a17ca614c2db05112ee62eb83470c251bf627b85cd17711a4634886fc984b0e541c3851683df07bc0f08518984714ec5c04c218a8e17ba60fc5670a76384a60ece4f0be9306658f8567162d305e2b0856b169530562b0856b16311eee08181010f752ed65da8722982711442e14c1186822f2a607c10302021eb2606c61d09dd302e2af8b1c8e6b1cd42f94c078ac215045f04c058ac2384a5decbbd1c111efe2b387be9807083428f487790ee150443a4513873e144a600c3e304852ff64a7856b12ad2e6e156857c8d9703145cd4373841e1b2a0d2c1a506e51c06072870084f702ec13d4be78b9e2f9a5f2c07d17c92f4601b8bd08efb14dc3be46b7817e1ada5fdc2a5175d2fe630e859e83a302fc0e846bb81921aea5e4c40f17912f5601a8bd4973b03b45ce46f586761bd25fbc5350e091cce158873297eb0d1c72446af81721aba59ec33916792fce087870c97df012c10d4bed884211a41624beb856a0de243fc4a910fd2fa62a0853b143d2f9e221846490ff12dc25a887e900b17642e785d516cd1fde40284a9096a1fda402c805095a1eba5abc5e90bce0f3a570c7050a1e13d45704a9d8a8614f42a38b56952714d42a1854115391dd654b877515252f960668098829b010c072814d022d2f8e2e1838b0a0b14140144be18b96383c3084bc9870210041f843a7807e0f5c28583a68af70cf430e8bc883bf077c11a45798af202cc2bd4b7b839e2dec0e64bdf893e0ffa31fc63f0c2109ee01a827a97bb05fc0db4bdb893605c23edcf3b1eaa1f6a092c1ab02492f5e15e836a97a706740608bd28dbf1b7c3424bd582fa02ec046427b82fa09ea3a2c7450b192f4e0a0827d00b92f46134808e96e715545b94bcf8e5217d25e6c6e308b90aa6154843c97971cd43934bc98aae18325e3cee10dcd2f1600785689787117c2444bbd8e461ab43734bbb89362e5a5dcc5ef0b521c825dbc4fd0a312ed63568308970713d45c185f49767172c3084bb18d5a0c12318c03300be0e9c3188642975b178c5964bab8ab218325d4cf71058d2e9e1a08330974704f46524ba1974205040a18d0e9743345c09f8d348e770d9434b873a973f1ab41834b9d88de0554099429d83ae0a741114b9b88721a9635286da80830104066807297330abc7f24b97870e0ffa5cac44f0b3b0e542e1414b829604ca2ccc5990c06167226ac4d50be92e4e5018b91896a27c25c6c41f072a0fe2563cac7095612a45584ac795fa12d45634b8b97162e343d9810111252e3607e8103100d2e2e3e2883901fe24da5c3c133003a02d25c1c7230df2))) (q (q (ReplayFast.packedGroup 6 0x267628b8c9716c926364ce84b51319309607e8e50909f213c25c898c97c70a9c5d74b7198c21652005c55500160cec1088dea925f01fc04184a2924f18142cf48fd9b8637c21bdc07f01060dec59a412b82560cb2128c2d30aee1662005c5550b8e002c19e820d05b6147c28c82890b7216fc2d982508fc313f43bdc5e7045e327a31ec337038e18d21c5c4a9096a1dea1b5c5bf0b660caa005c55500160dac32e8ce719de145c27f838a8b270cb4195851584560d6a1c5cbf907150dae2aa800b0a2e16cc2df851f05c60b4c11b8db90aaa002c28b85b90b8e19746738cef16e6147c0f984ff056a0b8c1c586610a2a0b9475b823d05a60dac0c684890c7a3034269858086d7164c0c281af091232841b54593832238dc3f045158aaa002c28f823705a60b8c28b85b30b7e36e42aa800b19de0b9475b851f047a0b4c28b84ff19ce2dcc32e838b0c3a14540838e2b0b02165228ac1c10322057c23b8712871729e47118e211c9238ac26e400b8aaa0e2c30e800b0b3d062619b81c70331002e1c582e305ca002c5b882d31c86155432e81891caa164c28a8185094632dc24f4515832201fc28a459385c6390c0c48e5505ca002c15a88fd1b2d06261c582e305ca002c5b88593171a0b4c721855517c60ec401084ff184a14640f98237192a03dc0c4814f064e0d0455487510b961d445da8d2b125e249c2b5893897c7070400a805117c52dc630e85550b8e18342dc8b711b69164e2c98e6291fb06bc1b5caa90ea2392c396869706d6270a3f0cba10fc21f8c725872d11fa1a5c6b387cc992b07045f1c1911cae145605a84d118190e2e1c585931ccd0e2e1c58b8d05ca002c28a4b8d8aaa2edc2c9c2131ee5145616982e30a2a08dc245848306b636ca28ac2d305ca0b8c72185550cba171c28c85b90b7e16cc051801500a21454241812d06b619a228ac5150b2616045c68dbb093a397a28ac0b51b3a38d42ca438b9c86155432e85c7071639941ac8e670426145410283b116e20bfc010802b1cd22f8c6de8c9514f139a62aa838b1cce14545b8865d0b8e39941ac802b1c86081417f85c30bd629e42358c949ccf171c2aa85190b7216fc2d980a3008e0922732c61f0b3d0e2e72185550cba171c17282d31cc6084c28a8205047a0ec45b882ff05be00841c58e6517c6120a732c5eb14f209de13b80b49cc70b4c2aa85c7176e14642dc85bf0b6614040518235008e0912532ca65095e12d453542078a02081c28c41ef83de097a39bc199032a039c39b4e5f9b3a365a72ac051023539264d88e23005136ee2ca84250b0134962808d50964f17a46924805900a2c9a6cac33b033206540858e48996b12d449f418980a206241d883890945328626786f09747365468182671b752e865d08cb517463282248cf130921393e46784b51199304e2f28c129c9301fc0144e358c0a06626a8c5550a312c2e6a88b0a995f020c71a4c958aaa197424e8c95195d22fe1a388be91fb23f452c89589a2316d46884d879b0e19126c9c16b1b253906150825a96fb11345be4e3b80a6145a35bc0390d6d38e60f0825c9c6f03b40984e35870e00a21fec3fd09fe0e1c28e4e2981ba049a713c2b306bd3896155825e87ff3f84015439387260ffa675c1330659197e67584a28baf175c32f46c58d8a0c9a711c45502d6388468a84a29c43127424f83f902d638aa4e7c5e71b86170a4b7c96f139d38461c28ddc83bb07740af4e0f865a03c607885c29c0f02ac1ad4df18bd2304a6f5c5190b7e0c326f0c5190b7e13fc28083131bbf042c0144ddd85ee0be40144dc385f6370a6e3c0ab015a16026e1c2fd005134ae2e58d2a9b7b137421285988c7f172c31f4db986b60ca26dacf3d005511462f4845105fa170a6d9c12d064d36c6087831492c30d1c4b0496f868e25ba4e1c9c3095626f26d0c0e901d6170a6cec0ad03a5366617e8328837b06f405a4d979cae06426c9c455093d2c9e2e68b26951312a45444d898ac20d1c7094b01803a2c026c3c5e50a652dd627a8b749653172c2e78b289373172c2e889b8929f1c4c0c949438a6e15044a7492f925e12ac4a14d838b120aa261ac55b186936061c283ce924325542a189209aff13d42a64d7b848e1e0c1204d778a722d8a5d3c5d5174d35ce4d985ee9ae318842ad865897d73014690834117d5261625484b513092cae0fb8b2a9adf07dc60ecc1d0b4a2f3a6b4cd550619359e1a38364932f0e844cb4c8d81563ada49dc92f096a24ea49ac92712692c0600a811b141d14962af85248e770d1c39d4aa9991a2c0239dc561057a1cea53acc270db1137e05684de8ea31d442548aa88ea31d4457f4997873e29d24c3c997096a261a6b2c61f05aa0df26b1c4af096226026afc5e50b86141628185049abb07dc1844ba785ce383422284c708c618540908ba69ab71ba42314be38bca2f8a39ac5cb0e692f3e5e7850e9aaf0a440658e6c98cf187c6334d558406083c0144d5383e638f26a8c4af09622ad26a7c5e91ca93536227871a982f305c5814d4b895e34d26a2cf3708712f3e33d8bce8fb70a343ed462d8ba218b220bc41707e1350617285989a7f0e841cf8a72982f12d45664b5383ce19b42654b4d982e2d345a94d3d85da04041834d39895e2c8269bc4f50a9d129e25784a68d6b0bb40fb86b49a6b12c45554d3387de) (ReplayFast.packedGroup 6 0x2d7e5af8b630ad62da25afc5610ace2d7a5b3cb6716da157c5b54f1f89ee15ac2934f1d8342067c5e546598c42196278dc0d703a53c660288e4302353c5e6bc8d3b028232e278ac23f1e270abc11a4f1182e6057a2d2c1f70df21ab42d2850e9e1f2a4c2994f0985aa187c0c14aa58a8615045524f0795b612d45884d3f9a7e29fc1ce8ab09acb0b841be42b385663c1c35983371e1201fc2128d6504493c360ce81b69e130acc04c807f1e0f39e41ad4f0581fa0404432491d8c360ccc1bb491987de0f2a00cc0190046045a3e3c91d12320e8448d40a780a2029a3dac5df0c3217da07fc7b51e0a03fc08187c69e0b202407e89389aef158469b4cef832a01240c94c3381d630ca5aec11f134d08562d882151b6d2d560738170953b0fbc1e74775883e2e5a284c775153a14242a2853f16a9142654e850916b9325e03882488a13142454e8d76859f155c1674c298b62146a105c557041630a24cec99d192e16c45b28cee85bb187c2ab82dd0b3d321e27e8c869e070ccc70a804f1c99044617a811106213c060d884d49dff0cf40c94efd85ea353a50ac5cb14293bee19c8209025133e625a8ac299ef009400d811499e333c407f8101107933c644c80fd1279099e1338cf919e2098c67b4ec98c06182c1ba4eb18b6a170419546498c420cdc324469d86720be4085869c9b6f156428e4d8f818e39aa626ce4b068e1cb469586970aba31341b24d8d8dea121a550c3411a55253e4a7815e952716fc2d983288fa315641068bb68f9b10440d6869e8c4b0cdc312467f818e3b221f8c7cd0fc60d1c3e84183866e0de2004c411017e101424b81650cfe3ac40c1865307e200240464267952636dc1338d8e952709a41328d8c86030324180477d866639323bac7750efa2a4c5504ef9870a0f2a77bc03307b23b82352c03307b21a92141c2a705053b261498ec89deb054c09940639c5a191c03145318a5614c42e1429f88260a7c7644ef3803601ca778c3dd018a10446f84eef818a37c2775c42307a53ba62c5883e81e303bc0784ee781aa02d2772c19f05221a7a03cc079052e3b22771c0311dc303140304edf8196162c21f4e67861a3934027811694ef1bc453c4a358aae0b6c17749c9938e0d1c4b3496993920d1c4b448bf919622fc46b496f83be09223e0c96f14691ef63e5880e8f571eac3de882d0202209a3dec0fd01fe22ea3d5c7c10f56040c3de46a5818a1a9441f411d80a2047241fc4011ccd20ee7c6805e8f6b1ed444a810110751f2e3dd87cb107d25961a3896492b70d1c4ad4a6794ee12d45334aad896e12e45564785821e283a3adc761096a1d6a00fc01f03821d0a00fc785003d06461088d08803f01f403f801f03221d0a341c07d01021a0a6cac0cb03b11e166ca838b87161e1425587789b2b2cd4275837a803f01f4010801d002a007c08b8d9502353b7603e8021002a007c6ca437b8bf202c41bd4edb80fa02043018605050d3b5e1178246924f182c4934d23827e348a76ac3e70a3d3b4e057835a9da305e40db4b3f8b6616dc59f4ecf8412339a747c16d094521662a28e8e860f0c1c25684a910ad0c1e42c84b713f10bbe19c8209050103ee17780fb060d3b36069878298ab072424149478c02181c2cf49439286251c29d8948824f03740d58126818703140618c549d8b3f6c2994ec38ba23b8444845a58b4a0c12760c4b90fe932560628c949d7f101436546d5808e1b5275eca7b0a8229fa75dc5c70b8a3ad275cc53b10353ad65898b230a6a2c6a69ac4b115592c0e69a8b029d5b171c7568eaf8a7615045864ead8b8e3aae588853716313aa6169822b048d3a9e2f38330863336b46a383191ba13a9615a867a9d4711a43224ea19b4200a274fc11f09453a762f6848a9d37156428c4e9781a6073a47ec8fd00512f8e2128be29d2b15542ca4e938a7a1492748c4e50371356e2fc860c8c2b17546ad861490fb12ac43e4cc381ba0674661438787fe0e1c0154e8f8ec6315a745c5610a9d3a1e05c80609d0b0ab412f4e83845e0902740c33306f939f6159857c8d5319ac354482f895620ba36fc02d0dbd39ee07181649cf30cdc0ca4e7783da09625ddc41d177539c6016805e892b0fa424e4325864a07520ecc1d904c61252736c079051a098c73640ed81da04ca20dc41b071a0f4a672c3950946127c672851a80b3015c02c831e9cdf010411f4b9f82022e7a5d4c0c3175201823dfc5550f7d39a60df83370c69399e207843a9ccb15d429948dd895e23720fdc2111cca0c34305860503f61462732c5b70b7e17dc30185189cc70d1c6954e5f866638861718c670b3215dc1af4b3f861a182c28c46118b9a15ac30843958b7a127c25183951a291c562b387050f221be41a08715167d36767098ca3068236726abc411035a355a70ac333025136c61998bf7842204a23dfc2e31cc91e463df879117ed1a360df81d48cf713d433d868d1b62143a1f9c0cb07e537c602a8f989bd70d0439a4dbd8bda121a6ddc0c1036a3bbc02f4db98b7e16cc1964db58e0a38545c04db19a6e07cc12582809b3b0ad41ba4d9783da097a64fc13d193d339e19d8db0996f0ccc31a421986760862624c6211cf1300e25b8c4897a3156460140bd817a2f42103c559040d052e072814a993f06747144c9587b200cc02f4c61808601ca379c3390de5)) (q (ReplayFast.packedGroup 6 0x15042a285ed0eb61ba440987b910b621d441e83bb1e69216e3ad8f4d1416247a409c8a114162a123dcc8130dd2051c2a08f450f72051c2a285ed0eb6282c4ef48138dd23d140a385450bda11fc43b8f4510b6051c2a085450eb6282c3d382e11d7a02d47a78a888dd33d140a385410a8a1ba44508a8508fe15044098f4d12822ca457987df8202169e2f98bb51ca21c8c28585a717991ba60a385410dd21f7c6a588748f731ee45d988988fbf1f7c0a38f4d0a823c3e49e84b512611f7e3ef81469767110c08085cf1c161c8c3718bb28fbf15045018e0b0e461b8c2e7854108862ecc08087de97673c3c5da46e99e8a11fc0a385451e6111862e585e70a66157423086e917653d160a3854113b13c3e285845c93b3280c2578a1a828f288c2a389d9028e11cc60b485b86aa0b4454d4147828e185642d84b713f90486263844506520cb41a081210c29391e2de85328883179c22085c106621196090846497d3179c5f44d4b9e863d1241cc4b710712fa615282a71e1d04ae17e812a828f051c5f48f06828f051c7834a0b866e071c310837706aa282c1be414793fa305c2f6875b1a9604ec0a386490f4e12241aa8a0b85c213261df80b4828f051c231c4b5148d051e7a6822f0bce3d44725872d0d2e1cac31d872105ce1c8c37185cb0a8e1da44838a0b02022e7c22185871c8e2ed422e82eb06820d241a5803f066204842318147099237c27a8c4b515bd3d3e2688c489a971f742a38c1708fe276260bcd4b182d3d362f38bf306760bd43ad870d190604a41178373065a0f1c0994adb89622b6a7a5c4af16193d260908ea68f1b1e341b24f45845e0c9c2f38d99078204ca2c3ce4b0e5a1a5c695858706c9296e52d86ef14bd3d0e79e83e51dad3cd617a877d1e6a3d06072832c9e7f179c79f85328ef73c941f7877a9e7f0efc2be4f399c1e33aa79bc22704060912088c20f02212a3e547854716853cd66aa8e149e6712bc53f4f318a8229cc25a8ebc9e5b19241a08ddb9796365625d8c48889f113c6af4d6583963592661cd950b192f4e09e8cc283bb0be40ee4aa5954632dc38b81ce95470ccc6334a9b839207520eec1c1033215ec0b981dd181906ce0d084190ade06cc2548b52953334841318d76830718840e3818294d3188454d49bb896e21da2c7c5610b1d21c654c8aa5154500c60188bd28f7b1ef44dd41ed83da0972436ca6910e212ac4364dd589e22d9a535c0f1064d21ce43984b9096629aa439c873096221b2429c8530972274a67fc0ab056201cc1214cfd815a0732203c40719fe10142008cfc99ff37542048cfe880f34046ed84071bad3c9e72b8e789bf3091412080d500e5277e6fc89de9d4b166c02081988ae70b842b9409d81a202726fec4b5146d2a060f98a088117022c2504a7b950229fa536ca7b096a29b26fcc9d90a8227722c7c6391d4a163a6b6c9d3096a2752534c4b9095a29a254bcdfd1bf2125c6b648db92fe30ec46d4a81896a29ca4cbca81132e2a5a774c1810399377e0898dde984318742ca443188623082750c0e5026503c607881329d2716dc2fb47158a6a1c52742c4f71d2537fe199862103920dda3d3c621066e1e9a6f9c55f1a2d1b9607186e49b8314ec6e046e5891a0592267c4cf0dc937062e6855f0e9d36fe0d081b69a47157c2c642ab85563a12671c9d30a8a27aa65fc7131e2103d607a87028857158c215858c8a9b15342c6454b9bea37cc2a58dbe9907009438683730251311e20286ae9847181c3008594883b3d1c1404393893210741c949a38b9e268a047c40f080a10e479b808e964f155c5fc48fd964e23f25b3c5f90b86115622a845300512ac625c8ab0969f348c65f4a9586722a52543cb4d169d1b3620f83f88983032c1eb8ee880ef01dc36644bd898212f4543454d880215321facc2307ea338a5afcdff1b82152c6fc4aff80863a824f0c9e1188d295e67887b902061f2251ec4b91569278625b8c8292b72d7c5b342178ab2085c1038b64914f16dc2df85328f970b6c30283b48f7b256c4f047258962221210bc2170a2d1aa63e587bd113a03f449f45318952229a17fca3d0a8a295a10bc5b1042e147a161c0c705861aa40dd411d9c8604720f4c1e90a6208bc17f46c190f2151445a46bf9e4e0cf4183457f895a2bfa1b3c3670d7e1b0435687250afd214642884b7137d3cae44e84b511193c9e7938c3f03f92486501853b13fd247e48f89209e4f0cf443d4c59896e316245cc8b9096e2c8214bc29b052e366a791c16d19413c7e58a84b7116927264e48a269dc712dc42d4e858b6e16bc2dd85c11b2d21d643a88b2827303bc09c4c758b7e16dc2dd85c103da3d1c7428532934717442e589a28177066c05d45d38ba63c7a2eac5d518e932a619b8ca887e7104c1f94d1180463442622c5bd18893aee1ee8ee2953b16b454e416782b6059a756cead1d7539c605c8e709d0f00b474348058bda2012768c18116a9388e21185f91c7e39f40154de186763782707c2fd1c1d344600b8e22988b114c6884701802e1c025bec5f916f920162e58804987b1564622496f92de091a05dc0bb1da1095e0f08256855b0ab42384a9d8b6616fc2dc8a9c975715744784a198b8e28624b1c33712c52e3611881f08e9f1d3c2f84b6d838213ba5b5c5c717552da65c68b7296c7156419a82d71879) (ReplayFast.packedGroup 6 0x22b60ac83769147244c258890c913f28ac29f89dc913b0cf45b5488f82e606623e5c7cb187921fe153824690eb368408b406b8b8e2df42808e48804721d429d806b00461edc490487590ea01ac501487580d62e42439c60b133903f622a849c804703f403580230b8e1d6c2f384fd045e23c47118225084602d473e82a714d608bc19381551dad21ae29d89da8e6f0b5c3d340fd90d6151c29d8737004601ac07e887308e629f2439c02300d603f425a847314dd21ae39b802300d603f4515853f0b9a17cc39187210e1238344398b25163e220464583e9091e21aa439c4b508e629ca435c1fd15f91cde035802301fa21ac29d86918d221cda435c06b13b103f62e3875b09fa08bc47883c1078e388c1e4845110d621c407e857c90e3084c102802881fb0a9c68580fd19fd21ae11783c911e239f46d948699102125625d84948cbb03ac72a44c9976e180c6858bed09dd01ae011855500d619745fc82e518421d6c4ce861d18c61324239847f101e0ad4409c805004a18745b88425102613bc68881af107b30ac4e14813839a13ba264c2e509911f7e25684b915851976011855500d618746318e950bda002c5b4865d0b02107c3ef481190a614fc55647df884a12743ef480f8c3a1fb617183b48fbf214c43f853f15f501ae011806b0aaa1d6c4ce802510f61cae6888a788e4b17ec5e283b480d7008c2f6800b10e601ac01185ed001614fc392872a8f5b1eb458e406b8bda01ac241402380461f764fe87d3896a27aa3ddcc511125008e011853713fe1ede25a89ec8f6712dc3d8c4b511091ebe55688948f5b12dc45b478d961a12d456b477b925a12d449c4691895e34d2288c6910a211cde56784b516091cae45684b716091c9625987248c77005c75b444585c611122cbcf4b168111966778eb71cf1118630f8ec90b2d111630f892706e90b5630f855d0aea15dc69582d5016a0d04654444186060cb21ffc04d033108ce2f38329065608cc5c3430385ea04cc072830e85ff0e145d841b19472151452540238046338c25a814793fa15144ea41218fa615143ee406b80d63a7207ec053154d008e1e0802280d708bc6a78db300d606c2011c1470046048407e82ff06060c2647f8545120d0c0e11785e710250bfe0a3846101fa0bfc11785e7114e0c24196842102a6303217fc147024203f4011844510ee21d43c64121828e008c07e8303107a118411781210c76119417f855d07fe0c2217fce4b0e420b9c70688710b9634ac652834105fe1104322849c8c7712ec31f855d08420c22232ce4b0e4221c42f38465114e14cc5d385bd0c8a127417f4465828e18743ad85750aee136a090c147004603f41818871107a08bc09082ff188a1194184864508421272232c57706b61e321ffccfd18190c0e07e830306cf17b42444309845e179c72e88a70a6616b448c4303828e008c11785e70f1a0d043bd8155065a06c6453857706b503f607e814700461fc40d882cf98ee32120d8c147004611843f880fd04a207e41ad81b083f331c449f40fd81fa051c0118461028a11fc0fc82cf0b960c0c52588d90fca07dc7828bb4860712dc434886717661eb2167ca51096e21aa0fcc0fd028e008c23083bf08fe094430e875b09b612ec0fc8deb036107e652887ed14aa2ecc52f40fd828e008c128835b01f907967a88b14828b0b6c59340fd81fa172c0a3822f08c211fc725872b0c7606c40f282cf03f2051444742cf859e1f7c0a2889e859f20443d881030b4d07960a3846108fe08bc07e81b11c961cac31d85cb03ca07e40a2885683f33b043d741e59c961c8417387230b9608bc22181e5173e0bac2328ea683cb12dc2218e4b0e46172c3db87b309ea169c38e8303061106c611783bf08fe094430e875b09b6071425d863f0aba229c6108d411d4e03b416740fd828e0efc230847f04a21d6c07e81e5029301bc05a40fd87aa160c07e8af5096e228a07ece0b0e5618ec2e78f1f07fe203c44e81b101fa30ac1b3814903f22ed21ffc7bb0b4d07960f28af5096a2af20f2c147004611843ad8251045e0efc0e285e708fe0eec1ff87f10b9e382c39082e70882246c5938bf9128e090c30581e500961cda48dc75b077e0b62011c22f0bce1d6c17182dd1d063b5c022891b00d6008c7668cb7043501ae1718ed71d06011411785e70eb604ac3c6806b0a0a0d5473280b49237011411785e7077601c479a80230435204e17a88129143246c2a2893690ef248c2a2894c8fe308bc2f382f50fe20ca243ac55d154121c652985451475216e541854516291fce40f85450fe5051607e8c25036205141758f48907b28fc2a28a5e8047008c17d8cea90270ca47038f3d1af51fc6128835a88c336f423087b98bda120a3c6c22f0bce1d6c19488a7084615dc05a82d900d63b5a222c22f0bce04ac3ad844488c311840a3477b845e3b5c12282b503e61e32230c0711d523b5c172875b0991051e2f68461028e14242398f44828f17b423081470a8a1dec23b854108e621c43f88a7f0b9615142f687df123e3d344dd477b828e15042a2877b1522051c2a285411e651dee1e084618bda11840a385410a6e2c6425a8aea8dd3134405a44618dd2051c2a084b7140511162e482f502220ca4282877a824311142f38121098e16fc23041f983f207dc1488ba88dd308bc2f38f45028e))))) (q (q (q (ReplayFast.packedGroup 6 0xda60f58369144e14dc5164369863a11842a3861d03d60ed47258d2b0e6a1cb42ae84bb0d2e166427782b5035e0da44df89c70a6e1eda2a3cc4905c612ec6f5818289b714dc348446183d61a4429b8c16876b008c4e4853712d10c7609081eb10f6187418e83b50aaa308423f8dc7056a1d6c4ce82e308e6204a18ec545063a008c4288c4d0a7d0c7618e802305c62a8c1fcce270b310c760f580230a7e151c3d785370f750ac66e38d4083bf0b8c124824703be0ac415784608613087c08f830e83d70c7409080230eb607ac2e38555077e2dcc68483ab03e60fe43f6861d18422fe4631823d046e1c94330833b09b61f141848a5918e11fb60f5812116e60eac18e85550eb629e4688899c8c4b15542e3862483d707ac3d847c5932212d44d047b1940e1d9e25a89f483d7008c18e81eb0c7a1d2e3b38c4d0c27257425a895e8bab25d425a897289b718742ae85750c7e12ec26d41eb961607ac011831d0fda04842f685cb06ca392c3908e0d0d620f042ea86130aba1ec46c643659ac6261a0fbc769041e080c3a641eb80461fb41ac8b0b14f2172c72587210e5a383434b88110baa34ac39a855d09761d2c10e8599056a08dc1b28d91114607ac0fb45d59616175430787c51ac625944bb4811878204823f9cb0912091fb618e8023066e38823a5cc3f0e951f165fa87668f630bac453821d1c8a1d9a3b4c33b065e0c540898ddc8bab1d9c4b085d512c91d9e4df8753896a26f23a6c33b1bbe3774187474b893a16d472341c3815602b40e1835f1e110c7618e80230a7e214462685459e5612dc51e431d863a1d2c68481f30a891d2e011853f0a8e3214011853f0e96224c61d882c8e97008c29f84b9119a30ec55545478ba212dc25a88cd1106221c6ae883283ef23040fb89788a8b008c29f85450a8e296441a4547897229644924545896e12d452c88328a7f14fc4c084b9108d14fe25b84b51089048609085450e9604842a285470a7e2b8c25a8b188d2715ac73145459ada1a4c3ad874d0a8a15541088de11aa216fc10c474d8a7e048440887b111291a4e3498d6c8e9721ac44f46938d2614fc090877a8d27151c0908693113e17b400585458a7e15140908a1e8d8317b40054693824214fc01186930d822ef4081885c8d8304844ff4693933612dc42645d78aea02d218dc4df09dd07ae0f5831a8b4f08446734577833232fc0c944c78082092214ec5d10be61c84358818306820c6c10e8a59193207cc07b824302e60622090c29d13aa048414e854714050e1e5588898853b0a7425a89d2853b04842a38b90828f12dc25a8888824304843e881211a1208440908d09028e07cc011829c861324fc52c89a0853b240c0c8ca5912bd051e090819102420a7430e85ed001634240f98023028e296462c429d8bda0484005829d067e008c1ac8b730aaa16542ba838714310a7630f87ed0241051e25b88488243048447f8d6c82430a74536812106ce048414e8309004617b40a381dd0905051e771814683bb172437a833b021e16ec0ee431d8046397a184c1210bda122414e8a27004604844d1831d06b217cc39086b1053a259c4e486931a561cd40a38443096a157425d84c706120c6c316821d09e214cc6c385b5093a2b0218ec1210bda0c7424444458aee266218ec29d004604844d18445068239a418e883911410c7601182d505da0c74728885b02061b020d8c0411e8e090a090cd6d053a151c51181210d7e06c420cc5c9041228d463a830c836310640d8885b10ee1fcc2d3802309c626ba2d3c0230a8a25fc271c5d1116d106620c885b10ee3d440118545153e25fc27a85d10b4e1164316441982760484130845f053a138c3a98e4b0e461c8439686ad1c1a1ac434b85d71ada151c20c8a5c8baf0a7409087531c961cb434b87210d62383439186ad0276098422f85830ece10665fa8e6308321cfc6b381a1018e0a4c16386a71cfe175c3a6874b1cd5175e3738e290bad1d9e090829d09c6118e2318a4a8ea7008c4cc80230aef12d44c444e38d7e0b5c16e8a691ada2a3c2a38ada8243048414e8a26824315dc3e2845f053a008c3a9812115460b8c1af81b3815608b46bd4121804627244b381471442138c27089c702421da43b38e630e7e06cc39a47539ada151c51145779ada151451380230f8a35b42a385450ea615dc58884af08ee2d0a2bbc35906be15dc63c47539096236c0a38d6d0a8a11dc271c75309c6285a46dc0231ada15144cc84af08ee26a2425cd6d0a8e15145518dff0f9f2c442578b428f8b06c442d88771ea2008c2a288da836306c43e28d6d068234ac2ae8c7911fd1f160118358863b008c1718e6905aa296472581f30e4233b412042d5933212dc425429d8a8a35b20d8cd6d120e117c29080230a8a392c16a87211c1a06c445087c5127623ec3a6874b122a398c39f8bf509c606ca0d8c02308be1f3c2e582ed1ca2392c39086b10e461ab401189c91a561cd418e829d1e52040439f81b085ab008c2a285470b960b544a489ad162222dc40d42d58612008c3e782ed05c6172c3ad8e5117160b542cc47cf9c961c8c35687cf1332040461c49079ada117c349c545027614840118e4b0e461c8435686b111fe11144e48d2b0e6a259c184829d94b20c6c1768c39053a0c7434981ab1c5a38a247fc5470a8a288a45bc2ed1425) (q (ReplayFast.packedGroup 6 0x3cf4703835b03e202bc14d42d585ea179c117832d0b92024c16a83331c2a3c0c181870115520f7e2fc89b1089a357a16ac2f50bce08bc194832d1e4a0d042e48f3d1c0e0d6c05781f103e60a6c078830309e20cec5e7881f14be3c0445a429b85ea179c117832d0b9204bc6a68d5483e3193c630823e83b307ac6b681f10536076419984db0f71076616a809303b2268c3838a010a2612dc0f98ce710bd0b564d1809305aa0ccc2f787230df20f7c26dca691eb237fa1efc093192621ec10582e79502339a16ac9a3144e0b9c4d08859136d0a6e0f884da841734e45a841d98e4e1c8c38485cb180a158469089c9117e34dc15f876b057a07620f8c5f303d635b4049829b06660f7c3938f2d0e461be4384820b109e07c416a8a991411082e0498f2d0c420d8410584e30639082e0498d9d0ac2082a1efc971012617442f787230df2289c1ef88b90a771e9c7ac864887bf315c503429b81261a3c39387230df20a6c4b3896b18ae14ec462429b81261a3c393872d0d2e1ca433e87230e0e1624500839f07be0a6c4e54707812627246028a208d1f024c51382e7134226dc1cf8b8285cf024c2e885ef0e461cb42c4869711ea0b9c53145898df2315c2c445f38be621ec19d86f5021e339c17c8a0f078e3552313cbf310f517ce0f58e9c89b70d9c0f5c1eb0bce08bc1dd83c109b601c45f9811102563cdc76b802917d23cfc2de80831d1e0e2a26dc2f50bce08bc194832d06060ccc7a141eb89b607ac3b284fb877607da0f5c4db0676172404985ed03d601c41a9847f0c4634c20f5c09309f607ac2f988bf118e301446445f3812625ac4ac85dd857a34844b841eb812607ac45f88d7180a23520f5c9a3012607ac2f7872d0d2e272c173c2bd1ace28c20f5c9a3012617bc3908e0d0b120b9c0f584e313a10b9e04985ef0e420b9c2c38a0d0fc6048c5f34589940e161c4df453b92ea34344d044fb89b611cc2f6862314f20cec2e485f91a61138e2e885ef0e5218e439187090ed613d42b08d2119863a2a26dc093044621ec6368d70863f13c42df8d530a1d0a6e6b385891cc5088e049853f063a21446c4854483e3231425b882883d7272452d41d78452075c0f84189838e06240738e7881eb17f42e18da101e9075e7208c008127008c04981d7096a25720ebc0930046257a0a4c8190fd6346440f409383d6136c2a08093182d048619b81bf129d03e6257894509c62052049c12108fe024c0f585d109b614ec2a081210be61c840a48789126e201c3c38b0f05da29645de803b01f2075c2398aee83af1ac409185dd063e075c14d82230d1e189c27d84470b51052626d854103d612d43fd84b509b607ac2a084e31255024e04981eb09b615045818541096a12bc566409389b607ac2a0814901262c3c25a8ad8812715044fe85410eb6024c2e684b5148e161c56f4149812607ac0a445878ac2398a0f5c1eb072f085414ec4af096a27a213ccd0f160d08564fd84b113c5084e25784b50ff107ae090847f024208540f583970e3a1c1c10987d114b207cc5db82790b0e136a13ccbbd01ee062413c829c8e3b1c1c10a81eb09b612d427187ff10061584731863f1b2a26f2383c21512061b8e25a8900872f048423f83968d2b24ec48b8d1912a50e5e10a84db0a7604843bd8219162e11cc40482ed097e174452c8bbd0be600ec39187210d62016457880f90246177418f81d70536088c347862709f6111c38e4219896a138c3fe42158d2a0484108875b083a0cec189810b043230a41cb80f7042a396c38383c10ba2136c2f987230dc61c942c3c9bf0f620d1c2c34725872e174426d84b508ba23342218a4315761cec55e470789b6024c09084730ba217cc39186e30a76248425a845d08862ae234ac75b02421074108865909b614ec1b48213176e182c189811701d6039c6728306842b081c34e8b6504291966108841d06220c3408488728baf1ea4213879e8b9b0cec0e387a703ee0b5c17080250036156c75b86591cb206520b5c16b194115d65fe893a89b7024c5018093172110762df82f705f22d94694427584ea1c1a1c3c3330b92082416b86f318ea0a020f5c2cf03d60e1c29d836883d707ac09080230a7e29640f983b587c2342a109c213190d0e1e0498146863b0c7463e8896863b12dc25c8aae828f051c1c34285866a0b5c534420b961e12dc45842018ac22d620f5c093029305243dd8541070d05260a385411dc5024e0f582dd0292024c20e855700460b6c1058a350b320c74125855d136617cc3918709076a289c29b8d3716c105260f581490aea30da0a4c1eb0126107419e855702421d6c16d820904a2052412141459b9a372c6e78d61001233ea049c1eb083a0cf42ab802305b6136c0a280ab01260a24142820104bd136e16d85570fa20834120414583d610740a282db067a155c01182dd0b3215742e6824103e60ed426d89530a6e25322e6c1eb05b616643ad82510bad136e01184db0e4a1a5439685f30ba217344d547259122259a120c2411c0a0a02105c33d012a082a20ec1eb028a21ea1dac3b51a55090e20e82428cc325a45164547991e2be21b4c7b30f5d0c763ad866083d70da418e855503d604843ad854708fe18746108bf916e2371c15a842508e63124409899c8cc308446f0454786d20c742aa81210eb62674230c0250e55) (ReplayFast.packedGroup 6 0x1ab41c389d908e62424018c8910dce07cc07b80311a15094604985d10bde1c8470687290c721c8c356821d0b0e090c12586951be622f2125c2ed0dce34f422c86fd1045090e4758df31639087604982510dce087469e8459071508765928693163108660b580930ba205242f7872d0d2e1c8470687290d0e1c8c35680c7070e08342ac87d10d7e106412582b5043a08642e88093048609462ba8bb912ad08762e88d67163a08745924243843a1a520b5c0930ba205242f7816b000a273419c87290d0e174404984f70a4907c64df84af138907a621a8d2282d705240638387012607c412185d10bde1c8c35681750b8e0b6c2f28c6d08e60e0c128844d02d604c41ac81e906310e0e2e885ef0e461ab45288a4f121e348460282ed060a0ad414881f30d86131c68142db8ba217bc3908e0d0e5218e439187090d5a0b6c12881fd07d227345b7833994c2198460242db94a223645278771121e29346908c0519760d3c15f82ed060a0fd469184111cd9090e04985d10bde1c8c3568243137d094625489111a7a1f9a121c4af04a2244a0f8c0930ba205242f787290d0e031c1c3820d0ab21f4435f841904960ad44e6821d1a4229820a4c0c70bda0e1c1218149012612bc005835908e607c450e42438bda0e1c0638149095e090a128cd3d0fd1090e0058473138905264df809306b207c450340c78706031c00282430292271a121c3870706031c00285d1012617bc39186f918ae35b423984b5137a27b434984af15a903e62578a44818f03e41c185d1070e117c04985ef0e461c8439686ad1c1a1a5c1218493095e12a425a825117ea398c2b6856f0e7e359c78e80c7099619b43bf878103cd09464a68d3d103d090e04985d10bde1c8c35686f918ae12bc6b683591ba222fc2398c4b120903e607c800504a20b6c1c18149896a2b7c3498ad681f3094470487230d5a0e0c07c8b8b0dce20e207cc2511c121c8470687230d5a0e0c04980f90486052478342438bda31ac636857b091503e6128838301f20e1a0a4c2431a7a052207cc47301f1094616d83870706024c128800504a2174425a84f50672136c573858715c5136e70487290d0e1744349852515d909460ec84b51c121ca435f825103d9076670487210ba20762249c7eb1a7a245219cc3390bdd0b6e3a9838284830b6c2ab824083b30bb40ec4383870600144df89ff0d26281a225ca3916ea290219cc729067209421c1c38713fa024c2e885ef0e421ac439187090d5a1be422f8b771412240c070cc4b002700fc21384f50ba20bb437381f50c5a01641c180e1002618bc7aa844b092635fc1f582991e75107650084b513dd086617686e70432116437e44198fa2083419e8bd10ab2081c68d824105470a8c11a43a38ac226821c3c613070e27dc1c384b513c90e1e1c387d7096a1f521ccc4b510a90e2e41087c905da1bf21c3c093024604dc6a34367967a1a7410b43138abe2dbc201858c84970a041448e051cdd087627b83f50abe37041258527056a09fc10e8e6e83bb2fcc0ee43038676320a143c0c9050d0c060128d1082730c8c09c42f385ea399a178c0c71dc90b560d083008013069c004428783423a42142c5d91d09097e5ba88591249094616d85570cf615742cc403189c207cc5db860b1d4a00c46188248806305d40d781990326010471b8cc70062351a121c94d11f625242c3891483db24c448688f90b0e24ca040c05109f10016002808106721062040c00501023b3c0f6828510f507b60028efb01023b3c11141d785120a1c166825e8103001410483390b9202041c38a951c7a0b5c3018c751676094c1be4081800a020437985c103da3bec37982f703ae13ec11141d7946a094412f4081800a1f4477d83390412020454a83670de60bdc1e3809306b20ebc6b68dd91ba22724111839f073a044c3bc874c8103155c16d824300820a22002c00509fa34a404086651cb61d940288e10810300141088bb70c1613f469483150d5600141088d09176e182c5fb80930f62088c0eb807f010201f404180a9015e0e2c25082e90976099c45f8bca83af13f469483ab04222edc305841d0626075c6ef42238446051a0f6c92f0715001600281ed0bce0bd4117832d05aa1df41718cb71dae052c1e08e2e85ab07b43f8800483e30d1c6e841ed800a397c002874b0f6107ae1cf839d13c500160f581ed17e600140a341ed8bda07ac2f382f5045e0cb40f683331c2a0c0c38083c11cce122c33985cc83db07ac17a85e7045e0ca41968341000a17240498f2503da0c0c0998f3906760394278864f03e62ca470b8a5d10363c0445941ed878207c20f5c00503d61d9450184af096e286c2e6886083d7024c4dc85ef0e461c242eb8a03144625b40498a33145e17bc39686970e422bdc0ec83a307320bc417989cd0eda18ac731873f1ace15b478e867e83b313d457b84570b51001604981d90bce0bd41178329068200145f98545180a0c72002c1d905ea179c1178329065a0d040f585c901260b540f683331c2a3c0c18187011c7230145e583df1cae136c0418793091e001226dc22f0bce0f1c79a41ed85aa0bd42f3822f06520cb41a085c901263c940f880f101da04cc2de84f10a0603940f6835b0c9e02cc0f98727180a2f2c39184bb0df2127c5ef850f000a123c59941f185ea179c11783291e4a))) (q (q (ReplayFast.packedGroup 6 0x17ba1b3c22f071509ae7778df101723402111c61b0dfe0d9a0acc3330c360df20abc33304d6055c0ac8cb703bf38bc18a415782ae09ac19981591d9a18d20acc15704d6122437f8bad03bd055e135833302b2055c30f8333047a088c1ba8e4d07f1056613583f502b232da1fac61f06660c3c2db861718aa0e1e199838706ed055e18a81570c690fae71e82f706cd0fa630d8b2d1a3e16dc19c878306190d161998b2d02b616dc187426b863a09ac2f6834509110e8e012801b022d0526394868702910d1613583a306660d142f68333047a0fa21d1c26b06660e8c71e812905ee0014124824505a208d21f4ca6909050e8e108820904d617b4241809306a635c2135c36104d50e2e19982f50bce11021c3c30f0272057a1c1c2471e260dd21b3cf1506e90d160ad8314868714f42a18596842b08541a183dd07ae33021a1ccc707b2376219cc6211ac909ae135848906661bfc59685b7061a0c3c18cc20f022e00941e7426b84d612044f04285850a12dc29842858afe226a135c8af0c36314c37f8579050a15e418c826b10c20ce46f38de5086a21bc26288788673157c76543198dfe15e42598285969a186c09d8333165a16dc71e830f02b2056c0a7837d1b0a33246a485710182067468286df037509ae30d833304a222b4749830e84a31374125c0b306bd090e186830f009e387a120cb170f222c82111c157136908660128116842b378c66283db1bad0206040831483e317e45b541498292086410a81f118d212b44464219895612e44548c69114908563ef888483d307a41428ab683e32b2c6348ac28327064c25c882e832720ac25688de8293173c50a84ad10f903ee38d8505139d03864408495191500c652283a11491004e0188013131900c6070803108ee004c29f819301c2004c01880930bda17540f88301029203ec10a84b5131e17744614215812600c400980e1032617540f883010292264c4cf88c50b9e0af41d1874e829307c42fc85c70ab20cf42bd88f713461f142f887290d0e18e40a484b51306263c4ce87d112f60a144c541499302267c16d81488327064c0098444832700c40708477032507c64c289948327038400980310126064c25a89830b9e216423f897a832726044c985cf15ee0e740a4c47f12f903860098364807723bc25788e88027004c4f78013096a2802009c0e1002611dc01840138076004c0f88005029100ee009833b01c200c40e0810f03261c4c0cc803b1e2107b619d887a81c321ec070824b00250386009803110f6024c1218c16807700c4767801380760b3c01d822303e2024c76181f30076004c6848148807700c40f880130076038410a81ed0432161c65a4219896a24f210ac5ed01f711fc00540e1807600c40ba84e1002607c4049813b08fe1b040708b930b0e03ec0c7c8cf096a238a07dc5d10be21c8435882ed00b21cb434b87290c721c8c350826b17ae345c15e8591019215942b182410c6d03862e885f10e461ab4373847f05da1cb434b87211c1a1ca431c82610fa209442c3821908b212d437e89ec807700ec0f889d90b0e2c2a01fc4b511c100ee3f9801301263b0c0f98d090ba217c439186ad0dce1c8434884f70bb6116410a401383e200c407082cf012604ec30a85d10be21c8c35686e71d8600ec39086b105da016438484f515ee109c01f86b503ea076431684b901f612b40bf8013088e135431583430d361b4c79d8d37082e0faa070c18f01c2097e639893681c3063c070803108fe174404985f10e461be457b825f0f8d063e0188093027605d401f87dc81c3038441b80e1012600c409d88ab180600fa070cc1702ea024c018813b0fe600fe2e8876b15ee00fc2f887230e12109c27a87210d621ab417686e703ea18b40ec805901c2111c224818e85cf02a405782e885b7158459b41f183e2214213cc49b1d8d07c60f8803104f21d4c2e8847f0d82290451c8a4f14a21584218427984f2024c01881f108fe17442f787230df2118c5bc8dfc84f3024c01881f10ba211fc3b1844b1495092e2d38030848717442f787230df20b9a120c3450d9d08764f1843313f500c6018861282d715846908c051976355c2c640ff84f212d42578ad0806300c420e40c7886a2382018c0c7000a00c407f814986d21a4c2a240ff80622142063c031018e17441c380930bda17bc394872d0c721a5c0a4824101fe087427e85e50232349c0b587ab1a2e2f5c15e855d035e37141e08533091608dc264421d812617442f787211c1a1ca431c87230d5a08742c382430f5a12dc1258df3104d03fe0188093018e03fc68481f31d860b3a07fc0310292024c08c8d2701fe1a4c35442418062031c1c3820d0fa21afc120822282d7295c678880a8293024c2e885ef0e461ab401881490fca243c5088864829312dc4188c0f0dcd00c606385d1070e024c0a485ef0e461ca4384863902d600c400282db0632161c12184af0952287419c81fd07d22dbc516433991da37cc59c4319829205ac018800514661a4c51542db8ba217bc39686970e423834394863906ce0b6c2c3876704310b6e130825194662fd473186930e7e359c2b6856f034212fc3d28d8e84332c74541855f166e2ad2018c16b012617440a485ef0e5a1a5c39186ad018e0e1c10c825105b6161c58584730062242a16dc0930ba217bc39686970e46) (ReplayFast.packedGroup 6 0x20413f80ad10f604bc23a861916620f42097c489061232841834081801e0d640408015003a02a40e68117025d02060408a95041213e400d887b032a11d430c8b31079d06560078218814f21443d883470a7d020643d820109d6020418785c105f205b4053408184020204007887b09da2cc467e847507a10206007820119fa065410884f90102006c68583cc832b21ec100816f091232840078cfd1ca60ebc0ca4201801e21ec1008315061e08442db82f9048211d430c8617026a2cc45d083f103850906100830f05f20c54101820f005221ec244813117421fdc1c681fc8403080443d8619166211d412086170b6e0c641864241840221ec30c81fb0b92156c6ad830683d713cc0f5850c846b1f04111c95b1ba5086600989e08403122443d8307023e32820cac01307f6088a0acc71109dd04be420807d00fe2e841f888d10e790486055823480e3172413f804101aa02ac097404b8cc214e44e4400f809601c423f800e8133159c5a4407180e2189c02540718096003c038887b021e11ec090404b8666003c025833902b218f41718c6708fa0d042cc855d032a0c24179801d01323934075849f050a008c7098544832b0ccc0ac8c6705c60fe20acc333009617240ac8665152a0c3c2dd86211a610566199804b0672003c0ac8203032a080432486731bbe0d541db80b484030564108804b001e065418581f306661884239824306ce080410c4223880e222c2568ac884330dd411b8326832b012c29d8194838707cc0e14195832a0f9400742018682070a0cac04b066618840ca837506be0abc12341c38c2a051c1b487910a8906560ac820f0096045c07580e70666029c31084eb044505660258333001e172471e81290b7616dc2df853b10ea01a4124833302523d641998129009638f42e0853b0c420ddc0b784eb014f127c183404b814e012c199830f0b6e2cb4243404b801e0ccc025820f014e0c3c3b283b91bb9029e0538bad090e05644d88a7882b3012c053800f02b20ccc633863505c606540e78355040609dc6ef419580de3b5c1584159814e2eb424380a7175a05640118ad282b3003c0258203041e029c43d810b03860f045d6830b042207cc10081590772141a0acc341066617245be88fd1cae01f40ca836f02b22cbc64d84a7180a2b12100c579011208f41a941c38096029c2f4830b083205bc195846d14ed05663cc879d0f2e1c543cd40a786661d9405382e318ce056455280a682b3070c12586fb0b31029e053804b0eca080c43d8ddf068a0864185820f0b9229e42fc8455063e05bc0ea815904a217ac2ce849c814f029c007847915a5029e43d8a7900960d1410c85ed041e1d941018c331bbe0c2c10881f30b92024c10089a7093a05bc25d846b03aa029c5b34201812635cc39486390e4626cc2fc8b9508d61bc40b781d506820dcc120838b01fe157c100438b8b1a384c56f8433168d090637c80930ed62b8425a824086e7024c50d87cf09621dac57443458eca012c43d83730776003a18fc65f093d029e1a082111ae62f2c39186f9063e24a40534219868a1d94025821906e60b841688487165a16d453c8417016a05bc1fb84a2868b1d94025821906e60b84168827794f20e2c13b4219868a08641d986ff07d20f4a1d9c487068b1d9417082d1001e0ef405a42239eb20dda10cc04b041e0862025ce3d0b6e2cb4243800f1c7a012c2e48333062a16ec2db85bf05ee1d941dc8afe8097012c1244157900212d4406404b9c2a0b44007876510f61da41dd83f4801f088c025800f02ae0ccc19c847704ff1e0c03980430629088e2dd85fb001e0ccc71e830f047a38bc740412f9b2e09fa025c00f02ae0ccc2e4804b1c2a3c0c17a85e904723bf41968073025e02a41f78d68809721ec0078333009606fc0878ecf111d012e3b281f70036003c19981df00e602ac170835f03a9003e0ab800f00960d14324835504450d16025800f17e62eb4245404b801e012c3d38649054a055c111c67306660ce405a84d31891012e3b2804b001e3b3c025800f066607dc10482d7004e088a053cb4517962d1a025c0a7001e0ccc1a281bf021e339c0ea837d1c6a012c646835e8447088c24540a7814e003c37a834582ae122c2f08b2c814f0d140534383969e350a1a2c30b0b6e003c199820f165a122c0df827503310856587839b15b1029e007832f0b6e339c596848a801f0ccc05385bb061a003c5ff80a7868a36c41a281570bd20bd443d83330efa0c2465085c9014e0854436434587d621ec199876507660d1418782f905ee18840ab83331aaa0f1c1c1434590f60ecc3b283eb066618840ab8203068a0e0a1d9c7650766055c43d8333061e0ce416883eb05f235541e180b487670fac7ac887b0422013c6ff8117004a0ecc10a8d6c87d721ec0ab841d0eca0ccc18a8621068a0faa20ec2d1066621ec19c876502ae02d41e483f4801f00ac2b48491046e003a20bc41702b10d162e48249009e0c2c10183450a56091a1f5c33307d51066194823703a9105e7ac891c87eb38f412282f704690fa61258e3312390e1e24b8cd6868b304c227802882af0ccc1c38157068a0fa20efcecd03bd055e1c3815709061e9c11e8ce709110e1e1fa8bad02ae14ec0ab83f50c360e1c24243f582ae120c3108489070f06fc087838687170fdc05a41498292)) (q (ReplayFast.packedGroup 6 0x2b4a038c14900e2006443d848108fa04220a4c07108ea21ea08bc195132d04262f185f70c321212045c2471e7a1b12038c9e1000b001477d8018800b0014108824117ee182c038851d0b660bd4197800f029a08ac183839506b609541954071800a0844120864f17ee17fc17a832f0b92045c084808b00a2028c55f85b5195e01c208bc00504220904327805105ea0cbc007811701ca2cfc2c9408b8e861962002c005011503e6703832881c33c94015408b8b92006417a808b03e6080c10780e1004617a407c8159026b2df462081fc81f329e460b8b0b0b9604d2070c08b041e080c0f98019004620140d98547100a17bc39187210e1238340d9878d03ca27ac25a878b01c22c3a045c01905ea1724327832f02e6006417a832f0046052400c82f5065e04a4302860b01f221ec6108b7109a2107c04541738bd20534113830716fa31045ae4149900a052418e4021890e1874010414d85ea0cbc17a8329001e193c79e832d029a08fa07cc00500320bd407c832f03e6008c0ac800f0032008c07c870d05ea0cbc101811302e606f43938b8116b106f639187290e421c2431c8e0d144e271c50f81bd0f422d6c070c45501c106f62b38d1711a505ce0f9802302e606ce2f7876b0e461be43828a2882e716845e74159828a36d42a3414595f612a467c41358bde1c8c37c876b0a1e1c143d18dd48243159c68b40f9800a003c00c802301f1043e0188d17119d03e62fa87290c721514428814706d2159c68b80a7119d03ae07c8a408163215c25c89e2814f12dc1cc4099963612d4572408186d2159c0a340719d1e0c1a00dc7950b29006600d833b01320064305860510f60086610842316e1006600d801901020cec23e887a8033003c00d801901320cec053821103850066040801b0c0a0064749831080330084040847500360cec30280191c5e01c405840198036026401080810676120400c8250816338bc02184ef0902045c03980eb1d3e137a040c00f0101026600780210f6a020600d833b043101c6277815b07463452010c1ed003701c410882090042020400d81dd0132088c0078013016211f4087815706b21f041c183e71b92289450283a113e5043e00d80b100e2083c0de8099004211f42f58081001e172400987c104060d64085830b021e08f45fc85fd01ed043e1bf80f787de38ac69940b18042020400d81dd013202c424486170b6a085400780210102006c0388211041207741078099044602c424486170b6e0c3c08581730c3a05d40ef861d02b213ac72b83af03e603dc0f583590c8a37446e78407028a274c1ed83dd1bd902c601080810036077404c87b5091102660108473001e008423a8071042235b400987c106b20ebc0ca8dc880e30204010801b03ba0c342db82f70c2e02642448071077606ca04cc0810042006c18685b70c2e003c00985c101321d42013c70f09dd006e0de8021001e0d640098579003611f411a401b8102006c0fb80b1037a0f3200dc00f0026008400d847d0f820d640de8200803700842e4820b03f6186409a8d5b00362a542ad401b810206f4010820b026a172430c8d5b03f6006c013810f024208242ad421586321c3c24e4135841600842408021041607ec09a8a95061e16ec61a41459996329c6558ccd193a038c00441358042082c30c808108ea009409a800f037a056418f818b030213ac007835902ea0c641478d431ac2038c0a2420b837a15e4007801306b208d20efc27f03be0c6a0f5c27713921ef41cf824a82e709d475b8173066504861288df9024209fa0dec021037a02040f58ecf021e07042bb41eb810206cc0de80210f6a0eec24441bd81020f1c0d9c75b03ed0266497831503f90086040800f05de00840d9800f06b2026415786170bbe374c58586910ad603fa04cc00f05e5012e01884af150e2d3404c820a8063090c60a8c1880430e141c88d29182e0e441c28d29004e0084025803100e207cc19c40318102003c18c81b300620824038c3e504a100c633089c904ba00c429a89d8806309dc4e48b0b01fe0d942578b5f068e00c2025c02107220e146948081001e0d6418c802b071e009c0d9804b037a1bcc1048ecf00e106f61ac825d14ca06f40f583430f9d07ae2a1853915c634fc5a5842f1bd906f66f78df50a9608545388c190485012e00787bd009607aa010c08103660eec1e38483078a0f1c1dd8391003600842ef8533090a08b4767810f19ce06f438182390e32057a0f5c9c90f7a19840f586f71c1a19e458580ff01c229e219ccb0b13b21e443484333815625ba038c5b700e2094218fc277096a12a44f341b38102003c0d982ef83ee1e1466c41b38846009c39981b3055e185c2db85df061e371c2c0816710fd06ce01387330102108c18f8579173615f41dd8b31054e06cc123860305de043c0b9815d1c690c7e2bc83bb078e120a18cc083062b0e340fb424b939209dc330824b088613cc288845c861305cc0ae819885f30a9c17442af801e0aba179c27716160d9425783471389092e1258a0c855f004c569424b92c22702121cb2518162c820cac24304962c4a040c08110f612040ca42a39d562c8a13bca07137e0d1c4af425184920a8c122424b87360e7c56e4243873a0e7c5594081810221ec23e81948483003c00942238e0204d2100c579044504be29a88248103) (ReplayFast.packedGroup 6 0x12e07b85f50e52276402584b514ca18e406380ea80cf019c5e883e100e5019e049801900ce01a203fc0bf011d01ce2f68073091200ac0e0813b0bda024c0338073011201fc130857909c22b1c0a28aa90ace02546c2407f867a0c040f88edb00fe0204244407f867a156403f408183820cf40f88edb06022afc0408caf08aa13a424e40959c262f8465181ad01f5022600c8067012601cc40285f10e5218e434380f7096a03e45768ae918d22b8a040c10d07fd01ce033802b0032001404980690ab2147c2ac807307fa390c23b8e551cae3bfc27680e1113901ce19e8559060226c40fe81f108ee13b4039807f9b6e14042d8809503ad01ce78c86d1033101a607b84b50bea1ca431c80f913e1019e01580190bda15540058d511a0e008430e83ab075a140415a859516e210947158c0d1b2611cc0d78805107900ae05380b080330164002801900560cdc03384fd1a16321c5db85e71d3601a473a810900e601fc03e89a5160101ce1d585c71b8603d45b240698c0617f41d585e709fa0cdc2e389631602273c6e1865d01ea065c72b8b6507be03c4118833080cf0164033810716c5019e015833700b2024c03383550f7e01a415a836d05c223cc04e80b502223124268806a80d3019c3df834100561e9c4ec8b0b183e1a42033c02b00b21924002801900ce01a415a833718ce024c04e4069866e092476480690a322c044ce836b06020394739870280cf0064049847f00ce325c15a809c80cf39a4015c87b00e6019c015407385c600ae00c80590b8e11fc0408559066a0a0403983fd01120cd431083790056072c5bd408180320084002847f0232024c0878e750102342c04f82670f56349a040c0050232024c2bc82491e16099c3d580811a59043e00c82491d923b52035ce570c76044a00cc5ed0032002c03582b501260b84168809d0ce602d432483411bb6043a088c1c7066e1192087cf4f155102764ec80ff1a422c2a00cc0191a1201ac033c2b501260c740a38d210a89006603582d710f601ac00c8e41013a024c2f68489099e043a00cc87b00d6006431081c900ce0c1c088823b0a3604a408f83948223006402c824502aa36e428d406786ee182c28f401990f600640e48e4302da01ac1b68e41013a01640498067021f2e8c0c94067899e33940998eb0803317b408780670c16390c00c830680cf001408e862106ee04a40338111060d04a61228b9902bd01ae02c8e8300d5042617d8b8c820f3d1c74d82071c4a2a4a051c5c70a3216e4306406b80b204a419b806b0ab20a0414480890d1a06c2044c35503dd01ae0948109012617b4005806b0bea1c8c39487090d0e18e44ec80ff14ca1a4418981e880d717b408480590252002c24585e9066e171c34681bf025a15e4044837d0c0604d40af823f021a041c190806b0146395c28e8e7900fa16c209ac15b061104ae6cc8ce8825321ec084c7a70211044e0e381891e4d04262f681090c1629a4087c307099e1222084c51f0f4e0c1c0848005023a01642f68111008e043c244408181021512087c1c9021d04467218abf076232bc1c48e8e821f08fc192815e8033006428c41099c863c8c183405980b204241b24059821e024c002810900b2004c2fc83010eca04444ce86030c4a0cdc2e885f10e5227643f980ff161618e45e3856117d616340df821304390446049810900b2004c2fc86250ba217c4394863913b203fc5858a650ac20b6c3a289e8821f29e4084c0590a76004a02cc87b00b2004c2ac85c7066a01cc183405980261efc43d81470216138408483d50026001404985450a7e0c742e587271a423384602856105da29645de87230e521c8415a8341069a0d3c38486390d622a6c2a9858d00b21eac06584110cc6098c3388551080610e2085c005059d042643d81470026138400280930bda0c1c24682cf0a8a14fc18e88530b961c9c6908ce1180a158417687230e521c8415a8341069a0d3c38486390d622a6c2a9842b0b1a016421b8bc316a503ee14883630585031e2c68d17018d01ae2e38b7d09fe01aa07cc9bd119a3f7c68b40f78bea1ca431c89bf021e280a045c61d1ab501ce3108d5a80e316c45b340218aaa2fe200cc16d0729003e25888dc800b008400285e5001e006417a822f06523b4c01082f5001e179411783291e4a0a6c0a640058042001459885df0c0a006417a822f18ba3934072814f19d50016010800f0b92006417a85e7045e0ca4792800500e20444095814d1da6080c22a80fa80e3001400780210032179c17a822f0652317479285c91e7203b41ca4005803200145f98070800b008400c85e705ea08bc0028ceb003a0c0c1424071800a0a12010c5c9001e01c419d801905ea2fcc38681290226042c101802101ee178c23c807301f217e4724844d172a1274236808b0a2a19a207cc01905ea01c419d81290e1a044c01085c90216080c07b847514f101ce11c80f900e503de2f18c530bf603da010c01900e20cec094820317ee2fcc17a80050b920424010847315a500860028ad300e21724007800500320bd419d8bf30e1a04a4101810b022604d415880210bfa1d440a48239047a1b14359859882933aa420d80f70b6a24bc374849c826b01c400c870d000a0cec0948bf70b923bec10181130ea2156c6ad84ed09d23b7422a841b093904262448751026a)))) (q (q (q (ReplayFast.packedGroup 6 0x1adc32b867107e636bc07a8da303aa0d8c1f28a3680e701cc6ac817517da36940018469023e35e4096810d1b5202dc65c8125012a00cc0e886410c8e36ec67980870cd603440db8d9f09c20d8c66a8da3091a04e40b280e31a7501ce0ba8bed1b4a36a40398cb9024a0744014407382ea2fb46d2800308d2047c6bc812d0b7e16dc0868da9016e30b461780d5019a367c679803908121adc03986530caa195c33586330ce20fcc6d780f51b460d8c14881b9036a0b2409d842d01e2044404d41459b3e35e46d181d510c504d60bc821f1ab104b60cf819d1b4604a609c8d3a81cf05f40734125823e11a400185bf0b6e30b4617813b01e23c5a08fc469015a1f6208ec26104d209946c58d9b03c6096208ac48d022901ce00185b70b8202ac616826104ca01ca08acbc91b4d01ce0398d9a81ef32e40868f6e81d3001407480f681ff102c6d440e781ce347206ccb551ab102166ac8bbb1b4d01860308da880a70d041b182f103aa1dba001c003005300a46794003815a000c6d68bed1b4a11a40868da9016e10240428d9f01ae035465c805301d636bc06c841b1b4e20fc2c18e1a81d7104c07540d99b4a36a42048003021a02dc6168c2f02c20e4c6d3840f0872138469740539af21b6c36c8eed1db2014c07f408580062fb46d28da9081202146178c2d015a36b4234810d056a162c08e83e51972036408a84eb09ae1a942098da71b5e106c24c8160823b1c3c48c8a7b0a5a166208ac10d1b5202dc6d68e870b161cc2001c003014b36a46d584e51af2034c06b824680ff029403f8da6814b034c65c802d1b52104408686cb1b5202b42048cbd1b4901862c58dac805303440668246800736ac00180291b4e0e340308cf301a20292030cdab000600a46d3838d00c232e406a80a59b3e0a4c3668dae80c302946d48411021a02dc08a8d9f01ae35e40308d1d028605f413e8e70822b043408e86db021f3bb474340618052369c0528da90822043405b80ad00a6190432586eb0ce210e42048e3f022a3692029c05b021a014c73840299b52104408680610db61b647768c271db200a46cf80d101ae03546798d79197210145ea8e711a3a014e09d81691e2d00a60868da9185a30bc1488293051a368c6d78d9b021e33cc20280bd1b16078408f8da500a63a1c65c80d3005203fc6bc411f97921adc246849702ea3a346ac4029815a02a41c283e300520f3471885291b41043e6cd8da9019a32e46d68ebb1b1609cc12b4061821a36a405b8439080a33cc068810f1b3d000e6d48dab082204340308cf3019a03440678d9f021e32e402a8d791b52104408680b70dae000c03b813b1e2e356423780ec8007015436d86d71dda0b54001805e823b04340878da880c336a46d58411021a02dc056807500c234ec02b81ab0d3e198c36b8675087210242028da51b4e38fc08ac48d099601be22f82c480c336a46d58411021a02dc05680ab015201bc6bc80d3175e32e46cf802d00c2192c089c671021f3b7c6d6407f997200b46d48411021a3afa037c0751b5236ac208810d0156043c22f811305aa01540008cb901aa367c0378da700fe098413482651b1611c46cd406f80aa32e40378644822704346d480b7015a1b5c21c8409058a3692087cdab034201d46d48411021a02dc089869f16a61b5c2468439080a043a089c10d00aa32e4037846f0eed044602b8d3a821b0f546d480ad015230b46178dad07ba0f5c65c8da501aa03340698047070a0b145f68d9f19e635e41e6845f08de119c6d5858b09ca068469d805702220a4c6d78529139e0432088cda9082201d405b82a916a61014246810f9c7e369a086c2910e2e368a084c6c71b4d041e1ed8dac81cf05d40bc8d5901ce2f6a07fcbd51a3903f66bc8cb91e2e050c7448d1c81f721a430840f98bbe179424440f782b6395201fc03f129503d65f282b281d7161421d40e5891a1362070c20d0031031e0498d2081630374092400f801e004a053c09d14ea2f2204ec40f08021af204ac03300be32540608d7c811f0f441e780ad1de501a667b81151b863d02027c5b5009d016647884230ae608bc27e85e70b8e23c47118e0f08463a0c43883850a2e39f4764404f8b7a170479c403f92aa14d44a8403b809e086a007c00501260164585803f001e0b5c02c802b066e01a40df837d0c0600ac01d83370e4e1ca44ec858f01fd01a60348071896212bc4f140698e4e1c8c35689870dce084c4fd403f80b21fca007c0590fe635bc007803f11c9016602c8737005501660158c49097601640158183182201a202cc2e105a201c402c403b85ba00ec0fc818f012a1ad4047403b813a00ec1b287f303b235bc00788e4807724ec595803a813f35bc467409d80560b8c2cc8e27030501a603481f8812b35bc47a408f9ade2322044c2e105a21d9405a408185fa08ca039cf211ced01c63398f4f016901ae2b0854c80d335bc0c740678526360a02cc06b0221006600587d100b200640058d091d0608bc478824501aa0be2025ccaf01f9002e033804b00560cf400c85ed0016188c034400b80ce00ac005804b0d06118410b404b8032019c0258d07012601c2025c0670032024c0258071853a03da025c06700160eb40158d511a4a16fc2d98a790b8e0c041bd8070801717b40338019012600ac005862300960cf4034c1f114f1) (ReplayFast.packedGroup 6 0x35640168d3b02960e14385402d997213846d48dad034600b405c800307ba011473884050c82192c6d380870ce239ec2468b970eea10346d78585087d014e0248da50002005a024c00102ce05d40018cb903a236a2022ce710172025a021c0c9000639c432186471db219ac39c80bb010900e665c80030dc1007600084090c5233ca00bc15b006d00260048eb91039002629b812e800736a4001813b00120f9402040098006005c6bc800904a63472008c2971de1002665c80091b4a0f6406280171af204ec09f8d3b08de3bd407680251ab236b4008822108363bac6d58da71b5e125c2008bc914ea03aa008c13b002e35e465c813f1a7611bc09b80091b4a3bd4008800300fa00041df8081002b2fec123401181da35646168137185e013c1ec86450852299c6d384211b56129424b8a8d098a029a004c003002e35e409d8c2d185e0e141298d1d027e34ec23783e117da04dc076804f176219145ab8dab1ab212946d78da7092e36b401183dd0b0a2a2c30b8a7a8007000c6d280110012005469d805719e602fc00b8d79027600046168c2f006e32e409f8d1d0f1e368c01c81cd1e363ba40ba818d09d613b46ac860d1b56038c00e4039800204ec00b8d79000636940088009002a34ec01b8cb9027e34743c780390c9200a201cc011002e35e41b880091a7630b4000813b0006369400a8037197204fc68e878f1b46015c67980bf185e073c0ba81811c3235640718bed1b56007620881a51b360a84138825a802b0c9c00b8e991af1002600b8d7908de052c68e8cf3027603b46ac817b0266036c0018da507c2058c3228dab0012369a008c0031b4a005c6bc859b048d000e001800787ae36b2001ccf3081200e400380110006010c0418da707020e94002801d002a04ec3a4811b02023472021ccb9081200e400b8d7900663bdc36586431db212cc35b4003800e32e4679866f000500460038cb91b3e33cc08784090ca21b6c35780bd07e609841328d8b1b5e0ab46cd400799e6001c00a80450086362c68e83e51b5a142c2048039002e35e409d80011af600cc024868b0d920e9c00883a88093102405f80171af204ec32886db0d6e10e40ba84e11d2d001e09d8001000d00ce20984111b5e2f8c6d54011802204040ff4017800200cc65c80171a7604f40b38d1c802f00cc65c813b00023fdc00b8006806f0f9c0238df9047a35ea019c1af0276016c0a18f1702d23472014c0050231000e3258e86800302a400185b700da35e40008cf3019a32e40198175005204ec0a180fd1a3a0bd402480688053000467980cd197201540688d9f005236ac0368d79034236a427280530822000c08680b71ede1904323864b0cd619c438f81bb0d76356415d80768067000467980d11b3e00a46d5806d1af236a42728411021a00cc089868880670004679803301a2367c06680291b5601b46bc81a11b52139400180b7050e06dc1b1813b1b460c8c07e4001805236ac0368d791b521394208810d016e01d407f84390db21b5c36e8ed90cd601bc143808d000200dc01682d51b1632e411e8d9f056e0242037c06f1a3a01b46bc805302ea05e406c406f9b5200a46d5806d1af21394208810d016e00d40be80951b4a01bc6a2808c80df014c6d480ad080a01ba036c003015a02ac16580d719e6367c08e806d0ca202ac05682cb19e6034c65c80531b5202846238da500df2e5c6d3406d80da347405580ad059633cc0698cb9000604347768e71027e01bc69d406d80a600a46d58ed11ab2069c00180ab015a0b2c679807501a632e401680d71b3e36a40148dab082204341358291051a368c1558d9a80a700a400185c1091a127c0298175043e000a029c06d00a501be0778ffa80db00a4052405380da35e4069805319e600a403f8daa80db014c6798da9005236ac2088003021a02dc0d784e5034201cc6d1806d1a7602546d2806f09961bb433a8e7f0d12327c0db8d1d01d23c5a037c0ad00dd02562048d450d6d01ce0148dab034236a427281af000602dc03981b7050e04ec1b18d9f01aa3c5c0778ff680e700a46d581a11b521394208810d0d021a243758671099a1aec3078583044a36ba029cda9005236ac2088003021a02dc06680d1019e32e46cf8d7900aa13940d0803300da368c0ea836305220a1c34086eb00a61f3403b84cb0ee6356422f847f01d901b607781a102720c8c22f8131099604ec33a8689036d00ce6d480291b56033c6bc84e5019a02dc69d8f171e1a1a1477680f68053000c0868da9016e11a408f8d79025a2fb46d2806d1972049404a80330c82190c32380871db219ac0398d5900521adc6dd81b719e613840688cd51b3e12341b181651b46038c0944029813600a2039cbed1b4a043408f806d024a32e404a86410d3201cc0018da901e605c45ed811481372fb46d2810d023e01b40928cb9012a190434c80731af2000c6d4817901ce35646d380f302e212345e4406d80e6047c6bc8003019a33cc09a8bed1b4a36a40668cf300e6000c234811f1af204b435b864d010e01b409c821f09be34ec3728d5880db36a40668cf317da369435b86530cd603546cf8073000611a408f8d79025a16fc2db810d016e30b46178da303aa05141b1806d10ce06d4078812b1a76048c421407397da369408f8d79021a36a40ba807301aa03346cf8cf30812)) (q (ReplayFast.packedGroup 6 0x15e44ad8c6e808f16ac2d785c5054a0a9c19487c112b631ea022cb7f02823022016cc6b008a171c2e2802d0a1101163ad82d90846308a021c09318d501066b68b7f18d60f74632403b97de00ec66f40399122257200fc411035a007a01bc0cb082200e200fc04106a1004600f8011003a1c8c356801903e6278c01b84fd0b8e179c254830513ce0bac2fc85c308a61f8200fc011003a1c8c356801903e600dc1cb84b5060a002c4ea8a030b462eac2184011872e00140fc85ed0016006449a82cf1e1e008c49d8ce10976010c18084fd0a2e0044102801e8087180c5b68037091101061278038807f027c4814033806605aa01ec03303cd00e60198f2e806f13f42e385e70eb60ed41f085170bfa08bc70783bb10e100d62e2848880671d7c25a8758805b11cc1cb4009977e2f04306400780120014003810105463abc75a40098012208440b8541013100860d18e7a803f2cd4025401d804617d200bc50918d500564388018802338ec28c400b8022187400584ee8023155430e85950b3e10943ad82d8801718742aa801f0b2a318c00584230389002e30e85550b3e002c11e82df143209b43e582e3000a0cfa005c00b1aa211d423e8d091539002e00581c100322782005c61d1d2a155430e80210146203c06b8d0916e20734212841f030a12840058750800f250c01f400381560a9c7624001802a0f5400b8d1d003a32e401780071af230fc6d3807b000600041f08da91b5a36940628c95005210043ad83810c621904325850b0d3219c46c58bc9098203ac2468d9f1b5e09b432d84230df636ac6d184c30021005600e8cb9002a369408380351b5600cc00b8d1d003a32e4017800300c600b201ac469006736a461f8da7002a369400e8cb900060f6464a80290c82190c2708699008a2f2425e8daa802b0e1400a845f079610846d58da91762007465c80071af230fc6d38003185a30bc019815301da04dc0278d59094a125c6d683dd0fdd00ce2108dab003a32e46d480c51b5e103400b8d1d005e30fc6d3807b000634ec0d580331b3e0a4c7b34033884236ac69d81ab003a32e40628daf016601540038d79187e369c03d80171a3a000c01986411dda3acc14f80b11b460c5c1ab4033803a32e406280171a3a00bc001805c802b36a46d6801d19720f74533801508de34ea00ac003003a32e46d683dd002e347401780c500be19047598eed0eb6001c6bc8e29035636ac2108014803b001c6bc8c3f002e347400183e502ba166c0208cf3080e001401a87c302061fd2003cda9000e369400e8037187e369c1c2803c803b00cc6798037003a015c02a8d3b009232e200ec01d1b5213940648c3f1b4e10540d0807b002e3474001803902fe1b3a01cc0071b4a00dc01c8d3b008636bc14980471b3d01260aa804080870e142378bb0807300746d484e50192068400b8d1d0006010c6cf80471b5e00e473f868517b900e600b8d1d000e369401b8038808f00cc67980071b4a013414c80468087005c68e80071b4a00dc00e8da909ca032461f8da7082a068403d80671b5e018421e86db1cfe00e664f845f05fd001e0198cf3003a36a42728c3f1b4e10540d08003080200a465c8007019210e436e866b008606da01bc01d1b52139461f8da7000600dc6d2802907ca32e201bc3d5006633cc00e8da909ca03240d0800300020f9c01c8685006e06da00ec01d1b55011e1378d9a8067005c0198d1c808b309c0728bc8803b11a400e846908421372019c17d006900566d48cb9018a015400080151b4606a41238033188601e46cd403782ea0a5201acda9017e005c68e8035000600dc65c8c3f1b4e1cbc39c4037808a36a400b8d1d0006000402383e70b3600dc6bc81551a7604240ce840509ce09ea022cda9002e347401a80031b4a074435b8cb90ca2199c022845b0209011600b8d1d01ba037c69d8b9d1ab100b600b8d1d0006117c23781271a75007600e8385005a011c1f183b0805b00741c284e11b52005c68e8003197200bc06283e1079610346d683dd107600b201ec40507620134679402d8eb6000421f8edf0b0a367c1418dae803b36942708da9003a13b40168cb907ca05742448b31011d00b60018029187e369a00ecda5002e347422d8da91af2032400b8d1d1b4a00f42708003003a36ac0d0802d19720f943228da7080209ec679804102aa34ec5e9804382ea0fb2016c0c909c2000c64a86470cd606dc0ba802a803b36942708da90006108400e8d3b005a32e40148da71d4611f423f880d049a008c6d6402d87ca05542144029992a3e3404e401d884236a46bc80c9002e34746d2803d0002015c0ce8bd302ea05f40bb8cf31ab2275c05a828b04f2369c00e83d907da32e200ec07b081e100470e40178052005c3558da4802f36a40148017005a32e400e8411081e36ac7518da680530e5c00b847f0051007600b839709c2000c00e8c951f1a1af2016c15b0051005e1cb84e1000600040ba802d19e6062c0c38d791ab2066c00b8da51b5203240db86851dda32540b38cb8802f000402180171971010e0168cf3031635e40c38d5903360e5c270800302ea36a406481b70d0a3bb47b78da907ba36b2016c39702ea13840248da500a632e40168d791b52010c1ea86aa808702e40018e710086191c6d5866b1b7d00b602980491b4a01440ba83970302) (ReplayFast.packedGroup 5 0x3639387211c1a398465d4001801e003400e87230df20004011802b005a143422b801b0a1e12d43908e0d0e5218e4384826113ea172c2d481db13de27c43ab8021137900b625a84f513dd00ae00684b50002006c1b0801d0e4238343948639004609844f789f10eae00cc4fa400d93c6006c0158001003a1c8470687290c721c8c384802304c20e5c39b89bf001a307450181f50eba281c0108a00801b00743918001000a1ca431c8023127a24fc006893a8003000400184a90956278a000c01b00560cf42ab8001072d00a624e80028043172c6908c0719ea1bbc6bb82c1035a10443ed401b9c9e003c01180210b4a006a010c723003a003a00dc0051202003c01184b5007d005e6568497199d003638486f909ea01ac5bb40018002022a004c00108a1001e002825e8007279c25a89f8800300042e38c65000635b463583d70daa317a001c3e50003000c000894680070004123800318d6024c2e28048800731ac0008c4f0006162c632400380060a4c2978c6e80072dfc00183d50452172400080c30b8e319412480070d4619dc353864b058e3b847438261005e00ea003c3d50a42024c2a440038b8e35b400383dd000500066328001005a00242118ef918d6012c6b640098012000401685c70c021714303801b002d00262d685ab0a66000400485c70b8a08ec5c78093075e045c5c240098b8e00041d7802d0c8a016c6b685c5001204ec24184e1001a0f740038c7e801b3224648802919010026000802d0069001e1ed83d71711000e1d78c7e80031d6c2e2804518d6001c016800d0042002406a823b0002010c04c80470005008602285c50126055a006c0070b8a01146048c6b07aa00b40068b7f001203040ab80650046191c09b802b0cd62f640ba80711e19003602783bf1dcd002660486090c02181c5bf804102863a84004400781ae31ac0498003077e035c02285c518d6024c001840d07aa02640238001046e08ec60d8b7f000e0b8c0e98c6509c23aec0628f8d0099001e01685c70c1218042e286070b92001c7568009001a05bc0a58119174a2fc45ec81751d0e190404384a90041011e291842318dd000e2d685ab0ae60b6405a8fdb0006011a026c43f0872160c25a8eac808b11fc1cb4041808a2f62016c041005a0f24044404b87ae317a020c02d00820b943ad82d30099010601683c1009600b4173804f05d20354020404f8b5a16ac027404b80960144166835c80a3012c62d85c7139209dc1cb84731ada0ebc1cf8c5e809700b42d685ab009602bc027c0b30005012e01685af0c12172402580d7045e353c0e68b01009b0f2405a404b872e180423484ee8093))) (q (q (ReplayFast.packedGroup 4 0x4666e83871965003e24480f90bed00361ec8d6c80170f746b6400987ae35b2003c3db1ad900162468e56800300044f94003940a000600080e1072e001c04987270e461ab40018001000a002400c81f3096a00e2004c0070126000c000800b062e002425b84b513de2e4c31083610e4e1c8470687290c72172c0638d130dde33d40068291082206b41a880cb038e1ae43a0803c80130c5c00380030002002c25a8009119a2e4c04987270e5218e409082bd1a2e031c2ae88f11451002604987270e42383439486390b96232c3aa89cb139a031c68986ef19ea0ae415f801e800f1d9c001ca07000626fc000800b000e00243b0805880130014000801903e60642003c001001600c42bc80931bd1000e000800b01261c9c39187290e421c2431c8e0d001216f427e80310c7e003c0038b19163e03ec001400986c2004c000801b002223c41e38e23079200242be80af0029006e0188a03001f34ac1a583490c7e024c39387290c721a1c391870906c2004c18b85cb1a2e1d3c2c6874711ce23a401b84f70ba605442a740078e12123c5018d1711ce2dbc4744001800227f400087d2800b042c00281f9072e001400780e1003622ec0038f0f127615840638d2b056a0af41a08183137d006e00286e2801f0014000825e800f00041cb800b000d) (ReplayFast.packedGroup 2 0x3602009c6450e1e00a2000c7b5000100462408000801b1864000400b8bee0002004c47d0001001e23a80008007003400880090016001c0018cb0801737dc24b8d6a8013002c004801680230044005800919a1004666d80071bf500360088a97001a35d470184971c01000e669849719b5000600184b50001)) (q (ReplayFast.packedGroup 1 0x1c0018009001a009a001c01109d600040038009001a002c2da8645079e004c0128005000500460048011000e0004047400f800e0044004800d001e) (ReplayFast.packedGroup 0 0x1cb800f0002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25738 : (runProg 6 (evenMask 217) (s25738,get4 s25738 0) p25738).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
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
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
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
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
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
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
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
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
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
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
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
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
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
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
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
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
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
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2958 := (m.upC 56 1 [60, 48] (by decide))
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4065 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4213 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4377 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4381 := (m.poolC true [28, 41] [2] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4409 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4529 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4565 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4697 := (m.poolC true [50, 55] [2] 0 0 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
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
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  intro h28 h29 h30 h46 h64 h79 h84 h92 h93 h99 h102 h104 h106 h108 h116 h117 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := negOk (f:=f) (i:=29) (fun eq => h29 ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u35 := (R u99 Z1765 99)
  have u44 := (R u108 Z2242 108)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u67 := (R u99 (R u71 (R u65 Z127 65) 71) 99)
  have good : Claims4 f s25738 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4857 u102 102),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u84 Z891 84),(R (R (R (R Z5547 u29 29) u93 93) u106 106) u117 117),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1925,Z6292,Z1925,Z1925⟩,⟨(R u126 Z3200 126),(R (R Z7835 u104 104) u116 116),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z5005 u102 102),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1124,(R Z5670 u106 106),Z1124,Z1124⟩,⟨(R u108 Z2287 108),(R Z6622 u116 116),(R u108 Z2287 108),(R u108 Z2287 108)⟩,Z3469⟩,⟨⟨Z456,(R (R (R Z5329 u29 29) u93 93) u102 102),Z456,Z456⟩,⟨Z1288,(R (R Z5767 u106 106) u127 127),Z1288,Z1288⟩,⟨(R u121 Z2542 121),(R (R (R Z6996 u28 28) u92 92) u104 104),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3789⟩,⟨⟨Z679,(R (R Z5454 u102 102) u106 106),Z679,Z679⟩,⟨(R u1 Z1666 1),(R (R Z5992 u28 28) u92 92),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R Z2877 u117 117) u127 127),Z7438,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩,(R Z4531 u102 102)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4895,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z940 u20 20),(R (R (R Z5573 u29 29) u93 93) u117 117),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u99 (R u71 Z2021 71) 99),Z6380,(R u99 (R u71 Z2021 71) 99),(R u99 (R u71 Z2021 71) 99)⟩,(R u126 Z3306 126)⟩,⟨⟨(R u7 Z304 7),Z5026,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u71 Z1158 71),Z5705,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2345 u110 110),(R (R Z6738 u28 28) u92 92),(R Z2345 u110 110),(R Z2345 u110 110)⟩,Z3528⟩,⟨⟨Z493,Z5361,Z493,Z493⟩,⟨Z1378,(R (R (R Z5785 u106 106) u117 117) u127 127),Z1378,Z1378⟩,⟨Z2613,Z7112,Z2613,Z2613⟩,Z3858⟩,⟨⟨(R u7 Z714 7),(R (R Z5472 u106 106) u127 127),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1729,Z6056,Z1729,Z1729⟩,⟨(R u57 Z2939 57),Z7582,(R u57 Z2939 57),(R u57 Z2939 57)⟩,Z4684⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4952 u29 29) u93 93),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R (R u84 Z1018 84) u92 92) u116 116),(R (R Z5598 u102 102) u106 106),(R (R (R u84 Z1018 84) u92 92) u116 116),(R (R (R u84 Z1018 84) u92 92) u116 116)⟩,⟨Z2083,Z6460,Z2083,Z2083⟩,Z3351⟩,⟨⟨(R u7 Z339 7),Z5209,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1202,(R Z5726 u102 102),Z1202,Z1202⟩,⟨Z2404,(R (R Z6840 u28 28) u92 92),Z2404,Z2404⟩,Z3616⟩,⟨⟨Z551,Z5387,Z551,Z551⟩,⟨Z1553,Z5838,Z1553,Z1553⟩,⟨Z2677,Z7242,Z2677,Z2677⟩,(R (R Z4065 u29 29) u93 93)⟩,⟨⟨Z797,(R (R Z5512 u29 29) u93 93),Z797,Z797⟩,⟨(R u99 Z1799 99),(R (R Z6132 u28 28) u92 92),(R u99 Z1799 99),(R u99 Z1799 99)⟩,⟨(R u121 Z2963 121),(R Z7665 u116 116),(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R Z4774 u106 106)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z4976 u29 29) u93 93),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1076,(R Z5646 u127 127),Z1076,Z1076⟩,⟨(R (R Z2210 u35 35) u44 44),(R (R Z6546 u28 28) u92 92),(R (R Z2210 u35 35) u44 44),(R (R Z2210 u35 35) u44 44)⟩,Z3388⟩,⟨⟨(R u1 Z396 1),(R Z5261 u102 102),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u84 Z1225 84),(R (R Z5743 u102 102) u117 117),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2454,Z6892,Z2454,Z2454⟩,Z3703⟩,⟨⟨Z599,(R (R Z5422 u29 29) u93 93),Z599,Z599⟩,⟨Z1606,(R (R Z5865 u117 117) u127 127),Z1606,Z1606⟩,⟨Z2827,(R (R Z7353 u28 28) u92 92),Z2827,Z2827⟩,(R (R (R Z4384 u29 29) u93 93) u106 106)⟩,⟨⟨(R u65 Z843 65),(R (R (R Z5531 u29 29) u93 93) u127 127),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u108 (R u99 Z1846 99) 108),(R Z6216 u104 104),(R u108 (R u99 Z1846 99) 108),(R u108 (R u99 Z1846 99) 108)⟩,⟨(R u121 Z3047 121),(R (R Z7758 u28 28) u92 92),(R u121 Z3047 121),(R u121 Z3047 121)⟩,(R (R Z4824 u29 29) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R Z4863 u106 106),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u84 Z901 84),(R (R Z5551 u29 29) u93 93),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1937,(R (R Z6310 u28 28) u92 92),Z1937,Z1937⟩,(R u126 Z3206 126)⟩,⟨⟨Z267,(R Z5009 u102 102),Z267,Z267⟩,⟨Z1128,Z5684,Z1128,Z1128⟩,⟨(R u108 (R Z2292 u106 106) 108),(R Z6666 u116 116),(R u108 (R Z2292 u106 106) 108),(R u108 (R Z2292 u106 106) 108)⟩,Z3475⟩,⟨⟨Z469,(R (R Z5337 u29 29) u93 93),Z469,Z469⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z5772 u106 106),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2560,Z7010,Z2560,Z2560⟩,Z3803⟩,⟨⟨Z684,(R Z5458 u102 102),Z684,Z684⟩,⟨(R u65 Z1694 65),(R Z6010 u104 104),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2888,Z7476,Z2888,Z2888⟩,(R Z4567 u106 106)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),Z4922,(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨(R u84 Z947 84),(R (R (R Z5577 u29 29) u93 93) u117 117),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z2033,Z6404,Z2033,Z2033⟩,Z3320⟩,⟨⟨(R u71 Z318 71),(R Z5035 u127 127),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1167 71),(R (R Z5710 u102 102) u106 106),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u62 (R u46 Z2354 46) 62),Z6758,(R u62 (R u46 Z2354 46) 62),(R u62 (R u46 Z2354 46) 62)⟩,Z3548⟩,⟨⟨Z519,(R Z5366 u102 102),Z519,Z519⟩,⟨(R Z1389 u92 92),(R Z5815 u127 127),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R u99 Z2651 99),Z7139,(R u99 Z2651 99),(R u99 Z2651 99)⟩,Z3862⟩,⟨⟨(R u7 Z722 7),Z5488,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1738,Z6068,Z1738,Z1738⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R Z7592 u28 28) u92 92) u104 104),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,(R Z4711 u117 117)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4959,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R (R u84 Z1022 84) u92 92) u116 116),(R Z5610 u106 106),(R (R (R u84 Z1022 84) u92 92) u116 116),(R (R (R u84 Z1022 84) u92 92) u116 116)⟩,⟨(R u57 Z2099 57),Z6484,(R u57 Z2099 57),(R u57 Z2099 57)⟩,Z3357⟩,⟨⟨(R u7 Z343 7),(R Z5221 u127 127),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1206,(R Z5730 u102 102),Z1206,Z1206⟩,⟨Z2418,(R (R Z6847 u28 28) u92 92),Z2418,Z2418⟩,Z3635⟩,⟨⟨(R (R Z572 u28 28) u44 44),Z5405,(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨Z1562,(R Z5843 u117 117),Z1562,Z1562⟩,⟨(R Z2691 u20 20),(R (R Z7256 u28 28) u92 92),(R Z2691 u20 20),(R Z2691 u20 20)⟩,(R Z4272 u102 102)⟩,⟨⟨Z803,(R (R Z5516 u29 29) u93 93),Z803,Z803⟩,⟨(R u99 Z1808 99),Z6160,(R u99 Z1808 99),(R u99 Z1808 99)⟩,⟨(R u126 (R u121 Z2998 121) 126),(R (R Z7733 u28 28) u92 92),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩,Z4796⟩⟩,⟨⟨⟨(R u84 Z183 84),Z4985,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1088,(R Z5655 u102 102),Z1088,Z1088⟩,⟨(R u108 (R u99 Z2220 99) 108),(R (R Z6560 u28 28) u92 92),(R u108 (R u99 Z2220 99) 108),(R u108 (R u99 Z2220 99) 108)⟩,Z3417⟩,⟨⟨(R u65 Z421 65),(R (R Z5273 u106 106) u117 117),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1232,(R (R Z5747 u102 102) u117 117),Z1232,Z1232⟩,⟨(R u108 Z2486 108),Z6923,(R u108 Z2486 108),(R u108 Z2486 108)⟩,Z3722⟩,⟨⟨(R Z625 u29 29),(R (R Z5426 u29 29) u93 93),(R Z625 u29 29),(R Z625 u29 29)⟩,⟨(R (R Z1631 u28 28) u64 64),(R Z5869 u117 117),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨Z2831,Z7371,Z2831,Z2831⟩,(R (R Z4399 u29 29) u93 93)⟩,⟨⟨(R u65 Z851 65),(R (R (R Z5535 u29 29) u93 93) u102 102),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1871,Z6240,Z1871,Z1871⟩,⟨(R u121 Z3060 121),(R (R (R Z7768 u28 28) u92 92) u116 116),(R u121 Z3060 121),(R u121 Z3060 121)⟩,Z4831⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4870,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u84 Z905 84),(R (R (R Z5562 u29 29) u93 93) u117 117),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u7 Z1986 7),(R Z6332 u104 104),(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R (R Z3232 u61 61) u64 64)⟩,⟨⟨Z271,(R Z5014 u106 106),Z271,Z271⟩,⟨(R u7 Z1137 7),Z5690,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u46 Z2299 46),(R (R Z6682 u104 104) u116 116),(R u46 Z2299 46),(R u46 Z2299 46)⟩,Z3501⟩,⟨⟨Z480,Z5344,Z480,Z480⟩,⟨(R Z1338 u92 92),(R Z5776 u106 106),(R Z1338 u92 92),(R Z1338 u92 92)⟩,⟨(R (R Z2585 u54 54) u58 58),(R (R Z7058 u28 28) u92 92),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3823⟩,⟨⟨(R Z700 u110 110),(R (R Z5463 u102 102) u127 127),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R u99 (R u65 Z1701 65) 99),(R Z6024 u116 116),(R u99 (R u65 Z1701 65) 99),(R u99 (R u65 Z1701 65) 99)⟩,⟨(R (R Z2904 u54 54) u64 64),(R (R Z7522 u28 28) u92 92),(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩,(R Z4633 u117 117)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4939,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z958,(R (R (R (R Z5583 u29 29) u93 93) u117 117) u127 127),Z958,Z958⟩,⟨Z2042,Z6416,Z2042,Z2042⟩,Z3325⟩,⟨⟨(R u71 Z326 71),(R Z5043 u117 117),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u71 Z1174 71),(R (R Z5714 u102 102) u106 106),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u62 (R u46 Z2362 46) 62),(R Z6774 u104 104),(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,Z3572⟩,⟨⟨(R (R Z540 u67 67) u79 79),(R Z5370 u102 102),(R (R Z540 u67 67) u79 79),(R (R Z540 u67 67) u79 79)⟩,⟨Z1393,(R Z5822 u127 127),Z1393,Z1393⟩,⟨(R u99 Z2659 99),Z7182,(R u99 Z2659 99),(R u99 Z2659 99)⟩,Z3868⟩,⟨⟨Z770,(R Z5499 u117 117),Z770,Z770⟩,⟨(R (R Z1760 u102 102) u106 106),Z6100,(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨(R u121 Z2954 121),Z7599,(R u121 Z2954 121),(R u121 Z2954 121)⟩,Z4742⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4966 u29 29) u93 93),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1046,(R (R Z5616 u106 106) u127 127),Z1046,Z1046⟩,⟨(R u121 Z2125 121),(R (R Z6496 u28 28) u92 92),(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3375⟩,⟨⟨(R u71 Z363 71),(R (R Z5227 u29 29) u93 93),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u84 Z1213 84),(R (R Z5734 u102 102) u117 117),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2429,Z6860,Z2429,Z2429⟩,Z3663⟩,⟨⟨Z577,Z5410,Z577,Z577⟩,⟨(R Z1574 u29 29),(R (R Z5849 u117 117) u127 127),(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨(R (R Z2743 u54 54) u61 61),(R (R Z7297 u28 28) u92 92),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,(R (R Z4316 u29 29) u93 93)⟩,⟨⟨(R Z807 u79 79),(R (R (R Z5520 u29 29) u93 93) u127 127),(R Z807 u79 79),(R Z807 u79 79)⟩,⟨(R u99 (R Z1816 u67 67) 99),Z6180,(R u99 (R Z1816 u67 67) 99),(R u99 (R Z1816 u67 67) 99)⟩,⟨(R u57 Z3022 57),(R (R (R Z7739 u28 28) u92 92) u116 116),(R u57 Z3022 57),(R u57 Z3022 57)⟩,(R (R Z4813 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u84 Z187 84),Z4994,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1106,(R (R Z5659 u102 102) u117 117),Z1106,Z1106⟩,⟨(R u99 Z2233 99),(R (R Z6568 u28 28) u92 92),(R u99 Z2233 99),(R u99 Z2233 99)⟩,Z3428⟩,⟨⟨(R u65 Z428 65),Z5304,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u57 Z1250 57),(R Z5756 u106 106),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2507,(R Z6957 u116 116),Z2507,Z2507⟩,Z3756⟩,⟨⟨(R Z650 u93 93),(R (R (R Z5430 u29 29) u93 93) u127 127),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨Z1652,Z5960,Z1652,Z1652⟩,⟨Z2848,Z7385,Z2848,Z2848⟩,(R Z4429 u106 106)⟩,⟨⟨Z859,(R (R (R Z5539 u29 29) u93 93) u102 102),Z859,Z859⟩,⟨Z1893,(R (R Z6254 u28 28) u92 92),Z1893,Z1893⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z7782 u104 104),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩,Z4846⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4890 u117 117),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z910,(R (R (R Z5568 u29 29) u93 93) u117 117),Z910,Z910⟩,⟨(R u7 Z1997 7),Z6356,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u126 Z3302 126)⟩,⟨⟨(R Z295 u102 102),(R Z5018 u106 106),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u7 Z1145 7),(R Z5697 u127 127),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2332,Z6708,Z2332,Z2332⟩,Z3519⟩,⟨⟨(R Z489 u106 106),(R Z5352 u102 102),(R Z489 u106 106),(R Z489 u106 106)⟩,⟨Z1358,(R Z5780 u106 106),Z1358,Z1358⟩,⟨(R Z2608 u116 116),Z7073,(R Z2608 u116 116),(R Z2608 u116 116)⟩,Z3830⟩,⟨⟨(R Z704 u110 110),(R Z5467 u106 106),(R Z704 u110 110),(R Z704 u110 110)⟩,⟨Z1720,Z6040,Z1720,Z1720⟩,⟨(R (R Z2927 u104 104) u116 116),Z7540,(R (R Z2927 u104 104) u116 116),(R (R Z2927 u104 104) u116 116)⟩,Z4656⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4946,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z999 84),(R Z5588 u106 106),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z2052,(R Z6444 u116 116),Z2052,Z2052⟩,Z3335⟩,⟨⟨(R u7 Z335 7),(R (R Z5053 u117 117) u127 127),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1186,(R Z5720 u102 102),Z1186,Z1186⟩,⟨(R u62 (R u46 Z2368 46) 62),(R (R Z6808 u28 28) u92 92),(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩,Z3610⟩,⟨⟨(R (R Z545 u67 67) u79 79),(R Z5377 u106 106),(R (R Z545 u67 67) u79 79),(R (R Z545 u67 67) u79 79)⟩,⟨(R u126 Z1544 126),(R Z5831 u127 127),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2669,Z7209,Z2669,Z2669⟩,Z3885⟩,⟨⟨Z782,(R Z5507 u127 127),Z782,Z782⟩,⟨(R u99 Z1793 99),Z6120,(R u99 Z1793 99),(R u99 Z1793 99)⟩,⟨(R u121 Z2958 121),(R (R Z7646 u28 28) u92 92),(R u121 Z2958 121),(R u121 Z2958 121)⟩,Z4748⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4971 u29 29) u93 93),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1072 u117 117),Z5632,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u46 Z2143 46),Z6532,(R u46 Z2143 46),(R u46 Z2143 46)⟩,Z3382⟩,⟨⟨(R Z386 u104 104),(R Z5237 u106 106),(R Z386 u104 104),(R Z386 u104 104)⟩,⟨(R u84 Z1220 84),(R (R Z5739 u102 102) u117 117),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R (R Z2450 u79 79) u127 127),Z6873,(R (R Z2450 u79 79) u127 127),(R (R Z2450 u79 79) u127 127)⟩,Z3690⟩,⟨⟨(R u108 Z585 108),(R (R Z5418 u29 29) u93 93),(R u108 Z585 108),(R u108 Z585 108)⟩,⟨(R (R (R Z1602 u79 79) u93 93) u127 127),(R Z5856 u127 127),(R (R (R Z1602 u79 79) u93 93) u127 127),(R (R (R Z1602 u79 79) u93 93) u127 127)⟩,⟨(R u126 Z2816 126),(R (R Z7322 u28 28) u92 92),(R u126 Z2816 126),(R u126 Z2816 126)⟩,(R (R (R Z4379 u29 29) u93 93) u102 102)⟩,⟨⟨(R u1 Z817 1),(R (R Z5526 u29 29) u93 93),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1831,(R (R Z6194 u28 28) u92 92),Z1831,Z1831⟩,⟨(R u57 Z3032 57),(R (R (R Z7746 u28 28) u92 92) u116 116),(R u57 Z3032 57),(R u57 Z3032 57)⟩,(R (R Z4818 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5001 u127 127),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1118,(R Z5665 u106 106),Z1118,Z1118⟩,⟨(R u108 Z2276 108),(R Z6596 u116 116),(R u108 Z2276 108),(R u108 Z2276 108)⟩,Z3445⟩,⟨⟨Z443,(R Z5316 u102 102),Z443,Z443⟩,⟨(R u121 Z1271 121),(R Z5762 u106 106),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u57 Z2521 57),(R Z6990 u116 116),(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3776⟩,⟨⟨Z654,Z5437,Z654,Z654⟩,⟨Z1656,Z5980,Z1656,Z1656⟩,⟨(R (R Z2872 u117 117) u127 127),(R (R Z7413 u28 28) u92 92),(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩,(R (R Z4516 u102 102) u106 106)⟩,⟨⟨Z884,(R (R (R Z5543 u29 29) u93 93) u106 106),Z884,Z884⟩,⟨(R (R Z1920 u102 102) u117 117),Z6272,(R (R Z1920 u102 102) u117 117),(R (R Z1920 u102 102) u117 117)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z7806 u116 116),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩,(R Z4852 u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4858 u102 102) u127 127),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u84 Z892 84),(R (R (R Z5548 u29 29) u93 93) u106 106),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u46 Z1926 46),Z6300,(R u46 Z1926 46),(R u46 Z1926 46)⟩,⟨(R u126 Z3201 126),(R (R Z7846 u104 104) u116 116),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z5006 u102 102),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1125,(R (R Z5671 u106 106) u127 127),Z1125,Z1125⟩,⟨(R u108 (R Z2289 u106 106) 108),Z6628,(R u108 (R Z2289 u106 106) 108),(R u108 (R Z2289 u106 106) 108)⟩,Z3470⟩,⟨⟨Z459,(R (R (R Z5330 u29 29) u93 93) u106 106),Z459,Z459⟩,⟨Z1296,(R Z5768 u106 106),Z1296,Z1296⟩,⟨(R u121 Z2547 121),(R (R (R Z6999 u28 28) u92 92) u116 116),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3795⟩,⟨⟨Z680,(R Z5455 u102 102),Z680,Z680⟩,⟨(R u1 Z1668 1),Z5996,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2878,(R (R Z7447 u28 28) u92 92),Z2878,Z2878⟩,(R Z4535 u102 102)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4897 u127 127),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z942 u20 20),(R (R Z5574 u29 29) u93 93),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u99 (R u71 Z2022 71) 99),(R Z6384 u104 104),(R u99 (R u71 Z2022 71) 99),(R u99 (R u71 Z2022 71) 99)⟩,(R Z3315 u127 127)⟩,⟨⟨(R u7 Z305 7),(R Z5028 u127 127),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u71 Z1161 71),(R Z5706 u127 127),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2346 u110 110),Z6742,(R Z2346 u110 110),(R Z2346 u110 110)⟩,Z3545⟩,⟨⟨Z503,(R Z5362 u127 127),Z503,Z503⟩,⟨Z1379,(R Z5786 u106 106),Z1379,Z1379⟩,⟨Z2620,(R (R Z7128 u28 28) u92 92),Z2620,Z2620⟩,Z3859⟩,⟨⟨(R u7 Z716 7),(R Z5480 u127 127),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1732,Z6060,Z1732,Z1732⟩,⟨(R u57 Z2941 57),(R (R Z7588 u28 28) u92 92),(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R Z4696 u117 117)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4953,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R u84 Z1019 84) u116 116),(R Z5599 u102 102),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R u57 Z2086 57),Z6464,(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3352⟩,⟨⟨(R u7 Z340 7),(R Z5211 u102 102),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1203 u20 20),(R Z5727 u102 102),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2405,(R (R Z6842 u28 28) u92 92),Z2405,Z2405⟩,Z3619⟩,⟨⟨Z557,(R Z5393 u117 117),Z557,Z557⟩,⟨Z1558,Z5840,Z1558,Z1558⟩,⟨Z2678,(R (R Z7248 u28 28) u92 92),Z2678,Z2678⟩,(R (R Z4068 u29 29) u93 93)⟩,⟨⟨Z798,(R (R Z5513 u29 29) u93 93),Z798,Z798⟩,⟨(R u99 Z1802 99),Z6136,(R u99 Z1802 99),(R u99 Z1802 99)⟩,⟨(R u121 Z2964 121),(R (R Z7691 u28 28) u92 92),(R u121 Z2964 121),(R u121 Z2964 121)⟩,(R Z4788 u102 102)⟩⟩,⟨⟨⟨(R Z165 u20 20),Z4979,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1077,(R (R Z5649 u117 117) u127 127),Z1077,Z1077⟩,⟨(R Z2212 u44 44),(R (R Z6548 u28 28) u92 92),(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3390⟩,⟨⟨(R u1 Z398 1),(R (R Z5267 u102 102) u127 127),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u84 Z1226 84),(R Z5744 u102 102),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R u46 Z2458 46),Z6895,(R u46 Z2458 46),(R u46 Z2458 46)⟩,Z3708⟩,⟨⟨(R Z620 u29 29),(R (R Z5423 u29 29) u93 93),(R Z620 u29 29),(R Z620 u29 29)⟩,⟨Z1614,Z5866,Z1614,Z1614⟩,⟨Z2828,(R (R Z7356 u28 28) u92 92),Z2828,Z2828⟩,(R (R Z4392 u29 29) u93 93)⟩,⟨⟨(R u65 Z845 65),(R (R (R (R Z5532 u29 29) u93 93) u102 102) u106 106),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u99 Z1848 99),Z6224,(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨(R u121 Z3048 121),(R (R (R (R Z7761 u28 28) u92 92) u104 104) u116 116),(R u121 Z3048 121),(R u121 Z3048 121)⟩,(R (R (R Z4825 u29 29) u93 93) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R Z4865 u106 106),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u84 Z902 84),(R (R Z5553 u29 29) u93 93),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u46 Z1939 46),(R (R Z6312 u28 28) u92 92),(R u46 Z1939 46),(R u46 Z1939 46)⟩,(R u126 Z3208 126)⟩,⟨⟨Z268,(R Z5010 u102 102),Z268,Z268⟩,⟨Z1129,Z5685,Z1129,Z1129⟩,⟨(R u108 (R Z2294 u106 106) 108),(R Z6668 u116 116),(R u108 (R Z2294 u106 106) 108),(R u108 (R Z2294 u106 106) 108)⟩,Z3491⟩,⟨⟨Z472,(R (R (R Z5339 u29 29) u93 93) u127 127),Z472,Z472⟩,⟨Z1322,(R (R Z5773 u106 106) u127 127),Z1322,Z1322⟩,⟨Z2576,(R Z7022 u104 104),Z2576,Z2576⟩,Z3805⟩,⟨⟨Z689,(R Z5459 u102 102),Z689,Z689⟩,⟨(R u65 Z1695 65),(R Z6012 u104 104),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2897,(R (R Z7491 u28 28) u92 92),Z2897,Z2897⟩,(R Z4568 u106 106)⟩⟩,⟨⟨⟨Z35,(R Z4926 u102 102),Z35,Z35⟩,⟨(R u84 Z948 84),(R (R Z5578 u29 29) u93 93),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z2036,Z6408,Z2036,Z2036⟩,Z3321⟩,⟨⟨(R u71 Z321 71),Z5036,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1169 71),(R (R Z5711 u102 102) u106 106),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u62 (R u46 Z2356 46) 62),Z6770,(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,Z3550⟩,⟨⟨Z522,(R Z5367 u102 102),Z522,Z522⟩,⟨(R Z1390 u92 92),(R Z5819 u117 117),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u99 Z2655 99),Z7162,(R u99 Z2655 99),(R u99 Z2655 99)⟩,Z3863⟩,⟨⟨(R u7 Z723 7),Z5494,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1741,(R Z6084 u104 104),Z1741,Z1741⟩,⟨(R u121 Z2949 121),(R (R Z7594 u28 28) u92 92),(R u121 Z2949 121),(R u121 Z2949 121)⟩,Z4734⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4960,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1023,(R Z5611 u106 106),Z1023,Z1023⟩,⟨Z2105,(R Z6488 u116 116),Z2105,Z2105⟩,Z3359⟩,⟨⟨(R u7 Z344 7),(R (R Z5222 u29 29) u93 93),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1207 u20 20),(R (R Z5731 u102 102) u127 127),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2423,Z6850,Z2423,Z2423⟩,Z3641⟩,⟨⟨Z573,Z5406,Z573,Z573⟩,⟨Z1563,Z5844,Z1563,Z1563⟩,⟨Z2735,Z7259,Z2735,Z2735⟩,Z4289⟩,⟨⟨Z804,(R (R (R Z5517 u29 29) u93 93) u117 117),Z804,Z804⟩,⟨(R u99 (R Z1813 u67 67) 99),Z6168,(R u99 (R Z1813 u67 67) 99),(R u99 (R Z1813 u67 67) 99)⟩,⟨(R u57 Z3019 57),(R (R Z7735 u28 28) u92 92),(R u57 Z3019 57),(R u57 Z3019 57)⟩,(R Z4798 u127 127)⟩⟩,⟨⟨⟨(R u84 Z184 84),(R Z4990 u127 127),(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z5656 u102 102),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u108 Z2221 108),(R (R (R Z6562 u28 28) u92 92) u116 116),(R u108 Z2221 108),(R u108 Z2221 108)⟩,Z3422⟩,⟨⟨(R u65 Z422 65),(R (R Z5276 u106 106) u127 127),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1235,(R Z5750 u102 102),Z1235,Z1235⟩,⟨(R u108 Z2487 108),Z6926,(R u108 Z2487 108),(R u108 Z2487 108)⟩,Z3750⟩,⟨⟨Z632,(R (R (R Z5427 u29 29) u93 93) u117 117),Z632,Z632⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z5871 u117 117) u127 127),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2836,(R Z7372 u104 104),Z2836,Z2836⟩,(R (R (R Z4408 u29 29) u93 93) u117 117)⟩,⟨⟨(R u65 Z853 65),(R (R (R Z5536 u29 29) u93 93) u102 102),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1879,Z6244,Z1879,Z1879⟩,⟨(R Z3069 u127 127),Z7770,(R Z3069 u127 127),(R Z3069 u127 127)⟩,Z4832⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4873,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 Z906 84),(R (R Z5563 u29 29) u93 93),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u7 Z1987 7),Z6340,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R (R Z3233 u61 61) u64 64)⟩,⟨⟨Z287,(R Z5015 u106 106),Z287,Z287⟩,⟨(R u7 Z1139 7),Z5693,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u46 Z2300 46),(R (R Z6684 u104 104) u116 116),(R u46 Z2300 46),(R u46 Z2300 46)⟩,Z3503⟩,⟨⟨Z483,Z5345,Z483,Z483⟩,⟨Z1339,(R Z5777 u106 106),Z1339,Z1339⟩,⟨(R (R Z2586 u54 54) u58 58),Z7059,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,Z3824⟩,⟨⟨(R Z701 u110 110),(R Z5464 u106 106),(R Z701 u110 110),(R Z701 u110 110)⟩,⟨(R u65 Z1703 65),Z6028,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2913,(R (R Z7525 u28 28) u92 92),Z2913,Z2913⟩,(R Z4636 u117 117)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4941 u102 102),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z961,(R (R (R Z5585 u29 29) u93 93) u127 127),Z961,Z961⟩,⟨Z2044,Z6428,Z2044,Z2044⟩,Z3326⟩,⟨⟨(R u71 Z332 71),Z5044,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u71 Z1175 71),(R (R Z5715 u102 102) u106 106),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u62 (R u46 Z2364 46) 62),(R Z6777 u116 116),(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,Z3579⟩,⟨⟨(R (R Z541 u67 67) u79 79),(R (R Z5372 u102 102) u127 127),(R (R Z541 u67 67) u79 79),(R (R Z541 u67 67) u79 79)⟩,⟨(R u126 Z1539 126),(R Z5824 u117 117),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R Z2661 u116 116),Z7185,(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z3875⟩,⟨⟨Z775,(R Z5502 u127 127),Z775,Z775⟩,⟨(R Z1762 u106 106),Z6104,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u121 Z2955 121),Z7620,(R u121 Z2955 121),(R u121 Z2955 121)⟩,Z4745⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4967 u29 29) u93 93),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1047 u29 29),Z5619,(R Z1047 u29 29),(R Z1047 u29 29)⟩,⟨(R u121 Z2126 121),Z6500,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3376⟩,⟨⟨(R u71 Z365 71),(R (R Z5229 u29 29) u93 93),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u84 Z1215 84),(R Z5736 u102 102),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z2432,(R Z6869 u104 104),Z2432,Z2432⟩,Z3665⟩,⟨⟨(R u108 Z579 108),(R Z5411 u127 127),(R u108 Z579 108),(R u108 Z579 108)⟩,⟨(R Z1579 u29 29),(R Z5851 u127 127),(R Z1579 u29 29),(R Z1579 u29 29)⟩,⟨(R (R Z2744 u54 54) u61 61),Z7298,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,(R Z4328 u102 102)⟩,⟨⟨(R Z809 u79 79),(R (R (R Z5521 u29 29) u93 93) u102 102),(R Z809 u79 79),(R Z809 u79 79)⟩,⟨(R u99 (R Z1817 u67 67) 99),Z6184,(R u99 (R Z1817 u67 67) 99),(R u99 (R Z1817 u67 67) 99)⟩,⟨(R u57 Z3029 57),(R (R Z7740 u28 28) u92 92),(R u57 Z3029 57),(R u57 Z3029 57)⟩,(R (R Z4814 u29 29) u93 93)⟩⟩,⟨⟨⟨(R Z189 u67 67),Z4995,(R Z189 u67 67),(R Z189 u67 67)⟩,⟨Z1108,(R Z5660 u102 102),Z1108,Z1108⟩,⟨(R u108 Z2273 108),Z6580,(R u108 Z2273 108),(R u108 Z2273 108)⟩,Z3437⟩,⟨⟨(R u65 Z430 65),(R Z5307 u117 117),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u57 Z1251 57),(R Z5758 u106 106),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R u57 Z2509 57),(R (R Z6961 u28 28) u92 92),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3757⟩,⟨⟨(R (R Z651 u79 79) u93 93),(R Z5432 u102 102),(R (R Z651 u79 79) u93 93),(R (R Z651 u79 79) u93 93)⟩,⟨(R Z1653 u92 92),Z5964,(R Z1653 u92 92),(R Z1653 u92 92)⟩,⟨Z2850,(R Z7386 u116 116),Z2850,Z2850⟩,Z4443⟩,⟨⟨Z864,(R (R (R Z5540 u29 29) u93 93) u102 102),Z864,Z864⟩,⟨Z1895,(R (R Z6256 u28 28) u92 92),Z1895,Z1895⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R Z7785 u116 116),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩,(R Z4848 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4891,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z915,(R (R Z5569 u29 29) u93 93),Z915,Z915⟩,⟨(R u99 (R u71 Z2016 71) 99),(R (R Z6362 u28 28) u92 92),(R u99 (R u71 Z2016 71) 99),(R u99 (R u71 Z2016 71) 99)⟩,(R u126 Z3303 126)⟩,⟨⟨(R Z296 u102 102),(R Z5019 u106 106),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R u7 Z1146 7),Z5699,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2336,(R Z6712 u116 116),Z2336,Z2336⟩,Z3521⟩,⟨⟨(R Z490 u106 106),(R Z5353 u106 106),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R Z1363 u28 28),(R Z5781 u106 106),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R Z2610 u116 116),Z7076,(R Z2610 u116 116),(R Z2610 u116 116)⟩,Z3833⟩,⟨⟨(R u7 Z707 7),(R Z5468 u106 106),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1723,Z6044,Z1723,Z1723⟩,⟨(R Z2928 u104 104),(R (R Z7568 u28 28) u92 92),(R Z2928 u104 104),(R Z2928 u104 104)⟩,Z4664⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4947,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u84 Z1002 84),Z5589,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z2053,Z6448,Z2053,Z2053⟩,Z3337⟩,⟨⟨(R u7 Z336 7),(R Z5198 u106 106),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1191,(R (R Z5721 u102 102) u117 117),Z1191,Z1191⟩,⟨Z2401,Z6812,Z2401,Z2401⟩,Z3611⟩,⟨⟨Z546,(R (R Z5378 u106 106) u117 117),Z546,Z546⟩,⟨(R u126 Z1545 126),(R Z5832 u117 117),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨Z2671,(R (R Z7217 u28 28) u92 92),Z2671,Z2671⟩,Z3886⟩,⟨⟨Z783,(R (R Z5509 u29 29) u93 93),Z783,Z783⟩,⟨(R u99 Z1794 99),Z6124,(R u99 Z1794 99),(R u99 Z1794 99)⟩,⟨(R u121 Z2960 121),(R (R (R Z7650 u28 28) u92 92) u116 116),(R u121 Z2960 121),(R u121 Z2960 121)⟩,(R Z4750 u127 127)⟩⟩,⟨⟨⟨Z141,(R (R Z4973 u29 29) u93 93),Z141,Z141⟩,⟨(R (R Z1073 u93 93) u117 117),(R Z5639 u117 117),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R u46 Z2154 46),(R (R Z6534 u28 28) u92 92),(R u46 Z2154 46),(R u46 Z2154 46)⟩,Z3384⟩,⟨⟨Z387,(R Z5257 u127 127),Z387,Z387⟩,⟨(R u84 Z1221 84),(R Z5740 u102 102),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R (R Z2451 u79 79) u127 127),(R Z6875 u104 104),(R (R Z2451 u79 79) u127 127),(R (R Z2451 u79 79) u127 127)⟩,Z3691⟩,⟨⟨(R u108 Z587 108),(R (R Z5419 u29 29) u93 93),(R u108 Z587 108),(R u108 Z587 108)⟩,⟨(R (R (R Z1603 u79 79) u93 93) u127 127),(R Z5857 u117 117),(R (R (R Z1603 u79 79) u93 93) u127 127),(R (R (R Z1603 u79 79) u93 93) u127 127)⟩,⟨(R (R Z2821 u102 102) u117 117),Z7326,(R (R Z2821 u102 102) u117 117),(R (R Z2821 u102 102) u117 117)⟩,(R (R (R Z4380 u29 29) u93 93) u102 102)⟩,⟨⟨(R u1 Z819 1),(R (R Z5527 u29 29) u93 93),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1834,(R (R Z6196 u28 28) u92 92),Z1834,Z1834⟩,⟨(R u57 Z3033 57),(R (R (R Z7754 u28 28) u92 92) u104 104),(R u57 Z3033 57),(R u57 Z3033 57)⟩,(R (R Z4819 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z5002 u102 102) u106 106),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1119,(R Z5666 u106 106),Z1119,Z1119⟩,⟨(R u108 Z2277 108),Z6598,(R u108 Z2277 108),(R u108 Z2277 108)⟩,Z3446⟩,⟨⟨Z446,Z5321,Z446,Z446⟩,⟨(R u121 Z1276 121),(R Z5763 u106 106),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u57 Z2524 57),(R (R Z6992 u28 28) u92 92),(R u57 Z2524 57),(R u57 Z2524 57)⟩,Z3780⟩,⟨⟨Z657,(R Z5443 u102 102),Z657,Z657⟩,⟨(R Z1657 u92 92),Z5984,(R Z1657 u92 92),(R Z1657 u92 92)⟩,⟨(R (R Z2873 u117 117) u127 127),Z7417,(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩,(R Z4524 u102 102)⟩,⟨⟨(R Z885 u20 20),(R (R (R Z5544 u29 29) u93 93) u106 106),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R (R Z1921 u102 102) u117 117),(R Z6276 u104 104),(R (R Z1921 u102 102) u117 117),(R (R Z1921 u102 102) u117 117)⟩,⟨(R u126 Z3195 126),(R Z7809 u104 104),(R u126 Z3195 126),(R u126 Z3195 126)⟩,(R Z4853 u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4860 u106 106),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u84 Z894 84),(R (R (R Z5549 u29 29) u93 93) u106 106),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1928,Z6304,Z1928,Z1928⟩,(R u126 Z3203 126)⟩,⟨⟨Z247,(R Z5007 u102 102),Z247,Z247⟩,⟨Z1126,Z5677,Z1126,Z1126⟩,⟨(R u108 (R Z2290 u106 106) 108),(R Z6656 u104 104),(R u108 (R Z2290 u106 106) 108),(R u108 (R Z2290 u106 106) 108)⟩,Z3471⟩,⟨⟨Z462,(R (R Z5333 u29 29) u93 93),Z462,Z462⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z5769 u106 106),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u121 Z2548 121),(R (R Z7000 u28 28) u92 92),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3800⟩,⟨⟨Z681,(R Z5456 u102 102),Z681,Z681⟩,⟨(R u99 (R u65 Z1689 65) 99),Z5998,(R u99 (R u65 Z1689 65) 99),(R u99 (R u65 Z1689 65) 99)⟩,⟨Z2884,(R (R Z7452 u28 28) u92 92),Z2884,Z2884⟩,(R Z4560 u106 106)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4901,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z943,(R (R Z5575 u29 29) u93 93),Z943,Z943⟩,⟨(R u71 Z2023 71),Z6392,(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3318⟩,⟨⟨(R u7 Z314 7),Z5031,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u71 Z1163 71),(R Z5707 u127 127),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2347,(R (R Z6754 u28 28) u92 92),Z2347,Z2347⟩,Z3546⟩,⟨⟨Z514,(R (R Z5363 u102 102) u106 106),Z514,Z514⟩,⟨Z1384,(R (R Z5787 u106 106) u127 127),Z1384,Z1384⟩,⟨(R Z2634 u35 35),(R (R Z7131 u28 28) u92 92),(R Z2634 u35 35),(R Z2634 u35 35)⟩,Z3860⟩,⟨⟨(R u7 Z719 7),Z5483,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1734,(R (R Z6062 u28 28) u92 92),Z1734,Z1734⟩,⟨(R u57 Z2946 57),(R (R Z7589 u28 28) u92 92),(R u57 Z2946 57),(R u57 Z2946 57)⟩,Z4697⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4955 u102 102),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R (R u84 Z1020 84) u92 92) u116 116),(R Z5601 u102 102),(R (R (R u84 Z1020 84) u92 92) u116 116),(R (R (R u84 Z1020 84) u92 92) u116 116)⟩,⟨(R u57 Z2095 57),Z6472,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3353⟩,⟨⟨(R u7 Z341 7),(R Z5212 u106 106),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1204 u20 20),(R (R Z5728 u102 102) u117 117),(R Z1204 u20 20),(R Z1204 u20 20)⟩,⟨Z2407,(R (R (R Z6843 u28 28) u92 92) u104 104),Z2407,Z2407⟩,Z3620⟩,⟨⟨(R (R Z569 u28 28) u44 44),Z5397,(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨Z1559,Z5841,Z1559,Z1559⟩,⟨Z2680,(R (R Z7251 u28 28) u92 92),Z2680,Z2680⟩,(R (R Z4200 u29 29) u93 93)⟩,⟨⟨Z799,(R (R Z5514 u29 29) u93 93),Z799,Z799⟩,⟨(R u99 Z1803 99),Z6148,(R u99 Z1803 99),(R u99 Z1803 99)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R (R (R Z7695 u28 28) u92 92) u116 116),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,Z4793⟩⟩,⟨⟨⟨(R Z166 u20 20),(R Z4981 u106 106),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1079,(R (R Z5653 u102 102) u106 106),Z1079,Z1079⟩,⟨(R (R Z2213 u35 35) u44 44),(R (R (R Z6550 u28 28) u92 92) u104 104),(R (R Z2213 u35 35) u44 44),(R (R Z2213 u35 35) u44 44)⟩,Z3413⟩,⟨⟨(R u65 Z415 65),(R Z5270 u106 106),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u84 Z1227 84),(R Z5745 u102 102),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2463,Z6911,Z2463,Z2463⟩,Z3713⟩,⟨⟨Z621,(R (R Z5424 u29 29) u93 93),Z621,Z621⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5867 u127 127),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2829,Z7364,Z2829,Z2829⟩,(R (R Z4396 u29 29) u93 93)⟩,⟨⟨(R u65 Z847 65),(R (R (R Z5533 u29 29) u93 93) u102 102),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u108 (R u99 Z1853 99) 108),Z6232,(R u108 (R u99 Z1853 99) 108),(R u108 (R u99 Z1853 99) 108)⟩,⟨(R u121 Z3058 121),(R (R (R Z7762 u28 28) u92 92) u104 104),(R u121 Z3058 121),(R u121 Z3058 121)⟩,(R Z4828 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4866 u106 106),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u84 Z903 84),(R (R (R Z5558 u29 29) u93 93) u127 127),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1977,Z6316,Z1977,Z1977⟩,(R u126 (R Z3210 u110 110) 126)⟩,⟨⟨Z269,(R (R Z5011 u102 102) u127 127),Z269,Z269⟩,⟨(R u7 Z1132 7),(R Z5686 u127 127),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2295,Z6672,Z2295,Z2295⟩,Z3498⟩,⟨⟨Z477,(R Z5341 u102 102),Z477,Z477⟩,⟨(R Z1336 u92 92),(R Z5774 u106 106),(R Z1336 u92 92),(R Z1336 u92 92)⟩,⟨(R (R Z2581 u54 54) u58 58),Z7026,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,Z3806⟩,⟨⟨Z690,(R (R Z5460 u102 102) u117 117),Z690,Z690⟩,⟨(R u99 (R u65 Z1698 65) 99),Z6020,(R u99 (R u65 Z1698 65) 99),(R u99 (R u65 Z1698 65) 99)⟩,⟨(R (R Z2899 u54 54) u64 64),(R Z7510 u116 116),(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩,(R Z4571 u106 106)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4927 u106 106),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z950 84),(R (R (R Z5580 u29 29) u93 93) u127 127),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z2038,(R (R Z6410 u28 28) u92 92),Z2038,Z2038⟩,Z3322⟩,⟨⟨(R u71 Z322 71),Z5037,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1171 71),(R (R Z5712 u102 102) u106 106),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u62 (R u46 Z2358 46) 62),Z6771,(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,Z3564⟩,⟨⟨Z529,(R Z5368 u102 102),Z529,Z529⟩,⟨(R Z1391 u92 92),Z5820,(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨(R u99 Z2656 99),(R Z7172 u116 116),(R u99 Z2656 99),(R u99 Z2656 99)⟩,Z3864⟩,⟨⟨(R u7 Z725 7),Z5496,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1754,Z6092,Z1754,Z1754⟩,⟨(R u121 Z2951 121),(R (R (R Z7595 u28 28) u92 92) u116 116),(R u121 Z2951 121),(R u121 Z2951 121)⟩,Z4738⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4961,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1027,(R Z5612 u106 106),Z1027,Z1027⟩,⟨(R u121 Z2121 121),Z6492,(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3372⟩,⟨⟨(R u71 Z361 71),(R (R (R Z5224 u29 29) u93 93) u102 102),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u84 Z1209 84),(R Z5732 u102 102),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2425,(R Z6851 u104 104),Z2425,Z2425⟩,Z3656⟩,⟨⟨Z574,(R Z5407 u127 127),Z574,Z574⟩,⟨Z1571,(R Z5846 u127 127),Z1571,Z1571⟩,⟨(R (R Z2740 u54 54) u61 61),Z7262,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z4291⟩,⟨⟨(R Z805 u79 79),(R (R Z5518 u29 29) u93 93),(R Z805 u79 79),(R Z805 u79 79)⟩,⟨(R u99 (R Z1814 u67 67) 99),Z6172,(R u99 (R Z1814 u67 67) 99),(R u99 (R Z1814 u67 67) 99)⟩,⟨(R u57 Z3020 57),(R (R (R Z7736 u28 28) u92 92) u104 104),(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R (R Z4799 u29 29) u93 93)⟩⟩,⟨⟨⟨Z185,(R Z4991 u102 102),Z185,Z185⟩,⟨Z1103,(R Z5657 u102 102),Z1103,Z1103⟩,⟨(R u108 Z2222 108),(R (R (R Z6564 u28 28) u92 92) u116 116),(R u108 Z2222 108),(R u108 Z2222 108)⟩,Z3425⟩,⟨⟨(R u65 Z424 65),(R Z5291 u127 127),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u57 Z1239 57),(R (R Z5751 u102 102) u127 127),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u108 Z2499 108),Z6937,(R u108 Z2499 108),(R u108 Z2499 108)⟩,Z3753⟩,⟨⟨(R (R Z646 u79 79) u93 93),(R (R Z5428 u29 29) u93 93),(R (R Z646 u79 79) u93 93),(R (R Z646 u79 79) u93 93)⟩,⟨Z1640,(R Z5872 u127 127),Z1640,Z1640⟩,⟨Z2839,(R Z7375 u116 116),Z2839,Z2839⟩,(R (R Z4409 u29 29) u93 93)⟩,⟨⟨(R u65 Z854 65),(R (R (R Z5537 u29 29) u93 93) u102 102),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1885,Z6248,Z1885,Z1885⟩,⟨Z3071,(R Z7771 u104 104),Z3071,Z3071⟩,(R Z4837 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4883,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z908,(R (R (R Z5565 u29 29) u93 93) u127 127),Z908,Z908⟩,⟨(R u7 Z1992 7),(R Z6344 u116 116),(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R (R Z3234 u61 61) u64 64)⟩,⟨⟨Z290,(R Z5016 u106 106),Z290,Z290⟩,⟨(R u7 Z1141 7),Z5695,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u46 Z2304 46),(R Z6688 u104 104),(R u46 Z2304 46),(R u46 Z2304 46)⟩,Z3505⟩,⟨⟨Z487,Z5346,Z487,Z487⟩,⟨(R Z1340 u92 92),(R (R Z5778 u106 106) u127 127),(R Z1340 u92 92),(R Z1340 u92 92)⟩,⟨Z2596,Z7062,Z2596,Z2596⟩,Z3827⟩,⟨⟨(R Z702 u110 110),(R Z5465 u106 106),(R Z702 u110 110),(R Z702 u110 110)⟩,⟨(R u65 Z1704 65),Z6032,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2925 u104 104) u116 116),(R (R (R Z7529 u28 28) u92 92) u116 116),(R (R Z2925 u104 104) u116 116),(R (R Z2925 u104 104) u116 116)⟩,(R Z4648 u127 127)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4942 u106 106),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z969 u67 67),(R (R (R Z5586 u29 29) u93 93) u127 127),(R Z969 u67 67),(R Z969 u67 67)⟩,⟨Z2047,(R Z6432 u104 104),Z2047,Z2047⟩,Z3328⟩,⟨⟨(R (R u71 (R Z333 u67 67) 71) u79 79),(R Z5046 u127 127),(R (R u71 (R Z333 u67 67) 71) u79 79),(R (R u71 (R Z333 u67 67) 71) u79 79)⟩,⟨Z1182,(R (R (R Z5716 u102 102) u106 106) u127 127),Z1182,Z1182⟩,⟨(R u62 (R u46 Z2365 46) 62),(R (R Z6783 u28 28) u92 92),(R u62 (R u46 Z2365 46) 62),(R u62 (R u46 Z2365 46) 62)⟩,Z3608⟩,⟨⟨(R Z543 u67 67),(R Z5374 u106 106),(R Z543 u67 67),(R Z543 u67 67)⟩,⟨(R u126 Z1541 126),(R Z5828 u117 117),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2667,(R (R Z7192 u28 28) u92 92),Z2667,Z2667⟩,Z3880⟩,⟨⟨Z779,(R Z5503 u117 117),Z779,Z779⟩,⟨(R (R Z1764 u102 102) u106 106),Z6108,(R (R Z1764 u102 102) u106 106),(R (R Z1764 u102 102) u106 106)⟩,⟨(R u121 Z2956 121),Z7637,(R u121 Z2956 121),(R u121 Z2956 121)⟩,Z4746⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R (R Z4968 u29 29) u93 93) u102 102),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1049 u29 29),(R Z5624 u127 127),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨(R u121 Z2128 121),(R Z6514 u104 104),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3378⟩,⟨⟨(R u71 Z366 71),(R (R (R Z5231 u29 29) u93 93) u117 117),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1217,(R (R Z5737 u102 102) u127 127),Z1217,Z1217⟩,⟨Z2438,Z6871,Z2438,Z2438⟩,Z3670⟩,⟨⟨(R u108 Z581 108),Z5415,(R u108 Z581 108),(R u108 Z581 108)⟩,⟨Z1584,Z5854,Z1584,Z1584⟩,⟨(R u126 Z2809 126),Z7301,(R u126 Z2809 126),(R u126 Z2809 126)⟩,(R (R Z4369 u29 29) u93 93)⟩,⟨⟨Z811,(R (R (R Z5522 u29 29) u93 93) u106 106),Z811,Z811⟩,⟨Z1818,Z6188,Z1818,Z1818⟩,⟨(R u57 Z3030 57),(R (R Z7742 u28 28) u92 92),(R u57 Z3030 57),(R u57 Z3030 57)⟩,(R (R (R Z4815 u29 29) u93 93) u102 102)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4999,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1114,(R Z5661 u102 102),Z1114,Z1114⟩,⟨(R u108 Z2274 108),(R Z6584 u104 104),(R u108 Z2274 108),(R u108 Z2274 108)⟩,Z3441⟩,⟨⟨(R u65 Z431 65),(R (R Z5309 u117 117) u127 127),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u121 Z1265 121),(R (R Z5760 u106 106) u127 127),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u57 Z2512 57),Z6965,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3763⟩,⟨⟨Z652,(R Z5433 u106 106),Z652,Z652⟩,⟨(R Z1654 u92 92),Z5968,(R Z1654 u92 92),(R Z1654 u92 92)⟩,⟨Z2857,(R (R Z7390 u104 104) u116 116),Z2857,Z2857⟩,(R Z4453 u117 117)⟩,⟨⟨Z873,(R (R (R (R Z5541 u29 29) u93 93) u102 102) u127 127),Z873,Z873⟩,⟨Z1897,Z6260,Z1897,Z1897⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R Z7796 u116 116),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64)⟩,(R (R Z4849 u102 102) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4892,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z917,(R (R (R Z5571 u29 29) u93 93) u127 127),Z917,Z917⟩,⟨(R u71 Z2018 71),(R (R Z6364 u28 28) u92 92),(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u126 Z3304 126)⟩,⟨⟨(R Z297 u102 102),(R (R Z5020 u106 106) u127 127),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨(R u7 Z1148 7),Z5700,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2342 u110 110),Z6722,(R Z2342 u110 110),(R Z2342 u110 110)⟩,Z3522⟩,⟨⟨(R Z491 u106 106),Z5357,(R Z491 u106 106),(R Z491 u106 106)⟩,⟨(R Z1364 u28 28),(R (R Z5782 u106 106) u127 127),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2611,(R (R Z7097 u28 28) u92 92),Z2611,Z2611⟩,Z3835⟩,⟨⟨(R u7 Z710 7),(R (R Z5469 u106 106) u117 117),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1724,Z6048,Z1724,Z1724⟩,⟨(R (R Z2929 u104 104) u116 116),Z7572,(R (R Z2929 u104 104) u116 116),(R (R Z2929 u104 104) u116 116)⟩,(R Z4672 u127 127)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4949,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 Z1008 84),Z5590,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z2054,Z6452,Z2054,Z2054⟩,Z3339⟩,⟨⟨(R u7 Z337 7),(R Z5207 u127 127),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1197,(R (R Z5724 u102 102) u127 127),Z1197,Z1197⟩,⟨Z2402,Z6823,Z2402,Z2402⟩,Z3613⟩,⟨⟨Z547,(R Z5379 u106 106),Z547,Z547⟩,⟨(R u126 Z1546 126),(R (R Z5834 u117 117) u127 127),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2672,Z7221,Z2672,Z2672⟩,Z3976⟩,⟨⟨Z795,(R (R (R Z5510 u29 29) u93 93) u102 102),Z795,Z795⟩,⟨(R u99 Z1796 99),Z6128,(R u99 Z1796 99),(R u99 Z1796 99)⟩,⟨(R u121 Z2961 121),Z7654,(R u121 Z2961 121),(R u121 Z2961 121)⟩,Z4768⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R Z4974 u29 29) u93 93),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R (R Z1074 u93 93) u117 117),Z5640,(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R (R Z2160 u44 44) u58 58),(R (R Z6536 u28 28) u92 92),(R (R Z2160 u44 44) u58 58),(R (R Z2160 u44 44) u58 58)⟩,Z3385⟩,⟨⟨(R u1 Z389 1),(R (R Z5258 u102 102) u106 106),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1223,(R Z5741 u102 102),Z1223,Z1223⟩,⟨(R (R Z2452 u79 79) u127 127),(R Z6881 u116 116),(R (R Z2452 u79 79) u127 127),(R (R Z2452 u79 79) u127 127)⟩,Z3692⟩,⟨⟨(R u108 Z590 108),(R (R (R Z5420 u29 29) u93 93) u102 102),(R u108 Z590 108),(R u108 Z590 108)⟩,⟨(R (R Z1604 u79 79) u127 127),Z5860,(R (R Z1604 u79 79) u127 127),(R (R Z1604 u79 79) u127 127)⟩,⟨Z2825,Z7337,Z2825,Z2825⟩,(R (R (R Z4381 u29 29) u93 93) u106 106)⟩,⟨⟨(R u1 Z823 1),(R (R Z5529 u29 29) u93 93),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1837,Z6200,Z1837,Z1837⟩,⟨(R u57 Z3034 57),(R (R Z7756 u28 28) u92 92),(R u57 Z3034 57),(R u57 Z3034 57)⟩,(R (R Z4820 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z5003 u102 102),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1121,(R Z5667 u106 106),Z1121,Z1121⟩,⟨(R u108 Z2285 108),Z6600,(R u108 Z2285 108),(R u108 Z2285 108)⟩,Z3447⟩,⟨⟨Z452,(R (R Z5327 u29 29) u93 93),Z452,Z452⟩,⟨(R u121 Z1277 121),(R Z5765 u106 106),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u121 Z2535 121),(R (R Z6993 u28 28) u92 92),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3782⟩,⟨⟨Z663,(R Z5444 u106 106),Z663,Z663⟩,⟨(R Z1658 u92 92),Z5988,(R Z1658 u92 92),(R Z1658 u92 92)⟩,⟨(R (R Z2875 u117 117) u127 127),(R Z7418 u104 104),(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩,(R Z4528 u102 102)⟩,⟨⟨(R Z887 u20 20),(R (R (R Z5545 u29 29) u93 93) u106 106),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R (R Z1922 u102 102) u117 117),Z6284,(R (R Z1922 u102 102) u117 117),(R (R Z1922 u102 102) u117 117)⟩,⟨(R u126 Z3197 126),(R Z7815 u116 116),(R u126 Z3197 126),(R u126 Z3197 126)⟩,(R Z4854 u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4862 u106 106),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z897,(R (R (R (R Z5550 u29 29) u93 93) u106 106) u127 127),Z897,Z897⟩,⟨Z1931,Z6308,Z1931,Z1931⟩,(R u126 Z3204 126)⟩,⟨⟨Z259,(R (R Z5008 u102 102) u117 117),Z259,Z259⟩,⟨Z1127,(R Z5679 u127 127),Z1127,Z1127⟩,⟨(R u108 (R Z2291 u106 106) 108),Z6664,(R u108 (R Z2291 u106 106) 108),(R u108 (R Z2291 u106 106) 108)⟩,Z3472⟩,⟨⟨Z467,(R (R Z5334 u29 29) u93 93),Z467,Z467⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R Z5770 u106 106) u117 117),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R Z2556 u117 117),Z7003,(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z3801⟩,⟨⟨Z683,(R Z5457 u102 102),Z683,Z683⟩,⟨(R u65 Z1692 65),Z6008,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2885,Z7455,Z2885,Z2885⟩,(R Z4565 u106 106)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4921,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u84 Z945 84),(R (R (R Z5576 u29 29) u93 93) u127 127),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z2032,Z6400,Z2032,Z2032⟩,Z3319⟩,⟨⟨(R u7 Z317 7),Z5034,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1165 71),(R (R Z5709 u102 102) u106 106),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u62 (R u46 Z2351 46) 62),Z6755,(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,Z3547⟩,⟨⟨Z515,(R Z5365 u102 102),Z515,Z515⟩,⟨(R Z1388 u92 92),(R Z5810 u127 127),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2635,(R (R (R Z7135 u28 28) u92 92) u116 116),Z2635,Z2635⟩,Z3861⟩,⟨⟨(R u7 Z720 7),(R Z5487 u127 127),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1735,(R (R Z6064 u28 28) u92 92),Z1735,Z1735⟩,⟨(R u57 Z2947 57),(R (R Z7591 u28 28) u92 92),(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R Z4709 u117 117)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4956 u106 106),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R (R u84 Z1021 84) u92 92) u116 116),(R Z5602 u102 102),(R (R (R u84 Z1021 84) u92 92) u116 116),(R (R (R u84 Z1021 84) u92 92) u116 116)⟩,⟨(R u57 Z2097 57),(R Z6476 u104 104),(R u57 Z2097 57),(R u57 Z2097 57)⟩,Z3355⟩,⟨⟨(R u7 Z342 7),(R Z5218 u117 117),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1205 u20 20),(R Z5729 u102 102),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2413,(R (R (R Z6846 u28 28) u92 92) u116 116),Z2413,Z2413⟩,Z3633⟩,⟨⟨(R (R Z570 u28 28) u44 44),Z5403,(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,⟨Z1560,(R Z5842 u127 127),Z1560,Z1560⟩,⟨Z2683,(R (R (R Z7255 u28 28) u92 92) u116 116),Z2683,Z2683⟩,(R Z4213 u106 106)⟩,⟨⟨Z800,(R (R Z5515 u29 29) u93 93),Z800,Z800⟩,⟨(R u99 Z1805 99),(R Z6152 u104 104),(R u99 Z1805 99),(R u99 Z1805 99)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7699,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,Z4794⟩⟩,⟨⟨⟨(R u84 Z181 84),Z4982,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z1082,(R Z5654 u102 102),Z1082,Z1082⟩,⟨(R u108 (R u99 Z2217 99) 108),(R (R (R Z6552 u28 28) u92 92) u104 104),(R u108 (R u99 Z2217 99) 108),(R u108 (R u99 Z2217 99) 108)⟩,Z3415⟩,⟨⟨(R u65 Z418 65),(R Z5272 u106 106),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1228,(R (R Z5746 u102 102) u127 127),Z1228,Z1228⟩,⟨(R u46 Z2469 46),(R (R Z6922 u28 28) u92 92),(R u46 Z2469 46),(R u46 Z2469 46)⟩,Z3716⟩,⟨⟨(R Z623 u29 29),(R (R Z5425 u29 29) u93 93),(R Z623 u29 29),(R Z623 u29 29)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5868 u127 127),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2830,Z7367,Z2830,Z2830⟩,(R (R Z4397 u29 29) u93 93)⟩,⟨⟨(R u65 Z849 65),(R (R (R Z5534 u29 29) u93 93) u102 102),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u108 Z1859 108),Z6236,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u121 Z3059 121),(R (R Z7767 u28 28) u92 92),(R u121 Z3059 121),(R u121 Z3059 121)⟩,Z4830⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4867 u106 106) u127 127),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u84 Z904 84),(R (R Z5559 u29 29) u93 93),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u7 Z1981 7),Z6328,(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z3231⟩,⟨⟨Z270,(R Z5012 u106 106),Z270,Z270⟩,⟨(R u7 Z1135 7),Z5687,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u46 Z2297 46),(R Z6680 u104 104),(R u46 Z2297 46),(R u46 Z2297 46)⟩,Z3500⟩,⟨⟨Z478,(R Z5342 u106 106),Z478,Z478⟩,⟨(R Z1337 u92 92),(R (R Z5775 u106 106) u117 117),(R Z1337 u92 92),(R Z1337 u92 92)⟩,⟨(R (R Z2582 u54 54) u58 58),(R (R Z7043 u28 28) u92 92),(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,Z3821⟩,⟨⟨Z692,(R Z5461 u102 102),Z692,Z692⟩,⟨(R u99 (R u65 Z1700 65) 99),(R Z6022 u116 116),(R u99 (R u65 Z1700 65) 99),(R u99 (R u65 Z1700 65) 99)⟩,⟨(R (R Z2900 u54 54) u64 64),(R Z7520 u116 116),(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩,Z4624⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4929,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z952 84),(R (R (R Z5581 u29 29) u93 93) u117 117),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z2041,(R (R Z6412 u28 28) u92 92),Z2041,Z2041⟩,Z3323⟩,⟨⟨(R u71 Z325 71),Z5040,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u71 Z1172 71),(R (R (R Z5713 u102 102) u106 106) u117 117),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u62 (R u46 Z2360 46) 62),Z6773,(R u62 (R u46 Z2360 46) 62),(R u62 (R u46 Z2360 46) 62)⟩,Z3570⟩,⟨⟨Z535,(R (R Z5369 u102 102) u117 117),Z535,Z535⟩,⟨(R Z1392 u92 92),Z5821,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R u99 Z2658 99),Z7179,(R u99 Z2658 99),(R u99 Z2658 99)⟩,Z3866⟩,⟨⟨Z758,(R Z5498 u127 127),Z758,Z758⟩,⟨(R (R Z1759 u102 102) u106 106),(R Z6096 u116 116),(R (R Z1759 u102 102) u106 106),(R (R Z1759 u102 102) u106 106)⟩,⟨(R u121 Z2953 121),(R (R Z7596 u28 28) u92 92),(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R Z4741 u106 106)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4962 u117 117),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1044 u29 29),(R Z5614 u106 106),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R u121 Z2123 121),(R (R Z6494 u28 28) u92 92),(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3373⟩,⟨⟨(R u71 Z362 71),(R (R (R Z5225 u29 29) u93 93) u106 106),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1210,(R Z5733 u102 102),Z1210,Z1210⟩,⟨Z2428,Z6857,Z2428,Z2428⟩,Z3661⟩,⟨⟨(R u108 Z576 108),Z5409,(R u108 Z576 108),(R u108 Z576 108)⟩,⟨Z1572,(R Z5847 u117 117),Z1572,Z1572⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z7278 u104 104),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,(R (R Z4313 u29 29) u93 93)⟩,⟨⟨(R Z806 u79 79),(R (R Z5519 u29 29) u93 93),(R Z806 u79 79),(R Z806 u79 79)⟩,⟨(R u99 (R Z1815 u67 67) 99),Z6176,(R u99 (R Z1815 u67 67) 99),(R u99 (R Z1815 u67 67) 99)⟩,⟨(R u57 Z3021 57),(R (R Z7738 u28 28) u92 92),(R u57 Z3021 57),(R u57 Z3021 57)⟩,Z4807⟩⟩,⟨⟨⟨(R u84 Z186 84),Z4993,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z1105,(R Z5658 u102 102),Z1105,Z1105⟩,⟨(R u108 (R u99 Z2224 99) 108),(R (R Z6566 u28 28) u92 92),(R u108 (R u99 Z2224 99) 108),(R u108 (R u99 Z2224 99) 108)⟩,Z3427⟩,⟨⟨(R u65 Z427 65),(R Z5294 u117 117),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u57 Z1245 57),(R Z5755 u106 106),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R (R Z2504 u104 104) u110 110),Z6940,(R (R Z2504 u104 104) u110 110),(R (R Z2504 u104 104) u110 110)⟩,Z3754⟩,⟨⟨(R (R Z649 u79 79) u93 93),(R (R Z5429 u29 29) u93 93),(R (R Z649 u79 79) u93 93),(R (R Z649 u79 79) u93 93)⟩,⟨Z1642,Z5956,Z1642,Z1642⟩,⟨Z2840,(R Z7383 u104 104),Z2840,Z2840⟩,Z4423⟩,⟨⟨(R u65 Z856 65),(R (R (R (R Z5538 u29 29) u93 93) u102 102) u117 117),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1888,Z6252,Z1888,Z1888⟩,⟨(R (R (R Z3092 u44 44) u58 58) u64 64),(R Z7774 u116 116),(R (R (R Z3092 u44 44) u58 58) u64 64),(R (R (R Z3092 u44 44) u58 58) u64 64)⟩,Z4841⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4889,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z909,(R (R Z5566 u29 29) u93 93),Z909,Z909⟩,⟨(R u7 Z1993 7),Z6348,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u126 Z3301 126)⟩,⟨⟨Z294,(R (R Z5017 u106 106) u117 117),Z294,Z294⟩,⟨(R u7 Z1143 7),Z5696,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2310,(R Z6704 u116 116),Z2310,Z2310⟩,Z3517⟩,⟨⟨(R Z488 u106 106),Z5347,(R Z488 u106 106),(R Z488 u106 106)⟩,⟨Z1341,(R (R Z5779 u106 106) u117 117),Z1341,Z1341⟩,⟨(R Z2607 u116 116),(R (R Z7072 u28 28) u92 92),(R Z2607 u116 116),(R Z2607 u116 116)⟩,Z3829⟩,⟨⟨(R Z703 u110 110),(R Z5466 u106 106),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨Z1712,Z6036,Z1712,Z1712⟩,⟨(R Z2926 u116 116),Z7533,(R Z2926 u116 116),(R Z2926 u116 116)⟩,Z4652⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4945,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z997 84),(R Z5587 u102 102),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z2049,Z6440,Z2049,Z2049⟩,Z3333⟩,⟨⟨Z334,(R Z5050 u127 127),Z334,Z334⟩,⟨Z1184,(R Z5718 u102 102),Z1184,Z1184⟩,⟨(R u62 (R u46 Z2367 46) 62),Z6787,(R u62 (R u46 Z2367 46) 62),(R u62 (R u46 Z2367 46) 62)⟩,Z3609⟩,⟨⟨(R (R Z544 u67 67) u79 79),(R Z5376 u106 106),(R (R Z544 u67 67) u79 79),(R (R Z544 u67 67) u79 79)⟩,⟨(R u126 Z1542 126),Z5829,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2668,Z7196,Z2668,Z2668⟩,Z3881⟩,⟨⟨Z780,(R (R Z5505 u117 117) u127 127),Z780,Z780⟩,⟨(R u99 Z1792 99),Z6112,(R u99 Z1792 99),(R u99 Z1792 99)⟩,⟨(R u121 Z2957 121),(R Z7641 u116 116),(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R Z4747 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R (R Z4969 u29 29) u93 93) u106 106),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1070 u93 93),Z5626,(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u46 Z2141 46),Z6524,(R u46 Z2141 46),(R u46 Z2141 46)⟩,Z3380⟩,⟨⟨(R u71 Z368 71),(R (R (R Z5234 u29 29) u93 93) u127 127),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u84 Z1219 84),(R Z5738 u102 102),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R Z2449 u79 79),(R Z6872 u116 116),(R Z2449 u79 79),(R Z2449 u79 79)⟩,Z3689⟩,⟨⟨Z583,(R Z5416 u127 127),Z583,Z583⟩,⟨(R (R Z1600 u79 79) u93 93),Z5855,(R (R Z1600 u79 79) u93 93),(R (R Z1600 u79 79) u93 93)⟩,⟨(R u126 Z2813 126),Z7314,(R u126 Z2813 126),(R u126 Z2813 126)⟩,(R (R (R Z4377 u29 29) u93 93) u102 102)⟩,⟨⟨(R u1 Z814 1),(R (R Z5524 u29 29) u93 93),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1830,Z6192,Z1830,Z1830⟩,⟨(R u57 Z3031 57),(R (R (R Z7743 u28 28) u92 92) u104 104),(R u57 Z3031 57),(R u57 Z3031 57)⟩,(R (R (R Z4816 u29 29) u93 93) u106 106)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z5000,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1116,(R Z5663 u106 106),Z1116,Z1116⟩,⟨(R u108 Z2275 108),Z6592,(R u108 Z2275 108),(R u108 Z2275 108)⟩,Z3443⟩,⟨⟨Z440,(R Z5311 u127 127),Z440,Z440⟩,⟨(R u121 Z1270 121),(R Z5761 u106 106),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u57 Z2518 57),(R Z6980 u116 116),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3775⟩,⟨⟨Z653,Z5436,Z653,Z653⟩,⟨(R Z1655 u92 92),Z5976,(R Z1655 u92 92),(R Z1655 u92 92)⟩,⟨Z2858,Z7405,Z2858,Z2858⟩,Z4477⟩,⟨⟨Z882,(R (R (R Z5542 u29 29) u93 93) u106 106),Z882,Z882⟩,⟨Z1908,Z6264,Z1908,Z1908⟩,⟨(R (R Z3119 u92 92) u116 116),(R Z7803 u104 104),(R (R Z3119 u92 92) u116 116),(R (R Z3119 u92 92) u116 116)⟩,(R Z4851 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4893 u127 127),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z938 u20 20),(R (R Z5572 u29 29) u93 93),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u71 Z2019 71),Z6368,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u126 Z3305 126)⟩,⟨⟨(R Z298 u102 102),Z5023,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R u7 Z1149 7),(R (R Z5704 u117 117) u127 127),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2344 u110 110),Z6725,(R Z2344 u110 110),(R Z2344 u110 110)⟩,Z3524⟩,⟨⟨(R Z492 u106 106),Z5360,(R Z492 u106 106),(R Z492 u106 106)⟩,⟨(R Z1365 u28 28),(R (R Z5783 u106 106) u117 117),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R Z2612 u116 116),Z7101,(R Z2612 u116 116),(R Z2612 u116 116)⟩,Z3854⟩,⟨⟨(R u7 Z713 7),(R Z5470 u106 106),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1726,Z6052,Z1726,Z1726⟩,⟨(R (R Z2930 u104 104) u116 116),(R (R Z7578 u28 28) u92 92),(R (R Z2930 u104 104) u116 116),(R (R Z2930 u104 104) u116 116)⟩,Z4683⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4951 u127 127),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R u84 Z1017 84) u92 92),(R Z5597 u127 127),(R (R u84 Z1017 84) u92 92),(R (R u84 Z1017 84) u92 92)⟩,⟨Z2055,(R (R Z6456 u28 28) u92 92),Z2055,Z2055⟩,Z3341⟩,⟨⟨(R u7 Z338 7),(R (R Z5208 u29 29) u93 93),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1198,(R Z5725 u102 102),Z1198,Z1198⟩,⟨Z2403,(R (R Z6839 u28 28) u92 92),Z2403,Z2403⟩,Z3615⟩,⟨⟨Z548,(R (R Z5381 u106 106) u127 127),Z548,Z548⟩,⟨(R Z1547 u93 93),(R Z5836 u127 127),(R Z1547 u93 93),(R Z1547 u93 93)⟩,⟨Z2674,Z7232,Z2674,Z2674⟩,(R (R Z3996 u29 29) u93 93)⟩,⟨⟨Z796,(R (R (R Z5511 u29 29) u93 93) u106 106),Z796,Z796⟩,⟨(R u99 Z1797 99),(R (R Z6130 u28 28) u92 92),(R u99 Z1797 99),(R u99 Z1797 99)⟩,⟨(R u121 Z2962 121),(R Z7658 u116 116),(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R (R Z4770 u29 29) u93 93)⟩⟩,⟨⟨⟨Z163,(R (R (R Z4975 u29 29) u93 93) u117 117),Z163,Z163⟩,⟨(R (R Z1075 u93 93) u117 117),(R Z5642 u127 127),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨Z2189,(R (R Z6538 u28 28) u92 92),Z2189,Z2189⟩,Z3386⟩,⟨⟨(R u1 Z392 1),(R Z5260 u102 102),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1224,(R (R Z5742 u102 102) u127 127),Z1224,Z1224⟩,⟨(R (R Z2453 u79 79) u127 127),(R (R Z6891 u28 28) u92 92),(R (R Z2453 u79 79) u127 127),(R (R Z2453 u79 79) u127 127)⟩,Z3696⟩,⟨⟨(R Z593 u92 92),(R (R (R Z5421 u29 29) u93 93) u106 106),(R Z593 u92 92),(R Z593 u92 92)⟩,⟨(R (R (R Z1605 u79 79) u93 93) u127 127),(R Z5864 u117 117),(R (R (R Z1605 u79 79) u93 93) u127 127),(R (R (R Z1605 u79 79) u93 93) u127 127)⟩,⟨Z2826,Z7347,Z2826,Z2826⟩,(R (R (R Z4383 u29 29) u93 93) u106 106)⟩,⟨⟨(R u65 Z840 65),(R (R Z5530 u29 29) u93 93),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R Z1839 u35 35) u44 44),Z6212,(R (R Z1839 u35 35) u44 44),(R (R Z1839 u35 35) u44 44)⟩,⟨(R u121 Z3046 121),(R (R (R Z7757 u28 28) u92 92) u116 116),(R u121 Z3046 121),(R u121 Z3046 121)⟩,(R (R Z4823 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z5004 u102 102),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1123,(R Z5669 u106 106),Z1123,Z1123⟩,⟨(R u108 Z2286 108),(R Z6610 u104 104),(R u108 Z2286 108),(R u108 Z2286 108)⟩,Z3449⟩,⟨⟨Z453,(R (R Z5328 u29 29) u93 93),Z453,Z453⟩,⟨(R Z1282 u93 93),(R Z5766 u106 106),(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨(R u121 Z2541 121),(R (R Z6995 u28 28) u92 92),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3783⟩,⟨⟨(R u46 Z665 46),(R Z5453 u127 127),(R u46 Z665 46),(R u46 Z665 46)⟩,⟨Z1659,(R (R Z5990 u28 28) u92 92),Z1659,Z1659⟩,⟨(R Z2876 u127 127),Z7428,(R Z2876 u127 127),(R Z2876 u127 127)⟩,(R Z4529 u102 102)⟩,⟨⟨(R Z888 u20 20),(R (R (R Z5546 u29 29) u93 93) u106 106),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R Z1923 u117 117),(R Z6288 u116 116),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u126 Z3199 126),(R Z7817 u116 116),(R u126 Z3199 126),(R u126 Z3199 126)⟩,(R (R Z4855 u102 102) u117 117)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25738 ok25738)
