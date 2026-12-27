import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1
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
private def s37711 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3211559) (lf 90117) (lf 90117)) (node (lf 12819095703) (lf 1008889887871205400) (lf 12819095703) (lf 12819095703)) (node (lf 532528) (lf 8043699256020504772672) (lf 532528) (lf 532528)) (node (lf 120410684874907) (lf 1103512763341062206) (lf 120410684874907) (lf 120410684874907))) (node (node (lf 9740205143286557491204) (lf 981870486713761803) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 10846928735012479320070) (lf 1117018062383251484) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 15503794375) (lf 1035937872572366920) (lf 15503794375) (lf 15503794375)) (node (lf 56631493189671) (lf 855785093397463048) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 9731940489) (lf 116555346771979) (lf 9731940489) (lf 9731940489)) (node (lf 7449468967) (lf 1117018063456993324) (lf 7449468967) (lf 7449468967)) (node (lf 130306155323533) (lf 136353669955668) (lf 130306155323533) (lf 130306155323533)) (node (lf 69826438324303) (lf 7674593213570546450452) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 30238650343447) (lf 8855139800492854706200) (lf 30238650343447) (lf 30238650343447)) (node (lf 34638307680295) (lf 8486529193584326639668) (lf 34638307680295) (lf 34638307680295)) (node (lf 6107603027) (lf 1103503963624030216) (lf 6107603027) (lf 6107603027)) (node (lf 2039993) (lf 882806693175001126) (lf 2039993) (lf 2039993)))) (node (node (node (lf 1597573) (lf 3244351) (lf 1597573) (lf 1597573)) (node (lf 864778000343957648) (lf 774704904928591900) (lf 864778000343957648) (lf 864778000343957648)) (node (lf 5033746499) (lf 8855419045659984740416) (lf 5033746499) (lf 5033746499)) (node (lf 123710025195727) (lf 828739306377019400) (lf 123710025195727) (lf 123710025195727))) (node (node (lf 42334217707533) (lf 918833289358835764) (lf 42334217707533) (lf 42334217707533)) (node (lf 12416491657) (lf 7379517379178834346028) (lf 12416491657) (lf 12416491657)) (node (lf 14027399367) (lf 954875279644983372) (lf 14027399367) (lf 14027399367)) (node (lf 135805726941351) (lf 8191291192222633558024) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 10134659219) (lf 119855223881739) (lf 10134659219) (lf 10134659219)) (node (lf 62125695672337) (lf 7379562419573154644020) (lf 62125695672337) (lf 62125695672337)) (node (lf 7449731143) (lf 136354072445018) (lf 7449731143) (lf 7449731143)) (node (lf 7583957040) (lf 7674737328758622568468) (lf 7583957040) (lf 7583957040))) (node (node (lf 12416393367) (lf 7822239225953552613400) (lf 12416393367) (lf 12416393367)) (node (lf 12416639157) (lf 1116998272918487094) (lf 12416639157) (lf 12416639157)) (node (lf 5704925252) (lf 1103489670777962516) (lf 5704925252) (lf 5704925252)) (node (lf 17248821441) (lf 8191291210914331230250) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 1409392645) (lf 3178833) (lf 1409392645) (lf 1409392645)) (node (lf 11476983971) (lf 8043645193033766928412) (lf 11476983971) (lf 11476983971)) (node (lf 55530505183301) (lf 1117024661869035584) (lf 55530505183301) (lf 55530505183301)) (node (lf 1843409) (lf 8191020976244990836744) (lf 1843409) (lf 1843409))) (node (node (lf 7526974222789667537028) (lf 136352327852096) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 783720904639398026) (lf 8486403088396713525292) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 1663051) (lf 1117019165116121164) (lf 1663051) (lf 1663051)) (node (lf 1974501) (lf 7305586270103599759372) (lf 1974501) (lf 1974501))) (node (node (lf 29138736029701) (lf 1080989262411497483) (lf 29138736029701) (lf 29138736029701)) (node (lf 132504104607917) (lf 1117002670830846004) (lf 132504104607917) (lf 132504104607917)) (node (lf 62128917192783) (lf 1117024664016519264) (lf 62128917192783) (lf 62128917192783)) (node (lf 811091) (lf 936849887629803542) (lf 811091) (lf 811091))) (node (node (lf 120407194837147) (lf 8043681219631762702360) (lf 120407194837147) (lf 120407194837147)) (node (lf 16711688377) (lf 1117009268034928694) (lf 16711688377) (lf 16711688377)) (node (lf 1630359) (lf 1103478676735262756) (lf 1630359) (lf 1630359)) (node (lf 3293449) (lf 909835988728627270) (lf 3293449) (lf 3293449)))) (node (node (node (lf 7231862348606289805445) (lf 126452897726475) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 15369281699) (lf 8855392004271011168284) (lf 15369281699) (lf 15369281699)) (node (lf 125907840311429) (lf 954873080621727816) (lf 125907840311429) (lf 125907840311429)) (node (lf 15504007331) (lf 6272640657369000624136) (lf 15504007331) (lf 15504007331))) (node (node (lf 1433739) (lf 1008918475777507404) (lf 1433739) (lf 1433739)) (node (lf 130304007577741) (lf 8486457131592242069548) (lf 130304007577741) (lf 130304007577741)) (node (lf 44535388921925) (lf 8855446078252865290324) (lf 44535388921925) (lf 44535388921925)) (node (lf 16175177957) (lf 7453340366678639755276) (lf 16175177957) (lf 16175177957))) (node (node (lf 117108525703317) (lf 16644104298) (lf 117108525703317) (lf 117108525703317)) (node (lf 12282388627) (lf 8855392017465150701620) (lf 12282388627) (lf 12282388627)) (node (lf 132506252353743) (lf 131949851967594) (lf 132506252353743) (lf 132506252353743)) (node (lf 2007269) (lf 828753601907441700) (lf 2007269) (lf 2007269))) (node (node (lf 10537312397) (lf 8486457120597125791768) (lf 10537312397) (lf 10537312397)) (node (lf 69823350956063) (lf 1117019163639726134) (lf 69823350956063) (lf 69823350956063)) (node (lf 2039961) (lf 1103486374122078256) (lf 2039961) (lf 2039961)) (lf 3162391)))) (node (node (node (node (lf 548871) (lf 3326247) (lf 548871) (lf 548871)) (node (lf 15100797085) (lf 1117018062114816024) (lf 15100797085) (lf 15100797085)) (node (lf 12953575601) (lf 8043735284817523802176) (lf 12953575601) (lf 12953575601)) (node (lf 120410617757850) (lf 1103512763743715396) (lf 120410617757850) (lf 120410617757850))) (node (node (lf 13490135177) (lf 1080949679992307723) (lf 13490135177) (lf 13490135177)) (node (lf 15503515811) (lf 1080949679992946716) (lf 15503515811) (lf 15503515811)) (node (lf 8486430125394151096454) (lf 1080973869248757832) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 531485236082262086) (lf 936849886690279432) (lf 531485236082262086) (lf 531485236082262086))) (node (node (lf 1187977) (lf 136353669611531) (lf 1187977) (lf 1187977)) (node (lf 12819243183) (lf 136350985437228) (lf 12819243183) (lf 12819243183)) (node (lf 1062963875027697804) (lf 8855446081551400173658) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 132507192058031) (lf 7453277320681902964756) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 100615582834835) (lf 774702705905336344) (lf 100615582834835) (lf 100615582834835)) (node (lf 105015777091735) (lf 1026919679543509044) (lf 105015777091735) (lf 105015777091735)) (node (lf 6107586579) (lf 1103472078054785036) (lf 6107586579) (lf 6107586579)) (node (lf 17181868268) (lf 999900283486847014) (lf 17181868268) (lf 17181868268)))) (node (node (node (lf 1597575) (lf 3342661) (lf 1597575) (lf 1597575)) (node (lf 1008911880251703440) (lf 7527082315773431414812) (lf 1008911880251703440) (lf 1008911880251703440)) (node (lf 14161584323) (lf 8486511185782886891584) (lf 14161584323) (lf 14161584323)) (node (lf 1008928926708908190) (lf 7453115184498247565320) (lf 1008928926708908190) (lf 1008928926708908190))) (node (node (lf 81000833945388945089052676) (lf 98965107064884) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1515697) (lf 819749698637578284) (lf 1515697) (lf 1515697)) (node (lf 13490512009) (lf 8855419052257054507084) (lf 13490512009) (lf 13490512009)) (node (lf 16175128805) (lf 6051198665889813790732) (lf 16175128805) (lf 16175128805))) (node (node (lf 10403111059) (lf 123154362876000) (lf 10403111059) (lf 10403111059)) (node (lf 11216124835161333678096) (lf 864790091615698996) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 14966989007) (lf 136354072608858) (lf 14966989007) (lf 14966989007)) (node (lf 16175194289) (lf 8781587009179482718228) (lf 16175194289) (lf 16175194289))) (node (node (lf 10268876937) (lf 8855256894083166552088) (lf 10268876937) (lf 10268876937)) (node (lf 106115288719513) (lf 8855337975369133785142) (lf 106115288719513) (lf 106115288719513)) (node (lf 14295916741) (lf 1103478675795738646) (lf 14295916741) (lf 14295916741)) (node (lf 3195139) (lf 1071957878195994672) (lf 3195139) (lf 3195139)))) (node (node (node (lf 4630683653) (lf 3318163) (lf 4630683653) (lf 4630683653)) (node (lf 15235113123) (lf 8412616103305648078876) (lf 15235113123) (lf 15235113123)) (node (lf 97926090784102505085681668) (lf 8265060189303468556360) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 6913040483) (lf 6493929528659879837704) (lf 6913040483) (lf 6913040483))) (node (node (lf 253969) (lf 1008916276754251848) (lf 253969) (lf 253969)) (node (lf 24741897609229) (lf 900814491930394668) (lf 24741897609229) (lf 24741897609229)) (node (lf 99740291179273090748661770) (lf 1117024662674341964) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16712081609) (lf 7453178237092054122508) (lf 16712081609) (lf 16712081609))) (node (node (lf 46732801122309) (lf 136354743804004) (lf 46732801122309) (lf 46732801122309)) (node (lf 16174686353) (lf 8265060178308352278580) (lf 16174686353) (lf 16174686353)) (node (lf 62128917192777) (lf 1035953267077333092) (lf 62128917192777) (lf 62128917192777)) (node (lf 2023669) (lf 7453376400973216923670) (lf 2023669) (lf 2023669))) (node (node (lf 14698143899) (lf 900803495471939608) (lf 14698143899) (lf 14698143899)) (node (lf 12819259547) (lf 8486484158687564480566) (lf 12819259547) (lf 12819259547)) (node (lf 16577716423) (lf 1103492970386636836) (lf 16577716423) (lf 16577716423)) (node (lf 3244301) (lf 936859785516154954) (lf 3244301) (lf 3244301)))) (node (node (node (lf 319495) (lf 900803497418096664) (lf 319495) (lf 319495)) (node (lf 12148121765) (lf 8486484144393913319452) (lf 12148121765) (lf 12148121765)) (node (lf 8412634141899923931268) (lf 8855419050058031251528) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 6778798116) (lf 7305658325498614562824) (lf 6778798116) (lf 6778798116))) (node (node (lf 1695879) (lf 1080976069815566412) (lf 1695879) (lf 1695879)) (node (lf 1062946280693907596) (lf 954857687458938924) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 43985633099844) (lf 1026937270387376212) (lf 43985633099844) (lf 43985633099844)) (node (lf 15906676909) (lf 8191264172823892541452) (lf 15906676909) (lf 15906676909))) (node (node (lf 99516339626117) (lf 8456585227) (lf 99516339626117) (lf 99516339626117)) (node (lf 3557179428) (lf 8412697181293080428596) (lf 3557179428) (lf 3557179428)) (node (lf 132506252353741) (lf 1103463281693196296) (lf 132506252353741) (lf 132506252353741)) (node (lf 8523800679) (lf 891813892295540772) (lf 8523800679) (lf 8523800679))) (node (node (lf 4228112411) (lf 954846692342661144) (lf 4228112411) (lf 4228112411)) (node (lf 96114251527134608588390430) (lf 100064014712886) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 16711852233) (lf 1103496269726875696) (lf 16711852233) (lf 16711852233)) (lf 3293463)))) (node (node (node (node (lf 286739) (lf 3260715) (lf 286739) (lf 286739)) (node (lf 12953297049) (lf 1117024659184680984) (lf 12953297049) (lf 12953297049)) (node (lf 141300197695665) (lf 954868681233039424) (lf 141300197695665) (lf 141300197695665)) (node (lf 53332690034719) (lf 1103496271471706186) (lf 53332690034719) (lf 53332690034719))) (node (node (lf 221195) (lf 85770362912779) (lf 221195) (lf 221195)) (node (lf 12416508069) (lf 136349911859228) (lf 12416508069) (lf 12416508069)) (node (lf 44535120453641) (lf 1080973870188331080) (lf 44535120453641) (lf 44535120453641)) (node (lf 15504007335) (lf 7305793433487435923464) (lf 15504007335) (lf 15504007335))) (node (node (lf 14027202705) (lf 119853881704459) (lf 14027202705) (lf 14027202705)) (node (lf 16040452267) (lf 136350985601068) (lf 16040452267) (lf 16040452267)) (node (lf 5436465227) (lf 1026940568922259546) (lf 5436465227) (lf 5436465227)) (node (lf 131957436039342) (lf 936849887495585812) (lf 131957436039342) (lf 131957436039342))) (node (node (lf 12282224791) (lf 7527082313574408159256) (lf 12282224791) (lf 12282224791)) (node (lf 135802505322647) (lf 1080962874132480052) (lf 135802505322647) (lf 135802505322647)) (node (lf 14295916691) (lf 1103489670241091596) (lf 14295916691) (lf 14295916691)) (node (lf 69826908110910) (lf 7674737338654227218470) (lf 69826908110910) (lf 69826908110910)))) (node (node (node (lf 1335443) (lf 3260743) (lf 1335443) (lf 1335443)) (node (lf 2885984291) (lf 8486313007608072929308) (lf 2885984291) (lf 2885984291)) (node (lf 15235342531) (lf 8855464081656258527296) (lf 15235342531) (lf 15235342531)) (node (lf 6510329936) (lf 6051198663690790535176) (lf 6510329936) (lf 6510329936))) (node (node (lf 95118293082253) (lf 136351521865739) (lf 95118293082253) (lf 95118293082253)) (node (lf 1400875) (lf 8412580083304722071596) (lf 1400875) (lf 1400875)) (node (lf 114912455598217) (lf 1008918473831350348) (lf 114912455598217) (lf 114912455598217)) (node (lf 16712081639) (lf 828743704692031500) (lf 16712081639) (lf 16712081639))) (node (node (lf 14161240211) (lf 136354475016199) (lf 14161240211) (lf 14161240211)) (node (lf 132503030849709) (lf 7527172400960118521908) (lf 132503030849709) (lf 132503030849709)) (node (lf 16040714443) (lf 1117018066946654304) (lf 16040714443) (lf 16040714443)) (node (lf 17248952529) (lf 7674584207470803320854) (lf 17248952529) (lf 17248952529))) (node (node (lf 12416393365) (lf 8043645190834743672856) (lf 12416393365) (lf 12416393365)) (node (lf 136901614297241) (lf 8412634131997808754742) (lf 136901614297241) (lf 136901614297241)) (node (lf 1098995421161226388) (lf 1103496267982045206) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3260675) (lf 8781560002974881234992) (lf 3260675) (lf 3260675)))) (node (node (node (lf 11074084997) (lf 3342703) (lf 11074084997) (lf 11074084997)) (node (lf 55528894275619) (lf 8486421093999130017820) (lf 55528894275619) (lf 55528894275619)) (node (lf 125907840311491) (lf 918844283602698312) (lf 125907840311491) (lf 125907840311491)) (node (lf 7181492323) (lf 7674521149379438624776) (lf 7181492323) (lf 7181492323))) (node (node (lf 647199) (lf 109958276907019) (lf 647199) (lf 647199)) (node (lf 24741830492172) (lf 8486421102795223040044) (lf 24741830492172) (lf 24741830492172)) (node (lf 120410282221763) (lf 8412697198885266473044) (lf 120410282221763) (lf 120410282221763)) (node (lf 1117024664420122824) (lf 7453250294686092181516) (lf 1117024664420122824) (lf 1117024664420122824))) (node (node (lf 86321931657363) (lf 1080990361923141643) (lf 86321931657363) (lf 86321931657363)) (node (lf 3557187619) (lf 8855355988668131672116) (lf 3557187619) (lf 3557187619)) (node (lf 101553310987325458780586000) (lf 1117024664284954724) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2023651) (lf 7674611231267590848538) (lf 2023651) (lf 2023651))) (node (node (lf 15944730714125) (lf 7822338305145354944536) (lf 15944730714125) (lf 15944730714125)) (node (lf 12752142490) (lf 8412724203990356328502) (lf 12752142490) (lf 12752142490)) (node (lf 1745097) (lf 1103478676869480486) (lf 1745097) (lf 1745097)) (node (lf 3162383) (lf 7674737355146901635140) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1368199) (lf 1080947482513244184) (lf 1368199) (lf 1368199)) (node (lf 15369412773) (lf 8486511165991677591580) (lf 15369412773) (lf 15369412773)) (node (lf 1630279) (lf 1008916274808094792) (lf 1630279) (lf 1630279)) (node (lf 15369789637) (lf 828755799051681800) (lf 15369789637) (lf 15369789637))) (node (node (lf 7600842271574581133446) (lf 136353133191244) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 3288719403) (lf 8855419034664868462636) (lf 3288719403) (lf 3288719403)) (node (lf 114912724082885) (lf 1035944469642133588) (lf 114912724082885) (lf 114912724082885)) (node (lf 62129856929895) (lf 7305586274501646270484) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 6641530511650192507012) (lf 131949851967499) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 101716973740181) (lf 1117012566435643444) (lf 101716973740181) (lf 101716973740181)) (node (lf 132506252353681) (lf 1103475376321282056) (lf 132506252353681) (lf 132506252353681)) (node (lf 16712130743) (lf 7674737337554715590692) (lf 16712130743) (lf 16712130743))) (node (node (lf 6375858207) (lf 981868288764755992) (lf 6375858207) (lf 6375858207)) (node (lf 12953575583) (lf 7822320312737077985344) (lf 12953575583) (lf 12953575583)) (node (lf 52232909840411) (lf 134703329247300) (lf 52232909840411) (lf 52232909840411)) (lf 3244315)))) (node (node (node (node (lf 1106053) (lf 3244337) (lf 1106053) (lf 1106053)) (node (lf 15101075613) (lf 7527046286976412385308) (lf 15101075613) (lf 15101075613)) (node (lf 1597507) (lf 8265123235300205346880) (lf 1597507) (lf 1597507)) (node (lf 69825364451359) (lf 5534653800828964536328) (lf 69825364451359) (lf 69825364451359))) (node (node (lf 1269899) (lf 136350984929291) (lf 1269899) (lf 1269899)) (node (lf 1515687) (lf 8264952087519248678956) (lf 1515687) (lf 1515687)) (node (lf 43985364615176) (lf 8412670172889455689804) (lf 43985364615176) (lf 43985364615176)) (node (lf 16577781959) (lf 8781532959386884407304) (lf 16577781959) (lf 16577781959))) (node (node (lf 5570207763) (lf 136354072313863) (lf 5570207763) (lf 5570207763)) (node (lf 8781505959783715651750) (lf 8264961099116549947444) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 5302214727) (lf 1035947768177016922) (lf 5302214727) (lf 5302214727)) (node (lf 62129856716849) (lf 7305793440084505690132) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1677885448) (lf 8855247886883911794712) (lf 1677885448) (lf 1677885448)) (node (lf 9076626847213796245654) (lf 1080962875072053300) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14698569923) (lf 1103512759985618956) (lf 14698569923) (lf 14698569923)) (node (lf 17249018081) (lf 936849888971980842) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 872488965) (lf 3195211) (lf 872488965) (lf 872488965)) (node (lf 11208532131) (lf 810733703289798684) (lf 11208532131) (lf 11208532131)) (node (lf 1613893) (lf 1117019164310814784) (lf 1613893) (lf 1613893)) (node (lf 1843423) (lf 7231790284410349322248) (lf 1843423) (lf 1843423))) (node (node (lf 112710479093893) (lf 1080963973643681803) (lf 112710479093893) (lf 112710479093893)) (node (lf 10994736874783047434250) (lf 864785694911365164) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 1712329) (lf 1026932872340865100) (lf 1712329) (lf 1712329)) (node (lf 2040039) (lf 7453151215494289850380) (lf 2040039) (lf 2040039))) (node (node (lf 29139004465171) (lf 123153758814219) (lf 29139004465171) (lf 29139004465171)) (node (lf 12953460909) (lf 8412616116499787612212) (lf 12953460909) (lf 12953460909)) (node (lf 8781650092566125297862) (lf 1035951068054077536) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 9445818464107209818288) (lf 7305703369191469744150) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 10404098780955983101962) (lf 8855301930079440338968) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 12416622745) (lf 8265096208204882935862) (lf 12416622745) (lf 12416622745)) (node (lf 1827015) (lf 1103489671180615706) (lf 1827015) (lf 1827015)) (node (lf 3178761) (lf 909834889216999492) (lf 3178761) (lf 3178761)))) (node (node (node (lf 13221601413) (lf 83571943604235) (lf 13221601413) (lf 13221601413)) (node (lf 10773348923200854310916) (lf 8043735265026314502172) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 112713432342661) (lf 8486457146985404858440) (lf 112713432342661) (lf 112713432342661)) (node (lf 15504023779) (lf 7010501413119470108680) (lf 15504023779) (lf 15504023779))) (node (node (lf 1302673) (lf 136352864755784) (lf 1302673) (lf 1302673)) (node (lf 130304007577771) (lf 918828890439909420) (lf 130304007577771) (lf 130304007577771)) (node (lf 981897982156300426) (lf 981901275455766612) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 60480320978986) (lf 891813890684928012) (lf 60480320978986) (lf 60480320978986))) (node (node (lf 117108525670547) (lf 136354878021734) (lf 117108525670547) (lf 117108525670547)) (node (lf 12148170915) (lf 8265096207105371308084) (lf 12148170915) (lf 12148170915)) (node (lf 114912858317001) (lf 126452293779558) (lf 114912858317001) (lf 114912858317001)) (node (lf 1859763) (lf 7674701303260138422298) (lf 1859763) (lf 1859763))) (node (node (lf 1946320908) (lf 8855355973274968883224) (lf 1946320908) (lf 1946320908)) (node (lf 1564735) (lf 8486529194683838267446) (lf 1564735) (lf 1564735)) (node (lf 2040033) (lf 1103492970520854566) (lf 2040033) (lf 2040033)) (node (lf 3293455) (lf 8191264204709729747014) (lf 3293455) (lf 3293455)))) (node (node (node (lf 40133852274697) (lf 864776894657298443) (lf 40133852274697) (lf 40133852274697)) (node (lf 8412526040113556504708) (lf 1008892086894460956) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 98531217785703672605851654) (lf 1026930673317609544) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15369543845) (lf 7231916385199915925512) (lf 15369543845) (lf 15369543845))) (node (node (lf 5435957261) (lf 1008922871206674443) (lf 5435957261) (lf 5435957261)) (node (lf 3154468903) (lf 1008900881645305900) (lf 3154468903) (lf 3154468903)) (node (lf 112713566560397) (lf 136353669791828) (lf 112713566560397) (lf 112713566560397)) (node (lf 62129856897071) (lf 7453223277486374420500) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 7822230220957683957892) (lf 16644137086) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1098979476296319124) (lf 1008905279691817012) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 8855446076609906966672) (lf 1103489669972656136) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 17249018103) (lf 828759099599880230) (lf 17249018103) (lf 17249018103))) (node (node (lf 1826975) (lf 8412724187497681911832) (lf 1826975) (lf 1826975)) (node (lf 1581121) (lf 8855337980866691924032) (lf 1581121) (lf 1581121)) (node (lf 51683154018330) (lf 134705074077790) (lf 51683154018330) (lf 51683154018330)) (lf 3195173))))) (node (node (node (node (node (lf 155653) (lf 3227943) (lf 155653) (lf 155653)) (node (lf 14966841503) (lf 8486529178191163850776) (lf 14966841503) (lf 14966841503)) (node (lf 106115691389105) (lf 8412634137495366893632) (lf 106115691389105) (lf 106115691389105)) (node (lf 122060489244874) (lf 1103490773510832196) (lf 122060489244874) (lf 122060489244874))) (node (node (lf 9740205143287027277830) (lf 1026906486007955484) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 10847144907794593103878) (lf 1026906485403975708) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 127007486173379) (lf 8855473093253559795784) (lf 127007486173379) (lf 127007486173379)) (node (lf 65428391780423) (lf 882806691161735176) (lf 65428391780423) (lf 65428391780423))) (node (node (lf 1187981) (lf 1080980467862077524) (lf 1187981) (lf 1187981)) (node (lf 7449600047) (lf 1026915281496997932) (lf 7449600047) (lf 7449600047)) (node (lf 130305886822541) (lf 8412724223781565628506) (lf 130305886822541) (lf 130305886822541)) (node (lf 69826438324271) (lf 7453250299084138692628) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 84022336846697872777953286) (lf 1116978479695626264) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 34638307581975) (lf 1026919678201331764) (lf 34638307581975) (lf 34638307581975)) (node (lf 5704933443) (lf 1103512759717183496) (lf 5704933443) (lf 5704933443)) (node (lf 2105589) (lf 891813892429758502) (lf 2105589) (lf 2105589)))) (node (node (node (lf 1138823) (lf 3309887) (lf 1138823) (lf 1138823)) (node (lf 1008893188419813520) (lf 8855211860285916020764) (lf 1008893188419813520) (lf 1008893188419813520)) (node (lf 6644392003) (lf 1117012567240949824) (lf 6644392003) (lf 6644392003)) (node (lf 123710025195679) (lf 7010393326728413020168) (lf 123710025195679) (lf 123710025195679))) (node (node (lf 42333143932933) (lf 954862086109429812) (lf 42333143932933) (lf 42333143932933)) (node (lf 1515685) (lf 8043600165833586163756) (lf 1515685) (lf 1515685)) (node (lf 14027399367) (lf 8265123241897275113548) (lf 14027399367) (lf 14027399367)) (node (lf 131407143297191) (lf 8781587002582412951560) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 10403094675) (lf 1026943867054456839) (lf 10403094675) (lf 10403094675)) (node (lf 62126769446929) (lf 7822284277342989189172) (lf 62126769446929) (lf 62126769446929)) (node (lf 7449862223) (lf 119855224012890) (lf 7449862223) (lf 7449862223)) (node (lf 16175194349) (lf 8191246162823429537812) (lf 16175194349) (lf 16175194349))) (node (node (lf 1253527) (lf 8043600154838469885976) (lf 1253527) (lf 1253527)) (node (lf 101717107974297) (lf 8412616117599299239990) (lf 101717107974297) (lf 101717107974297)) (node (lf 5704925204) (lf 1103490770289606676) (lf 5704925204) (lf 5704925204)) (node (lf 1157561459784024256) (lf 882806693846089776) (lf 1157561459784024256) (lf 1157561459784024256)))) (node (node (node (lf 2483134469) (lf 3244369) (lf 2483134469) (lf 2483134469)) (node (lf 12013854883) (lf 8265006121918684200988) (lf 12013854883) (lf 12013854883)) (node (lf 55531042054213) (lf 1080969472141819968) (lf 55531042054213) (lf 55531042054213)) (node (lf 2105569) (lf 8781316786604770230280) (lf 2105569) (lf 2105569))) (node (node (lf 7527046280383705464964) (lf 918844284206678088) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1417261) (lf 900814490588217388) (lf 1417261) (lf 1417261)) (node (lf 58829979623499) (lf 1080976068272013388) (lf 58829979623499) (lf 58829979623499)) (node (lf 16711983305) (lf 7674521151578461880332) (lf 16711983305) (lf 16711983305))) (node (node (lf 46732801155093) (lf 136354743484423) (lf 46732801155093) (lf 46732801155093)) (node (lf 132503030833297) (lf 900818889976905780) (lf 132503030833297) (lf 132503030833297)) (node (lf 53331750395977) (lf 1080987064327864416) (lf 53331750395977) (lf 53331750395977)) (node (lf 811059) (lf 7305766419586253045782) (lf 811059) (lf 811059))) (node (node (lf 10537361555) (lf 8265042148516679974936) (lf 10537361555) (lf 10537361555)) (node (lf 16711622809) (lf 954863185017077814) (lf 16711622809) (lf 16711622809)) (node (lf 2023575) (lf 134702523777060) (lf 2023575) (lf 2023575)) (node (lf 3326217) (lf 936857586492899398) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1105927) (lf 16644104203) (lf 1105927) (lf 1105927)) (node (lf 99517413499043) (lf 1117009266290098204) (lf 99517413499043) (lf 99517413499043)) (node (lf 125908377182341) (lf 8265123239698251857992) (lf 125908377182341) (lf 125908377182341)) (node (lf 1035953273856082082) (lf 6494001586253917896712) (lf 1035953273856082082) (lf 1035953273856082082))) (node (node (lf 1695883) (lf 1026932874287022156) (lf 1695883) (lf 1695883)) (node (lf 130303739076749) (lf 954857686116761644) (lf 130303739076749) (lf 130303739076749)) (node (lf 44535388921869) (lf 1117015867118059604) (lf 44535388921869) (lf 44535388921869)) (node (lf 16175177933) (lf 7305793435686459179020) (lf 16175177933) (lf 16175177933))) (node (node (lf 99516071190661) (lf 16643866635) (lf 99516071190661) (lf 99516071190661)) (node (lf 1466531) (lf 1117009267900710964) (lf 1466531) (lf 1466531)) (node (lf 123709085556937) (lf 16644030570) (lf 123709085556937) (lf 123709085556937)) (node (lf 2007253) (lf 7305676355290286866468) (lf 2007253) (lf 2007253))) (node (node (lf 86321998758028) (lf 954846691000483864) (lf 86321998758028) (lf 86321998758028)) (node (lf 69823216672799) (lf 1035927978309894198) (lf 69823216672799) (lf 69823216672799)) (node (lf 15101239497) (lf 1103489672657010736) (lf 15101239497) (lf 15101239497)) (lf 3211543)))) (node (node (node (node (lf 155659) (lf 3162411) (lf 155659) (lf 155659)) (node (lf 12953313433) (lf 1026904286380720152) (lf 12953313433) (lf 12953313433)) (node (lf 141300197744817) (lf 8265096213702441074752) (lf 141300197744817) (lf 141300197744817)) (node (lf 999919527894007962) (lf 1103492972668338246) (lf 999919527894007962) (lf 999919527894007962))) (node (node (lf 7379382255801213173892) (lf 136349911932956) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 15503646887) (lf 136349911695388) (lf 15503646887) (lf 15503646887)) (node (lf 1646665) (lf 136352864485448) (lf 1646665) (lf 1646665)) (node (lf 531485236082262054) (lf 999900281473581064) (lf 531485236082262054) (lf 531485236082262054))) (node (node (lf 14026940553) (lf 116557293273172) (lf 14026940553) (lf 14026940553)) (node (lf 16040468655) (lf 94566456573996) (lf 16040468655) (lf 16040468655)) (node (lf 1062962225558880396) (lf 1117015867520712794) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 131957436235982) (lf 7674638249566820237332) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 100615985504407) (lf 1116987275788779544) (lf 100615985504407) (lf 100615985504407)) (node (lf 135802505339063) (lf 8855473082258443518004) (lf 135802505339063) (lf 135802505339063)) (node (lf 1745107) (lf 1103473177566429196) (lf 1745107) (lf 1745107)) (node (lf 69826975227999) (lf 1071957877524906022) (lf 69826975227999) (lf 69826975227999)))) (node (node (node (lf 1204363) (lf 3162439) (lf 1204363) (lf 1204363)) (node (lf 1008911880117485712) (lf 7822230220953321111580) (lf 1008911880117485712) (lf 1008911880117485712)) (node (lf 15235326147) (lf 1008911876761583680) (lf 15235326147) (lf 15235326147)) (node (lf 1843297) (lf 7674476113383164837896) (lf 1843297) (lf 1843297))) (node (node (lf 81000834017446539126980612) (lf 98963160465419) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1450121) (lf 7379562415175108132908) (lf 1450121) (lf 1450121)) (node (lf 13490512009) (lf 1117012568046256204) (lf 13490512009) (lf 13490512009)) (node (lf 16711999717) (lf 6124985642184786214924) (lf 16711999717) (lf 16711999717))) (node (node (lf 12013723795) (lf 123152416636939) (lf 12013723795) (lf 12013723795)) (node (lf 11216124835161333661712) (lf 8855301945472603127860) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 16040730831) (lf 8486529217773582450784) (lf 16040730831) (lf 16040730831)) (node (lf 16175177937) (lf 7305604289999667413014) (lf 16175177937) (lf 16175177937))) (node (node (lf 12416393365) (lf 1116992773347000344) (lf 12416393365) (lf 12416393365)) (node (lf 136902151184567) (lf 1117002670965063734) (lf 136902151184567) (lf 136902151184567)) (node (lf 14295916693) (lf 134702523662358) (lf 14295916693) (lf 14295916693)) (node (lf 3219847) (lf 7305793455477668479024) (lf 3219847) (lf 3219847)))) (node (node (node (lf 4630814725) (lf 3342687) (lf 4630814725) (lf 4630814725)) (node (lf 8338730055520019054755) (lf 900805694495195164) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 112713432342723) (lf 8486421118188385828936) (lf 112713432342723) (lf 112713432342723)) (node (lf 7181475939) (lf 828744803935240200) (lf 7181475939) (lf 7181475939))) (node (node (lf 385035) (lf 1026930675263766600) (lf 385035) (lf 385035)) (node (lf 26941055082509) (lf 7822338316140471222316) (lf 26941055082509) (lf 26941055082509)) (node (lf 99740291233317385788735498) (lf 1080976069211586636) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 2040049) (lf 6494001588452941152268) (lf 2040049) (lf 2040049))) (node (node (lf 83417800140907063963435012) (lf 125352782102539) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 8855301943827497320592) (lf 8412634130898297126964) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 53331750363153) (lf 1080989262411546724) (lf 53331750363153) (lf 53331750363153)) (node (lf 2007267) (lf 7674737329858134196246) (lf 2007267) (lf 2007267))) (node (node (lf 14698111123) (lf 8855337958876459368472) (lf 14698111123) (lf 14698111123)) (node (lf 12819194011) (lf 981884781439172662) (lf 12819194011) (lf 12819194011)) (node (lf 14966907031) (lf 1103496268921569316) (lf 14966907031) (lf 14966907031)) (node (lf 3260685) (lf 999913478834339920) (lf 3260685) (lf 3260685)))) (node (node (node (lf 581639) (lf 918817895927611416) (lf 581639) (lf 581639)) (node (lf 11611185285) (lf 981870487788011548) (lf 11611185285) (lf 11611185285)) (node (lf 8412670170696942895236) (lf 1117012567777820744) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 55531914428452) (lf 7453232278088559411208) (lf 55531914428452) (lf 55531914428452))) (node (node (lf 1433759) (lf 1080976068271767563) (lf 1433759) (lf 1433759)) (node (lf 1062944631225090188) (lf 8265123224305089069100) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 43985633099788) (lf 8855464092651374805076) (lf 43985633099788) (lf 43985633099788)) (node (lf 15906480301) (lf 8781559983183671934988) (lf 15906480301) (lf 15906480301))) (node (node (lf 117108525670533) (lf 136355549077616) (lf 117108525670533) (lf 117108525670533)) (node (lf 3557179412) (lf 8486484157588052852788) (lf 3557179412) (lf 3557179412)) (node (lf 123709085556881) (lf 1103464381204840456) (lf 123709085556881) (lf 123709085556881)) (node (lf 8523800631) (lf 936849888569327652) (lf 8523800631) (lf 8523800631))) (node (node (lf 6375596059) (lf 8265123213309972791320) (lf 6375596059) (lf 6375596059)) (node (lf 11732696719070564040734) (lf 1117024661197946934) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 14295834777) (lf 1103503966308384816) (lf 14295834777) (lf 14295834777)) (lf 3326231)))) (node (node (node (node (lf 548883) (lf 3309867) (lf 548883) (lf 548883)) (node (lf 15100780697) (lf 1080947481909264408) (lf 15100780697) (lf 15100780697)) (node (lf 17248559289) (lf 8855392024062220468288) (lf 17248559289) (lf 17248559289)) (node (lf 69825498701903) (lf 1103503968455868496) (lf 69825498701903) (lf 69825498701903))) (node (node (lf 352267) (lf 900814488306286599) (lf 352267) (lf 352267)) (node (lf 1368229) (lf 7084360466799689891884) (lf 1368229) (lf 1368229)) (node (lf 44535120437257) (lf 136352864649288) (lf 44535120437257) (lf 44535120437257)) (node (lf 16577847527) (lf 7453367386077380771848) (lf 16577847527) (lf 16577847527))) (node (node (lf 1204243) (lf 1080983766396960858) (lf 1204243) (lf 1204243)) (node (lf 12819226791) (lf 7379517383576880857140) (lf 12819226791) (lf 12819226791)) (node (lf 5436465223) (lf 8855464095949909688410) (lf 5436465223) (lf 5436465223)) (node (lf 1080995317645164718) (lf 1071957876316946452) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 6715326495144419672198) (lf 7822230218754297856024) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 7010591510958326464662) (lf 136351522308148) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1794259) (lf 1103490769752735756) (lf 1794259) (lf 1794259)) (node (lf 69826907979838) (lf 8781559997477323096102) (lf 69826907979838) (lf 69826907979838)))) (node (node (node (lf 1597587) (lf 3293511) (lf 1597587) (lf 1597587)) (node (lf 3422855203) (lf 810733701947621404) (lf 3422855203) (lf 3422855203)) (node (lf 14161633475) (lf 1117018064799170624) (lf 14161633475) (lf 14161633475)) (node (lf 794704) (lf 6124985639985762959368) (lf 794704) (lf 794704))) (node (node (lf 112710479126669) (lf 900819990092513334) (lf 112710479126669) (lf 112710479126669)) (node (lf 58826892337187) (lf 864785693569187884) (lf 58826892337187) (lf 58826892337187)) (node (lf 1646789) (lf 1117015866581188684) (lf 1646789) (lf 1646789)) (node (lf 16175128777) (lf 7010429357724455305228) (lf 16175128777) (lf 16175128777))) (node (node (lf 7748434236364146507923) (lf 136354475335776) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12953460911) (lf 7822320306140008218676) (lf 12953460911) (lf 12953460911)) (node (lf 14966972615) (lf 1026943868799320160) (lf 14966972615) (lf 14966972615)) (node (lf 17248952497) (lf 828753600967917590) (lf 17248952497) (lf 17248952497))) (node (node (lf 1253513) (lf 8265006119719660945432) (lf 1253513) (lf 1253513)) (node (lf 12953526453) (lf 918834386655871030) (lf 12953526453) (lf 12953526453)) (node (lf 1827027) (lf 1103512760656707606) (lf 1827027) (lf 1827027)) (node (lf 3285391) (lf 891817192172601406) (lf 3285391) (lf 3285391)))) (node (node (node (lf 13221568645) (lf 3252619) (lf 13221568645) (lf 13221568645)) (node (lf 55528894341157) (lf 918820093004709916) (lf 55528894341157) (lf 55528894341157)) (node (lf 125908377182403) (lf 8043735289215570313288) (lf 125908377182403) (lf 125908377182403)) (node (lf 6913024067) (lf 828747002958528520) (lf 6913024067) (lf 6913024067))) (node (node (lf 81605370723245044590002182) (lf 1080973870792310856) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 26391299260428) (lf 918828889097732140) (lf 26391299260428) (lf 26391299260428)) (node (lf 120410416439491) (lf 981901274113589332) (lf 120410416439491) (lf 120410416439491)) (node (lf 61030076801099) (lf 828759097855049740) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 99516071190675) (lf 136354877718535) (lf 99516071190675) (lf 99516071190675)) (node (lf 3557187603) (lf 1117004869854134324) (lf 3557187603) (lf 3557187603)) (node (lf 101553901283135817486237712) (lf 1080989263351119972) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 2023635) (lf 882806692369694746) (lf 2023635) (lf 2023635))) (node (node (lf 1946370068) (lf 8043699234030272217112) (lf 1946370068) (lf 1946370068)) (node (lf 12752076954) (lf 1008906379203444790) (lf 12752076954) (lf 12752076954)) (node (lf 2040021) (lf 134702523793446) (lf 2040021) (lf 2040021)) (node (lf 3211535) (lf 8191246189211708604484) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1630343) (lf 136349643497496) (lf 1630343) (lf 1630343)) (node (lf 99517413499013) (lf 1008892085552283676) (lf 99517413499013) (lf 99517413499013)) (node (lf 56629748359235) (lf 1117015866312753224) (lf 56629748359235) (lf 56629748359235)) (node (lf 125909316706469) (lf 7231889363602151653384) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 1187857) (lf 112158642372619) (lf 1187857) (lf 1187857)) (node (lf 3288719399) (lf 1117012565898772524) (lf 3288719399) (lf 3288719399)) (node (lf 130306155323595) (lf 1117019165652992084) (lf 130306155323595) (lf 130306155323595)) (node (lf 69826572574827) (lf 7674521155976508391444) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 7822122132367603810436) (lf 16644030471) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 99517816152213) (lf 981883683269722164) (lf 99517816152213) (lf 99517816152213)) (node (lf 8855446076609906966728) (lf 1103478674856214536) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 2023655) (lf 8781587017975575740452) (lf 2023655) (lf 2023655))) (node (node (lf 1302683) (lf 8855419023669752184856) (lf 1302683) (lf 1302683)) (node (lf 12819292335) (lf 8043681241621995257920) (lf 12819292335) (lf 12819292335)) (node (lf 50033349713947) (lf 134703463465030) (lf 50033349713947) (lf 50033349713947)) (lf 3277083)))) (node (node (node (node (lf 1138821) (lf 3309873) (lf 1138821) (lf 1138821)) (node (lf 12953264273) (lf 7822194192156302082076) (lf 12953264273) (lf 12953264273)) (node (lf 4765294659) (lf 8412697187890150195264) (lf 4765294659) (lf 4765294659)) (node (lf 12913153249393756454942) (lf 6051162634893771505672) (lf 12913153249393756454942) (lf 12913153249393756454942))) (node (node (lf 1400971) (lf 136350985707564) (lf 1400971) (lf 1400971)) (node (lf 1368201) (lf 8412526040109193527340) (lf 1368201) (lf 1368201)) (node (lf 114912455614661) (lf 954875278302806092) (lf 114912455614661) (lf 114912455614661)) (node (lf 15503777959) (lf 7453376393276635529224) (lf 15503777959) (lf 15503777959))) (node (node (lf 1812127763) (lf 136354072682586) (lf 1812127763) (lf 1812127763)) (node (lf 1450033) (lf 8412535051706494795828) (lf 1450033) (lf 1450033)) (node (lf 6375989323) (lf 8855473103149164445786) (lf 6375989323) (lf 6375989323)) (node (lf 7584202832) (lf 7674728321559367811092) (lf 7584202832) (lf 7584202832))) (node (node (lf 10268893333) (lf 1116991673835356184) (lf 10268893333) (lf 10268893333)) (node (lf 9076653869361651826838) (lf 136351522471988) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14698569875) (lf 1103472078591655956) (lf 14698569875) (lf 14698569875)) (node (lf 17249018049) (lf 7305793452179133595690) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 1409359877) (lf 3244363) (lf 1409359877) (lf 1409359877)) (node (lf 11476967587) (lf 8043600157037493141532) (lf 11476967587) (lf 11476967587)) (node (lf 55530505150531) (lf 1080969471202246720) (lf 55530505150531) (lf 55530505150531)) (node (lf 15101321425) (lf 7305577260705321746440) (lf 15101321425) (lf 15101321425))) (node (node (lf 112711552835717) (lf 136351656763446) (lf 112711552835717) (lf 112711552835717)) (node (lf 11745468587) (lf 8043681230626878980140) (lf 11745468587) (lf 11745468587)) (node (lf 14027399305) (lf 8855464088253328293964) (lf 14027399305) (lf 14027399305)) (node (lf 1892553) (lf 7674512144379207122956) (lf 1892553) (lf 1892553))) (node (node (lf 46732801122323) (lf 1035953265466703883) (lf 46732801122323) (lf 46732801122323)) (node (lf 11879686289) (lf 8486403092794760036404) (lf 11879686289) (lf 11879686289)) (node (lf 1712209) (lf 1080987063388291168) (lf 1712209) (lf 1712209)) (node (lf 974947) (lf 7674638250666331865110) (lf 974947) (lf 974947))) (node (node (lf 85232590831888008332066826) (lf 1116998270905221144) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 16711622837) (lf 8412670160794827784246) (lf 16711622837) (lf 16711622837)) (node (lf 2023647) (lf 1103492969715548186) (lf 2023647) (lf 2023647)) (node (lf 3211529) (lf 936856486981271620) (lf 3211529) (lf 3211529)))) (node (node (node (lf 11074183301) (lf 100064618266635) (lf 11074183301) (lf 11074183301)) (node (lf 10773348927598900822020) (lf 8412670146501176623132) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 125908377215173) (lf 954873079279550536) (lf 125908377215173) (lf 125908377215173)) (node (lf 15369789635) (lf 7231862342004387381256) (lf 15369789635) (lf 15369789635))) (node (node (lf 1433745) (lf 109960223506504) (lf 1433745) (lf 1433745)) (node (lf 95119232770189) (lf 8043735273822407524396) (lf 95119232770189) (lf 95119232770189)) (node (lf 981896882577490058) (lf 8412724220483030745172) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 60480320782378) (lf 909828289194442764) (lf 60480320782378) (lf 60480320782378))) (node (node (lf 117110136283283) (lf 126452293746699) (lf 117110136283283) (lf 117110136283283)) (node (lf 12148170899) (lf 8412670159695316156468) (lf 12148170899) (lf 12148170899)) (node (lf 123709085573325) (lf 1117024664419172454) (lf 123709085573325) (lf 123709085573325)) (node (lf 1728691) (lf 7305793443383040573466) (lf 1728691) (lf 1728691))) (node (node (lf 10537361557) (lf 1117004867975086104) (lf 10537361557) (lf 10537361557)) (node (lf 35738356211759) (lf 1026920777712959542) (lf 35738356211759) (lf 35738356211759)) (node (lf 1843353) (lf 1103496269055787046) (lf 1843353) (lf 1843353)) (node (lf 3326223) (lf 8191291226307494019142) (lf 3326223) (lf 3326223)))) (node (node (node (lf 9739988966106397196292) (lf 900805696441352220) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1368103) (lf 8486529180390187106332) (lf 1368103) (lf 1368103)) (node (lf 12027736542807803314182) (lf 8855464086054305038408) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 130307497435301) (lf 7305703361494888349704) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 3288473609) (lf 1026937272333533268) (lf 3288473609) (lf 3288473609)) (node (lf 4228243499) (lf 1117015864433705004) (lf 4228243499) (lf 4228243499)) (node (lf 130305886871693) (lf 116556689129556) (lf 130305886871693) (lf 130305886871693)) (node (lf 69826572574799) (lf 7674584206371291693076) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 7822230220957885309060) (lf 8043483061248158040088) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1098977826827436180) (lf 8855446060660679245876) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 8855446076609906933904) (lf 1103490769484300296) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 2040055) (lf 7305703377987562766374) (lf 2040055) (lf 2040055))) (node (node (lf 10671579287) (lf 1008889886529028120) (lf 10671579287) (lf 10671579287)) (node (lf 4362584112) (lf 1117002671636152384) (lf 4362584112) (lf 4362584112)) (node (lf 50033282596890) (lf 134706147819630) (lf 50033282596890) (lf 50033282596890)) (lf 3227941))))) (node (node (node (node (node (lf 286725) (lf 3260711) (lf 286725) (lf 286725)) (node (lf 10671595673) (lf 1026904285038542872) (lf 10671595673) (lf 10671595673)) (node (lf 12953575609) (lf 8855355995265201438784) (lf 12953575609) (lf 12953575609)) (node (lf 122060489244826) (lf 1103496271069052996) (lf 122060489244826) (lf 122060489244826))) (node (node (lf 10268778629) (lf 85770967531548) (lf 10268778629) (lf 10268778629)) (node (lf 10847144912193109417990) (lf 1035913683316555804) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 15503777987) (lf 1117019164847685704) (lf 15503777987) (lf 15503777987)) (node (lf 61029808136231) (lf 891813890416492552) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 11879456909) (lf 136353669611527) (lf 11879456909) (lf 11879456909)) (node (lf 11879702699) (lf 1117019162968637484) (lf 11879702699) (lf 11879702699)) (node (lf 1062963875027697860) (lf 8486511200076538052698) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 110620845065368920025317422) (lf 828759098391920660) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 10256524826167014998022) (lf 7084324427007554584600) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 101717107957911) (lf 8855464075059188760628) (lf 101717107957911) (lf 101717107957911)) (node (lf 5704933395) (lf 1103463281961631756) (lf 5704933395) (lf 5704933395)) (node (lf 2105581) (lf 909828290939273254) (lf 2105581) (lf 2105581)))) (node (node (node (lf 1204359) (lf 3350935) (lf 1204359) (lf 1204359)) (node (lf 1008911880251736216) (lf 1116987276057215004) (lf 1008911880251736216) (lf 1008911880251736216)) (node (lf 13356277955) (lf 981890280339488832) (lf 13356277955) (lf 13356277955)) (node (lf 14967070927) (lf 7231754255613330292744) (lf 14967070927) (lf 14967070927))) (node (node (lf 42334217805837) (lf 1026919680147488820) (lf 42334217805837) (lf 42334217805837)) (node (lf 1351817) (lf 8486322023603420708908) (lf 1351817) (lf 1351817)) (node (lf 114912455614601) (lf 8412697194487219961932) (lf 114912455614601) (lf 114912455614601)) (node (lf 135805189808295) (lf 5534689831825006821388) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 12013707411) (lf 1026943869403299936) (lf 12013707411) (lf 12013707411)) (node (lf 11215908654132681342992) (lf 8043645206227906461748) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 14027448523) (lf 1117024663613866074) (lf 14027448523) (lf 14027448523)) (node (lf 17248952559) (lf 7674755343157132083220) (lf 17248952559) (lf 17248952559))) (node (node (lf 10268893321) (lf 8412535036313332006936) (lf 10268893321) (lf 10268893321)) (node (lf 136901614297269) (lf 8486403093894271664182) (lf 136901614297269) (lf 136901614297269)) (node (lf 46734747664404) (lf 1103496267847827476) (lf 46734747664404) (lf 46734747664404)) (node (lf 3162371) (lf 891813893100847152) (lf 3162371) (lf 3162371)))) (node (node (node (lf 4630618117) (lf 3342673) (lf 4630618117) (lf 4630618117)) (node (lf 15235080355) (lf 864776897476165660) (lf 15235080355) (lf 15235080355)) (node (lf 55531042086981) (lf 136352327778368) (lf 55531042086981) (lf 55531042086981)) (node (lf 17248821457) (lf 6051207670890045292552) (lf 17248821457) (lf 17248821457))) (node (node (lf 7527046286980976582794) (lf 954873081225707592) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 26941055131685) (lf 8855337969871575646252) (lf 26941055131685) (lf 26941055131685)) (node (lf 58829979639883) (lf 136353132920908) (lf 58829979639883) (lf 58829979639883)) (node (lf 2040037) (lf 6272586616372495335436) (lf 2040037) (lf 2040037))) (node (node (lf 29139004465157) (lf 136354743771236) (lf 29139004465157) (lf 29139004465157)) (node (lf 12953460881) (lf 7822338320538517733428) (lf 12953460881) (lf 12953460881)) (node (lf 62127843418185) (lf 136354475262048) (lf 62127843418185) (lf 62127843418185)) (node (lf 679987) (lf 7305793441184017317910) (lf 679987) (lf 679987))) (node (node (lf 120407060603027) (lf 8412616101106624823320) (lf 120407060603027) (lf 120407060603027)) (node (lf 9150449853405433594008) (lf 8265123229802647207990) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 14967005383) (lf 1103489671851704356) (lf 14967005383) (lf 14967005383)) (node (lf 3178765) (lf 999907981276201030) (lf 3178765) (lf 3178765)))) (node (node (node (lf 73735) (lf 702645113813434392) (lf 73735) (lf 73735)) (node (lf 125905692565667) (lf 954848891365916700) (lf 125905692565667) (lf 125905692565667)) (node (lf 8412670172896167502018) (lf 8412697192288196706376) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1876069) (lf 828753600028393480) (lf 1876069) (lf 1876069))) (node (node (lf 1302663) (lf 1026932871938015243) (lf 1302663) (lf 1302663)) (node (lf 792728653582860428) (lf 8855392013067104190508) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 42336231399437) (lf 1008922873220038740) (lf 42336231399437) (lf 42336231399437)) (node (lf 16175177901) (lf 7674728317161321299980) (lf 16175177901) (lf 16175177901))) (node (node (lf 117108257235077) (lf 16644137066) (lf 117108257235077) (lf 117108257235077)) (node (lf 1466515) (lf 954862085505450036) (lf 1466515) (lf 1466515)) (node (lf 132505178579145) (lf 136355549003888) (lf 132505178579145) (lf 132505178579145)) (node (lf 2007221) (lf 855785095276511268) (lf 2007221) (lf 2007221))) (node (node (lf 1302559) (lf 8855392002071987912728) (lf 1302559) (lf 1302559)) (node (lf 11732417495893667069982) (lf 1080963973644107830) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 16711950549) (lf 1103490772168654896) (lf 16711950549) (lf 16711950549)) (lf 3227927)))) (node (node (node (node (lf 286731) (lf 3195179) (lf 286731) (lf 286731)) (node (lf 15101075615) (lf 1117019161626460184) (lf 15101075615) (lf 15101075615)) (node (lf 17248559295) (lf 8412670166292385923136) (lf 17248559295) (lf 17248559295)) (node (lf 1826911) (lf 1103496271203270726) (lf 1826911) (lf 1826911))) (node (node (lf 1138699) (lf 136349911056395) (lf 1138699) (lf 1138699)) (node (lf 127005875298467) (lf 85770363551772) (lf 127005875298467) (lf 127005875298467)) (node (lf 44535120453701) (lf 109959619362888) (lf 44535120453701) (lf 44535120453701)) (node (lf 16040911075) (lf 1071957875511640072) (lf 16040911075) (lf 16040911075))) (node (node (lf 1450129) (lf 116556688949259) (lf 1450129) (lf 1450129)) (node (lf 11745452199) (lf 1117024660526858284) (lf 11745452199) (lf 11745452199)) (node (lf 1062963875027648652) (lf 1008926171754922074) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 131957436235950) (lf 882806691967041556) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 12282175639) (lf 774702707247513624) (lf 12282175639) (lf 12282175639)) (node (lf 101717107859607) (lf 1117019163505508404) (lf 101717107859607) (lf 101717107859607)) (node (lf 14698586323) (lf 1103478675124649996) (lf 14698586323) (lf 14698586323)) (node (lf 69826438225983) (lf 7305793449980110340134) (lf 69826438225983) (lf 69826438225983)))) (node (node (node (lf 1335435) (lf 3211591) (lf 1335435) (lf 1335435)) (node (lf 1335331) (lf 8043591149838238384156) (lf 1335331) (lf 1335331)) (node (lf 13624729795) (lf 1117015865775882304) (lf 13624729795) (lf 13624729795)) (node (lf 6510329936) (lf 8190984947447971807240) (lf 6510329936) (lf 6510329936))) (node (node (lf 81000834017453136196747268) (lf 1080962874132037643) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 1515657) (lf 7822284272944942678060) (lf 1515657) (lf 1515657)) (node (lf 14027399365) (lf 981896877409255500) (lf 14027399365) (lf 14027399365)) (node (lf 15504023753) (lf 6272559594774731063308) (lf 15504023753) (lf 15504023753))) (node (node (lf 14161207443) (lf 1080987064931844192) (lf 14161207443) (lf 14161207443)) (node (lf 11879702701) (lf 1116998272784269364) (lf 11879702701) (lf 11879702701)) (node (lf 13893198023) (lf 1026943867457142880) (lf 13893198023) (lf 13893198023)) (node (lf 16175177905) (lf 828752501456273430) (lf 16175177905) (lf 16175177905))) (node (node (lf 1253525) (lf 819738703521300504) (lf 1253525) (lf 1253525)) (node (lf 12416639129) (lf 900819989488533558) (lf 12416639129) (lf 12416639129)) (node (lf 117112149942421) (lf 1103489670912180246) (lf 117112149942421) (lf 117112149942421)) (node (lf 3227907) (lf 7674728336952530599984) (lf 3227907) (lf 3227907)))) (node (node (node (lf 9463472261) (lf 3285391) (lf 9463472261) (lf 9463472261)) (node (lf 1351717) (lf 1117002669220233244) (lf 1351717) (lf 1351717)) (node (lf 117111478853827) (lf 918844282260521032) (lf 117111478853827) (lf 117111478853827)) (node (lf 6778806339) (lf 7231799291609604079624) (lf 6778806339) (lf 6778806339))) (node (node (lf 385031) (lf 1035937874518523976) (lf 385031) (lf 385031)) (node (lf 26391299309604) (lf 8043699245025388494892) (lf 26391299309604) (lf 26391299309604)) (node (lf 113813212455107) (lf 136353133084748) (lf 113813212455107) (lf 113813212455107)) (node (lf 1974473) (lf 828753600296828940) (lf 1974473) (lf 1974473))) (node (node (lf 83418980732527781374738436) (lf 126450951569419) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1466419) (lf 8486421107193269551156) (lf 1466419) (lf 1466419)) (node (lf 62127843385361) (lf 136354743533668) (lf 62127843385361) (lf 62127843385361)) (node (lf 2007251) (lf 8191246163922941165590) (lf 2007251) (lf 2007251))) (node (node (lf 8043492070650799079562) (lf 1117002668951797784) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 12013887643) (lf 8855419040162426601526) (lf 12013887643) (lf 12013887643)) (node (lf 1108007568218308758) (lf 1103503965503078436) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 3293453) (lf 1071971072872398928) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1122439) (lf 954846692946640920) (lf 1122439) (lf 1122439)) (node (lf 15369347237) (lf 1117012564825030684) (lf 15369347237) (lf 15369347237)) (node (lf 8412670172895966150788) (lf 981894678385999944) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 6778552356) (lf 7674593206973476683784) (lf 6778552356) (lf 6778552356))) (node (node (lf 1695903) (lf 136353133158476) (lf 1695903) (lf 1695903)) (node (lf 1062946280693858444) (lf 8412697176895033917484) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 42336164282380) (lf 1117018066141347924) (lf 42336164282380) (lf 42336164282380)) (node (lf 1080994217999302828) (lf 8781587004781436207116) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 117110136348821) (lf 136355548889099) (lf 117110136348821) (lf 117110136348821)) (node (lf 29140413874196) (lf 981883681927544884) (lf 29140413874196) (lf 29140413874196)) (node (lf 132505178579089) (lf 1103472077786349576) (lf 132505178579089) (lf 132505178579089)) (node (lf 7986798647) (lf 7305793448880598712356) (lf 7986798647) (lf 7986798647))) (node (node (lf 4228112407) (lf 8412697165899917639704) (lf 4228112407) (lf 4228112407)) (node (lf 12953575607) (lf 136351656689718) (lf 12953575607) (lf 12953575607)) (node (lf 1117015867118911640) (lf 1103512762401538096) (lf 1117015867118911640) (lf 1117015867118911640)) (lf 3162395)))) (node (node (node (node (lf 548899) (lf 3178801) (lf 548899) (lf 548899)) (node (lf 12953297041) (lf 136349643423768) (lf 12953297041) (lf 12953297041)) (node (lf 17248559281) (lf 1117009268706017344) (lf 17248559281) (lf 17248559281)) (node (lf 69825498701855) (lf 1103512765488545886) (lf 69825498701855) (lf 69825498701855))) (node (node (lf 614411) (lf 94565113888779) (lf 614411) (lf 614411)) (node (lf 12416589991) (lf 7379508371979579588652) (lf 12416589991) (lf 12416589991)) (node (lf 43985364631620) (lf 8043735291414593568844) (lf 43985364631620) (lf 43985364631620)) (node (lf 16040911047) (lf 7674728314962298044424) (lf 16040911047) (lf 16040911047))) (node (node (lf 1543675923) (lf 1080983764853276683) (lf 1543675923) (lf 1543675923)) (node (lf 16040452263) (lf 7822239241346715402292) (lf 16040452263) (lf 16040452263)) (node (lf 6376005711) (lf 1117018066544001114) (lf 6376005711) (lf 6376005711)) (node (lf 131407076245678) (lf 7305766418486741418004) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 1253401) (lf 8043591147639215128600) (lf 1253401) (lf 1253401)) (node (lf 9076653869361651925158) (lf 98964503085108) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1728707) (lf 1103492968776024076) (lf 1728707) (lf 1728707)) (node (lf 69826371108926) (lf 882806693443436586) (lf 69826371108926) (lf 69826371108926)))) (node (node (node (lf 1597603) (lf 3342663) (lf 1597603) (lf 1597603)) (node (lf 6644080675) (lf 8855247889082935050268) (lf 6644080675) (lf 6644080675)) (node (lf 15235375299) (lf 1026926276613275712) (lf 15235375299) (lf 15235375299)) (node (lf 15101321425) (lf 6493920521460625080328) (lf 15101321425) (lf 15101321425))) (node (node (lf 112711552868493) (lf 1008906381149601846) (lf 112711552868493) (lf 112711552868493)) (node (lf 10994466657705893576714) (lf 8855301941074556616748) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 13490495625) (lf 1008918475173527628) (lf 13490495625) (lf 13490495625)) (node (lf 1974503) (lf 7231790286609372577804) (lf 1974503) (lf 1974503))) (node (node (lf 1220629) (lf 136354475016203) (lf 1220629) (lf 1220629)) (node (lf 16174686383) (lf 8043681235024925491252) (lf 16174686383) (lf 16174686383)) (node (lf 16040714439) (lf 1035951066711900256) (lf 16040714439) (lf 16040714439)) (node (lf 16174948529) (lf 7305658333195195957270) (lf 16174948529) (lf 16174948529))) (node (node (lf 1515673) (lf 8486367048604578218008) (lf 1515673) (lf 1515673)) (node (lf 106115288703129) (lf 1117004869988352054) (lf 106115288703129) (lf 106115288703129)) (node (lf 1728711) (lf 1103478676064174106) (lf 1728711) (lf 1728711)) (node (lf 3318163) (lf 936853188446388286) (lf 3318163) (lf 3318163)))) (node (node (node (lf 10000375941) (lf 3187075) (lf 10000375941) (lf 10000375941)) (node (lf 55528894275589) (lf 1117004868243521564) (lf 55528894275589) (lf 55528894275589)) (node (lf 117111747322053) (lf 8265096218100487585864) (lf 117111747322053) (lf 117111747322053)) (node (lf 7181459523) (lf 7305604282303086018568) (lf 7181459523) (lf 7181459523))) (node (node (lf 1187979) (lf 136352864206855) (lf 1187979) (lf 1187979)) (node (lf 97318390292645) (lf 8855355984270085161004) (lf 97318390292645) (lf 97318390292645)) (node (lf 8043708269824413548682) (lf 8855419056655101018196) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 61030076604459) (lf 7674638245168773726220) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 117108257235091) (lf 136354877988966) (lf 117108257235091) (lf 117108257235091)) (node (lf 12282405043) (lf 918833288486420532) (lf 12282405043) (lf 12282405043)) (node (lf 101553901350691461298487312) (lf 136354743697508) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 2023603) (lf 891813891624452122) (lf 2023603) (lf 2023603))) (node (node (lf 1946370060) (lf 8265060162915189489688) (lf 1946370060) (lf 1946370060)) (node (lf 11946770586) (lf 8855446061760190873654) (lf 11946770586) (lf 11946770586)) (node (lf 1745049) (lf 1103489671985922086) (lf 1745049) (lf 1745049)) (node (lf 3244303) (lf 8191291225207982391364) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1122313) (lf 774704900767711243) (lf 1122313) (lf 1122313)) (node (lf 125905692565637) (lf 8855446047466539712540) (lf 125905692565637) (lf 125905692565637)) (node (lf 56630151028807) (lf 1008916276150272072) (lf 56630151028807) (lf 56630151028807)) (node (lf 15906676933) (lf 7305676339897124077576) (lf 15906676933) (lf 15906676933))) (node (node (lf 1140957193) (lf 1008922871206674439) (lf 1140957193) (lf 1140957193)) (node (lf 4228259887) (lf 981879285223211052) (lf 4228259887) (lf 4228259887)) (node (lf 114912724082829) (lf 1035944470984310868) (lf 114912724082829) (lf 114912724082829)) (node (lf 62129856929839) (lf 7305604288900155785236) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 7822230220957885309074) (lf 16644104318) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 101716973625493) (lf 8412724202890844700724) (lf 101716973625493) (lf 101716973625493)) (node (lf 8265082710607389065360) (lf 134702523547656) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 16577781943) (lf 828755801064947750) (lf 16577781943) (lf 16577781943))) (node (node (lf 1302679) (lf 1117012564556595224) (lf 1302679) (lf 1302679)) (node (lf 12819292319) (lf 8412616123096857378880) (lf 12819292319) (lf 12819292319)) (node (lf 51683154083914) (lf 134703731900490) (lf 51683154083914) (lf 51683154083914)) (lf 3293467)))) (node (node (node (node (lf 1204357) (lf 3326257) (lf 1204357) (lf 1204357)) (node (lf 15101075609) (lf 8412490002516081475612) (lf 15101075609) (lf 15101075609)) (node (lf 5033730115) (lf 8486484164185122619456) (lf 5033730115) (lf 5033730115)) (node (lf 12913288357932668928030) (lf 6124949611188743929864) (lf 12913288357932668928030) (lf 12913288357932668928030))) (node (node (lf 1663115) (lf 94566456066059) (lf 1663115) (lf 1663115)) (node (lf 11879620745) (lf 810742498040643628) (lf 11879620745) (lf 11879620745)) (node (lf 13490512069) (lf 8855392030659290234956) (lf 13490512069) (lf 13490512069)) (node (lf 131407143526567) (lf 7674737322161552801800) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 3422740499) (lf 136354072313867) (lf 3422740499) (lf 3422740499)) (node (lf 62126769446959) (lf 8855256909476329340980) (lf 62126769446959) (lf 62126769446959)) (node (lf 7449731147) (lf 1117019166055645274) (lf 7449731147) (lf 7449731147)) (node (lf 7584202800) (lf 8191237155624174780436) (lf 7584202800) (lf 7584202800))) (node (node (lf 10268893333) (lf 7379517368183718068248) (lf 10268893333) (lf 10268893333)) (node (lf 9076653868811560468630) (lf 7822284278442500816950) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1744981) (lf 1103478675661520916) (lf 1744981) (lf 1744981)) (node (lf 17248952545) (lf 7674737340853250474026) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 2483101701) (lf 3260747) (lf 2483101701) (lf 2483101701)) (node (lf 12013838499) (lf 819740901202378780) (lf 12013838499) (lf 12013838499)) (node (lf 55531042021443) (lf 136352327614528) (lf 55531042021443) (lf 55531042021443)) (node (lf 17248821471) (lf 7453151213295266594824) (lf 17248821471) (lf 17248821471))) (node (node (lf 112711552966797) (lf 900825487650652224) (lf 112711552966797) (lf 112711552966797)) (node (lf 11611234467) (lf 8265042159511796252716) (lf 11611234467) (lf 11611234467)) (node (lf 14027399305) (lf 1117018065604477004) (lf 14027399305) (lf 14027399305)) (node (lf 16712081637) (lf 8191020978444014092300) (lf 16712081637) (lf 16712081637))) (node (node (lf 29139004497941) (lf 125351439925259) (lf 29139004497941) (lf 29139004497941)) (node (lf 16174686381) (lf 900818888634728500) (lf 16174686381) (lf 16174686381)) (node (lf 53331750412361) (lf 136354475098208) (lf 53331750412361) (lf 53331750412361)) (node (lf 974931) (lf 882806692101259286) (lf 974931) (lf 974931))) (node (node (lf 10404368998033136959498) (lf 7527172385566955733016) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 136901614280857) (lf 954863183674900534) (lf 136901614280857) (lf 136901614280857)) (node (lf 1826967) (lf 1103496268250480666) (lf 1826967) (lf 1826967)) (node (lf 3227913) (lf 999906881764573252) (lf 3227913) (lf 3227913)))) (node (node (node (lf 13221666949) (lf 109960223064075) (lf 13221666949) (lf 13221666949)) (node (lf 11611185315) (lf 8486457122796149047324) (lf 11611185315) (lf 11611185315)) (node (lf 125908377247941) (lf 8855392028460266979400) (lf 125908377247941) (lf 125908377247941)) (node (lf 15369789603) (lf 7453223270889304653832) (lf 15369789603) (lf 15369789603))) (node (node (lf 1695889) (lf 954875280248963148) (lf 1695889) (lf 1695889)) (node (lf 130303739125901) (lf 8265096202707324796972) (lf 130303739125901) (lf 130303739125901)) (node (lf 981897982089117834) (lf 8486511196778003169364) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 58830449360938) (lf 936849886958714892) (lf 58830449360938) (lf 58830449360938))) (node (node (lf 86321931657349) (lf 131948912394251) (lf 86321931657349) (lf 86321931657349)) (node (lf 1499315) (lf 8486457135990288580660) (lf 1499315) (lf 1499315)) (node (lf 132505178595533) (lf 136354877915238) (lf 132505178595533) (lf 132505178595533)) (node (lf 1108019663920054450) (lf 7674728324857902694426) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 10537361549) (lf 8043735262827291246616) (lf 10537361549) (lf 10537361549)) (node (lf 69823350956087) (lf 1117018064128081974) (lf 69823350956087) (lf 69823350956087)) (node (lf 2040009) (lf 1103512761730449446) (lf 2040009) (lf 2040009)) (node (lf 3195157) (lf 8781587036667273412678) (lf 3195157) (lf 3195157)))) (node (node (node (lf 79791760533807327459983364) (lf 918820090991050763) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 56628540137507) (lf 1026906484061798428) (lf 56628540137507) (lf 56628540137507)) (node (lf 12027736546106405347334) (lf 1117018065336041544) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 9003074083391570215076) (lf 7453277314084833198088) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 5435957257) (lf 1026937269984591883) (lf 5435957257) (lf 5435957257)) (node (lf 7449468971) (lf 8486529189186280128556) (lf 7449468971) (lf 7449468971)) (node (lf 130306155323589) (lf 1117024663211212884) (lf 130306155323589) (lf 130306155323589)) (node (lf 69826438324327) (lf 828753600833699860) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 1237015) (lf 8412417942723020161048) (lf 1237015) (lf 1237015)) (node (lf 1098979476296204436) (lf 1117015864970575924) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 8855446076609772716176) (lf 1103492968507588616) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 2105593) (lf 7674638259462424887334) (lf 2105593) (lf 2105593))) (node (node (lf 12819095707) (lf 8855446045267516456984) (lf 12819095707) (lf 12819095707)) (node (lf 532542) (lf 900825487046672448) (lf 532542) (lf 532542)) (node (lf 122610245066955) (lf 1103490773108179006) (lf 122610245066955) (lf 122610245066955)) (lf 3309861))))) (node (node (node (node (node (lf 548869) (lf 3309863) (lf 548869) (lf 548869)) (node (lf 12953313437) (lf 8855464059666025971736) (lf 12953313437) (lf 12953313437)) (node (lf 141300197744825) (lf 1117004870659440704) (lf 141300197744825) (lf 141300197744825)) (node (lf 122060489179290) (lf 1103503967650562116) (lf 122060489179290) (lf 122060489179290))) (node (node (lf 10268844169) (lf 85769020735499) (lf 10268844169) (lf 10268844169)) (node (lf 88859811120685952352403462) (lf 1117019161894895644) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 15503843527) (lf 1035937873914544200) (lf 15503843527) (lf 15503843527)) (node (lf 65427854647335) (lf 909828288926007304) (lf 65427854647335) (lf 65427854647335))) (node (node (lf 14026940557) (lf 136353670029396) (lf 14026940557) (lf 14026940557)) (node (lf 11879702695) (lf 1080958476085968940) (lf 11879702695) (lf 11879702695)) (node (lf 936861435992506508) (lf 1008926170412744794) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 110621361578709332299202606) (lf 7305703368091958116372) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 10256632915856606773254) (lf 8043555118842196099096) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 105015777091751) (lf 1117018063993864244) (lf 105015777091751) (lf 105015777091751)) (node (lf 6107586627) (lf 1103464381473275916) (lf 6107586627) (lf 6107586627)) (node (lf 2007277) (lf 936849888703545382) (lf 2007277) (lf 2007277)))) (node (node (node (lf 1335431) (lf 3195205) (lf 1335431) (lf 1335431)) (node (lf 1008911880251736208) (lf 774704906270769180) (lf 1008911880251736208) (lf 1008911880251736208)) (node (lf 13624713411) (lf 8412724209487914467392) (lf 13624713411) (lf 13624713411)) (node (lf 14967070879) (lf 7305541231908302716936) (lf 14967070879) (lf 14967070879))) (node (node (lf 80999653353768227677749252) (lf 1026919677798285323) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 12416589961) (lf 1116992774689177644) (lf 12416589961) (lf 12416589961)) (node (lf 1646791) (lf 981896876067078220) (lf 1646791) (lf 1646791)) (node (lf 9076870067985174806694) (lf 5682263784414951669772) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 14161191059) (lf 1026943867054456843) (lf 14161191059) (lf 14161191059)) (node (lf 11216124826914795126800) (lf 8265006135112823734324) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 14027448519) (lf 1080983765792981082) (lf 14027448519) (lf 14027448519)) (node (lf 16175194321) (lf 8191291198819703324692) (lf 16175194321) (lf 16175194321))) (node (node (lf 12416393367) (lf 819738702179123224) (lf 12416393367) (lf 12416393367)) (node (lf 12953526455) (lf 900819988146356278) (lf 12953526455) (lf 12953526455)) (node (lf 5704810516) (lf 1103472078725873686) (lf 5704810516) (lf 5704810516)) (node (lf 3187075) (lf 936849889374634032) (lf 3187075) (lf 3187075)))) (node (node (node (lf 2483200005) (lf 3277151) (lf 2483200005) (lf 2483200005)) (node (lf 12013887651) (lf 1116998271173656604) (lf 12013887651) (lf 12013887651)) (node (lf 55531042021381) (lf 8043699260418551283784) (lf 55531042021381) (lf 55531042021381)) (node (lf 1859683) (lf 6124994647185017716744) (lf 1859683) (lf 1859683))) (node (node (lf 7527046286980775231620) (lf 981894678989979720) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 26941055131661) (lf 1117002670293975084) (lf 26941055131661) (lf 26941055131661)) (node (lf 99739700883462732043010058) (lf 112158642618444) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1876169) (lf 828747003226963980) (lf 1876169) (lf 1876169))) (node (node (lf 46732801187861) (lf 136354743484427) (lf 46732801187861) (lf 46732801187861)) (node (lf 16174817457) (lf 8043699249423435006004) (lf 16174817457) (lf 16174817457)) (node (lf 62128917192781) (lf 1117019166726733924) (lf 62128917192781) (lf 62128917192781)) (node (lf 64877763379250) (lf 7674728322658879438870) (lf 64877763379250) (lf 64877763379250))) (node (node (lf 14698127515) (lf 8486403077401597247512) (lf 14698127515) (lf 14698127515)) (node (lf 12819259563) (lf 8412697182392592056374) (lf 12819259563) (lf 12819259563)) (node (lf 14161600663) (lf 1103490771363348516) (lf 14161600663) (lf 14161600663)) (node (lf 3195149) (lf 1071965575314260038) (lf 3195149) (lf 3195149)))) (node (node (node (lf 188423) (lf 810731504870522904) (lf 188423) (lf 188423)) (node (lf 125906229436579) (lf 8265123215508996046876) (lf 125906229436579) (lf 125906229436579)) (node (lf 7822338331541218279556) (lf 981894677043822664) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 6778798148) (lf 7231871349203642138632) (lf 6778798148) (lf 6778798148))) (node (node (lf 1433735) (lf 112157300195339) (lf 1433735) (lf 1433735)) (node (lf 1062946280693907620) (lf 1117009267363840044) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 44535388872717) (lf 8486529211176512684116) (lf 44535388872717) (lf 44535388872717)) (node (lf 15906676941) (lf 7674737324360576057356) (lf 15906676941) (lf 15906676941))) (node (node (lf 117110136316053) (lf 9060728938) (lf 117110136316053) (lf 117110136316053)) (node (lf 1482805) (lf 8265123228703135580212) (lf 1482805) (lf 1482805)) (node (lf 114912724066449) (lf 1103458883646619656) (lf 114912724066449) (lf 114912724066449)) (node (lf 2023543) (lf 882806693040783396) (lf 2023543) (lf 2023543))) (node (node (lf 2080595991) (lf 1117009266021662744) (lf 2080595991) (lf 2080595991)) (node (lf 11732696719620923834398) (lf 136351656525878) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 15101239449) (lf 1103492971191943216) (lf 15101239449) (lf 15101239449)) (lf 3277079)))) (node (node (node (node (lf 548875) (lf 3244331) (lf 548875) (lf 548875)) (node (lf 10537345169) (lf 136349643259928) (lf 10537345169) (lf 10537345169)) (node (lf 12953526449) (lf 8486457142587358347328) (lf 12953526449) (lf 12953526449)) (node (lf 69825498701915) (lf 1103503967784779846) (lf 69825498701915) (lf 69825498701915))) (node (node (lf 106507) (lf 85770967695388) (lf 106507) (lf 106507)) (node (lf 8486322024707295297670) (lf 1117024659453116444) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 40136939708425) (lf 1117024662405906504) (lf 40136939708425) (lf 40136939708425)) (node (lf 15504007367) (lf 7305766411889671651336) (lf 15504007367) (lf 15504007367))) (node (node (lf 1712273) (lf 1008926169741606923) (lf 1712273) (lf 1712273)) (node (lf 12819226795) (lf 1080958477025542188) (lf 12819226795) (lf 12819226795)) (node (lf 1695823) (lf 8486529214475047567450) (lf 1695823) (lf 1695823)) (node (lf 1080995317645164718) (lf 891813891221798932) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 12282159251) (lf 7379508360984463310872) (lf 12282159251) (lf 12282159251)) (node (lf 105015642841239) (lf 1035926878798266420) (lf 105015642841239) (lf 105015642841239)) (node (lf 14295916739) (lf 134702523580428) (lf 14295916739) (lf 14295916739)) (node (lf 69826908110942) (lf 7674728331454972461094) (lf 69826908110942) (lf 69826908110942)))) (node (node (node (lf 1597579) (lf 3227975) (lf 1597579) (lf 1597579)) (node (lf 2617548835) (lf 8412526031313100505116) (lf 2617548835) (lf 2617548835)) (node (lf 14161600707) (lf 1026926275271098432) (lf 14161600707) (lf 14161600707)) (node (lf 794718) (lf 5534689829625983565832) (lf 794718) (lf 794718))) (node (node (lf 112709673787525) (lf 136351522545716) (lf 112709673787525) (lf 112709673787525)) (node (lf 828759099600830600) (lf 8043645201829859950636) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 14027399365) (lf 8412724216084984234060) (lf 14027399365) (lf 14027399365)) (node (lf 1892581) (lf 6493920523659648335884) (lf 1892581) (lf 1892581))) (node (node (lf 12013756563) (lf 1080987063388209163) (lf 12013756563) (lf 12013756563)) (node (lf 106114751783085) (lf 864790092957876276) (lf 106114751783085) (lf 106114751783085)) (node (lf 14966972619) (lf 8855464099248444571744) (lf 14966972619) (lf 14966972619)) (node (lf 132507057660081) (lf 7305649325995941199894) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 10268876937) (lf 7379562404179991855128) (lf 10268876937) (lf 10268876937)) (node (lf 16711622839) (lf 7822338321638029361206) (lf 16711622839) (lf 16711622839)) (node (lf 14295802005) (lf 1103490770423824406) (lf 14295802005) (lf 14295802005)) (node (lf 3252619) (lf 7674737344151785357360) (lf 3252619) (lf 3252619)))) (node (node (node (lf 10000343173) (lf 3309935) (lf 10000343173) (lf 10000343173)) (node (lf 29140078338083) (lf 8412634117704157593628) (lf 29140078338083) (lf 29140078338083)) (node (lf 117111747289283) (lf 1117004871196311624) (lf 117111747289283) (lf 117111747289283)) (node (lf 6778806307) (lf 7305586267904576503816) (lf 6778806307) (lf 6778806307))) (node (node (lf 385055) (lf 109960223342664) (lf 385055) (lf 385055)) (node (lf 26391299309580) (lf 8265060173910305767468) (lf 26391299309580) (lf 26391299309580)) (node (lf 120410416455883) (lf 8265123246295321624660) (lf 120410416455883) (lf 120410416455883)) (node (lf 2040009) (lf 828755799320117260) (lf 2040009) (lf 2040009))) (node (node (lf 83418980840614172431630340) (lf 1080990363466727526) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 3691421747) (lf 918833287144243252) (lf 3691421747) (lf 3691421747)) (node (lf 62128917192721) (lf 125352782151780) (lf 62128917192721) (lf 62128917192721)) (node (lf 2007219) (lf 828753601236353050) (lf 2007219) (lf 2007219))) (node (node (lf 1286173) (lf 900803496814116888) (lf 1286173) (lf 1286173)) (node (lf 12752142506) (lf 1117012566569861174) (lf 12752142506) (lf 12752142506)) (node (lf 1843413) (lf 1103512761596231716) (lf 1843413) (lf 1843413)) (node (lf 3326221) (lf 7305793463174249873470) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1237127) (lf 1008889888475185176) (lf 1237127) (lf 1237127)) (node (lf 12148056197) (lf 8412724189696705167388) (lf 12148056197) (lf 12148056197)) (node (lf 8412670172896167501956) (lf 8412724213885960978504) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 15906676963) (lf 6494019600652427411464) (lf 15906676963) (lf 15906676963))) (node (node (lf 1695919) (lf 136353132675083) (lf 1695919) (lf 1695919)) (node (lf 1433647) (lf 981879283881033772) (lf 1433647) (lf 1433647)) (node (lf 43985633050636) (lf 1026937271729553492) (lf 43985633050636) (lf 43985633050636)) (node (lf 1957999) (lf 7231799298206673846292) (lf 1957999) (lf 1957999))) (node (node (lf 117110136283269) (lf 136355549110384) (lf 117110136283269) (lf 117110136283269)) (node (lf 3557064724) (lf 8855419039062914973748) (lf 3557064724) (lf 3557064724)) (node (lf 132505178546321) (lf 1103473177297993736) (lf 132505178546321) (lf 132505178546321)) (node (lf 2040055) (lf 7674728330355460833316) (lf 2040055) (lf 2040055))) (node (node (lf 6375596055) (lf 8486484142194890063896) (lf 6375596055) (lf 6375596055)) (node (lf 12953575599) (lf 7527172407557188288576) (lf 12953575599) (lf 12953575599)) (node (lf 1794139) (lf 134702926594110) (lf 1794139) (lf 1794139)) (lf 3195163)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3211569) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15100780689) (lf 6641602571436743295004) (lf 15100780689) (lf 15100780689)) (node (lf 1153027620231119024) (lf 954868682575216704) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 69825364451407) (lf 5460866824533992112136) (lf 69825364451407) (lf 69825364451407))) (node (node (lf 1155211) (lf 136350985674796) (lf 1155211) (lf 1155211)) (node (lf 1450151) (lf 7527082324569524437036) (lf 1450151) (lf 1450151)) (node (lf 43985364631560) (lf 8265096220299510841420) (lf 43985364631560) (lf 43985364631560)) (node (lf 16040911015) (lf 8191237149027105013768) (lf 16040911015) (lf 16040911015))) (node (node (lf 1812111379) (lf 1080983766665396314) (lf 1812111379) (lf 1812111379)) (node (lf 16040583343) (lf 8043600170231632674868) (lf 16040583343) (lf 16040583343)) (node (lf 7449747535) (lf 1026940570264436826) (lf 7449747535) (lf 7449747535)) (node (lf 1974385) (lf 7674701299961603538964) (lf 1974385) (lf 1974385))) (node (node (lf 13745439023113) (lf 8412526029114077249560) (lf 13745439023113) (lf 13745439023113)) (node (lf 9076653869361651925142) (lf 1117024661063729204) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1728659) (lf 1103496267310956556) (lf 1728659) (lf 1728659)) (node (lf 17249018097) (lf 891813892698193962) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 7158066364012550996100) (lf 3162443) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 2886000675) (lf 1116991674103791644) (lf 2886000675) (lf 2886000675)) (node (lf 8338874188302428700867) (lf 8855473088855513284672) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 17248821471) (lf 828743704423596040) (lf 17248821471) (lf 17248821471))) (node (node (lf 95118293049477) (lf 1080963975187660854) (lf 95118293049477) (lf 95118293049477)) (node (lf 90068884478223274941366282) (lf 1116998272247398444) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 13490495625) (lf 8486529206778466173004) (lf 13490495625) (lf 13490495625)) (node (lf 16711999689) (lf 7305577262904345001996) (lf 16711999689) (lf 16711999689))) (node (node (lf 29138736029715) (lf 123154363039840) (lf 29138736029715) (lf 29138736029715)) (node (lf 132504104607919) (lf 8265042163909842763828) (lf 132504104607919) (lf 132504104607919)) (node (lf 16040845519) (lf 1117019166458298464) (lf 16040845519) (lf 16040845519)) (node (lf 141303419117745) (lf 7674593214670058078230) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 1269787) (lf 864774698452910104) (lf 1269787) (lf 1269787)) (node (lf 136902151184565) (lf 8043735279319965663286) (lf 136902151184565) (lf 136902151184565)) (node (lf 1728663) (lf 134702523695130) (lf 1728663) (lf 1728663)) (node (lf 3350935) (lf 891820490707484740) (lf 3350935) (lf 3350935)))) (node (node (node (lf 11074117765) (lf 3219847) (lf 11074117765) (lf 11074117765)) (node (lf 10773132750418740527108) (lf 918820094346887196) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 125907840344261) (lf 8412670170690432434248) (lf 125907840344261) (lf 125907840344261)) (node (lf 7181459491) (lf 828752500516749320) (lf 7181459491) (lf 7181459491))) (node (node (lf 1187975) (lf 136352864723016) (lf 1187975) (lf 1187975)) (node (lf 97318390292621) (lf 1117004869317263404) (lf 97318390292621) (lf 97318390292621)) (node (lf 927853687049044106) (lf 1117012568583127124) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 60480320979018) (lf 882806691430170636) (lf 60480320979018) (lf 60480320979018))) (node (node (lf 99516339626131) (lf 136354877718539) (lf 99516339626131) (lf 99516339626131)) (node (lf 1482931) (lf 8043735278220454035508) (lf 1482931) (lf 1482931)) (node (lf 101553901350691461298454544) (lf 136354877751398) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 1859795) (lf 936849887898239002) (lf 1859795) (lf 1859795))) (node (node (lf 15944663597068) (lf 8412634115505134338072) (lf 15944663597068) (lf 15944663597068)) (node (lf 104465551409306) (lf 1117015865104793654) (lf 104465551409306) (lf 104465551409306)) (node (lf 1843401) (lf 1103490771497566246) (lf 1843401) (lf 1843401)) (node (lf 3260687) (lf 7674755370644922777670) (lf 3260687) (lf 3260687)))) (node (node (node (lf 40133852209157) (lf 810733703893778460) (lf 40133852209157) (lf 40133852209157)) (node (lf 125906229436549) (lf 1117015863359963164) (lf 125906229436549) (lf 125906229436549)) (node (lf 12027628456416746422278) (lf 8486529204579442917448) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 15906676901) (lf 828759097586614280) (lf 15906676901) (lf 15906676901))) (node (node (lf 3288473613) (lf 1008922873824018516) (lf 3288473613) (lf 3288473613)) (node (lf 7449485359) (lf 8412724198492798189612) (lf 7449485359) (lf 7449485359)) (node (lf 130305886871749) (lf 1080980466318524500) (lf 130305886871749) (lf 130305886871749)) (node (lf 69826572574823) (lf 7305649324896429572116) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 7822230218758660702340) (lf 16644030475) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1098979476296319140) (lf 8486511179185817124916) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 8855378520966094717072) (lf 1103486371437723656) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 2023607) (lf 8781415882289246978086) (lf 2023607) (lf 2023607))) (node (node (lf 1564831) (lf 981868290106933272) (lf 1564831) (lf 1564831)) (node (lf 864796144030826654) (lf 900825485704495168) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 51683154083866) (lf 134704134553680) (lf 51683154083866) (lf 51683154083866)) (lf 3326235)))) (node (node (node (node (lf 1335429) (lf 3162431) (lf 1335429) (lf 1335429)) (node (lf 15101075601) (lf 8486276978811053899804) (lf 15101075601) (lf 15101075601)) (node (lf 5570601027) (lf 981890278997311552) (lf 5570601027) (lf 5570601027)) (node (lf 15101321435) (lf 6493884492663606050824) (lf 15101321435) (lf 15101321435))) (node (node (lf 1155085) (lf 900818890580885556) (lf 1155085) (lf 1155085)) (node (lf 1450149) (lf 1116991675177533484) (lf 1450149) (lf 1450149)) (node (lf 13490512069) (lf 1117009269511323724) (lf 13490512069) (lf 13490512069)) (node (lf 127008828350631) (lf 8191246156226359771144) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 5570224147) (lf 136354072715354) (lf 5570224147) (lf 5570224147)) (node (lf 62126769446957) (lf 1116992775226048564) (lf 62126769446957) (lf 62126769446957)) (node (lf 6375989319) (lf 1080983764853407834) (lf 6375989319) (lf 6375989319)) (node (lf 62129789599792) (lf 7453376399873705295892) (lf 62129789599792) (lf 62129789599792))) (node (node (lf 10268893321) (lf 7527091320773662916632) (lf 10268893321) (lf 10268893321)) (node (lf 106115288719541) (lf 8043645207327418089526) (lf 106115288719541) (lf 106115288719541)) (node (lf 46734814781461) (lf 134702523645972) (lf 46734814781461) (lf 46734814781461)) (node (lf 17248952513) (lf 8781559999676346351658) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 4630585349) (lf 3342667) (lf 4630585349) (lf 4630585349)) (node (lf 15235063971) (lf 1116992773615435804) (lf 15235063971) (lf 15235063971)) (node (lf 46734412161093) (lf 105561572851776) (lf 46734412161093) (lf 46734412161093)) (node (lf 17248821457) (lf 7674512142180183867400) (lf 17248821457) (lf 17248821457))) (node (node (lf 6346382602072256233604) (lf 1080969471201902603) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 11745452195) (lf 8412616112101741101100) (lf 11745452195) (lf 11745452195)) (node (lf 1646729) (lf 1026932873683042380) (lf 1646729) (lf 1646729)) (node (lf 16175112393) (lf 8781316788803793485836) (lf 16175112393) (lf 16175112393))) (node (node (lf 46731190542357) (lf 1080989263955099748) (lf 46731190542357) (lf 46731190542357)) (node (lf 106114751766673) (lf 8855337974269622157364) (lf 106114751766673) (lf 106114751766673)) (node (lf 62127843434569) (lf 123153758896224) (lf 62127843434569) (lf 62127843434569)) (node (lf 974899) (lf 891813891356016662) (lf 974899) (lf 974899))) (node (node (lf 10671595675) (lf 7822320290746845429784) (lf 10671595675) (lf 10671595675)) (node (lf 12953526425) (lf 8855392018564662329398) (lf 12953526425) (lf 12953526425)) (node (lf 2023623) (lf 1103473179177041956) (lf 2023623) (lf 2023623)) (node (lf 3260681) (lf 1071964475802632260) (lf 3260681) (lf 3260681)))) (node (node (node (lf 13221798021) (lf 112159246352395) (lf 13221798021) (lf 13221798021)) (node (lf 12148056227) (lf 954848890023739420) (lf 12148056227) (lf 12148056227)) (node (lf 117111747289221) (lf 1117009269242888264) (lf 117111747289221) (lf 117111747289221)) (node (lf 15504007363) (lf 7674584199774221926408) (lf 15504007363) (lf 15504007363))) (node (node (lf 1302667) (lf 981896874993221643) (lf 1302667) (lf 1302667)) (node (lf 97318390243469) (lf 8412670155297269645356) (lf 97318390243469) (lf 97318390243469)) (node (lf 1679437) (lf 1008922871877861460) (lf 1679437) (lf 1679437)) (node (lf 495454789460115498) (lf 1071957875780075532) (lf 495454789460115498) (lf 495454789460115498))) (node (node (lf 99516339658901) (lf 16643866631) (lf 99516339658901) (lf 99516339658901)) (node (lf 12282388643) (lf 954862084163272756) (lf 12282388643) (lf 12282388643)) (node (lf 132505178595529) (lf 136355548889194) (lf 132505178595529) (lf 132505178595529)) (node (lf 2040053) (lf 7674755346455666966554) (lf 2040053) (lf 2040053))) (node (node (lf 86322065875085) (lf 8412670144302153367576) (lf 86322065875085) (lf 86322065875085)) (node (lf 69823350956079) (lf 1026920779055136822) (lf 69823350956079) (lf 69823350956079)) (node (lf 1646745) (lf 134702523875376) (lf 1646745) (lf 1646745)) (node (lf 3293461) (lf 8191291228506517274698) (lf 3293461) (lf 3293461)))) (node (node (node (lf 9740205138888510980100) (lf 954848891969896476) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 56628540203047) (lf 8855464061865049227292) (lf 56628540203047) (lf 56628540203047)) (node (lf 12027736546106338197510) (lf 1026930674659786824) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1892455) (lf 7674638242969750470664) (lf 1892455) (lf 1892455))) (node (node (lf 5436219409) (lf 116557293109332) (lf 5436219409) (lf 5436219409)) (node (lf 4228243495) (lf 1026915280154820652) (lf 4228243495) (lf 4228243495)) (node (lf 114912724033677) (lf 1080980467258097748) (lf 114912724033677) (lf 114912724033677)) (node (lf 61030076833839) (lf 7305658332095684329492) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 30238247673875) (lf 702645111867277336) (lf 30238247673875) (lf 30238247673875)) (node (lf 1499191) (lf 1008905281033994292) (lf 1499191) (lf 1499191)) (node (lf 1728595) (lf 1103496267042521096) (lf 1728595) (lf 1728595)) (node (lf 17249018041) (lf 855785095410728998) (lf 17249018041) (lf 17249018041))) (node (node (lf 14966579355) (lf 1117015863091527704) (lf 14966579355) (lf 14966579355)) (node (lf 4362584112) (lf 7822338327135587500096) (lf 4362584112) (lf 4362584112)) (node (lf 122610245001371) (lf 1103496270666399806) (lf 122610245001371) (lf 122610245001371)) (lf 3162407))))))
set_option maxRecDepth 524288 in
private def p37711 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x25c062467d8ec219f22d8c7630b610de63b2837886fb1d941be43778eca0dda7f5c0991fd5073604c81cca0531d9481444b580a612d27f2c0711fc9448e3b68746a2431b9c3c4507b80de07d40d08192833707d4037819b20f5447e309878ea15b03ec856511d8a02402288dc4130f121b9c1d98278a203040c04b80c1017e43ce111911b0441204e03781f52201203637582e6856f0adc406881310ae212440b87cd064a029c1fc90f28fe7024c0f487f303714246848880ca2371e847f751198dd6141288bc72721e944563218788a22707e431c82229043422c41047f38fe60ae2888c6291023164c30447f390221fca411c849104520fe412883ea21f159428247ed90aa1fb2886c08f01ee0b2c02180a6a21702640ff9104a21301c40fa838d032506260c481328963014c258501f8ed61d1a2f9c5f30e8d0a0e03482828faf0424036901e81a71f5c06951078222149c07851058222440e29480f0a1a3005c86887c8a20306940c950ffa14a02aa87ec33301e10cd619a80f0a1f71c642a950f981261eba87bc82b0f7143d6320857aa1e7073c11047d381a620e43e950cd88424332844d08901a541ae17c906aa1e320b441cc857107143be04d830501e1136604e84d8a1db043407847d180ca034c3e888550f7201fc002906ca1d70d0c07850e5821a088a417c62b04451f5606987d10faa215442987b9105e439423b44dd813a1372874c071060e03c2873c4930aa1438e0f4809121c54396003807e900f0e0c40350e3823643861c187aea1bf1b4c3a350dd807202aa86dc62b0c394366032849108f1435e4208552a1ab040c07850d38c821cd42bd47db8fb6034a868c8530f590fae3c683eaa19f034c3e888550f7201fa866c6d50995432e3de8842a1931f44069506da0da0a0a84bc065212d431e3de8818810701940415097807a01ea83cc06520c9201e03290971092201c1408011000a41e284bc0650f821fa484b5089a1120a121f4c78d07d11eae00b80d30f561ea2862c8491025430e11d82e8906b209441a50a5a14a034a860c7d301a51ece06987b3037142fe3de87c8856b024c15a4811909a204285ec845104a1f3a4f1c81310921f323dac7b5108925fe4bf813d0286297a4bfc9e3028e25fa3ecc7d901a542ee35a8714a1730a8c17650b785520e5285ac60f0c5d418e0819062a16714ac07850b18a6e18a23ffc1010ffd42be03782010712064a405c8551015200e42988028f7b214c3de50ad80d242b23d7c0670f5d1f96213850c8f5f034c3ea87af0fca061a0d4c04f035142b601d807a8f8f215c3e35067a0ce0c9a84ec09300d208dc84e82b7100242ae42b880ca113422440150a980d24272853c0d3015242963e888550f89421607b82cb064d1ffe04b804d017d1ede026804f03c51ed606987b70fb51e9e3ff88070f4e1ed43dc88332109428e3ea80d2a10b421403f50a190a620ba84fc807109220ca84ec2370505426e210847ea133043c3208228a12f01ec0018182a12b029c19290938f8e424642b8816a11f0274846c52501e1421e84380d2a117214c3f2508990a61f52843c7d7205e060a40dc7b5103542160038478a0c7025c0f090628fc321543f0507f80ce41fa832c07b01a641943dc5083909a1fca83ad0750ffd420642a87fe8fdf215c3f7482b90aa20aa41ec0d30faa1ebc41784768f671fbc3d5c8570fa500260dd87ef0fe61eac3d987d3107a034c00484c6a0ff046c83ec0d30faa1ebc3f28184a0f704840c947e78fce21344025079830601ec83bc7e120eb21543dc47dd90ae1f72839c04d2041409604e9024a0e31ed4403506f8c961b5a836c80701a61ed43ec506b846e0a02834c32520cf034c40a906590aa1f42831c055017d41863b48790848b09c481e4243848609143ae505f8e8a17da82ec18d0731416e059850ca0af1d9482b505986360fea82bc35506f1415611f8036a0a716042fb50518ed61e4a1dec15f0ebe0d5c1de8378a09f04d41b541678ec60d5c0b38378a09b0f441e983630581412e3918788a09300c40198662a08f0c34160457d8dce117428245738ae603742be5045803a00cc233423d847a08ec1ea504387a20f5404d823b061e0b022e2c5cb0b8a04ca820c373024a05c2805c42d201540fe04e852d085a137281ec76507660dda81dc19b024205c281cc7ff10aa205281bc0d901ba18a240fc855103d40d606e80ed044540ce0398773091106a603681090352022a818c831205f21343f3502d891240ae34786990eb940a61ab8376a04f038c0748036847f08f411f875ca04b14bc26e50238f0206d42f6502180da043c0d9901f8976022a80ec53701e1406e3078630a03304240fa819f044512d6084806d036612d40455017835a17b280ac19b202704840b9422b81ae039411342258456036411250118c76403e294857aa01b03ac113500b813a14b426a50098c8a1e22803c5290af6036431450058442088c801c7a10f113ff604e84271ff940062938073093610942444ffb8a4e3fea7ffc1f90c7614a431444b180da042c258808a9ffb13c429284d49ff712942bd4ff984ee099c01b4ff78e9a1e227fac4c30be93fce26186da9fe31d347f7c6eb0f113fb626185fa9fd704c40e64fe98b1e164401b4fe7863e1c827f2c241061a0a3a7f1c31f05993f862a285491965) (ReplayFast.packedGroup 6 0x3aea92ec03909c602a292dc5f1098d3dde17b8f76a4b3016c0bb52578f8a029a92ac5d90451494606d8228a48706d4202837f24a20dfc0da840503ee490c11452538f9602a2928c3570bb20f12927c51d0daa0bf407c84e301521f1440588370992005415c5135a26a1f22926d0bf014d45fe07a803922ee18ec2ba81cf22fd492e04d830f01e1492607d807aa48f0c241fb52458f521eea921c0db07ed41f6033907ca4830b1c11b82b4a263079c89887f1037148fe02f8036a47b08c416482b4a47704240d9808aa473197c91bc7750eb948d605a82e8a1230bc41929091056948ce38c8328a43714b490d52318db248be1ec922d85620f3a915c73b0f1d48a61e4916ea44f173c2eb8466a44b0b8408280c2a4470fb4910c35d079d487e3248668a43b0eec1bc495b84d20dda0bdc79b0f1105d60bd801d02e9255e379879092a3025404891f6929b0c3c1fb493b92ae1d7c4a6893b12a125364ad8095012647ec4a6493b8f2e24ec3c44579820e15e290dc42d091111be3cb878888cb1194010846ea433041c061521780b213e42138466a42b0d3c1b4521386ae0f52908c58d0b614766047809323b1483e1ab837aa3cf02f48f3520d817a482e0e381e2a41311742d852078eee1732902c777072d480e138837ca4031e743c451ff88ba19f28fec777031a0e5a8fdc6f30db547e60e38604a3ef183c2fc51f5812202548e151f388ae14328f8c761224147be3cf8788a3db05ac2d851eb8cba196c01b51e98a7618b28f3c50d23cb14ec31951e38b1a180a8f0c1c723bf164c30250eb866243aa8eec217041203c28edc16d06f5476618f82cea3af051c0eb51d58ec61e228e9c23b0581474604a808f2391473e1d99028a39b025404991c4a3970ce420b51c98a8e13aa8e3c091011e075249dc09501261b8449d894d238b192c36e51c38b0217ea8e0c0691066428483890a3001a0a0a8dfc0950a3a212a86ac09721a946f602c80c08fcb13643f284dca2ef043c8bb51bb8f8e20b276ac0fd01ea03ec76a51b988f243dc03f510383f2043c881503180ce426c8188186a36f1f843e251b581ee139402290d8a367013406048138252204a8d8c625235f164c30151ad8dd6142a8d5c0dd01b61c420c1c1ed0706060a8d4c5930c3e180a8d3c0f9008a139c05551a58f7201fa8b2c1f5081208a216fd19f20c6078402a82e105be08948b287632011468e01e807e9fbf12e42bd4fd99fb2145428f8fd69fb33f7c2898fd8a343198c3ae519f881e418c0f0805505c20b7c8b2876323294676184834aa33710c4217875ca33320d423b47b381260bec3d95197a0ea0a0a8cac4150f11464e2938488a3230d541bb518f8952022a8c6c49f0911462e037820101e1462631d8228a30f00e424984e700fa461685f80a8a3070684110518186721ffa8bfc4df01511cbe39b872f0f1145f6324866aa2f703d401c807aa2f303bc2ba51778c76089a8bac1b50c8245ce3c085eca2e307a40dc516f87ee45b61ae83d4a2d71b94175516987e203c2882c309040644128b3c6e30f114076101901ca2cb05cc0bd812506ed458e20d8476a2c344bc23543918a6e45221c7c391071e1d7280ec3172039457e25f808aa2bb139c054515b830a40bc00b50e3a2ae438a8acc5270ae9438e08190e2a2af1cc48aac72b0f11454e1718788880f101c3c45151884a119a8a7c03508d1435e42590d6a29b00c413c514b82ae097c01b5149862e1c4a8a3c9e3014d0ade07d82f101260b1c01c82b6a28b12e42f651438f7a01fa8a0c2010242064a89fc1e70236061289ec425093e11aa89dc1e7030944e61ec83fca26f19e423551358f7a01ea899c42508d544c68458184a0ef41dc03d512f885610a43ae512d80ae0b8c28180c2a25707ac4255129862e0fda893c7e10309449612b87fb101d4476179909581ee010c1659094a213043c2ba5107888244062a284e8a1ff422c0c350e7900a40bc0c350e38af644742bb50dd80aa078488047f38eee0e521cdc1170fe50e4e1c987550735002604a8008a12b023c84a50d9811e43fa836c06920d942260349088a05b01cc81647a780d61e9a3f9c2fb0fe5433607e90e6a1930254866509d85fe438a84dc51b2135215e039910690ab144c86c4853811e4372428c2f9213901fe032807e80f7019403d408180ca020203ec06500f906e604881b8850301a414040ab811e02aa056c08f015906ee04881ba837b02440de447b80d611ea23cc06b08f1029e04780a689930254264447780d611da23fc06b08fd11f6035847c850f01a4143428580d20a120c3c067030d061603381848307019c0c144c7812a131a054c08f0151213e2a384e88573024c15c44cb812a132a426c1a122111eb642987ac8ff7214c3fd484b90aa43223d2c8550f4920de42a8836904b20944284849904a212a422c825108920a64128828908f212442747fd90921ff2413c84d108d1ea642b87a88ff3215c41347b190ae1fe200bc7b1002d1eb63d680168f531ea400b47a58f4a005a1f2c1e905f60f92835c06920d5411e04d9046a083016c8204ffb82163fea808c10f2021135604e84d4818f025c06340c3812e030a1bdc76506f5135e04e84d689b7027426d428f80e20a3a160c09b058112260398488832701bc0c9408b80da022a060c097018102fe04b80be818b)) (q (ReplayFast.packedGroup 6 0x1eba9b2c6eb017a14329a8c54926a24d929b3c40504514d960bf896aa6c71b4415482a30cfe39e472d9361845e4caa9afc1b504514d763428954a6af108493f90f1098d4d462458491091a4d443cf80e501ae01b49ab8e8326be4d729abc0e501ae4d5c9afc5d504514d4624684910a7a150c07480e500da4d447418e9726ba18a40368d791d2e16349af86090f1246e6074802923714d7e2f7806d1af201c473385ff1d261084263883b214249fc8258e98a6bb122c811535b8842131a83fc1e720fd4d662c085a0a6af00a400c9356a6a300a400c848b26a24d5e360846aa6a3122c92991d4a66f225c457825312894cce129866ca4a700a400c86e30cea11a28dcc6e309ad217e036808f012a217c71084f91d0d21ae83e85d510b11ca618082f31d1a1ca473b417fa4a61e040bf85d3091601cc0368029003221ac742933326a921ae245806d00520064248848d10d522de9aa8e8490d322dc45a417f82fe1b3c434417f82fe240e07280d7032a08a2438c015000a46e2434c5e110d105fe929817f0bc221c247bc4931e8921c636786cb10e221a2435d3331d05150643788710a861b8c435417f8f36494c3af807300de01b40128019032a1e040bf93370ba605dc2ee93590f124d3c13f85410a9e1234742454f80da3a0a2a0c493032e3cf213fc07304fe12442498f1884ff01cc0368e3b091a38e20bfc5d30f0201b4014801926a21b149ab86cf08d605fc46488f726ba24920bfc6cf0052006492986c508d61e04037806d00c61ae4481885d1166231446588cd0d9609fc13e88d30a9e15047258e83030205fc9ad49038a921b2c036890326ba24fa45bc549116d4d762218e82a6b7111c21e87aaa6af494c3628781005200642ee846b26ae4d6631788c8a6af01cc9aac49109263eda9a8c78124a617749a8935500e200a400c93331f014d5607e819501ca035c039807100de124c01f8f331f06065c289841b1dfa11dc11181e1105a073c76687c722b94d4e3dc882b08ed4d46038806d1cc946ee8dd80a8a69f00a400c867508d54d363748788a697050c2d3487190de15244385349a12e1ee413f884aa66f1dc41d29336a68f431c19353438ed24cd637b878ea4a74cd42ee9253268549968738286a4a703a407286290bde174c0ca875f01ae01cc0378029003208a4111879b039e1e2496083c1268e3c440f081db0d8a11ac9a48fc31e823b747ab8fbb007203d408d81e7091e06ec462908324ca494a9a4c06d1d114d1e037806d1d124d160cb8f40a58303a406b92c0a68717743af87811f964d0606b80e9267f455c2bd53358bc24cd299ec87f0f114cee1ee905090ff006401386e70dd609e2432c87f10c94ce61ae839ca66f01c4037835507314cd6316886ea6671b14235533181d2035c962532f8f7e20c42488477000e01f2996c2f323814cae179906c8f4f1e9c141532986ba0f42993c22f264b0c0414151438aa2450c421404d809a04040455323a04e1222990c53509114c7e07680dd034608a298ec0dd01b61c5298dc4f92633109c26a5317821a102498ac639044d4c4e08b81d103754c4617b80f721454c3e2f881bc87d707c418183eaa61b019c0f787d892fb040c0ee80be9147165421a875c90a30be4143482583da061a382c4cf23610c8634280950daa08dc836828310a2202419088250e0921b605e86eb0a11219e433886d12fa050c52d486d827a051c4ef4867932e28bc09f8b5a90cb2194436814710cd21fe4518877028621fa451c13f027a228a985c58b26131ddc3ae5307888616943a0866aa60b1d0c1b6530388864c063258666a5ff06343bb85df25fd0e8e1d19056a5ff164c301921b0b994bf62208666a5f707dc92552f9a5da1d0436b459f8e82167c33552f78c92199a97ac0a509dd4bce3c2863f0a194bc6379906ea5df0d6c0ad837aa5db183c2fa52eb8de24ba632886d6a5cf1bac05e82e8a5cb0f741fe52e3882e4b8618d871c9f7f3efc746848f1f8d4b7e7328f81091e3e0a96ecf751f0a1b547c552db826a0db28cbd19700fd4b6612982cca5af1db43288746a5ab1604969c43f0b414b462a1862ca59f04d42d152cd888a19b2965c5450e354b2604e80990c0d4b1e2a4871aa58b1c9c2bd52c38a8e18b2960c72b0af54afe09a9288a57b111433352bb8dc21e2295cc6ef0f214ade04b809b06824a6a95ac34f256704f41b552b1869e0daa957c707108e1f62956c4c30dad4aae09a81e2a553027404c929ea54f413c0f152a589861b72951c5812543050c2d1529f8b1a1822346c68d0eb94a763069050a5371b9417452998cb21d7294bc64b0cd14a562c0860f1fe94a4e2bd8508a523183c2fb528f813a0264408528d8eca1e22945c0970132078a944c5810b454a1e02c80c2a50b1bf48304247848e09243ae52838eba09241ea528181260bc43ec44cb8a32108423f90f109951e96034822f0f494636212918ca4ff1474210868508fd49f68ef84dca4f7025428d884aa4f30bfc0f890a2a4ef08bc12b416382c60df293ac10d24e707dc078527189ee1e22937c10d24db07e4078526b80a2022a934c64b0cd5499e02f916091c7492c078809907a9230e93288c30886238a932c445087e232a92ad255078a0d5c0fb822105460dec0ed894d07a9498e18f83faa4ab07dc92a52618d72122292fc10f0206) (q (ReplayFast.packedGroup 6 0x15362a688e892d7023c04a8e1709f238f2474c06d00e238cc117938300de38bc0f780630fb6212430e906d0e2e03a4073806d0cfe1bdc3898e428b67096c2488e3700da4e0c3c0811f00de38bc0f780711c66147c2458029003211ac2d988e90e2e1534368867f05464704718847f045e003c83648e99e3a23a492985cf270923a62e7892c8b6700a400c848b08d638dc3c080e501ae18ac2a4896b036a08a420991d484b738dc2458f1d023e039406b8073005200649ce85b31e421e0412d862b0a92150c0da8229082623a49b8425b80e601b471d8f070f0201bc77881ef0a2a03f40388eff0916018c01480191dea4c6c85187db0f7a1fec401884504b611a426f85550e2e1b4433f82a3050608bc77b425b8cca19e477b803d045e425c12d8281032a0d9c1bf8383078a101478a4ef58bde01cc0368e3b1e0e01bc77881ef0a2a03f40318ef50fb6212430d4f1f845e0a0277ac0d700e60064047809501223adc78f8ef503ba13e40604f0780e201cc77f82f305523c1a98dc0e900e6023c04a8eb726363c7a9d2c6f70d114e8e039806f0eae1d442e645b3891638dc2d781b10b661dfc21c85a7120d4e8637b939f87ba41829cec48b273a3c747ea9008a73b122c7ea8e371e3a03a406b939ba70a15ea71bce372733122c78e8f0f8c824d0271bc07300da4e642d78e371e1e1244788539989164e649cb8f10a7334e64245806d09224e5c71b5399891601cc7879397835a16cc321877d0bd94e563ad93938eaa1732001c0fb05e6212c83e87b9000601ea9c8ce0d0926380a9c7c23720d94e36129836ea6730be48544fd581d2035c27e92530aed3f4e372878888eb0bcc11782cb21b202ac23a87c910060a0a78ec02900321d8c3b0846a823f3c74320811e8d03455c2bb45b38b5e4ce208fcfd31e3a1a04245806d0b664e347508e8b091a06c474b85af1faa190c08f538d8c723c7299ccfd5023d0c8617c806d06413a4e289806d00c63f6c739809305f2212c3e2933926c60c8639191b90e5a3a6474983211cf14ce607480d700da00a400c86e70dd219dc06184d71cb6389474982c909c602aa7edc0e700da009c16086e90dca0b749b1808f1c493f562d7934e9187009400c8765118523769468025003247540bb48c38ec605da337c1c7265118de46188dd088223ea2d9c06d1fa601cc74f85b31fa601b40398e850f023c7474f86370d0206c46bd848b004a00642e785bb02ee241c3c48371269e1d74748866f088625127e9cf1d1fa6123c249864100e618e47ed4fd38d023c7431c848b005200647e984910c863f540d685af08d64ce42334fd58c823f527e9c073005200647e98fc50b5e11ac23381b10c864ce6373811e9e4700a400c846b23e2119a470cee51edd22d63bb93388d031a0424580730052006445a938d1e4209fc791939111c211a42a2938ea7233c8c45a8073271a3c84787827f1b4601c477f80e501ae4e4415182a9044608a477b8f07039e0fe4209911d0f12140c75b5391916a01cc0da8f0ea71f1b044964f23916a01cc31c8f22a71b01cc45a8f230c6a3c763408f1782fe24ca720c58b0b6122d6720848f0d02122c78e88b526f64d0245ac49101ca035c038806f1de63c44780938d045210141d38f17070622d29c6c3bf26fd3c762458e41091e124478e538b80520064793c6af08d53c769bd85cf271a3c9c78e863f27154e362e7937b0c6a3c6c9a786370f11390672085d902fd3906340806d1c8201b46b4848b1266173c31a86371c7e09fc9c5d34f0f114e0e03680711c660bcc343c2a91c691a063159382823f009400c928d02ed0476179806321824cac3d486870d02047408f87469dcb06c407280d700e23e3c154937f044607847d683f9039e4474772538990722002403c2ff100d4e1e8f78228a70b47bc9bf5383a27618b29c0c2a31df54dfe07280d726bd4df61548f0aa6f700a400c87630ec211ac6d05379a5821e229bbc03920c94dce7e19369891e3eea89bc029003244da996d32d001e11fa98bc0e901ae15ec0398df322ad44ee245817f00e601b49a893691d0a4d5489d8f0f0b5e405a89dd36900e64d440368e8526aa3f140378f3f00e23e0c29e85430a9615240728197022a4dcc3dc87bb0f821f843e3881b03063ecc9bb8ed926f24c5c0ee913b1ea94de603780731e7e01c47c180d700c600647d282f3064e0b0c06180bf09f23f0404a884b03ce07747aa537780da01cc742803b01ca02a442981cf03a23d541e593171f2e0b1c7d2537380da01cc742803b00de3cfc0cb807aa6df44d40545369a6d2124c9a8853d0a86152c2a4848b26de06549b9817f01ca035c039807100de00a400c82230452076c209840511d217b43b1878912d611a47a28f8d1eb73f3c84e8f5a91d31d843c486e70dc223a29b9d36f032a4da424993510a92122c0bf80e501ae01cc037822908264ddc0cb8daf1e8a17b42d49372a6ef4d449b780e5032a035c11484130a92122c0bf807304fe3c8c6d185b30bda4dce9b993758cea1e229b9c76302fe039406b8029003208a420985b126e31e24234896b8dc625aa9b7c1b502fe21ca904c58b24114db60d88872a6d306d49b4536b8bfe18a29b4c07326a201b40388e6900de393c29e854b01ca035c1118229080a3a3c0f6838305fe427472a81dd03b6389c71d808f022a) (ReplayFast.packedGroup 6 0x16ae036807300e239a417982a91cf5096e03680731d3a073c0388e691af6122c03181dd1c4e1e24047804101f24d3c748915d05521f1473d82f31095047e0da807100e601b4734806f1c9e039406b91130442088c74f840f080a19040f78e7b1d1e3a7417980ff070614543d788b510b504763ab85b080ef047412d811f00ee122c960885884ff39042f6407781d2096c06b848b023e15ec03b806d1aea455a08fc077023a01cc036811f1d0a3a0c2468e88823f047c306806f00ee047413f81b101ca096c06b8229080a088c0ed848b00e6408c2d587b58b9a1d541e84687891a39b22d9ce2b091a3892190ce79091a39fa12dc077023a047c07380e500e601bc0368063004e096c34385b306423a447278e3b036a19040f78e9d21ba1454713804501f2139c1548e7b05e6436416182c7058239d2190c5b309160394037806d0a3e1ed471c8e4d036207bc32091151d2a43742ec8e25011e03e47498fdb008639cc72d83210cee4d8a3dac6410836123428f85b301d2039c072806d00c609fc31f81b103de445486e8e2b055239fc3da883508fe19fc3428ea30e461c4a3dac08f05e603dc3ed468780ee0474039806d1d0a3a0c24686411d1109f6179827c8c7f01bc0368e4d091a394231bc48b0c6d09fe036827f1c7d16ce036802500321d943b18d69036205da13ec2f91cdd096e03b811d00e601c40368e691cce12343208e6c80ef122c039807100ee096c249827d1f063bfc7c881b10c8216ca13ec07700e609f434387b50c7e21846f9878890c318fc03988611b461e22430c1b111b91ed6343827d023a122c3da885981d2035c2bd8731036a408c2d98ff70b611ed603b848b262d1a1e13e825b092601dc08e811f0c1a122c039806f1f863c849c881b10f020a8c88a85ed0b564e8c2e6867d0ee64e143684681a4024e1230dc7730b9909f612d849300ee122c039861b0d0209f411b822f0d0e0a8c7b8468781d2039c06b8073004e1cac2bb82a30dd60b047b1468180e61044790461b84b6124c08e848b00e610449b942b78f7201ea13ec78103620a8c154825b092601dc245807308223dc47d7825b092601bc03b8073091610447a5803f023e1834074802901f60bcc13e82b70cfe0a0c40090710f8e218c986851b1fb2135c26f84fb1dce125616580aa88231904960427d81ce039406b80730032009c39586e30dca1c8c8dc827c856f03a407380e501ae01cc0148019004e1b4437386e90aee135c387827d8582030c7eb8fdd1f3a0adc773425b80ee047408f80d700e601c40378fb71e32380c7a28f8d036207bc12d8fd101fa145413e86430f1212541548fab05e61044140837f07063f3c2d4c40524a9125603980711f1a08bc1518f6c882301cc0388f8d05e6018c401907121464a040478f9b1dc60b7483142b78daa0ada13ec0731fa2145407e81b100e601c47c6806f1e8a039406b8229044610140ed8f5a84b701dc29d849480ef096c13e81950922123c08e80770c82096e13e819504b61244247811d091610442d488c301ca035c2d98ee51ede08a42098375267916ce07480d70b6615ea208c48b00e64dcc6f8934084fb1244247811f0a3e047424580e901ae01cc038806d00c609f40f7841126e63e0430d857b26621cd47df8fa30d0a03ec99680028c37176c2a64411891604742478491082206c42ed85a88823047c245811d091e124412d827d03de147c208861b0ad201de03b8f1a8c37216403880630b5216cc7c7800305523eb22d9c8c322ad16a69bd93411e351046245811d091e124407480d70a9a15ec78d811d01d2035c245854d0af610422a6c5d910e511ce30d88490fd509f60378f3d1dde1e049b6425b8922123c08e848b01d2035c039827d04b606c42ed857526e509f69bd8f0f1e35096e248848f023a122c12d8fbb00ee09f2208c491091e09f615188e080ef1244247811d00e23e3c7dd80250032173c0b9817706ea3dbc117811f0922123c08e806f1e8e07bc7dd80711f1e147c0ed81e105523d7476a8fad012201dc239932a84b7230c07480d70d01047624580290032047423385d50032122c014811d08d219d433c8e370f0201b423385af0b52096c78e811f0c1a03a407380d700e601bc2e785cd0aea1dcc3bb854d078a104436087130b6638fc71a8e4304fa1c644a745b38a3e01c403784911de63c0477d8f0b1e5207bc11780fb05e61a14430906c8a9b047c306807300de122c0148019023a119c2d485cd0eaa16bc234867906f509f6038806d1c661a14721411d891604742d79396823b153421c84991c6e047c12d854d023a09f40f7851f00e20aa42d9868709fe13e47808f0b1e4a025421080768d0f190475d45b389be09f40f782a90c821a1c785427d80de1904779411d8a9a047c12d851f1c6e122c78e807100de16cc9a08ef31e0207bc3da8ebb09f23c9421082a91e16025403bc2f301f6018c00190a300ee428408e847f002209f43d747b589163c749a084df0d0e4df2208c4110f111a1e07a803900e23c040318475270116ce036851f00de38fc717896b09e213fc0f78e3d1c2e03a406b857b00da01c4719806326621cd47218e3524fe4284988454d823e096c28f8e37091612442d9845d0a9a18ac811454d80da25ac33c8e31270601bc71781ef09be018c2a687b501fe1a1a3dac7b50aa9)))) (q (q (ReplayFast.packedGroup 6 0x3a1c14f8e7104fa108412d8e77058e205c192472980da047c03b81971aea400c115d1ef00e201b408f8077032e39946ba806f0f121034115453f80e201b408f8077032e39946ba81950916039406b806f0a7d16ae038806d023e01dc0cb8e651aea065424580e501ae01bc0208049008e38847418e570a7f14fc89687891d12190c114840d0f3e08ae1c98e81070621a208fc07900ee122c037806d023e392c08a872d1d1212342898e830fbe07bc4038e770e6608ac26f85ab00da047c245807700de392c08a872d1d1201e4289848d1d061f7c0f788071cee1ff43f187dd0f8e01c47328d7501ce035c0318863269e44dc72b822f0f52108474384f9232a388407c80ab20fa0b0c394834a90c701b40378e4b022a039406b859d029a073c2e785d5044508ae036811f091601dc0378e4b022a1cb474480790a26123474187df03de201c73b87fd0fc61f746ba80e501ae00a400c846708d2167433a8679232a395c023814d039e08ac42dc5e7044116ae3fe87e30fba047c03680790e5a3a242468e8300ee01bc72581150916023c000885f1c42137c2d5480780da01bc72580711cca00a400c82f301fe41f4435885f09be119a3efc11f00da01e439687df1d111ff608f806d00f21cb4744807700de392c08a82b70fbf3a2c31c93511e2d1cce023829f1cad1cb6036811f1aea122c787425b811e01c40368e6501ce018c01387c70f52096c1178e711cae0b0416182d5015603dc73b453f9faa03a406b84ff0aea053e9008576823f047c07d80f500f21244247848b029e3e9c7d1853f1da5053e24580e901ae434c03c84911bee053c39687330f11053e245807300f212449b9811f01ea3b7403b806f1e8204540388f871bee00ec07380d7053e3dac117814f0a0646541a580bd222a08aa0a7c0d70052006423480c30b56199416187df0ffa096208fc077007601ec3dc87e10f7601e4248807700e201bc08f88071e823e1c08a81831f6a053c42d8639056e3f2a42dc07700f212440378f41022a122c78e87dd0f8e00ec014801910c6119c234859d0cea216c0a6486389be13dc27c8edd0152216e0e7822b0a7b10343c4414f80ee01e4248806f1e8204540388f870f761f743dc803b0916018c01480191f92025421087a504b63dac7cc91370cf21674234814d029e073c1b3853d10fe1422403d399023d1fee08a8184856f07bc0c2411f80f212442478fbb0c8201e424780711f0212447dd87c110361ee4840848b01d2039c06b807300da009c2bd93310e2e1cd47df8fa30d0a0bdc19390a905860b047ca4079891603a406b8073023e01e46f982b726aa3f0c320933e856f01dc037807300f23cfc08f81970076122c3fd8fc301fa0adc03c811f00ee01bc0398f3f032e0454245803b0ff63f0c07e88070c723f140f7851510b6190c6f988631f4a102442c878890c701cc0388f8300c60bcc4614807823e01e4039848b00ee00ec0378f3f032e1fec7e180fd022a01c47c18063100e3f140f7851510b6218c7d282f3215a1ee4461c84b012602447cb83cb1ea9218e03c811f00ee01bc0398f3f032e0454245803b0ff63f0c07e88071f8a07bc28a885b01ca035c2048227039e061408f807900e6122c03b803b00de3cfc0cb87fb1f8603f408a87e3205e1f743df814d212e167489b8f6890b701bc0398f3f00e23e0c03183931f660bfc1c1885b210d201e03c80730916047c03b803b00de3cfc0cb87fb1f8618340bf913b12651fee03780731e7e03a407280d700c6190429f85750af64cc476c84f10e2e1cd47e3808f01ea3f0403d8fa505ee14743dc87bb0f82212c3e3881b03de0ca47e283f922fd16ae06b80290032030423381cf0b5514fe78e80e921c501e624588631e3a01dc08f82a9007601cc09a806f036a22d43c082a31186065c03c8f4b1e723cbc4038f430ff63b044b5853f03ba045c79547fb80de01cc03881971e6a06d401d80d700c6023c16587f5039e04f488992771e9a1fec28a92788feb0b2c11782f3212a23dc1fc87c90ff6200c93b828106ce0dfc1e2453f80de01cc0388f3505e6122c78e88b51e9606d406b8063003225ac0ee88e91e561fd4841809103d2206c069853f0a220c9c7a482c309f2030a4b5c0e501ae006411082230182140c80148e980de01cc0e781dd22e23caa403c06f00e601c479a82a31e5e08bc1798781036a3c7407280d70052006420288e904420dfc0e7828110021f1c47b8ec1100e19d44a7c50308d123de16580a691d3101490783c491871e040da887290c7047c03b88630f0206d4461819710e52386151837a91bb0c7c20048c380e601bc47b8f4a90c7122c43188b490cb0ecc43248b581d2035c20886412735218e24588618ec645d242cc0e701ae00a400c925306961bac3748468900f44549bf468183da201a2d5c59d0299047e039806d00ee047c742453d81ae006416d80be84b7024c11b87a8823f01cc036806f1c9e04546bd848b04b64dfc209811f26f23a7208fd37f00da01cc0378e4f080a3a3c0f680711cd2103c73d82f30706047c07f853d0f5e42740478e5503ba389a29ec06d00e635ec29e85110a7e3a6c49691b90d01096e039806d036a19040378e4f0c723a7c0f78e9d0a2a190c08a811f043201c473480d70b9e096c72a80910b560aa473d80ff213a1ebc747837f24a9) (ReplayFast.packedGroup 6 0x10cc8fc4e31803e008416080ef09ad387e453889d1c3d38be34287a69c3f387c44a4e2d8e8217ea715c1c70c0d38a60e3893d8c0a1d6c1ea490192022256047809312ba22543708c871279389e01080552422136a712c0db01ba0b0401a84d69c4714dc18880f09c3f025404986b51276386e32886dc92231bb404a80930dba1944357893a92031ba437288d1a39a250244ac95d0dca2252455c091012a24448e185cf12012276453889d115a22ac8e8892a9157229c44e88ad1156175c4684e19838e1cca44ec8ad1c32025404991cd23f62274374894a9c33025404986db012a023c04982cf0e3213aa456c095012622b437086e7129f239c47591fb11e522b645688e50dc6250449e8095012647ec4a548ad9c32253c37588ac9c33024c0478c8784a60b424b5c35d0729253e8e68894915b473447348ab812a023c2a284ea914f253c45686e111564734453494f9156253c49d91cd0d5e229a4a7c8ab012a4baa481c0fb0f4d23de1ab83d08e1f14c4188870e8f4f21c43d34851846e2142474c05b02f1230e1968278916b1114934487f90de321c3788c8c90df1bdc3798c8090d70f5416a904290d32ce462b8147149121966798445198118de01c863690c712ec026485f845e0bfc1404101820246ca42cca19143a111450d480795ee111456e47338b1a1812396c0f90a2e4362394c75d225e1c3633080368e171e7c39c463f8d2a4c82120c241208d18de07a924d00f516ce297936a8a9b04a4857453f8f3a3f4a25bc03b249111d610083f6847308e414744118e1603bc386440f80b202fa171c41b0a26469c3e490a108ed096e02984b70115047e1a7874680f31a14992406380de01b4031811f00f2122c07280d700e200a400c82e3082235ac72381b5116a1ff49bf822304b60fe420781cf1c920a8c7228789223a19d44a78e188823122c07480d700520064247841108ea15d412d84690ffa4dd223ac48b091e104407480d7267e122c24784750822096c281880688eb122c247841101d2035c99f849100de039406b80711e6e3b0c0da82a326fe088c1548f3107f2073c88e8f3a882301bc78e8dac85c7190403180790916096c3948063091601e412d8f1d2229096e037863f091e12447a340778ec61d7c2f6406384b601dc23a811f026a122c396807700c6065c2a6406388ea096c03b811f0e66190403b811f04b611d4399807300de18e42d5806d00f211d403b811f04b61ccc31c806305c50c862e687730da10b8e74b848d1d41018e03b8079023e096c23a88590e66190c20881150b9e1e0407280d700da018c0f7851f0f120aa429f83210eee0bcc17185b3011e010407b90c10f5e1f1c1c1863710ca088231bc0f701ce039403681cf043223dc15183f71cb114fe31b807908ea104403b811f04b61ccc31c93a300da1e0403980710a7e1a9c9ae463781d2039c391871085c7122c06b806d0032030c37482dd0dca0b8c31b86d11d2a39cc72d867f01fe024c9b048598e6618e49d18781091603a4073807300e2445437186e70da21dcc38886a68fbf07740604733826a122c396c78104fd153612d854c88eb1ccc23a848b04b601dc3ef81972716173c39647df8916047c399847504b600a400c87df0b9e3c9a3efcf1d116a0a8c0368e5f00e239b407280d7005200643fe937f04461e2415483f9039e19d473f911d08d2140c7154733823e1e042458f1d0e661ff43c492530cea1b42399c5cf0c86122c791472d8c6621ba23ac0790a261244245811f08ea1cb478e802900324dfc3fe873326ea11a2399c405081e3c74038806d0f12494c28184f70dce387470f8e231c521e0436880ff05e607b41c180950cfe4222396c47500f21244245811f0c8618e439685131e3a01c4036878105461e24929850309ee19d415486d11c3a38b470d8e1f1c5219fc0f7822f01fe0bcc04a906c8e5b190c2458029003211a478e93748a832004140447580f2096c03b811f00821cb439985cf01f2144c248848b1e3a039406b807100da018c0148019004e4dfc11187fd081e073c3c492530a8219d423484df0dd602a488d87c921421e04368867f074e11fc4348421030239ac73e84751cb91cce24587df0e66047c78e88078f121ff6209937e8fbf03a401484f709ad1cce08f825b0b9e1cb604f848b1e3a00a400c84670e5a1ccc32192708e67122c8b9472d89164d3c014801908ce14ec28446878bfe07322d5c74d0e9217322a7c2b5218a4a0229fcea3091a3a62208c07100da1a1c733425b836a047a115c635267d047e03b811f032a01b403c848b00de08ac7258dab092210449a2422b80ee047c0cb822b00da35d403c848b0a9e12347878e88845701b408f8077032e35d40ca848b00e21044744825b0456240c321878910b20aba115c07100da047c03b81971cca122c0ca8d7508223a2412d8e57045e16ac01480190e5a14fc234867504551cb6036811f00ee065c2458d750c861e24394c5cf269d14fe08f8077032e137c42f8115032a01e407280d700da018c11181cf0456140c27b8e211d0e03e4054842121a108ae08f807700da065c6ba822a882303a407280d7082219049c3857a84b7047c245913704b6173c481425b8032122c014811f00ee065c33c846909be01b429f8e2101f201e42d580711cca0454073802707f21ca437584f70582)) (q (ReplayFast.packedGroup 6 0x10d426e48a59e3a2d7a0a8c09d08a2118426e803701ba03b40e181e302a208a2447c2b109823a0445291c5111e2e2436f8f498d6a2e02452c4c105623d242c088a5057602f404e8b9523863a3c0db8b7903c604d48ee85a50a4a10e49b24f4996da47145b44f378ee61a9a761d1c51a2647ec68b4e2d9c5a1b725c5cec317161b7c5cc4f3596ae3cdc5af48c5918a3cd415884c11e923d2e67e8cf923f634027a4cf71118a21dc79a8f4b056213047c68f4923f61b7454886470e821d0c0a38f5c9f1f0f643c84f8d9a4a3d1c5474f7189820ac44628f351cdd3dbe0fd812903993db63a285a29ec7051c36e86470e821d0c7aec36d0b4a093421c867c9eb7043c2bd4f4d9e8e34827a5cf35118a21dc15884c112c22e4c67c8f499a422a2c7a3c58111513d1669e8f439ac63a3c6904f379e6e2d9279fcb711c962e6a79ed2b117cd3cee0db83d09e730d341e848838672220a79bcb611c962d6279ac77d1e5d3cc61fa83969e5f1d7c3c44f298bc23ca2795ca89028e33da641c6f30dfa320a794c43300661d7c3b785cd11460d740c94f0b8de61bf45c548c590ee23147854f25867a1ce2791c03706ca3c862cb875c918b14c4266855d01da03a419e88c49e3b2db45bc8b951d1f160497648c588de3bdc15e903f013a130439c879d118a143405d80370d820d9404f82bb1d1e0f44780c3f71dff165c0c792069d1f0ac40db8eff1d1e3c0467c48c589f22314176805f12cd3c2e19e8f0a9e373c6c69e4f17a2ae1432785c87709ba3c2c2138433005240fc04e8f1705b61ed63da856d0a191ed615d87b49e37183c6904f198e9e455a78bc87709ba3c2c2198029057640fc04e82ed016a1ed607892fb03ea1ed278ac60f26753c3e07f90d688df1d7c2374f0b90ee3c1e26e80331de53a3e8e28e8f23ae2a02780d1d715153bfe77f8e81238a2da45c48efb16e93bfe5af8b6d16f22e5477dc58125213bde15d809d06823bc426e80290066109c7798ef723de14343a7856d22d20f4277bc3411de2027405a80f123de0fc477ac74f07a13bce0f981cc9de31574298870a90ef478443b4eef8ebe05ea773c05b05d93b06075822890ef21dc8ef46df8ca21bf436f4ea3847619f2447d1c5111e1b6a74ac33905d921be4378c889d2335842a48c8c92cf1b342354961a38a35548fd8d50927f017c286492588b21432485c147256122a60a385a2911f2e243798b8490f709d433e487790ee22a415e81cb099e24943ce879909a20274260887b0562223c4b091c523f624fc03186c711a5223e4b3888f1d82242a73cc74306d522a64928799099e1344158809d098222bc73d856b016a143474884391d0222a43a085a0926f2a3c0a38cfc925b1bdc830492986821c2a492c601099e134404e81cb057a1e2473c887b9cf600dc2b580b51d2921de43b887b099e1344158809d098224947488929126e3a8c8fd892c9d47018c464856523e53a4615e81cb1d4600dc230850c924b0af40e584cf09a20ac404e84c11d22249473d80371de23b9c66f8a73028e3bba778c56d0686143402f82ec9ddf0cec126836e9dcf471469791fb1a653a4615884c11d2129be8e286dd19b629bc3a18ee4924b24a48e289249dcb051c1b5487b90ee21ea771c14706dd3b56136867c9d8747ec9758b8e9d83051c44fc89f0b453a8e15e81cb1cf600dc088827505d93a868e28cef23f633aa43dd1e510f53a7e3bc875c91f7110c93448c58cf20bb244fc7410db9220e13682ec90f7143426784d1056202740e582bd10f623ec4628ea090f70af40e5850d036e134404e888308ae118401b8063113e3a6c43d48ff828e169a442c06311ad220e28684cf09a2027474f82bd039614340db84d1056202742608459006e229474d8883238a2212462c461006e018c46248fb813a130422b8459006e23fc8e288fa9d43027474fc46b0032017c19d8e7a9d3b15243194e9b828e074a454c6dd0cce2e0a452c8a5238a22a274cc12302f11c3e366870e9d2f07cc1134e958a1a017c19dc33b05d939e63a48e7890ef133c26884f9017602d443b4e9383e603c2748cb75238a2de273dc2bb039203c243bc2db10ee39ea747c1d514b53a1618890ba9d032d6c8e28b5e9cf70ac404e84c103960af401b88ff238a23ec9d1867c90ef0b6c43b867d049202740e593a3006d21de04f8e7b10ed39fe2d18e7d8e8a0daa73dc1b70562027426082bb039203c473d91d7238a220a73dd1d7110939e603780730b9939d6188871090ef072c04f81b7013a21dc15e80369ce71b743258b8690ef075443b4e6f97362e5c8fd8b929cd703f48a14e5f84de452a3d9c1e90f6539763b493a49cb703f49974e59811e4c4272bc44125ed395607f92329ca301a493c4e4f83de40c2726c10d22c9125602184949c971bcc97c4e4983d64c3a723c7632615391607c915c9c870c2493a4e3f823644c271ec0f9230d38ee28c90c89c7301ac84d45b383fe16ca343c1ff0d0d1ff632187fc9c63080c8944e2783f245da712c3b32405214e07a88529c3f0d5c1e749118182016471349018dca1b8c456890101ba03140618e290042136a480c6e50dc622b426c84d71c52008406348ad9c4a38c406148a780ae09e244ec6b50d9a122244ac8a7113a225445684df1202387c4884e3789b2135c2c68e35884e16c2719c4d909ae) (q (ReplayFast.packedGroup 6 0x3b9c7eb917721ad3f5e3cf834122620b9c17480570182036c0838fd6a2ef0cf47e843ff87aa0f3c0db83d903aa0ffc04f831b05d1435e7ec8fd522ee353486b8b92a2ff051c87151779dce3f647ea84c122fe2a048bb8a54a2ff45fc6199177180d45fe8bf814703a607640db809f07a60ba48c3c3d920b145fe5c38b5322ef11142769269049a45d604f82eaa2e722d48b8c33d22cb0934173515d96962d348a5c6fd20dd450e21a86629dcf1b04773513b849a0da289bc1b723bd44c629285310e7142b62cd81cb0c093b9e3658ee7215a33e488ac2b121a313048e24ee78d9642b4868834105623f6426091c51dce3312856d0d1215a3bbc6a650ad8562130486e90d11dde434485682b11fb23f5465e834109821b7436d87430dde24a429d84e909d610fc04f82ed049a0db436688689dcf1114276809f1dce0bb270dcb831c362e02868c2b11fb213048689115238a326c67c85dd0bb2316c66f911b8882432288acce921bb386c869cce70d6233b2868d0ad05623f647ea84c121a2434c86e50e3888a169a86ed1c521af331422285a7028e2a2a868d0ad05623f647ea84c121a2434e2ec85e10449434665e8d4d1c361b743a085a10b4610fc0a388690d6629ea856c46f215943262a184e8a177150c31950ad89820ac473950a986ba48e284dc42d0a5a135a7eac1c70c0a24f43a6859b08660af48f7878909ae1e7406e80ed204e02dc0f1815d04513f4613682e69e0307348b7420182a23f64074809d040215a43ce87891e021d3c1e78fd11fa93c060f981f707a53bc61ae83f5079d08067ec8ef101da13742198151207e3c040fe8201212b4e4c1ea4f0181da1374219903f079e0f4c3aa81fb0b993bc60a88fd91de23c041e983d506ba0fdc06d82269e0305447ec8ef1207e0734019836509ba0f3c0778f00a08f42d45b84ef18f3e0d0417382e91de2454c26e874f00660f541e78fdb83fa07327ecc151127a07247ec86011fb601bc03980e7208e0f3c90383f6a10f0cf41745047927a01cc0378601272540c627a872f05d13f6e04e8151099e24f40e481cb09a23f6a7ead0eb1faa0c5c39c4fdda1d600dc05d82e89fb743ac17382e90176097401b4fd9899e47bc1a0874f05d20f3c27a83ef1faf42ec4944fd5a1d648d40784fd38122023c8eb4fd18a623c92190c5250af5006600c832101d23f4415e80bd12c24d9429287630f124bcc2e887b51eb53ede0ac80368f6b02f415e809d01d23f447f482bb207e25849b285250ada03c40df87b492c3027421385af006e070c0f14321857a0064190809d01d23f447f4845d0b6240fc2ea8ef70066048426e85cd0a4a1d447db4321857a027400c80e91fa23fa415885d30b9e0c8426089611dfd3f46010845f01763f3e26e85250a193bfe6908d63216a34f277bc09d006e05c471a447582aa0622190c01906420aec15e8ef71f7e03a481f85d51dfe11d27dfc02108be02ec26e855d0a1911d60b884749dff40fc01983651dfe13741e88f1781da0fda23ac09d0b62109c01b836502663bfc23a83d086430af400c80e9013a3c5c7f483209f6f19f416d850c86430c842e98fb70ec61e242e787a29f6f0c8400c87630f121e740f98227039a037401984dc9e9717540b84f17803a0084783c1cd01da1372190c5d3003240fc77b8f0701da073400e81231cf616c422e80ed039a04a41904ee7849a19b200cc58d00321812761c45f23d939ee22a8e7b024616c2739ce731725006626784d1013a071c0e580191cdd3a8603188da8033163400c8e7b0ba6221245ec06311793a7e03188ce9cf711542d885eb02e139be0e582bd0b1a39ec01b80b508be14342d881111dcd23160768192911f00cc010817690ef1cec36e4151918a21dc78b8e6f056213044478e9f1d4205447a54e9f89823bbc10c8d0119fa335c7258ce2911f39bc44782b109823edc7618e9f02a2084c7df91fb0dbe1abc6ad4fbf942a050c73c86dc9d8739bc44780bd0562130476186dd0e8638b40db92a69f6f39bc05e82b111063bbc26089609f5f0d3c1b64fab8e8a17ea7c6c56701e139be7378f8d19f23bbc0a84f8d9cde223c7d581511a42160474f8ed584264a845074e9f857a02f40748ed482a31d843c482bd057602f4074809d1f6605449b2852509ba00cc0108433086a3e341e68e9e9f573bbc7d78d2081d300a40744e6f89823eac7378cfb19f23bbc7d98c1119be183c99d92ed23ee2ef439e81b726520f643c94fb38ebe1e643c44e6f8b0202f42608e6e9f5f16042608eef1ac608649768d3c9f5b165401b4fab99a63444690875f1dde1e2460f87991a0e3eac21c91e69f5702f42d385a10b3e09341768f978636100278bc877118a0af41588f171f2e11bc2608f9d09821b7c8e2846f0d6a351a7ced1c51aa93e668e28d149f2f21dc462846f1f2e33e42c08f990ad24d9421c85a09f3706dc8e14f998b0211bc2608d3d25da358a7cbc46f1a413e5619e82ec9e7f2e5c79f8b7c9dab05449b2852509ba10d476a4f918ed60f743c84f8d83c605dc0878f71840a03c27aec43926012e2e7478b7c914b083c0bb488f857a0ac4260888f1e2e2e2c4524e6f8b46470c09a81b703c52e2e5c586ab1cdd22963b08789098222943cc8e6e9e2f1d843c480bd23de1e7478b845102a203a607484dc9e2f1d8405e8f169e3b) (ReplayFast.packedGroup 6 0x192c5998b4494332d4c5a78b86942f1d4c37186e10dca13048f08a1724661b8c37086e514323f5c0a3938d15a5286665c8b8323e62bfa50bc4c11432287c5a787530dc2478450b8a83098229ea50bca1f142e2864513c0a5028e076250fc75323c2287c37086e3149e130451386b114a9289e52b914b14a1287e50b8a190ea61b8c3708a1f226e130486e9252943f1b8c370814722b9286650b87530dca478450f8a19145e289c2608a97888a41bc8e28703116a13b42748255247a03e48a34a2f943e28648bf8a169433287c3a986e50dc6478450b8a19028e13048e282b121a624f250fc7530dca478450b8a1f0dc21ac45804a1f8dca13045178a9722fe287c86e8a2695370d7491183ed0ee20eac1208394952f1b8c3728ad122962b62517c6e10dca2c0c86e8afc942f2a5c50b875323c213045178b4f0dc61b847194a2f8dc61b845a58a2f014a1b8c3708b4b098213b421f86b316712a5e5a68a17a3c21d4c37284c10dc21b8c50b8a9b1d022a5a5c0c77107560e525a6c7530dc61b842608b4d09821d4c5c084c125d12e0637186e117be1bf45a6cb4d169e2e025efcb55169e2e22518c34f22451d4e51886bd14621d4c2608d0119f243743548cf294631b2c5184bd994522ab2570cadf20de1bf45704b15a42a2ef2532c347082d28c658a875310b32d8c67c8ae7145233b23a9c8590d7a2c543a9885914ca28c454884c1151643743548a8694cb42b426781c71c5218143ab875b20860f4433e830f08c20b04452802725f528e63ba8398946328c4519c14714b928c642c8a3114661af45c94a338982437435e86a9171928c635e8b9a943b1ddc94c485990b22c545188bd923c228cc5108a8b04a6287422186c9149528c642c8b1509822f7c53284c1146228a45128a2720de1bf43588a1e946328dc51c906f0dfa1ac45184bdfa3c21b2c5404a659c520ac48e248a5816622940f14859962a21645328bdea26f094c7714bdf828e2f649c68bde9edb1e7c3cb8c3c97bf11bc5844bd988de3532552c24112d5296e1208a5a953b3db41b6470b868e1c2a532cb1510b2051c2608a65153a4e340a38f4925622aa486e86b115492a76532814709824ac45ee8bdf21ba1ac45ec4a65828e130453291c50562488c54e938d0d962ada54ec35d153a1b2c7a4d2490d664c0c5634a65828e29947a490e3a1ae434e0db81d29e931b2c6194a6586ba13045328a9d828e0dbc1b587430dba0ac416482c523ae0fec0db83d907ad29963658b0094bb44dc0e94a5b874e25aa42cc85914571b2c5c9434997361bf45c6433586920cd242cc4c110b2286e8378a1b0d664c0c3588b409437286c37e8b8d0d924c0c59d4a1b8d962e6a42cc4c1171243747a447538ea638a458a8859153a29945158a5f1436130486e8a5d21a61aa452d50d39452297a54ec859153a434c35e8cf8a1a72c5442c8a9d15c6326c05284c119d213b42208c5b0d9233e254ec6c110b22c5426090e3153a130486e92551452434a673c6b119cd49565738ae18d622b82871cb6516b62d8c83786fd0d622d7254ecae919de28a6129929690b31d4c7148b15153a28a442c8a531442480c3608a7c943b19ac32486b1150921663608b150ea638a454e8a1d10b1407e1a7901e943b130450e8b4f150629ee54090dd14f528762608a5514ae43743588a5090b3287442c93009fb3094c90a4a29898228e450b8a3314521aa486e8a30945313045198a29145e2d3e22291c509da0b2445a4a9d8d822c543a98fd9153a13040a38ad3169e02948eb81b7256213b4222916d17b52d3e9c68cb895a7051c56990e315fd2a762608b4f153a02947eb84ed087e1afc59e4fd98d823f62924cb1121ba2c127eccfd9162a49240a39255014a475c0db86050afe168a92ac4c122ba43749c69253997a1ac465b5249898249248bb8b03160243743588afca493130456c8ad721ba48d63588ad0a3e7029489b91d6a2bb4e3465f4fd98d823f62892c7732531437632886fd0dad3f6658a84c11fb2192c95e8b5516a61ac48ae4fd989822e1c5a58a9b014a13b421f86c916713a068e2844520de0bf427688b5014a028c1189125247938ce2608b5522ba1acc9818b308ea72c5436087531d0238cc8f08a5e9c670ac42608e330f3e47cc8e28a5a9c670ac426091c5013a296c6068e33038e03bc1fe83d920993a063a98b150d820ac47408fd90562130486e4e8189820ac436087531d013f665718c9b1fb233a286ed1c521b929ee3588a7aa46728cc5108a5314fa480e12992cca3e7071c8f6c7890e9a18128f3cb0b17d2094c7d750d786ba0fb41e848ad8eea25aa44fc25311691d4e58a86c1115a0904158909b09821b2c44f8753151633146a681c703c6111430281350afe16923a9d1c50dba1b6c54086470ca21bbc0e387531a8d386e10981768ea71a9c3a98604913f2c5436586c10562130470d889f161233147ec8d4c913f051c15884c1113d386e7398fd7238a1ac470d4fd984a602941684fd7953a2e0c5a784451fab029427648b380c622ca58ac6cb16293b9e1a7913a962b3f647ea90d714c63f647ea90d71dce3f5c58a8c1522cb0ffc200834d063645941b44b1596462c545b24b33a0de4bf437e8b330d662d7258ac3ff06ba4b9458a51e5867a0b9a8dcc24d23670c6c17351778c964af286bcfd91faa))))) (q (q (q (ReplayFast.packedGroup 6 0x1d8c8f786e50dc62b5c2608ac70882173c8648afa9cf7054442d8a29122139ce1a789e386da3c9433549118b1a18143b191ef0dc61b8437281b7160232f405289e3141217ac65e84c118fa179c48849e3827a075a488cd310a8613aa42dc6c102a23864488858d0c0a39cc7ee885b1d02130470c858d0c0a072473d84df036e278c57d82530b1a3d324f1d06f238a0bf40ea81d3026a05142d884390c6649a407c8253247a278c055485b82a23864488858d0c0a39cc74081510b1a386485686050392216c7ee891109823a8c6038ab7014a13b422090d317f53a8e0a8858d1c3242b430281c910b63f744888e7309823a8c57d8cb3014a13b42208c7321a717ac1124ea38b1a18140db8ea29fbb054470c89110b1a18147ee8e72a12b04f40e94fdd9c322a042c68605036e074c7ebc13d1da939ce0db84c11ce62a7a73dc6e30c961e742b48e7a9ce728dc5c38e7303a6075409a82c91f3716c421c92689ec71dcc3ae4f4da4d23c941b74e7b8bce088408687390dde1b5a22ac6e308aa39ec2b285b100aa143242dc85b09ae00d401480210bce3bda42dc0dd10b53d1605284ed03ae3c9621c8a2f826a16c2488c911099e134437281510b1a18140e490ad1c32027400c8a2f1e8a30cc4608f249e8b02747a28a8111163c968758f24945f1b944578b2d145e28da792c6e51e493d261ae83f3079d3d1637291649e4b0b9c5aec24d252d28be7ee836307fd244637281510ec648042c68605036e42b470c84c1145e2d746228c330c961b7483782b10dfa45c461c9269122210e45d085b1069e4b6a5aec4c116ba3c947518a9125ca28fa792cd451a622f5c8e2921507ba0ac412691b307f53a8e0e9813d0c6618bc7518ed520de3c063c683fc9dab17545044ea3999a28542a185eb19252d763b1858d09820d745ae82b112220ffc54890dd150d2f7e6a290dd1a6d24461ae858d0ec61dd4854875d09ae198406e8911204d2d767ce91c50dbe1b746a38647246d244648882eb0b1a2b4e02f8a1980b616c20a8c6cb02a233e43658a18953b1d7c1ae87710eb92a5e75182c094a32d9486e8b5c92531b944944a198d8228640a88d01098241bc37e875294370fdc1e74a1982a233b2480c365079d1d4e35a8cf282a3286c2ec81510ea61b8c26c8a1b0dca03bc26d803505820084370803301da24042608a19172635345288a17043a25fc54e8ad3144129461098d2102ee3e6c0f14a1994321d4c0a886e512021b843718a1b09b22f7c07784db006a0b040108433006603b481f84c114a23b5450b81cf042605dc0f181b7152e2d3c54e81432386274a54bd1c3152d29463a981510dca240437086e31436136407784db006a0b04010803301da13047808219043a219c5284f01942e084c0bb81e3036e470c68a4a198982054437286e30dc2286276ac219244608740e681932129329e5778e8f15f12e2e6588e8f194d2b366888e8f1a59286e3a9815114361b8c26d84d9207e03b47944a1b8ea6054437186e10dca13045c5875302a21b9437086e314362f7a54bca971599286e35a8a1a97bf13045ef41518d96054236dca731d1e29aa100c445088631320a8c7530db605441008d210b022e4c76a8a8a9d4719747514b8b97263d0c6968af9240632c2100c75302a213047a241518d961b043a981510db608045178b8b0b023a0410986cd1e0228a4528814314113c065808ac708861682740ca2514522a025c5caf314523452517c4c1170e1ad41a4906e9433286454f47e5969e2d4a100c1510f3a1d4c51785691e4a14c43f280bd0401293e02f846a945f1e7426c833d2261286e2608a1a915b1bf43b4878e82a31b040a8478b851622b20a8c1510ea613047408b8b1e021604527864b20de471415885f523861e2c517459f8b3e1d1a780c4c115e628a45274b8b97162dc2740c4c1173634a46aa8b111f3a094c158921523862fb40db916c9c6745bc8264bdf9aaa2c445a78ccc82a31b6c3a98bdf1c6605447404ef1869a0f3a740c2c309823a046988a9719653a061618e811d1e2a5c6554e819a2a4a5465e4e338ea605445c38b5316e2339e2c08b3297bf2f7c0a8c20102a22d325efc4c11aaa33348e282b122e52d3619e92e6966711142d04afd8bba2b0a570c0ef006a0b02568d1e71a9d1b6e36d875314561b2c7a64a9d84a62a72541c0a503b129ee0db83d294df0b041e74a579f36435a36dc6c10db5286e86e8d371d1e347236dc1cf0db6080450d81470ea613043658a5114523d22528d2891a29293e6988e8f1a29287e08180be8e170d741ea8ef103991b6e3a984d909b603bc2928531006a00cc36d82c10e1603b407781cf142d1b6e3a984db084e10d401984d90a62149407680ef1436073c81f84c11252285c1588a1f22620c6c16a867d1e52471465e8f9d1866345436d85811fea1e341fd4a1f89821e743cb8f63238a073c65e8f9d1a2a4a545374a1b8ea613045278a1b143d293e26086cb0d522e6c86e8b8c945f1d1c0db834d07a9285e0e68a16943f073c5b48b890b023a3c5ba85db10ce168a50bcf0107a51d4e50b87530dc61b8437291e1143e28bc64d8a5f15c60294674825305a20ac449e81b703a928be50f8753142e1b842608a2f14521b8437284c115d22b845734a2f99de33b486e8ce6943f1d4c3718a170dc213045af8b6516b6) (ReplayFast.packedGroup 6 0x294c6a782530886323490f8d590d6e358a529cacd04a6110c90f8e8f1a32348435b8c6694971b0c260897f0982292c9998d4e94974ccc56649fb95c633ec674825323c21304669860f0bea1d0433449e38d86162466f8d2d1a7a2be412989e3088631c490f86b71a69278e9998af892ff329c58546c39716162422a84c113f6278c4bf8a5f15062c1c2608a850d86051c64d8a9b1496213c275843f15f9292e9588bb28d872a2c5298fdd087e1b0c5254a8594662a12678c3d92651326e58484eb19892a165108a451516294c18f85470e3e1bdc3558a84960f2c2c54684eb198d2a0e5838f2b15122a0c6614a5f99ee2b8c64d8a5f09d7151c05284ea92ff27ec22a8b8b0b1233c44bf8a33151925fe22a8589171627ec3738cf112fe3bbc7d0497f88aa16245c589fb19e23d0c7d086ab12fe29743558a21148a452c542497f828e25fc5228a850dee3e4497f8a3c9f4328cc5454f439e5629745444cf18dce33dc67d8cf90d5633c437b8f431dde30427a1d1df036e297c0e98f9112fe4bfc5de49e388aa2e2c2608d3b15f234fc53989e319620294275854518e21b0c69e49e38dce34f43558d350dee278c8238af89d230f641fd4b8ba3c227ee22a8589098240fc4fd8e9109b2136c0768e6f246e3e845c58f43109e10fc74786c318cd48de7948d629f4333e43558fa09d2327ec3b086e70f121304748879b1e8633e2748c4c10f461aac7379237161630fc2ee8e911fcd48de7d08ca71d1e346460f914b8dee411e18f871c9f43334c7d08cf09cdf33dc68f8e8f1ac127ee66f8d070b0234f42f085a3028627ea2c4c5891cde411a7eeca53109e2a22737c4391cdd2a9691183ed1549278e7778c2a8b1311542c48e1909823f74823843908ba116c4f1884f228f174c66250478b1238642c68605036e16c409a81d3208d448e165836ea08f174c5454fdd8d8a34f24f1ccc3160e2a244f18c888b133f7421c84550b1239be2e98e6e9fbb11542c48ea30b1616c47a581350982174c5848d4d1ac6094c5a6836c8b13162422e8eff884e136a2c4c4c11d463bfc26c84db01de143c29280351e960b047df85d30b113e8630793428b132c244af8cc51ac6151c30792ed23ee13ac7d0873d0b12028405287b30f253efe2e98d5e9dff3a8c77f8f4b8ba6348277fceff0b6204d47a58f998ba6358a7a5c4c11cfa4bb277fc6e701d20274260857f0eae163c33e84dd0a4a143402b8fe9047a3bde0db85fa9d47174c69e4a1788ba16c437380e90eb2197421a915d09ba048c076852522ca07322f5c7a30f11115604e81510ec611540748a170bd528be517836a9d3f094c73dd21517a538ce30787928bd7006422a86cb1dfd11560a885cf0d9600645c9801902a2386422a858d0c0a06dc6628a8b1a7a074c09e8a0f0bd618cc2a18c8a93c7150c97a4455803205442c68e190c0a115474f84cf09a2027436089e309f238cc5c984391cdf35349998b089c671b8c0e490eb1cde0ba24f1c1511c3242b42c689e30dc616c428680551e95278e00c853b0c6634f200cc6cb0031216e12989e2803305443b1809d10b603a400c8a178f3a179c89184d909b603bc0768035006600842198427228e38cc77b4019898200645cd8961a1ba1ad45c6401990b6006426d842708661364298852502a213044b08a17125216c43608e7b05621ad48e286dd0ca2351a73dc6e5067a03b407782e91cf63a060ef916e9cf70ba40ef83d2942f216c00c84d90a6214944b0892909b600cc07680ef0982285c1588e7b238a3e647ce8cbd1a623f743078e809cf7216c00c84d90a6214944b0892901da136c01980ef0dca109c21a843302a2130433e824d0b6204d49828fdc92c31b0426086b51cf628a4924401980322df442d87b5a08e2e6a00cc0191d4602f4371815110b63efc07487b512c24d923dac1510dc61d8c3da4ea38032054442d858b1d453eae5e78c2307ba34a2751d13109823a8c3608fab0c9640c48a591f313c6094c55b8b1124673c5455351f38e8a0d3c9768beca2972bec7ec8bd6a0632f3c7ec8af29f5734546aa8d3118663c545ee4ea38ec613041ae914b0d821c2c73d864b238a0ac492483d504a606dc4f18fab1a3a43746944e7b9aaa43746a3470b8eea19843ae401982a21b8c42d8763098247cc929801920623a8c73d85b10a1a04d4385809f246e48f4919860f25da47dc39e81b71e0e1e4a929c4c114521ad4924523da5622f5a91bd2b1179d48ce0ec8a90a3e7216c36091e79a2a355485a8d30a2e709041e747b58f6a40c2385c35d0e16048c1ea514b8dc603a404e835d229645740e191651fd245c605c845f0a19459604e8ec3006e109c28681df0b6145761ea83d1061e0b028a5c52509ba10d472351478432087477b51318ec63f6e37191ee9c6716c40ed87890dca0b047194b4d8e8a4bb24b0c961057a2d32751c75b0b223a8c7ed83d4a2471b8c869c7632401421e7a283d29fbb285c7a2c2b10db93c960db8f0787b20f4a751c75b0b1e164478383d69d031d047fa4e7b8dc613e4843491186ba391a42dc1510ec613042c68e190c0a06dc42d91ef0dca1b8c4888a3716a63d1454f491182a2163442d876323de1b843728e19098224445128a8104a6192c8e289e305620d3c9118a3e9223054442d876323de1b9426089111cf63a0435992489d03)) (q (ReplayFast.packedGroup 6 0x34a469092851a393e662438f369edb1d6432e915c9e9705dc6a74f439a1616046714f3f8b4a338a79dd1f11e571b043d14ef781be16226acc097013a03540719292804702640118d1894b731a41e74a57804e092c15f80f08ffb3564653467b813200b48ae4267821e416a0a8c151221d098632e82610cf903a62e98a5708c6114c3b080e906ae05b41bc928b06f619ec13387890ffa329a074ca5701d2163470c81c70c1214bc52d40e981d2295c22e8ef71a693c1e2a3854916613bde0748a5708ba1aa45a98b9317362dc45418b8c96db2e543078b6c9d47194437886d894af03a452b858d1c32071c2d8860d02da174c2dd86db22ba0d743608b9717262e6c71acc67163d295e2e980e90b1616c40b686c11a6a1b042c585b102da03a471a8a5712222e5c5c98b7117362c7c737c60f18cf1bcc3b5878e94af162c2d8816b18ce008c52b4e3581d2162c2d8816d16f9295e2c585b102d6056432e865b14ae409c07286292745356607382c09a9f2c540fb83d09a6b2e4c5b88b5309863cfa68cc3d107a6026c6344cfb8132026c1e94cf781aa037c1144ca798d200dc64dc1c322b91b0e3618d0a991315142774c6986c60d9401b4c678dce196c52b8097160d231681f84d9118a173258ac1e3020608a2583cfcf0a152b8657c926318552b4618282c081d303a42c681c70c1238642978a5b0b6216ec36d915d069a413a52fcd5f2586331252dc45d145f109c26b4975898625fa36dc76106c619743ae46c39a8232cc63984c32201116e2618e4a81d31b6c36180e912ea116c22e84391f32174c30dcccd1926130c86440e981d2186c4bac5d31a51186e30d8f9912ea130c2e98d6525d6162c6ae85b10cb2244409a91f306d525d62e98ccc8c37297c66685d12176324a074c0e90dce142c05c80970c3647c45178eef12ea295c52d920923fe2fb409a824d1f5d28be2e987a28db728bc22d845d0d862b4436d8ae1160e116c58a8bd58a8e150c6344b1594ba2c52583c45d0ba632aa570c60f12fe130c583845d15c11b6e3b086e114be47bc36d8bb3995642ec63546db8c1e25fc45684c31982301c36d933b17692b46517845b08ba1b0c5688f4b08b6183c5d98bd50c612f8e73e85f697ab151c2a18c88976711748a34ad194be33146908c8b0c1e4b42522c6510dfa48c48304a2f945e1b0c5228ad1162a3d2c37985d319562e2e2a3871a962b174c6924ad181d229142be853b1e962974566c6c51a4929163b086e10d52297c8f78d1d1a42194437e928507b229147d54a2f8d8603a4517860f159a2b444bf84c315c22c1e379878f0f2a1cec57ec73d07b21b642fb8a7b856229ea570c5d319912b467df901b0a8e451a566d1e90af928be30787610dc21aa452f861b0f1228bc4bf88ad09863302517c60f1aae3db43b4933b0f262f9c1ec835d07a206dc51785f6951b1ddc4b54a859e7617da517c57f0e8a28ba541c4c321b91b0e36185d31a89297e370846e8d871b0c52f4a7d88223f3252fc5d31a15295e3ab865d0cb63edc2d846c39d461b0c0748a5f14ae29cc2e98cb294e71bcc2618ff30c021b5c15883d90e820f4c0db8fec94bf15f429d8a5714bb1bcc38d4a5b812e435c91181df152e16c415f8fe894af174c6a04a539de20da250bc4c323f60ac41e783d90c011b0e3618a16948b1b6451ec35d2459285e370846f1a151b0e074861b0d861b842378a17098632ca50bc6e108de1aa45ef46db8cb22442361c6e108de34f230dc76122ae15f2074c09d01d214bc2d986290b1303ac101904c81d30d9c074416189824baa074c5d301d22c4407486c31c32162457984c112fd03a62e984550b121b0c0748e190db6386481f8455098235949758a1709b2136c07680330866109c2d8813502c2064c958861b17c5285e373845d142e19f412692150d5e2f8a36dc4c112fe349437991fb0db61b5c26d87430866109c2d8813506da28ce162871c92ff183c8fb92ed036e1d0439e86dd0f260ac478346db8dce117450b867d049a390409a8faf179d03a670c85d301d21d843d187890dce136c21a89108d87115470c85890d8603a42e98d45098225fc1a786db069e1b9c22e8a17227619f24bfcbd512fe2f12074d22301d2136457084da942f1d5c50b40e988ba1b9c07490d72446070c54b80db01de0afc26e84331fbe45924bfc6f323f6180436b82b107b21d0477b83d28d8738642e987610f461b0c3c4834f0dce1b6e1b584db026a10cc71a46c38ec213043d187890dce136c2198bdf21522f5a300c6f30dae1cec3c8458992fe1154361858914be29cc30086da94430fb4911877714b51b6e2608b0b1d1e2bbc5198a208c0311542c486c312fe297c30086db148a094c5298ee3242a28f2529ca9b14973b8c5454a45946629f236dc60108aa1624361897f14be29cc2608a4b0db6294c0a38d2314ae2b42300c4550b121b0c4bf8a5f14e61304541825314ba2a1412986011dc62912544c5dd17ed1806129831f242a3f8c158860115123b8c51e4a8986ba3a441eb4601a42a06dc3008fa11d3628f454e86470cd12a162608ee30db71b6c5464a5d9e562a2452e8e6e9507353c53e8a33159929ce57c8a73226e34b252fccf715c633a41298a5f162a2a6c67c4a5f91ba30424fdc36d05a2278e04f92aa92ff478426085890d86278c4fd8a4b12fe) (q (ReplayFast.packedGroup 6 0x42d46894ab3956202849798afd1566237457f4ab381424bcc5588afd15722ca437988dd15762acc2e88ade965323745814afd985e30d460d86f31576174c6064abb8c1e48ac5f94ab991ba2bb2558d2f925e60e6c54990b5122f2bc468f891314522dba489c91712261dbc3af835707760ddc1bc8a451cbe346c8cd88a30b2a44bc32f84369527349c5878d61151228a45cc4a8986ae174c5d78cfe936f183c32586f30f2a2bf43c749b1828639fa4c2c2b106ba0f3c327c3d924c50e6e1cd8ab925e642d446e8aef0de64b1c3678aba877b334c37992c70d9e314a1cdcab901424bcc4c283bd0baa26c41cd86cf15610e6e30783bd039e2f646048b2904a63bec0db86690e761d0c327879306da0e6c97e49b1955e307c5148b24930b4bcc54489b1130a2abc54985d325462ab24d8ca8901424bcc4d88bd918222ca495189b6982302849798ab9151226c45ec8c098c961bcc5f9c60f0f2a3bec36c8a7b87b229ea5eccbd90ba630425ecc5d317b126c64d88b2504a6174c8f98c0895132ae49798bf30c1e30fc9698a88987f2ae42e992f317e6183c61f86f317be1e5261fcc110de64b1c612c6cf17e12fce60f86f3258e1b3c5f942d389820c7c169809f1fc649a436a8439259a1c7a597cd2316e52ae655c88dd0c6615242ee8ac895734bcc6128c3f15724c1c5148b2ea60f0d5c2e98c17175f2ebc9445293849a4a4a982c4390cd5348e5148d22a5ff1bcc90e52fd84a627ea97cc6e308dd4bce3af81c725e61dbc8f085930c4a182494184d706ae0d9401091650ba617840bb52f3838e1d7c3b7928f23c2164c313860d0c1205fc268928306ba31a491892ed24a14a0e941915ca5db057405c81e2957f071c102894c95673a7455f4ab195662ac455652e984a64b6e1b487430cd14b4e2a4862ca59b14ec2834ab195564c0c558521d8c961b627a5cf4b22b93e362ac8f8c975f04d490e4b5ba59a32925a5cb5b16962ce496a8b6895972ebc7ec8aca934f094c1b4498993123f644d3529f838e4a7a94cc6cb0dd92fbe5f7820126b12fbe94c8bef259f110c9ac52cda546275a961cc0325aa2fd2960c14304a64c1a955c14325614a6696a84c3169e2aaa5eccc0d17b22c8a94ac35720864a4e1dd9028a4f3007c0189274a28f0d5c1db927894bf01540bb40a194be02841ab81c7208623dc1ea830f2052457420291e1228e3bdc1fb529181da15d27efc3a106f1028636380a081d314bc26c40a18d8a02841ab824501d13cee2ca875c994f06dc77d4bdf97be3bea074c6c51e7603a25efc1b707b223da09dc97f26b2130421c850481d31b140748ca719c6329c3628fdf1a1604ec65892d518e104ee65386c501420d5c65984c3142e04ec5ef4ca781d21b146538d0119ae33e494884c3193d4a4672590dd19e61aa467e4ca78d8a329c6908c8b25aa3312653c6c501424a44694835716be31ac655843f0cf61d8448d8ca70b4215fc522875d0ee63472948c6c5216a324c96a8ccca4f3410c1bb52778de61c7e18f871e9e6b0d5c33d80370ffa039c1fb8e1e96bf05a413b837a94a349dc5af84c31e6a1ac45285277a5aa2cf4261858112fe4b4c5a1527582ee4592938c05903c5495685d8c52a4a71bcc7c8494d87aa25341e852498de2411a7a5c01f00623d2a91bc2c909d929ce64b8ce114e6333a8f9c14306dd3efe18283ce94bf1b1452f4f6d863e3d0e379871c94bf3efc05086c1038e3d0c86b91e10c1a47cc0e38f6d14be48dc9248c6725863332924d2c3176948de6b28beb20a222b43b583d91ab61e3c1e983d10dde09043ad87550d4e48b684d8608a3e734f46a08bd718ce3512880c6f30f1d3d0e7a18fbf01421b048f0860d2202301c9618c40a20318348f9922d25864402918c3f7209944066668bb507ba4402916cd6526762faa8f9c1c706ba45748a3c5930eee1b6a880ccc5199a1bcc3ca4fb7863e151c379871e9e8730b405086c11a8234f40e391e11a8a1834379933b0f2a33c45eb4f3f8a5e135a498c60d1c551b0e2a38fe68b0b2d144ba8b648b07151c52e44e986ba1ddc1ea824102930eb482e413b8d523502050c6c70141005e90a8047069e047c32b8ff50e8e3fb40f58655022e005a050cfbf014203a45a98b4116c64b545b840a18d863efc0749101027624c46358bcf1a42246448e8af3195634a421f8543069e16842d384ef0c5a13a43a085830b0a0524050851b0c2a0da412782c90f5a1b6438190a29263451c49892d519264a546454931998a33345da897f0ed6183c1a785f30da61e3a09dc0e92202073c5eb8cb318e6351449a89311e86342c69e8bb3069e10fc3b58ff50e8e130c2768f3f03d6195c32a80410276005e0dc9083002d1b0e7df86c29f43050c4e64bb399663d0c6858fed1a792a5e21f934a8d8703a4880835d0d863e845d9915d003e00d415f8467152e1b847db8581259e45960f1810301852ece0db914717653e861ae83d5079e06dc1ec9147195631ac7d0843f143a15fc2d051479df6470c66684c31ac51b0e6598c731a1634f4261843f17be1aa4361510199ae338c67c8c9f098625fc6804a8d87da2a32827c5811fd93fce2618e2c943b1d8450e4fdf9a1a4d647eeccb5087e31d2653c65d0cb6329a7dfc6c71f7e3cea7e7c1350b4d3efe07482110bd93ede6948d2118d6349437992c69f43) (ReplayFast.packedGroup 6 0x25341ec82b10b12181c26091c50d910ede00b8ae7076e26245b18fd914422f0249ec1c70ed60d3c4fd87930562183449e4989876e005c6718d011312335c4d48bc113d70fb41cf8777140926a6307876519f226a40db8c6719fa3f6c64f84c323ed26b63b58e329353183c47b899f87b241424c4c357076e1d4e0e3904320790ede00b8d0119c60edc5b18ae7145233e21dbccf906ae0edc66b89b719fa29143a943b7838e23dc1ec83b6930b42f42a849279726248e7ec8be6922f40c45b84877906e1f12403d2970e3a0b1490e46c987fa30f22a7c23705e2153a327ca2916c50ede1fe8c14874b34f46858afb17e632ca1cdc21501e1005e1d2839b0142261400b8a93074a0e6c050801715362f446968d030b02245c1db8017874a0e6c05080171a660d746138d2d0c9e29143588d2a802f0e941cd80a117a226141d2839b01421b246578af7184e34b44938923039e4bcc68184c3100e160482781b7252a2dd41a7921506d60b1443b80168d930e6c05083a5184e4be4364864f17a126162e98cda8c9f0e6c05083a51a5e2bdc3278771075e2812364c3a50736028461392f91a5e1b24696491796ea0d3c96b86b91a55201e1fd83dd1a651b269298d32874b0e6c3648af9074a2de41298807153639ea403c39b0d922be41d28b79122e32c49018806922f0e6c3648c2b15f20e945bc92f91a76094c90a8bd3130a3f8a1d2c3b70d920e6c1d28cb125e6341c67388078ba6337a1d2c6c907364be469d8d3f0ede201c5e983a5140a0f64570480798560f7457046c9933e262448b839b0142174c40386c913522fcc5148b4893532d9c44f8ca28d93339464b8b5914e6094c364926908823152403cacf100e4c024cfc989122e0e6c2e983b7133e2bac5678ce715b9267e1ab899f074a2d741bb499f933e26a43678bf3259e31224d4c99f1816339464b8bb914e6130c1ee86c9238a0fec62a82c5165d267e60c8d0d25ca2f124c4c917073626244cf8a9b0ba626a42f089ad1452192c58c8b7f16b21dac2c0874726060d3459b8a450d6e2dda4d6cb67135a094c90f86b71a0926b65b389eb18c64b04667499f873626b44cf85d315b926b64c4839b25f226b44c4839b15120c7c94b82531e862dfa544ca29164d28161ae917312d526b65148b7a93532b744cfd3030d9e2af24c4d293252d261e0188c9a922f071c94791e10c1a1894313817f25e61e6c54444fb838e13449768c68873702841cd85e1076e261c4c48b83140a13ec2e98d11254633a227dca9b17b60edc5c185e1069e1d7c3cd876f038e47842c992830f1218943048365122e13ec9534989930e02841cd83b70bc22a6c57785d31312267c4d4860f12ea26b455d92a316b61bcc97c8a06935b2eec64c8c6725f233aa4d4cbc713da4aac668499f9a2e282c95185d319dd26265c48b690c1e2b524c3c39b15362bbc4d68ab1130e178454d8aed1312174c4cf4989a54626224cfcbbd1fb22b8a4c3c64b0bc2174c4c3860f136e25d455c858125463bec0db8af513524be44cf4ab995964be45df8fd915c9261e55c8adb04a62a8c955898695b70da41b7834f0286268a55ccadb1fb22eda558caef07360edc5588b6d0c5d2ac632589ad15de0e6c1db8a9b0ba62ac430789b712ea4c0455c85811df6110c0db8af5163a1b245894af58ed641443a383d91e712ae65b092f916892ac65ab85dd26062cd24d6caef07360edc54d8ab1135a2c2c7ec8be8935b174c2f08af5135a0d3c1b48253157126b64d692a317852bd657a89f719b2094c8f94ab195622e52577ca9307352bb65e58fd915dd2b66129834f13f52b565c18b1b18ce2e1436492f90ba62d2a55cc5d30bba2ba49818ac89563174c2ee8b6526062d0a549c79b038e4a3c8f0860d0c4a189c0bf8a89842a03c41f783d321de0f0420b491789ae00842e99274876f0d5c1db91471227076c1bc46c386ca45722c2c05b22990e6e05092f315620e6c2c28913122e2a244ba8aff0d861b2c6a54a898c1e32e499d88ad176232dc1ae8b290562294437986b11975294691586d8922f32fc48b8d530d9242ec63f49178d862c0a489cd1715da34446528fb71a261b2485d8c648b0b306c6178c351806116c2e98c31181a1b24961439b95620e6c4898917157229442c289750d96183c99d876f17ca0d745948241075e44e44b545858b0a1b2c66145858c1e22b42c2923515a9161654486c90ba628a42c292cf16612a265148b5094a30e6c5448ab10736244c48b8ad914a22c3c36485d315924b545744a51922e2ac41cd891325e62b642618b4f15261b242e98a5118c2094c597c44124d12b665aa8cc719962b6412986c924d2174c6288adf8886328255ccab10736245c55c860f15be25d461d86c925a22fda56fcc050d92174c5f78bfe9573310c36485d317de305a544c6cb1ac1245e979839b165e4bcc558839b12262b7c5cc89170d92174c8bb925492270e6c5588913216a2f642e98ab90ba62a2436490bb191a31845f9c4c3169d2f663658cca92274bcc1cd8913165f1b2c68f4913a5e62ac41cd85d317322cbc1ab89130d9249545d7c4450b4e22d409a824d06f52e663658ca8965f349c65686c90c66150c6364b298c1e0f3c1ea83d9036e1e4c57ec73d0bed2b7e5978af49573339c5744ab38a8e18ca558d2f301424be45588ab31aa6)))) (q (q (ReplayFast.packedGroup 6 0x347469086fd2439111e0e3891687b7005c1ed81c71a510f6e1e883d913510ede313894c805302cc0b68379076600a400b816d06f6410c0df824d06f2261c12f826f07423cd42c785b1087249a461e83db17cd00a60b683790766005c6b1864b076e05b41bd826f04be005c4c3867b00520d247f485b108721134227861a805319ec01488c10ffa10f689c83ce876f005c0b6837b2086071c12689870cf6246c33584390b62163c1a4c25f04de00da168c9132085054633d843c82771b8c2b281510a0a183426085f48167005c050813b1aaa34c46768d4d01661d6c1a6835d17ba1dac1248d150b0225fc86f8aba84932f746a691f90c1a22b46338d470d6a3542059c0a1002e04ec6768d4d1a6235540598c33049234542c082d1170e25fc55d86d31df6407c0db90d717b90b464f58a9317b9092609d80170142355469880b31866252421e40b399da35344a48a451a8e0b4468a860f12ea2aec5948efb267632f437786f3048206dc5ee8d5107a2410c8ae877507ea1b8c00f803504921a9c243913d14ae02cc58342d1930e25140e383d107aa457400f803523c2164c3b98ef70c4a1824941924b09ae1d94452413b802e0b4457d813b16fa094c94b8d3c85a304ec00b83b705a20d245888a9f1612192c223875b0e9e1d543ac835d154e167c5798581203d167e00b8b0911362c440e391f90c12183426090dd160a267c82683d30622090463386a7161a3f6c84d4447802e2c442238af30c1e329c86b83d1133e2a9a223c017113610f60e383d52086457412081c707aa09241e883f123c2189410a8a5686930b441db813b06920d743a7834d0eb6005c21e89a7002e2e4c58f864b0ed6111c5b885898b021d1a223c0171726071c8fc86090c1a130427487e4887b0d344d38b9a86930b441db813b002e0d243b3843d1a42183c77d81b721ae0f444cf8be6887b005c3b381cf088e488c158859f0b1210f22cfd0d7036e3bec5b844478c96005c3b381cf124e094c2c4843d05622ca45e7834f0ed6167c1b6443d84a649a4223843d0886192c8e286d9190e0b34379870101ee02a43e287cf106e211426385532035249e00b8b1f16e2329c307899f07a11d9e5cd8d292546084450a4349838e435c1e883d507b20ac41a4876717262f9c129893c8ecf071c1ea82b107a20f643b392fd238a1cfc26089310f251d9e0e383d504824574821867b0ece084493c4767838e435c58f83d504920f441f8821514ae133c3048e2b0e9a1834274cfdb18ce2e5a1a4cb9b15b22fb2168c3b70276005c168834916222a7c584889b156e2bcc307897515762b5c37786fd26763bec9518b050ee62a9c0db898b06ba0f441ea904322ba4bb44c383f50482092445286a7090e295a1a4c2d1002e0edc09d8349069a0d741d28927122e3bec0db85810c961d1c4bf8abb0ed61b5497e8b1e874b2e6c7ec8bec8693005c1db813b05a20d246b18b931a424a8c7ec8efb141e2f9c0db84e88693005c1db813b05a20e942c48a89002e0edc09d82d1074a0d240db8efb14522dc21a4c01702760b441d289870cf60f54821915d04820d222c4c975116a094c5b843498c960f5415886d90dde0f441ec8249003e291445284fb07ea295c54d860f0f261d9c39f92fd0b120d2254dcf991a39162624386a689f70f440fb894c874b28a45cd42d1802e071c07383d5074a0ac458482d12389039e0e3875b06ba47e4304928f0c4a189c91880e701b608a427d84d7004206b48b243a5802e04ec0e38f4b07aa09041d28b931fb22f9c0a4c77702910e960e383d522ba007c15883d107b2005c1db813b01420e942c491e122ca183409a8a89088a1e4c39e85a4951328a45a94589827619ec4c381c707a20f548ae801f049209048218f4b114a2afc1fa870514ad0e960e38f9d05a31304408413b86ae1d9400b813b074a0b448e79043036e16246a08fdb1765162600b8d3d15f626246a243a5802e04ec69e8afb1a8a0d5c1db8c2d0b12342c1d292e517ae184c126904324d206dc21c8443238631cc26082d31a821b8c88746118dc614322c4c357038e410c81483a106ae071c33d894d0b12478209dc017076e04ec16889eb0c222c445538a9315e518461db813b05a2005c3088a891a422f9c549c60f17be4142544c017076e04ec168861106ae2a248e78ca720852a2600b83b702760b4430891cf049a1d9445a8cab1fb634944c4c6f3100d1d4e2ca865f1ec518466948357257e0ecc1bc42d186ae1d4a09dc3b702760d5c00b82d10c22262485a8d2093130d5c33d8017148a2a2477d81b713112a263b2891b1a3a0e841bb83791cbe27ee2ca92389313410c309c3a120511846694838ba57e3f7a168c3570eca071c47b904320520e2c2c992828277005c4c4813b16222bcc9198ab68277005c1db89890eca0b445f68be7179e2fcc4db8bb517d61b8c8ab813a85a30b44262cd63187a0f6e1ee86c885a326240e78a9311ee387c0db82b107b61dac26283dd238a1e4c4fd8efb012a1854309824d12323e4416882cd24d222d43818a9a898b3bec61143db86ae073c4b98977188a34a45f98e2d098a414c3088a8907b64afc1bd824d05a20b349348a9b81ee01148534a9393120f64544cb5d13f70d5c1bd813507fa27ea539c60f13e927ee9448c2293530ff4622498986ae19ec0e388f707aa) (q (ReplayFast.packedGroup 6 0x2b3e0228e4495970d5c1bc4abf83f604a40c94abd884e00da55dc34105d923ee3c9905111f52ae61ec920495630c5c38a4aa58a66122254dc35526112a4e26885049513165c0994a658b3607145328a859e7e1822532c6030c0a135c0e29026838307043024a5782b2070c09981a31a9d27ae7fc898713d5285e3ba89610eb927ae0ab8378936f00ec03e492392463f2a4cfc7771e4126260ab8036930f0d641ad803692c30d7c4b0497f870a1d724bac5c30b6e1d724b0c361006d24f62948574800701a4001493183f22c52491cfcd0f1a3ed248dc7770b2e0d843ae49138eee417247dc76917c1238e64885431995231609281270eb9227e06e80ed0451225e1078f7090b71e047dd47b58b361812385cb510a862cfa359c54917aa311a33dc3ef22d10b461688376849300ac12444f389e61e22311c2b10c4519b60e386088c6f0b2c31b464f97f61104603462389821b7230dc0db01b20fda2cfcb0504a62e322b5c5610ae2238a059c0b30ac7173c00b43a586920dda059c0b30b3e158c1d24447888a111a2b1c0170e9e1e748b3835d06ae158c2b5861b0c46192c32785810cda2c4480f8aa68cdb4d642228fd91769193e579889f1955188e4918b08874b02cc2cf83a48c372d4c5c98a9f17e62dc21d2c0e7002e17ec1ae83570ad60e9481885810b46050c1098a1513764b944d543a597262e5c54f8989074915ae5738b631fb22f022b1c35706ca1d6c00b81c723f2182431084d70042386c8b24249803605dc94540b3802e02cc2b185fb0c3615ac6908581049115ae05985630c36005c2fd856b002e17ec3118ce7259e313a2b5c56b0c46339c52286bb1981188e5798cab116a094c5d78b708c3702cc2b1801715ce327c67c85fb19ae130c325861b18be110436e923724d1186e2fd8cd70986340450b906f19fa1bf43598cf28bf7187c8f04563802e4a647d940b38b3e02ca1c5cb0d04a62e5a169c6f302770ac490e40b38166039e10c80168167005c07385fb016634849ac84430bae322a059c5fb01ce005c059879d0dc64a34169858107164d6421c844302762b1a1c5c0e70bf602cc00b86e30f3a4a34169858126b228a421c844302762d02169caf316e2094c1c588fb18d502ce2fd80b316224c0c5638a450d762c12059c0e70bf60b4c2b18581016626245148b968ac717ec0738b7104a6158c1c58c6a8ac7110c336438b8bae005a169c01705a64c0c2eb8ac685a7005c169853b0ac60e2c30d85810b4202cc2219277191d186e9818c6a87174c0c5fd42d385a60e2c3bb8765130e19ec48d83a106f20ddc821834903be228c897850685a7005c30d86230b02168422185a3026a0dec1269043036e470c16985d7191d188e6948fab179e34943b589568c3731144c48c408bf7340467c8ae7002e262467e879d0dc64a34327459f8bb2005a2b5cd2919ce3332274c293073102ce5888c451aca0c7c2748d290b4604d405981b70bf60b4c126825306f62e6a274c017038e0f441ea82b1061e13a431190d11c55156e1ee926289d319ec00b81c722ba085c01380f1099e188471544478886313a124ccf916663312059ce9107a102863788806805315ac2ad80f0802f00a405080b3002e34c2059c0a1005202cc00b8d4c82a3194436c40e7838e164c1db861b22ba0f543bb8765048d02ce0508029002e02cc6aa80e702a21d6c1ae8bdd049234543078975197a44c46338d50849300a40508017049235520a8c0e70052005c0508d550166054468a860f12ea32f48988b291aa20ac43798a5081cf00a400b80a11aaa30cc223835d17ba1dac1ee80e71c663452223c029002e02846198d5501661d8c4a28949130e244c68a860f12ea32f4522933b0b16351c3858bdc8053111c014835709d22de457c835d1d3d13a600b844700520d5c5be875b01662bec1a6885a888f13a422380170b3e2c22274c44700520d5c00b8b9281d303a4462444789d2111c3da80b300520d741a6875b002e216c5538af31622183c3b5889712ea2b5a44bd13122022c32274c02906ae005c2238b710f6a02cc5cd84e91a6a2d4c261896089d344c44db8b96888f1ed4059802906ba0d5c1b283630e9e0d343ad80171c32071c304860d0c4a111c0b584e909824aa442d8897006e17442688ac722362b5a42dc64b10b513a62608b1f173613a42e88b5322362d023dac0b300520d343ad87b506d604d47ae85b08f6b00a4059893106ae005c3da49318baa33dc1ae8e19038e189c9289230888f16c40f184f91c6d00a62238029002e2bec2cfc59f0165249e3b9875d0e1b197c386491787b22a12385cec321521c2c01b49138ec616340e392830eee0eda452c1c707a1186e30d83b69137113c2d844478052005c5be8029002e02cc69e816d06f60934325858b088d20de0db905e8ffb0e9c55247e5874e1d9e3cf8a648c37261c0e3859323c20f448ae86090c4e18941f9801f004e00d426b88a511c50ede0e383b723c1167e2c583db84a61132014c0b30b160f6c00b8029216a2e6c2268253162111361b78369026a1d0c223d3050b610f6e059801700520f6c0a88b7115e63484129844714422f3a223c64b0b1639ca1edc0b30ec6005c01483db0b161ddc94181c716e22bcc69082531e990f6e1ed8029002e111c059858b0ec6005c1ea894d25060ac477b87731c32) (ReplayFast.packedGroup 6 0xc4c6c28031025e4bb43ae899f0ee60a3a976c03106261a741c3828ea5c71c6419352e19d620a4475442a185423aa2968c831106640bc838818500220a0a967c4910c6a3aea142d07505094b361409075010548fe897923e902708bc17980ff0a6e14c475e8eb9012a144c03592ad186a20cc850907121460a040f781eb06fe3a944098ea6a5874ab475780ff007a01fc3dc882b251e3afc2988c351d714b06084925f1c2e4ab401e92b6a57f48dc342883320e24c9a95bc0fd00fd0a9e1538eb0a55b12442468e17096a3ad2954c2c5064d0e361c68eb08bfb14bc2fe4387870e3ac2953c093271d465e94c9196a537005403c529981fe0c042488e1a9a4f13c4693529589e23ad28cbce1705430a8475845cb9d4a172c75e4001800200348cb4687a52a3acc0f481ed1d4e3a9434382170b654a562978ab0a5270684758529185223ac2947ceaf05ee03fc2488e1b24f33aac93bc2991d6149560d38eb0834341ec0d081291d4e07a475984050c3616a2928c0791d6d49161568eb0a46f1a1420d852108fd436e2e5889d1d7a15ec291878d03e2436a349c6390b991a36349868c893f127c31f52358b7e16d43ae5233982a291c0a38b2ca463242c5f64f4d80b21d843b18f4c82f301740bc4f4d884e3d328c3d18705d542f685e8552a45719042f64f2180b23c82909c42708d5480e0e488f6a3ff0f540fe83cea3e718a456c80f0a3df042c5cc51df803e46ee01a846aa34b194495651938dce11745ad48838dd2220a8c8d2b7002d45ae04b809b22d5461e00d802d067a09e256cc0e301be027404c8ad8a1ef00e487b8e18a2e70934172516d812e026c94d51698dce356422b8b5aa2cb026c04c916ca29f16bc235514d8842452628c847ea28f026c04c9212a247486c8c9850888df1b94237411d88ba04745ec4a5ba23e0af452d511f806e072c68c511b86ca496243dc6e908c621ea887c65d04ca2f621a9c35302720daa880c5312291433e4ff854713b542a685f8852a12342445b14e9f8ebe1d8c3b28b971d3e33f2853c4911b8d427e35386d0a12311145a9508d839e3d0a83fc0fd01f637a282fc2bb079d41760409031a1ee30d27fcc4f5020e14942bb4fe381fe0c927efc253243d29e614b84169487290c53c4fb786020bcc6f64f9d845e3e6617982829ee30a8c6ba4f4d89f211b27a5c4ff23793d0e07c8c3509c646ea79dc7c701513ce60f687fa977b03f45de4f3594ee051c6714f218ec21d8c8994ef79336094c5044ec194c6050c51b4e9f82862842748ca0d02862e3273dc3c1239539ce17391871c3d397e05882ec9cb7192c08f4669863619a22fec4330bfa137272ac2bd07a9391600f914e9c6f03ec84b4b6d8212088a5a2cb45006d2b9629b8b6c83ff07fc572435186a20daa013c035005a009c00f8a5a9c5f34d484b44758b1a0d740e584748c9b1bcc36c443b8a6e358212cc2cb002a001c40087c70f62125412c864d0876199a70dc5211c5d386607a807e95fb183c57e878e9ac30c5c3884d4f8ec6400a6a5c03102e1029e01c80a69a7f046c0dd4d3b858e0bc41924d35a18e0c92696c2ff109534ae01c807c9a4f14945174d23814a262a683c01d1a0d343611882c52121341e01984689a0b024c17882c520d133be33f822f050533a6367804c99cf04240fa8228962b07d458a4cd3821208a2007c00f002a41b2667c78505cd331e02682ae99871b941734cbb877e1d9a37dc6fb223d32e630286090a5e109c33d8d18996f03ec9a3807e9963017c13c4ca18eae181430484351e7d2fbe29784d494eb1b143764a7194ea255a521ca71148529d61ec8bee94e332c453a8a770d7229c437b92e1194132c63658a76995b0f649714ca194ee1ae41e0879b14e2105c1ec892d0d9629d21cfc39f23212fce07f851520d119a63258bf30cd1326e02f8abc8af313d42bc4c998dca47ba481c2f31205325e15d801698c707cc04c810f2119315607f90fa98a7077c0e64c4780ca433a621c69b23192076422881c987f07bc3fd4c3b81360c340784c358a32108423b468782521a1a617c1ef030d30ae07d807e9823071c499c75b07a12326464893298131d643a883988f4b00f43d291a49807491403f48c980c617744644bf3a43a093415882e697df0c6c20b4be98dd2047433e4be58a26396a5efc2f71ca92f6e05e91ac97b31b9c8ff449581ee12523fac0f50fe92f4e0349348978b1a1493f909f05092ef6249803f00f92eee40287bf00f600141414bb7812241fa5d9d201002d2ec68918400867f0cfc19780f0975f017482281729733013c0454b9586b60de25c1c13f0b452db6185926e96cf03ac076871096b7025c04e850a96ab026404e860896a3486c8c98504969f063c1cc4b4b8a3617c49ad4b4592c2267a59bc75b2409008e04c809b01be03848b78022966b0a541ce4b2f8eb21d441cb46a18d421d72594c5810b492c9e3018609236207fc0784a5798d23fa452b8036963b049c0f14b1b81b63b0258cc05d02ed2c4e01b81c31a312c3e2ca843696170d744894b038eee3cea4f5d31d0e7109de13b89ea95ff187c8ef4af988ba143257bc4530b1e16c257ac7731e412bbe04c809b07a92af604e8abc95db18a42d98ae584060f42571c1c302ae078a570c96115b51ed60e287b495b7164c9844ad9a222181a56ac0d92521))) (q (ReplayFast.packedGroup 6 0x1f44757869d1d4e034c75281130386100c1848eb307060fac4108c2e88071f44757810d054e3adc2e28ebf0d0a034c75281ef0d3a3a9c0658025213a1a8c9a086991d760e0c6318eb31d623ae42018e390442065496845c58fa23abc0698ea503de1a7475380cb0226427418585c50d4a41f43d7819507063acc204810d03860882352c69d1d4e00cc352400f8d0a003a3e8d3310d47034c75281ef054e3adc34e8ea7019600cc00786851d7e1a8c352c0951d7214c40e584dc8d47034c75280cb03de3ac434e8ea7025e044c83e87af032a0dfc1c187811d66101447083c4801f4704007847e8d3f144c92f469d8056009406981b7006600746348a888d330a9c75b80d31d4a044c012802b213a03cc9a080f11d7614a42928ebd1c9e3ae2153c2a70d321a3c019801d004a00ac0188d851e451a5e759924b1d590e1e0698ea5004a00ac84e8386810340bc3df8080870f44140888eb321d20e0c75542a780660a9c2538488854f0a9c1bf80d31d4a032c089803101de037428785330a5a149c1478ebd1d723aec75581ef012a4d041c18eb31d6241f40ca85a8854f034c75280cb02260a9c28785330a5a149c75e8eb91d7607bc04a93410f5d0a9e99783871d5e1a5c75d8033094e165c24480d31d4a044c84e8d850b723af40f78187205e0a9c0ca8eb124be190484c857b0aea104c8b342a7a66219fc0698ea5019636145dd8eab054e1a8c0978ebf1d4e148c5db43878d2e3aec012802b213a0e1c08890b3260d1a5e97e93410066129c244867f0b2e034c75280cb022636140f785150f5e02449328ea71d5604bc15343d787ae01fa23ccc2b07af0014140438781a63a9403380cb022600cc1c3830706120c147558eb31d5a07b404990ff21464d0475d84a3091219fc41287e710a10e1e012802b213a43b2150c5330a5a3af42f88eb8825b0e0c14040d381a604b475f8311062e04a409583d6825b034c0968eaf060a0c1c7568eab054220041c3867f26710e1e150880101a604b475783071d560c14756823724a2034c0968eaf060e3aac034847902523a9c04880cb05420e1c86093411d7603bc01984a309110a860948ea701a604b475783051d5a0c1c755823708f203bc0658113006642ac3f782b9037a1b5434e412da65a04b475592451c2e01940948ea701a60c4c759830d1d5a4cc406d8113213a14843d981cf05420fe48c18eb085434cc468692e0825b4cc423c80d301de04a47538091006616f475e8523025a385c34b8eb7054219fc255848885434cc41504697a6621a14150d361054104b623c806902523a9c04880cb214642843ec9071025a3adc342869f00f104b623c81291d4e024406580d301de04b409580331b0a1a5c245902c8d2f1f44623867f007e4d3a23cc129052b3a9c0f586a081a74cb423c8ebf0056009484e80d301e20a5475580cb0d2d1a7e00a847e8d2f03cc922925f0d1b4ab470d8e1688f3034c34f8eb3025a04ac6c2868d156106868508c3481a7034c9228e1701f64c2a069c69f1d66034c75883890341034e28782951d5601a40948ea70122032c00e80d30fb2428c841907121421a5c75f86a50a5a149475b8ebb0d0a4a6c28780dd08f221542458e17034a022a352c1291d4e0244065850f052a3aac03480d32106044c75c8e490d4316f475e4697822614dc29886971d791a7e09483d902560f4234ec5ef09ba3ae234bce491d711716012802b213a03cc9a080f10a563aea1c3c12b0252148c2908ebd0b8a3ada14ac38d05290be614b928e854f1a7c352875c852b04b40958031051e36143b986910eb9032e17782a71d7e00c406582950d2e0a3a14ac0cb052a3abc17a8386854f032c17b930e819b1a7435040cb85de00940158031213a3aac18082f305f23afc7578ead019603c416090eb2355032e75583011d7e14c475c85351d6e108429b8ebd004a0be475682f31d5e0bfc75980cd0196044c019801d005631a41e58ea71c921fc44358ea9045e1eb401e82a6a67f145c18190a2a1670c2c859531b8346426288bd07110a14276997933f222e3aec84e8eb701da124c75a918d0d2a4c6c75f533fa22e3aec99f85151d7a42749a4c5b91d6d4cfe88b8ebb26824cfc93b8eab03ca49140f981f71c2e3a9c759809105fe1f429a0c0fd265d4cfe997867f213a3adc0f280ed26824d24244921b084a3ae475a8095267d4d0693b8eab05fe4d029a7d18d1d694d2684e84a71d6d4cfe01f8c46a13b427499f5347891a458a84ed1171d76144c93b8eab248a07cc0fb8e171d4e3acc07e909c854f0a9c70b53458706217a88bd117265d4d060fb8eb2a67f07d4752511781da036498d8ebf0972445a99ec4a124354cc607d932e870f0e1c759532fa48a385a98dd30503ea07cc0fb8ea51d4e3acc93b8eb11d560aa498d909ca65b170475b5325897243d298dc0fb1d5d0a5614a8eb0a62f03f462353118a221074264530f852e3aba985ceaf108f0aa475847079d7e1c6428b80ff0cfe0bbc2e08ea500ce07b41438eab061a3ab494088470e0e1e3497e428783da019c1c1926521461ebc4018011050d4996005800d24c940e638c80ff05de0c4c1878eab1d5a465c754933920724aa2984c093046e4caa787c7191e1d4c1e75f93058a42148c75b92fd8b723af283ad07500fd4bce0c98ea4a5db0bc416282b4933f) (q (ReplayFast.packedGroup 6 0x49dc75582f3001e3adc2968eb9012a43043f785331d7a49ec40a80051d7614d475f871906520fe407782371d5a427415c8eb307ee0dfc1e582811d4e004415081bc85734c2c93b8eab05e64cc49228e1700ca061c0078eb70a5a3ae404a87db109214cc75e927b102a001475d85351d7e1c6419483f90f1a1874758862b036a227a11bc0051d76061c0078eb7261649dc75582f3248a385c9988065012608dc9539281214619fc86287bd038a3ad4212831524364c8475c8ebf0daa0ae218ad2451c2e001475d87bd038a3ad4007849d1d6d071601f8493256d0016097800f1d6e149c03992451c2e4c2c93b8eab26624274002840324963ab40e2867f20023ad401f831510761ef4401807b030241aa18ac3eb001e3adc29381c50cfe122420c83851d723afc84e8073000a100c9258ead0daa061c6c284c909be15dc8ac872b201107161c28eb91d7e003c75b8527213a01cc002840324963ab436a92771d5608dc98582f32672200485582b8800b0e1475c8095001e3adc293818700e64c2c93b8eab05e64cc484e81c5254e001434b41c5a61649dc75582f326620e1475c8095248a385c03281870fb620fc75f91bf102a003c75b852707d6427433f900109123ad420c803f20ca065418a4005830e4c2c93b8eab05e6491470b933100ca009484e906d211200141bf838320ca071475244039d6607b40f885ca87d7003c2518eb6870b003c75b933d001e3adc33f84811d7e0fac759800f1d6e061c985933124ee3aac17982871d4a171c2168527248a385c6c2902d070a2eec41390da870b009484e819503260e1475843eb801e3adc293818700e64c2c93b8eab266242749258ead0946486c33f930907af17041c3c5b91d4a07bc75e41878a1e003c75b8073213a4c1475f81871d7a145428d8ebb1d721284847921b0e1243d20c3d349001f0f5c012909d07d60dfc0078ea50346064a007c00f07d60e1c75992451c2e4c2c93b8eab05e6061c75d829526621e9c84e81ef1d7a3ac496781b526cd06061bf8025213a06540c092f287d7061c75d92451c2e4c2c99892771d560bcc14a812f1d7e1e9c2478eb5178a349c75c42958d0a0a521ebc5190a3e3ae475e81871d7614a49228e1707ae122c24792cf252a15d21ebc1871d764c2c93b8eab05e6491470b93311c360a560978ebe801f4c2c93b8eab05e64cc414a8ebf0a42003a14ac187025e3aea0c3c471261649dc75582f3248a385c998909d2532061c24885131d7e1e9c33f82951d5a026c18880f100de3a941eb83eb012a21743878eb887af07b42658eb2852b49dc75592451c2e4c2c1798513266212443d3867f25323afc238818707ae3acc18b840309963a948c580990529132e6c281ef1d7a0e4424fc7252095100e93b8eab0126144c9228e1709224c2c179933107d701943ea43d7a4ee3aac11b80930a26491470b849126160bcc99880650faa144c9228e1709224c2c93b8eab05e60e1c140880921021ee4615800723310e1e0f68ea506fe4a4a18ac2f70c8242641fc83290e2e1bc42b984df09910c3617892a8861713c42bb42f989224ada153c03d20e907160ca8192830f3adc75581871d52071475f9299265d061e179806b2682143c8cb8ebf0a6214dc75c8ebd012a1084956883d004a42740f78ea5248a385c61a8833106a41c43e1808307ae06540c341c58636204c9618e16830f0dfc0c94131834e064c2db85c312fd04be08787270a564c92069c425093d0336210847e819704448594025854e3adc34e8ea7004a147c28c85131d7a3ae475d85ff1ffd0096012802b213a0fac75e812f02623afc29b80f124be04bc0988ebf0d4a0fac75e8403019a3aac1538eb701a63a9403380cb004a00ac9228ae5255a385c75787d5030e20cc41a90710f8611e40c08082830f0a9c75b80cd1d564ab4015802502623afc1f58ebd15ca3abc9228e17120619fc0698ea50196019c09784030d4a1f5484e853701e230d43438eb8826304bc1f58ebd004a1a7475381311d5e442c75d82a71d6e03347558403019649143464131854e3adc0668eab07d63af40978025005649148818e1725323aea097c0cd1d560a9c75b80d31d4a032c097818702623afc34282871d660c241878eaf1d5a40e499c8ebb101220d493f92371d723ff475a418781de033475583eb1d7a0a9c75b80d31d4a044c064934126623aec757838706160c140c38ebf1d5a1fa434291168263033475580d31d4a032c089831706223acc75681ed070643e2097c0cd1d560fac75e869d1d4e034c75280cb022617fc75c8095025e04c475f83171d6607b48704131825e1a7475383eb1d7a17fc75c85ef019a3aac1538eb701a63a940658685050e132c75986d5061e3ab2097c0ef07d63af40698ea5022603249a093311d763abc1c3830b060a061c75f8ead0fc620e434e8ea7054e3adc2f785ff1c763ae2066d2451c2e03341838eaf2662034c75283131d6607b41868ead01260c5475f80db07d63af434e8ea7054e3adc065811320fa0654889928f038a3ffc75d40cd87d63af434e8ea7026204bc0698ea50196044c0188d8508060be475f80cd0d4a0a3c1bf87af03da267c75942f98b8a0a6c70b82a705f23ada34cc62b0aa117161f58ebd004a00ac8818eba88070094015909d01e64d0407885291d750fae93c85c51d7e) (ReplayFast.packedGroup 6 0xc5275fc0f91d7d3ca601581709de7063c0994ec180be19e489e499584ba09ac01b45358a6a27740a389949d7f138c28890d89d7b3af4760813f027a2d8a75ec9e71306051c4cd44c7898e28425c1c13d1cfa2e0a75dcd371a7a22b46a24eb996a604f452a42fb85fe0bec7ba4eb782aa059401b4eb599f641321f4c1f107d128b63b48a2c9d670bcc9204d3b81ee34ea758c1f92311315628b8c5494cb00c453240b38cca02ca757c51926b536162508d849d5b13849884eab8f3e1c22754c513268d3a9e375928c801f06bc0074ea583ea4c6a727c219232134ae07a8d2a9c930d046614e1980723862673c19f19cd15e62928578987701c461d4023805e008a55dc6e515751ace0f086b28d3f12ec34f46d583b61b5271dc1071e950b8e24682e295db14bc5764b278b262c9a71cc42d1e51299600e8a6485a30d5c16840238036008a54dc7651535385e212842f0b613616293890288e711cc3fd4d27820646f224dc49b22b11f7e08187de9a1b16d48164ca980b64152629c06703da1f62621c059084e13e4234430b8a4a0c2a1f4c30307d1102e2058788985f17fc8124b938622474a5c8c4a120162bfc8ac4b7983e21e3495748b7916e3f0a18ec31d0df21c725abd09b23c5168622185a10e82199a59ecfef002d28ae5c986cf167a2d5c5bc8a2b1d3a2e425eac4a70c7d2f4e3b092ba851b0a341254bc5872e3dbc1e84bbb8dd647525c0c65917b12d5e2ec8b92966f1d849a64ab18dca400a544c1b715fd29e637483391fa1100e3cf840294b3017c8dd82788f631ec46ad86fd1abd1ec637986f71aad09666ae8d650de2358a12bc08f00ca03d49bb4043845e01a41658043011e200412c87c70f621ea4886835304ad28d63f98192945b194437e868a8383189c0e0499f8dee1c6a4bfc5af1041240e320910891c301748a7486b821a08a242ed0a122c5215602e85af208a05da428c2af06260a3a0fec1fd07ed21261f6835d23f9211e9d08aa6907b3d847b283831e5920ce25c8572904f14dc55848258b8a198c824801f02e1172e29785ca90430174447846a9027007c0188172901705a40ab870c900b01748b047f786ea49623f3c10301890ed61da83768fab146c92d47d185f2144c9a947cb80b6015c0f147a7824e3eb2387c3bb12b51c2637291d48e0f048c0e646d582463bca359c1030d4b015406046a38eca261c3ae46a18d662f54654469f835e47ba34ec6e32401171e0b485c68d2f1b941358f948317062c1ae8f308d1b261c1bd468788be16c230ec2690c2517e637582ec8b97109c26e45c784e6483a2e2c033004205c22e1c5c3027e050c51a45c394c204f45b045358a6a296409e8b568a6b04fc0a18a2c89970274297926c898f2a3c09e8b9689031e1420b447d9e823c440cb8e8888f72cdc903447983e62db2201c341082d0fae3cd8a7917010f5e0f98222871b023c17882c720cd0e1e37286eb0aed0e1626185f8862f1bc438d43158dd219f2150c79f25190a5621c84c117b50a461768439049a49a2140c0371fd2226a11bc6eb002d061e3c281818a0a142c096c107017d009628a81f11095005618b92728023048c629400f809e463a006c51501f2138c2f881bb0fee420c41f87cb098e001c054400b80b22af2000d2791d62000417982a91d5d0006000800b001a3adc92f851525f9003634f8000801749e49228e1700223aa4117800101e6002c00a87b921020a04012880b108e3abc9768ead0506003c752800d07962f4c0f38ea6804b0044754822f002a1ee484082810016000407992451c2e01940c0800d109500560088ea9045e491470b803d0016003c752800101e603746c2807f09163ac492f810d038a0be47578eb51d6e0f5c212918d0b6a19fc816932b24864992008c2a31d61003604980911d5a0f2c753400b800203cc9228e1700ca003c7528eb303da002c8518803211600347558383025a0044412400d801e3a9475981ed248a385c032800101e6002c42587b9030e3ad47588291002a3aa2005ceb3001e3a9400080d7004a024c04a800d1d5a3ae40058ea90476326c75a81870f72420409692911d55061e00092451c2e071492f400b8016003c7528eb324ee3aac1c1885f100a40bc4124015800203749608c431d6d003e000810d265a3abc0c38eab05e608dc3dc882b2102003c15082950506005423d42a1846e1ee4415800f1d5e061c75582f32102009475d851308ee0054140837f20f63ac2007c2370f72061c75592451c2e124475d82950b7a003c75e4237804a427411b9255032508de75781871d560dfc35082f3248a385c000851f24be4ab417c8479000e46644044187804a427492a838d0325003e28f882b0002491470b847d0922497a002c67f08f90006000800f1d6e0e1c007932c8003001475d8187001e3adc039930b24ee3aac17992451c2e4cc4012909d046e3ab41508eb5007e124c0e28c4700021ee404a800d0cfe420475c921b050214b41bf924b1d660e0c75285df03250a8611b8ead0136001475d8187001e3adc039930b24ee3aac17992451c2e4cc4032909d084a0a8485180951d7214b492580f11d660c44383800f1d6e025475c82b98a5a4632150c2371d5a026c0028ebb001e3adc039930b213a0c541508489249603c475983110e0d0a8640192451c2e01949859331030e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x143428280bb016a133c33d8a5aa4e704d4908505fa0be03c2938c52b0e2149be1798cb6a4db070c01b4e1f91ee387c0df8c9701e11a5e05b8696a37f07248df52658392497c303875b03fd497e0e48608a4b71154303525583fe2532361c1cb0d85492e928826f04be492a8d7c60d235d49461bb837d02d2261a925c06f130e0de25bcc52316f107f61ab9029249607f4821524b86ae40a48e983ce86f70d641bd413383862c4c0f183d5026602c4321840d263e43c2922d2ef04e5465e306919684e71d8c139524382ea00020a9c3b90eca0d5c8148acb04be09bc0a9870d1ec549064628172a47f424c301523784e2184a909c35d1489481e3749002824f049c58c51f38b2619b28f7c65b0cba46428f5cf3f08a947962b6855d01e1477606e80ed044d476e82488c4a383412448d51bfa126182a3f2c3ed0fc946ee2c585cc8383164c0e0456f809e16c22afc55f0ade03c28d5c2bd05cd46661f983f501e1116626d845901762c1a8c8c16f2321465e26091e2a323056c01b518f82b200da8c5c3ed074e1e2a81ec569119621b49b2805f24252b167ec8ac4924f0ecc5658357207a097c13791610eca1e9c7b189271016056c0a991889ec71e9c7b145958b2a249a8c4c357207a0ecc13790431596460e0918172a2e702dc234516186ae0ecc4ad514f8dca479289ece3318e544ae05b8036a23f1bcc33451178c96322a816d19b2059442e2c683da8b231c2400b43c3877e472a139c58b124d098e2d883c30b22163c1398263006d403606d900ca20b17c47e850f5a1ea3b6e76d84e309c23b5a76dcfb909ce3b6a87acedd1f9213947dd50b3817a078c0e1928b0b8e483c1318280962b2afc58a437b90260dea1a2c34521e9018e03190b29c47018c7114e9380c63a4a849c06321252d160318b448db7018c36d4ca980c632a24cac06313293ade0318eb6a09b018c826433580c60cd2346c0630d19132e03184ca8f4f018c3d3470d80c61c32493c063124d202e031880a8d47018c351508f80c6423a005c0630015440e031923e9937018c64d40cb80c6032a00ac06300290a0603182808737018c1cd4a5b80c6296a50bc063142d43fe031911ea1fb018c8f550f980c647ca87ac06321f90cfe031833e9973018c65c4c6380c6318a572c06315c92c4e0318b12912f018c44b4b2780c62c9a52bc06314ad2af60318abc95c3018c570427780c609da33dc0630cf5261e03189868053018c014456b80c615aa4b0c06312c13e360318f8c8693018c1a44c6980c631a268cc0631a311ca60318728a1e3018c97d50ef80c643ba876c06324dd43ae031924a9c87018c72150d580c643aa82cc06321a9407603191dc9fd3018c8814f9780c64072078c06301e100de03180369d43018c7f44e298a7e02ca70dc6b9138d320622289bc98230d5c1dc895a963b130c8374989a42a09344aacf97119525167f780b2920f1bac77748ed8eca1a7246dc3391195235e37580bd05d519a6334871c91931ae464048c7982219b245dc75b0cd922ce1dc9028910b317c2238c7c907b0d941ab8170874b054c1a1c063074905fe15e80bd02fe10a421991ac82ff018c589803707962c72039c0631c5247e415e909280e307cc0ed822080df018c0b4898880db018c05e88cb06620d0c0f18e930aba21b4297920f08a9018e03685d900c601b40bf860d119201c4039806f0ede17342c988c70c1e236a038c5dd00db01b4154806d00e2035e14f902880e32214363806d053e035c19c933700de01c406b806d08120e4c41e88ba86030c0470d48af88361122445c641044501b603684b9110901b644280d7116622bc03683a711763a844a288d7266e1aec4aa864920b2174448392bd11da4d94485888aa0b3251435d895508724bda750c6c71109235e44288b301ae01b41d388bb242a22ba036c07100da0abc36386bb049a251490f895491671b1c35d894512aa035c1d9807100da0abc126921e90e71b8c8ea43c391ae0dea150c6e30541039684087b91855035e43988b301ca0f0c06b862b0451235e3ad85b091a71ba48ea487380c6235c3c08872919f09a48ed48cd898246a21e1c87300c6177c1e188d6919702f42fc48bd819201f20afc15f159522ce2eb88c890e7232c45e88b30bbe21ca465c0e501ae065411485d7117b2214459c8bd116601bc038806307260f6403686c50d9e1ae446588cd243e093482c82ae91671b2c45986cf117a3a8403188d31f221bcc4674ea18d9e3a82459c6cf11652306372928c917b22f42ee88c0a1d301749384feb8b1a3faa82ac3cd0eb93c8e82a871a8db71d8436d8f22a1c3138c4294e9381323a4a86dd0db1dba03fc76950db81ee03e47d350c59a2a183c69850c1814a0002764c08f012a3b22859cfe90b61427622284ee968b2c0c5a250938b36166401b50898a2e1c642ab5075821a10241a548e991d205e433e45718ae21ce212bc19704ad388e04d8e22a0d702448954e1b81ea386a832c0d901da15ea82ac4e10dad266622a91e29303170c4c0814713313c3e28b8f0ea09b31a44a6504b88962a4a822c1f5032540e604982f121453ffe088857a84b31ec412c4fd19d5e43c461a440f8a12103c2824fad817a1bac583418986c20622681c6c51a053e562a483169ecb027c8b94f4b831a0eb49024f31892a424c8424f2d8cb2) (ReplayFast.packedGroup 6 0x10bc0ad803318220ca40fe80eb06f2172430140bf8766176c1d985df02b6451c1d983a50652058c60888b302a602fc3a88b0f08721dbc56580350f4e00cc1ab85bb02ce180c1bc41678652451c1d983a5006a056c565813502ce058c8df85a719c6249c66b860f1a01056e0a9914707660e940198c1106ae0ca426881fd01d60de205fd147159600d43d383570eca228c897819d030e07f406d8789017e1b8c807815a82a7054c36581530d9a451c1d983a506ae054c4598167159640a43b282a5088e16fc8cd444788ca04d48ab8987116e31f422385a6930f119445b8c5e82a70ecc2f083b31166054c2ef86d082a7054c1d94927982a340499d8bc08d2733f43798d008d1f1a3c3498cec91830404844416384de058a38ac2591aba30e47c88be08ddb487c9348d568d2710fc2218cbc8d1f11042218c9e899b3f8494c43b386ae2b2c814826f12b60ecc0b98123208510de2da85bf20590ece2e7832904490e7e074843686fb03ac06c834a86f307344a64377957e45041e843739aaa1bcc6a643298652177c06b43298652175c06b435b83c2142a194d1cf04d2005c1944359a52e487c6ab4329a39e09a419491888693111467e43298ba2035a180c1c11cc62c9a150c4cd086d09f62a38d4482df129c2e640d78766035c152929501af035c10c816e84731b2c2f6416fa2c2035a0adc8a30a0e1bb206bc0d7073e1ddc1d9835502b613a410e83550b9e2c4a06bc3b302b6035c10e823904d2173c8c440d7868e473c0ad83b3228e08741068b9501ae0de43ad875506b61a4c2ec82710692121436840d782b6035c8a391cf00b60ecc10e820d172a1764138825f0f4e1b443b9816e8473451c1bb87550eb60df43d08359033605be11c869282b705bc0ad890702de174c2f0918884731d9411c805b06e6097c34792ae84731a6c157416f82de0ecc80b8aca82df056c150892702de41d4368415b876608e41cf83550eee056c2f085d3162613a2122cf411f6a0e0c7c342398472056c2e985e104d2462211cc3b302b608e42e985e106f61b1494d83390dda3bba0cec19d0b99035e1d980d682b708e40ad8927202e3894368416f84e21b420adc239076617540ad8e25206a1b441be826f228e0a4c1bc85d5130e4a3c388415b84720d5c0ad816f228e091413986d084731b2c1a383b3047206b456542398f3e0ecc20b83ed076608e45d78aca84730ecc3cf841703ee17b411180f301aa40d4884928f20b21c5c1fc8357159640a402d815b24ee230438a82392086474c36a825f14e22d5c20c88b704fa0c047108ecd1c321f0440d83291a763dda710c2f3065220643de8c2b1c3200fc76b430186023b2c7bd8f7d00721f42180cfa91f4a0c047694e1d807e1f4213ece1d04fa39dc1948817215638847598e70972b066c5ca8192938327044e7860f13852d5e2dc8b5681d303a401984da975f16bc5d752358d1e48d2920c77302e61e9c92081210d1e1732957caf50b2a00da956c03308d54aa6293857aa533323c627854718e527664398468937b272c4de8547138527564ec89fd0a8a2752731c4d301e1320e94c8e64903b20742aa486f990621ba4ecc5430a92276270ece1d1cc54a9e98b8c4701ea3b7294dc79b0d72214294ccf8309223e1a94ac1a906f94a4e02e92409cdb01742354e6988ca22da733c2db07a90d661bb835910a139867b08ecd05923dd270ece671c3a39b47348e61058e0b8a863c0fb0652431c03d5291806600840b9528f81b603ac1114e83807600e40004c8390fe320a428c851082d22de45b8e8326d23a22887c22f00863e62641cc831921404e2a18cc89d074d542468e8296270ddc1bc805b20252c1e81a8f5a90df21bc6464af7a1fa2584723411d823a464c22e86e715ee2c1c02b8063221e02fc06e810709ba15f2542c58d150a109c3044a17a4721c3450b423b91964b9c9b2886d0476026c02f8427162505568c9811d17b205540b290fc9943071c650528b823a1174887827500c5461e04d809705d545ae372809b012e461c1744e5fa2d6435472f80f0916709c44594335866a1ce2940c4392421494622e9210a35700d419e89950dca46aa542c58d150a1cca549c6e708a22a4a8f7d1c7111140968128454a31f05ac0ac90fca1674d9455e886c998f1abc13686e90d8e331a644c2f517e5279620d87d09303029464445c39302170c4f250899fca0aba5f4c6e904da0c545f482610cb605ac8c74cc785ce0bb47f28cc6a0eb2f648c991ef02390e961ab83a4924f451c4934ec982da42ca039d2c900e515c63ce85708b5b03fc84441278b5a049a758c5690c2139ee184907499731e6c73d4a65821e3ac244dc03314c9163e0488ec887d7163c44d43ab87560faa5aacb551971300e0328c028feb00e43fa438d81ee0e32787c2f71e1d432621f90c88fa312443e8428785fe0a1a006c1eb001943fe67d90fe9c5f03ec717427784ee4942311c8d70c462f6a93fc6e521a50cee37580b50675491601080bb00ba2c1a50dd1ff14354646907914702de0d5c92249878ee61d648c88986a4f701742365279888611044e85277a28e0d5c565815b04e5464624286a68b9740fc2e585cc82a7451c0a94a71a3220d241be42898de629c438e424b8512092a8b0d161002d2346468895c874b0ee41d28aca84970af41254a5b8dd6)) (q (ReplayFast.packedGroup 6 0x1d3c1ea46f18de219a2714c2531c51398e129917c9cbf1e848f84e29817e2c7a712c51109c243325bccb7903c5388600e92ac9c3b036c8bc4d3b83da311a663c33904da232a65acef71315215e42b86a6990300c400e827898cb3e0c28f8f888adf022c12d856e851b0af41464c118a5e18a25d7d0cf14212e5605d8b448907416417642a189060a8243dc75710f63a8248dc67112352de60f9886a94b7265417245978eee296a1b0c3610b2d2d9e4c589db02ea3af406290c113052d5e8f2850896ab19c42234a1984f232c450c4b4f98fe183c6324b45a3ca18422c1c6f30b061c74478831b0dd60212593c1c707aa44544084b139516051c67c4b0f99e6051c5434b0b95ce051c5124adf90da13047474acb8de64b2a14ad301052a1b5a0b1c1630ae529c6512813d131529be7d08b4094b70d845a7447b832207e423d43ab86ba0fb41d54a578b8a0faa51cc8a309b5286e0b590e90b6127ee7618a5693bf0d840908986825b015c09649d7999a111468049d58c262b7a376c439049a1bb2266c4cd1a82404c64747a78f4e00da4dfc9bf25ee2c124dfd33325ee2e324dec549133d261e1458a3892b70d7450b493f9e1628aa493c72f0a11165e2cb8ef2810b026c04b82e8804f0af40134061810a01820b2c01b005e11ac5ad40618176059422f8060924b02e449f48ed81722492467c1c307a922ce85f8e188acf3914683800a8ab3451c06b86eb1166451c1ab80d70ab2159c33d920320bd02261df808906720b9c35d90889167412c52d48858516198a423c4450b49204e1ec8e329017275c4ef843f138907f693c81fc860300bc18047a7805a46aa125c66104950a36330828c88b3008422c468d86062de2125c363049505fe04d817e8a6b073c29a41578066055c34647418de63c8a387c6f7259518763cf85908c2711142208c608ab72af491f447386ba3d2a223c757231e16c21afc41311a50a361af828c87774abc01b875b090a17321dcc3390422331a099cc691d4200dc2d781328743424c5aa437998ea151465a4377a15245ea1a1c1ef08e50b46897825e84df27d426189da84bf08fc8d041698dca397a08ed251023902fe0b49147017e0d543b283a1051628e44fd818f0685061e02c85b0817f02fc2ec818706ae1c3c00b4187817e17841dc8187017e1dbc1dd8740830f174c05fc1690c3a0e84168914702d2184c137825f0eca0d5c5a283a120ae1ddc91b861d017e470433191432206061c3c486e306ee0a4c585437786f24a42138c0290a1109a6451850a817f02fc134835712b60b4205fc26906ae40a4565895b049a09c41378135208602fc8c185df0bc21c1c2d3855a817f09a405f87770eca0d5c814826f228e097c5a2827122860ddc22391e286ef09a4565835712b640a412f83768ab7156c6764741852602fc1aa8b1307311c1e347888486930d24664455b8cd61d0432485a519e513a64ea89bc85f300f417c44478b7a13a21dcc61302d10de62e886d084f709ec1b8c6490d150ca620d8e1c84d30e840b4c1690d9a02fc1dd832904d205a43b2853f06ae0ee446785ec84d30ca4134920f02d21b9419e82ed00aa0dc42ad88ed01824c742b8432982d21b0419480bf077605a41bc80170eca0dc47148d4d1a8e2f746aa84470dfa1db43c8437b87fa301a1bcc329017e0ee40b482a30ab6173c476920f06ae4a441bd837906ee135c8d4455b817e0ca41dc822486ef457438380eb058247fa1b8c6b502d305a405f83bb06520dc46208d6517d609647c8437186e202fc1dd816904b20ddc6ae8d63208e2c442ad871585623a8a2e4cc8b189e130c63543b385621b621bbc329017e0eec0b4825906e20d5c1bb83d907660f741e78be1056205421bbc0bf06520eec0b4892d0e290dc619480bf077630f40b48c390ca231145d0876b0de60d5c3c883d9079e0ac432641698d5e05a419480bf077609641b8855b05620ddc6af921d1aa10dde19480bf077605a41b8855b056209641bb8d63243a35521bbc329017e0eec0b483710ab60ac41ab825906ee16542e493a1243a2f9a2e4d21d1aad16566a6925317b9156e134920f06ae0ca450d83d501b60cb440682e503be1a921bbcc3d148a30e21b8c25906e2356c6208beb273e35921b8c37106ee358c6ae8b11249231121bbc25906ee156c82388468ab730f40508ab686ef30e46ad8be10ab62c121b9cbdd1aaa4b94619437186e62f746aa8f91186505a635d80bf077605a436843218b9e11920b4c37704d2483c05f832106ee09a40b483710eca451c405824b1ec50d2e088919d1f7e0d2a1bbc321017e0ca41dd80b316020ddc223cc3317ba10be1ee8d54876730f41ee8be686f303bc0ad8a6e86ef35449318c32864302fc1518321241d0dce1b98d50864302fc14c832106520ee42e7881306e21d948a38377246a0de400e812324aa49021bcc77307661d5c2e681ff0c3e0de21d9c7730eba3cdc2c98b6706f10e965078a110de62852190c0bf07761b4405f83bb077217b405f82a3232107f64df8c811389067650793011411059e8ee8f5a82c70c8428540bf817e058c0b387650a7e0b420b3c1630bae40a40b3816304e217643684167817e1d948a3835720522b2c925826f02ae16520b1c0bf06ae256c00b415b81de3c5a0a9d065213102fe1ab8765228e0ecc1d280bf2336) (q (ReplayFast.packedGroup 6 0x4284754443781ba374c0d08f83094e10da0d0c0d901b6037482c8ecd03423e1443280d901b6037482c8ecd021a3de445280d901b6037482c8ecd021239941c688b310a506860878f87021a3de406c80db01ba416476681091cca0e344ac90e103421f224acc0db114b0b0c16582c71ec2474c7ba4865821e3e1c06e84df09ce219217cce6505f23d82432ca2f1f011bb63de8e18871b219408780dd071a1a5408486ec871b219406e8dd3114a25647c0918d0cfe48d42e08f33071a04347bc438d871a1a360818ecc871b043c7c38f8b0e323e240f780670a2e03cc047868d1efe0f1c1c68f7492b3043c7c3849312a7042473248a58b722196087810919051fce0698f828f632e4c7ba47018b7a3cca376ce651f0e320c249918d1f010a5632582948d7f4e2475746978d7233722f5c4cb1fd221b22cfc26326ca21b47108427099e265423588d711960cec87481f321dd118605c84610a1515c60cb837687ff24dc5cb434192c21fca131c2630ec2190c89042638d82331c3b086c50f462cf2051c3411872098c54380a319e602fc5c68b0f07fd13be89c932887ff0ff49588e9b07b22f840db932881470ffc27780a317760d042b0c5cf1e550ffe6a383411872098c54384ef01461bac26f8d5d0586254c1fe92e507b20f7c1f08be108024ca41ae81b71aae0ffc0e981d50c960ac402080f70db21c0486c40a39aba0d0427782c31872098c54389531982173c69b85610dca15c46a383fd25ca0f641ef83e117c24ca41ae81b707fe355c0ea82b10146471490e8ebf0f1a18c22b8c5610b9e34dc66086bf1e4515866ad8cc10b9e39ba277cb0504c62a1c2778cf3017e2e3489b8d47068230e43608d5b04b2411a277c34118722c14277831f1ab63bdc05f8b8d04c62a1c2cf8f0b06dd13be1a08401187111365d881d884c713bc1a08c3904c6356c582831f089a351c05f8b8d0b3e4b641fd82b107b2294a277c2631ab6158469b85eb198215c42a38d5709de213c04f84c30d2e34746798fcf241517de260884e8bd702fc5c685eb0bee33ca311c64b0c4517ae1a0856104c61e8c5dd4571889a351c660886508821744642444d8ac2098c00b86e90ec20d042f541578b8e0d5c0e18ae31cce055a131cef70ac2355c2268cc104c633cc00b88b50ae20ac48e284c1098647cc68e4571849a453a131cd57089a33042b080170dca0d0461c89590d82351c34b91c5056215c4739816d0dda098a2b8cd5719821a5c6ae87b11a3a071c2b8899907aa0f64306835d11f51ec62b08d370f623c948fb46978982130c94f8d1c889b158400b86c11a8e22946798ec9171a0cf434b92e7119605fc126844c914b158400b8ed30bef0d0461c83fd136226241ec8a0d08e62f822b0ced30ac20f641a08c391aba0f745f0835d079e0ac41e881b7114a34741b38abb0bee1e342398e911cf2355a55dc5811e2d22961ec8341187219bc5f083dd1ab9180626186008f6333043078d571fea1cf471945718682357461c88a50cde071c3ad8be10c0a0f7494e456186820ff461c434192b23bcc3d883410dca2aec76589291ef634dc2b885610cf53dee3d88abb07de25641f88ef31d9624a48f28cc10abe3c8a765cabb1d962f846ae876b07b24ae277ac44326952aee77987b10dca1e7c20182a315763dec54381dd1dea1e227bdc0bf1d963dec5068b8d256a2f827bdccbb0f613dde15d82e89dcf096438d47b19de63b9c15d89590f623ddc5438ecb17c202fc5c68f7b1a6e4ad4506820b043603c46ae82590ed61e3c30787051a393b9e7be80bf171a3ddc7798ecb17c23b9c4064f7d86723bca7bbcf771ef71ec454380bf171a3b2c5f092b5141a179c4858cf29eef33046ad8e6f956634da3d8cd5b0f623bcc737832f043234dc15d92e719820f4c0e38d1d1aba116c6ab4e6f840e39ba476c6eb1f1a23b48594e6f9aae39bc10c8d5d0f62356c4ac8d371c963474452875b042a47e431280f09cdf1ec46ad8ef31d962f844ac84c1118e355c68e84c3198221b40148d371cde35727b1cf8d10d91ec66ae8ecb17c21dac1ec87b09e6f04f40ec4ef39ec63cdc5438ecb17c202fc5c692b51de53d8e7698f37161e3b2c9588be08f631ec43c84f379da6005c78b80171d962f842ed92ab14193c8e85d8c849d233a4478bc5cf19e53c2e09e8ef29def1b046a34ef38baa283273cce790db13b2e3bb8eca9da702fc5c64ecb8ffa0d7486b83ed074e0e548e587851d960a4c74a4ecb836e027c0ee81d5150d3ace35784109a971db43b48bec992319e42324c8f947e051c5e04c7b817e28aa5f7c5ff17dd2fe620e84e50faa21dc0544ba98b5e2c6259fc01f1a952b16357825894e73f3474684911f8d23c687a88f0918329cc50a43b98d5e29e4441833904da0ee446049cb840643aa1d8cc8f0bc2272c1d880d7167e0eac7658ba887632fe41fe86c518f632441d88ba907ba2fe406b8b3f158a32441d88ba907ba3aca62ec3d919710ec61ec85d318ba0ec44e580bf13622cfa1d8c35d076247f2765d2ab0ba63172759c3d919722fe2750c3af0f153a0e91782cc84eb09d41328036966b3a0c03e4b2f8ea21d6459a8b2e80f73a0c03d4e8f80d6025428c90a29d170bcc78f4e878f0a14324add16512b539de04b809d0a11394e7438e8b0be2394a311d301252e10e412686229ce3) (ReplayFast.packedGroup 6 0x454c8028f6105ba0b8407940c3820243cc3ff400580e201447c1806b001a06540558223044a07940f981f903ee0fe47a78f891efe024400287ff23020b0c6448f78800b01447c180ab032a01c411181f51e6607cc7a7809103ee3dfc0f29035044a4a3c289806b001a14ec7328c8301fa065c77e86b320c6467c26f84031ef23c3c17a8f8b21461c4c850800480e301447c1851300d6003429d8195015607840ee8efd1e9e01c47328c83032e00ec79981f5018608a417d81a11f02106c01d87d085f707ac163c5bd1f1106861fc8e6501fa02446e981a10a7a46547bf8f7905ea4c5a0d0c059015644b42818f61250e489416e80f39ef234147ba40c3801a01c473280fd03ba3d3c0288f830a2601ac0558dd30c72190c7c4878903d603cc7c08059225a140c91280c305f23de416e87bd20723dd2079c00d03ba3d3c0f08efd00e2399431c8f8903d618ac0cb8f3303ea00ec028853b1906045c0488f83083603f4289807f188e39ac60187c305de1384438884520b23e142ab85310df23e2a038c195001a019e25f804c80a300340ca805109560132028c00d0a7606540558dd31cca01440338efd0d66078483186eb222601c4216852d200a07cc93e4071a0c64464359406783423992028c00d0156374c1638425032a1acc0f08503200a03b424e80f31a1900360ca8dd300a23e0417d8f33001a037c07680711cca065c77e805d0b5e019c212849d1cda40cc24485b50cb21a8c4628ba880cf01447c08071001a07cc7a781f91f1203b4766853b1f06320c0338f8505b3109c93e407180a23e040ca80ab04b5019e2719104801b01447c0843705f60d047998ecd032a02ac12d8e65032e3bf402e835500ce08844358071039e18e47a78f89023600347c284271a31019e055819500a23e0417d8f3304b639940cb8efd0b5e019c10c838c80cf10dc20a82fb1e66374c055819500a23e041a0825b1cca065c77e83551efe07b40338ecd01f2088c0e781db0f123d3c08d83051f1214543d98f7505b2005a182c0f9011e02ac2dc8f830a261ecc7ba83051c46132c7c58f850606429492e4355861210241fb434187263ccc0ca80ab081221ac6e980bf0612096c3218e650f12065c77e8071175245bc01882d915a10bee17d843703ea065455f81930066007468c81f5032600ac204815b1c850bee76680511f0210dc1aa86a5039e3bf402080f9011e14ec0ca80ab1ba6096c73280650b8216dc2de84b31f06320c7c48c651e863e1404e84270daa0e3c7bf834103e20bec02f884b1cc2495a1c7c1f51c9a0e3c2e786710aa6137c23246d58eee078c1e5896a8d4b07d40ca80ab151a08821aac59703ea10dc0288f811d9a06540558dd300ba096c21486a5013602747ba8f850daa073c110817108120d5451a46d59cca00e407c853b24ba493c3e48f8b2142034c7c18c83186910a6732803900ba14ec214842b084e109454d8f851f06320c846903a8d4b01742cb877703ea00dc1a08309081202fc0388127048e45ba21bc0511f020654055825b086d1a3607c90bd015110de0288f81055e19e402f8e65086e02fc7668195015612cc4bf8efd032e3ccc0fa85c11f06144c2a984df09c62294234455380724adc3dd87c701f202a473581cf105d10de29d81950156096c7328c83055e3b042d782c79dfa06860cb895880a33b3407c81950156139c028848b091a124c7c18e65054a022c1558f6100423de416584950c7e1f347c5881b05ee4b8a028cecd09ce011421c853b00a20b1c0d08437013a3e14283841d089202fc2ce802b00360654450817702863bf221bc31b1cca0194273804501f2023c0ca8437038a39ac3dd87c30f7a18ac3e38845159e214c2a981cf05861c5c8728e7b03ca3dfc99f871c834301447328ecd10520682163c0511cca3de476686ed09ce1f244218853092a315416182c71ec21ec47c5431186220b02028cecd0d1a00840288f6109ce12fc1558f79092a1f243e790a1108a31547c5863f1d523e0a346c1950156457a21bc5170a2a3e2c5728f8885c702ac12d8f810b8212fc15282ab1f0601347b08f791d9a0b2c171438d817e05d2194cbf91f09004604c81df0022466438286a48373106c87b847683431f0c70c40f38eb21d542d7929281570ca47c480dd01b2036c82c810d1d9a3de421b8efd03421fc405587f31e9e07ac0e88117037102ae0d087c901b2036c06e90591d9a042473280390d1a043c7c380f3234e43840558f811f0a137c98c41a1886e3bf406c80db01ba416476681091cca0e343de8d2b032e3ccc2e081a11f0510de34683291f121b547a781eb086e036406d80dd20b23b3404781091cca00e40868f79021e3e1c1948f890a2a0e3495382f505e23dfc1e38f748d1b0ca421b875b0c0a1a3421b83cd1eea024c1e48f7f05f60ca47c481f112a6043c7c383291f1214541c68039262d25662e08f329167139c4c28ace914b109c7c247f3886e1d643aa875b1ba60b1c459432982121fcc7c0810f1f0e39942dc83291f051fce0878f87114a145c28987f31f1522ce82a8f74914b10dc0878f87114a16e42de8f831e6622cc0848e6517ca40bc89f83c91e9d22ce0848195086e39940cb8efd024a01742d7835702ed22967bf80d501ba036c8768f7905ea040c76681091cca00e4047838d01e616f469d8f3290cb)))) (q (q (ReplayFast.packedGroup 6 0x1ac0478f8b02e63dfc181802482e700140038efd008203e403e87c3108a1ef40558dd3071e3de42d68e590c2a273a092c00517ca40bc289809d000e3bf4055913f1e720adc7a78f7f1f12132c5f78f970612137c7c590fb1ef1030e29d84b51905022e2dc848b2436109c0558f89024a030c029808b0baa3c9a092c48b0a5a486c0558125201617bc0b98f87061615d4354832082e7001c77e8005015614542e08f330686152c0798ecd03ba46f2092c52d09e213e47c38ecd01f214544ac80f3811e001c77e8005015604540f7907d05de3a4a061ce650b72122c0038efd007600147a7812509be13c427c8f8701e63b3407c8f3303a2030c0544125a43602ac8058aff0e66126c2328f870d561aa42664113987e3cca028cbbd21963892016c0bf02e1003e0ba817300b640a2003c007001e176c2e7838c801f003c0f08ecc801f00b47328039001e3e0402e81cf000e00140ed8f4f00a23ccc0cd86411f0e10a4079800909be489a079c5c11905014600281e700a218ec7c4913f0fc61fbc69f85ef0be23ff47c240518236079c00291271f0e399401c80f50f8a49740548f8509be109c913402d801e3e04055802c809f3e2c17b8f78801f001c00780f901ea3e1c732804f04261f5a007c1cf000e18ac05580510d3e003c0dc8f871f06122c28988b280a3073c0028e651c7a0142004cd2b01ea4612003c0090972001a061d1b7227d002600385df1f0e001c00484b31f0100260038009097e3992004c0050156030a003c0050156001c7c081b91cca06b40048f8701872ef43dc882b0fc23aa47c185c11e6644fc7a781db07ad00260898009035a001c7c080ab0372399401f8dd3024a3e0c07987b91056458c61a850f18ca3e142ba80c309e503ce00280f2824b149c11c857a822702ac0dc8125000e3e046e981a102263e1c3cb9154837306bc5cc41858156137c2728ad51c3a423c7c241258012405a090cb4111522932089c0071f0202ac0d092df25523e1a003c1ad001202ac016800708ca00142f686bd0ae6033e2748f86805b06bc12d40078226002473280071f0e13f480b85e10efa4a3458c4007800a00b47c18be5205e03f424885130226017400481ad000e05cc41a81e10f8634ac766400789be044c0168f8300ba002400280ab186a11dc7c28419000e485c27b8abd1cda01f4766865d0f76033c3e38f4f015244fc0e790151e65044e0048e21202e374c3b78671118900b602e80091ba644cc0c28f4f005a06e4089812502423ccc0de865915e906f60f38425000a486c5528f851f1244fc2f887e30fde06f20dcc0bf02f100b6004805d084a119c89981b9005a00ac8b486a9264506e60dc800900ba44cc3388dd30b7e23120dcc00900ba44cc2128277035a05da0c2c00900ba44cc04c812321fa109423386e7030a077c3579122830b0174899842508ce1b9c05f88e8819f048c0ed8e9701ae23a2004c5d100123e1c0c285d30baa033a0c2c5d500123e1c2d78f810342167400280ab13862e64732803f177a1ee43dd87e10ff222bc2248f83002616e44e785c11f1218540c28f32834302ac24684931f06003c73240cf8b5e3e0400284e71d9a013473284931399002600280ab0012033c0d085d122b224f47c491e30d3e4b7c2ea89c08343002405585250ba215d2067c4af0012374c06440098012137c2ce80050d3e16bc7328f81007e17540678f8325be22bc41487c301e734ac03e8ecd01f60b7c7bc40cf8942149c4398f5a801306b42e885af0011030e532879f202100263c28dd30012455c7ad40098a4a0d6c81a400580123b340618e65000a3e1c0ca80ab019e444c079848b094212b47c18c6503723e02079c0ab032a00147c38641019e088c1128dd315aa3f6c83240cf839e00147c38641032a374c06781db1e9e03cc7c091570972002476680c31cca00e407a80051f0e02ac807857b1f12149419440f3817e190425685af12fe215480b82390dce3bbc0a940cf800a3e1c0618e651dfa065c7998ea50186399477e81971e6600240ca81e3151a2afa05cc6410171030e0028f87032a02ac6e984b109761a7c3208071017309fc32086cb02a615cc3cd8b3c80e319041119065001b1b2c13f4009800a3e1c0068071017200248108e64801300147c3807109ea3e1428084df001a07747a781e11dfa045c0e78dd3032e3ccc75282fb0b7a14f48ca8f891efe3de428d85f105ea03ec004407180e200147c38dd3018603268ab85728187001425c8f8680e30014028c6411f0d00360028f87032a02ac445800d1cca01940028f871c763e040ca81e503e607e40fb81f51e9e3e247bf8f330122065c77e82df0d663de426f84f501f60bd47c2841d0a361f4c3ea400d800a3e1c0ca8862800b01c40288f830a26003429d81950156374c002862b060a088406180f3190603240d08195015601c40028305044203cc06480cf0f420fe46e9800d018601447c182c3200a454c1708f791a6a0be2182c071001a0654182804d0d9e174405f8ebd02ea3bf2182c1f51e6601c400681951cca065c3218efd0d66418c75385cf02e903ce002862b00e201447c18513001a14ec0ca80ab1ba608340618e65190603f407981a18fce287c26f80590aa23e0442e884281e7374c0558195001a01c4002820d0186399407e87a107f201447c1851300d6) (q (ReplayFast.packedGroup 6 0x7d40038efd1ba6399401d805109164b7c0d18641213204bc1fc8f8b00e201f476680ad09be13f405485bd03c614f43e28f89157e3dfc40f837f07d102b66e980470092399402892df0c8201f4766848b039e20cc39587350e62475464880c280fb190427f9157106501c607d80f51ef23b3439a84ff0ae501460038efd007600247c28f83000a4172024c049008e073c0298ecd03ba122c64187b7247501267c3804901fa03fc0d6404980123e147c18c35106a1f0c7c38015000e3bf400280ab136e39940cf804909c2096c7c04049802a00247c28f83186a011c0e780531d9a20b441c81dd1e9e2d2c1634047802a3e0c0048f85000e3bf400280491f0e011c80c8e65190600ec07e81a0808f01247c380150c56011c0cf82e2808f01247c380091f0a3e0c28c8e651906011a024c641002a07d405581a30445011e0048f85000e3bf4002803b01fa014403e8f810f8621142a884df09c6349c7664015809200540038efd1e6604540048f851f06108428c806b012a032461a80710fc620e43e38eaf099217bc0238f890be23d3c06881cf03ba3b3402080a901ee02b43d48f79058608b41598ad11ee903460f9848b039a007491d40479f0600247c284210a323ccc00a80c908fe01c43f188390992194475785ef0fd2208c3e3867f015607e40238e231eea034408988271efe052c7a789010399052e1fc86ef07ca1db434540d1839e052c0688f4e8297073c0038efd013207745728ecd1ef2010407b80a881a3001471f40479f0600247c284210a323ccc00a80c908fe01c43f188390992194475787e9104601240038efd022a01ac04a8f8b25ba1bfc34186fd054a3d8402387a9046603442f98f4e822707e4055931481a301ac0048f85012a001c77e81150842011c3d481f901560f2c7bf81ed01a24c540038efd008e1f743e38005039e07740a58ecd049e02b2068c3f907cd01c60048f851f063ccc00a84210a3201240038efd022a01ac04a8005056e44fc79c8f891e9e3dfc1528f61008e01c4264883b0f5a08c41e58f7480e302ac04c8f97001201c2064c0071dfa04540048f850842146400280ab105a20c441c902f09920adc89f8f391f123d3c7bf80991f2e01c61e592dc80933ccc7c180091f0a001c77e80051cca00ec02480c9186901260038efd1cca00ec00a8f33022a00247c28f83084214640358095000a122c641812f1f16004c7c481ef056e456c3f187eb045a20e441a84c908fe4b7437f907d01f603d47bc8ecd05ae2b4200ac0071dfa3ccc0048f851f06146400280151f0e01c47c084e51d9a41cc73292df0092458c064c831106a40bc3e188bd0ff5022e31d893c80e33ccc00a8f8709be374c25686410191005626f80091f0a02ac27184e11d9a3e0402c8d27250e1f7c0e78f4f00e203f400a407183ce001c77e81151f0600247c280710fc6422c3f78e8f03760bbc2f88f8903f2416429b8f8b05ee0bf47bc82d71ee901c60f380071dfa00143fd40678a4e019c0a7915880cf14041c39218809f1cd4393804e802702ac6e98529045500260048ecd0026149427a84b91205004e7c380131f02001403887b9177a39940d9806680e3004c7c0882b0fc23aa47c185b9019e3e22033c00900ce3b32004c0131f02001c77e8009036601c47c1808b1f0e014c07c84e71d52144c24681cf03a242847a788430d3211e2045c1b30a4a190425d800d1eb501c603880f903723e1a038c009015606cc25485c11e6616e47c4852d0026001c77e808b039e07440388f4f037a3e1a004c09f011e001c77e80050156399407a800903a23d3c068852d085a16e42e08e931f123ccc177811503de41f42918bd51f15034673280131f02001c77e80051f064b7c59a87b910561f848b180d118ca1fec38040099cca03d40038efd00263e04024800500a6190404592df001212e40c2408b80a6001c77e80131f0201246c285b909be3e2408980a88027022c0098ecc837b145407941b98372128429681f318c6361432084f51eb63b3407a80f71cca3de40d98337213106e60558b9109ea3b3407a80f7035b39941558f78834340c403e41739cca05cc7b0800501561c5c39a85690e4e3de47c580fb05ee38dc3e0881b210a0c9c76682c3250d05ce33c84af0642374c27e9008829b03d49b740539f0e03e40038efd008200140a68e6500a63e1489a925c80a7004c029414d896a014e7c38f81000a38f4732814d00a63e0a0a6cacf10ca1f22092c5130249014e07c80071dfa010400284a90b7217047c48f33019e04543f187c70fba2b3c054814d1f02137c2ce805322a10496273848d0d19044e3e4908b019f001c77e80050b82044a061ce651ec2001431b8f78811713e402c8427000a489c25992170ace17543608ff9019d004e25980071dfa0014009808b0b7217047c48f3303de1fec81787bf1a560052009c0131f0e149427889028027004c00ac4b51cc9004e07c80c31f06144c0038efd0082109c0028be500fa420c3dc87bb0f8620ac3e3884508ee004c0928f330b7a3e2400a8f4f03d6074498980a90bde137c77f4015884e3e0c06180f9000a001c77e804100fa1f0c42285130f7220ac23b8013024a3ccc0fd85bd1f1216dc035808f013a02ac0d18abf02e614c4078801505de00947bf41739f06144c00280071dfa010407c807d0f72) (ReplayFast.packedGroup 6 0x5ce837871b09c2199a0a7c3311eed052e19c90d707da0e9c24084171d2a1e840ee810303e62124111412f8f023c42096c46510b5047e4c58a9f02862b9a08ccd9f093d026e04d8aa6822704f453b40f580124092079c99b0ba6266c367898f01ea03cc4cb40f58d8a266a079c5a1132503467b281d4819f322c2e490dd192502be1378a0e815b02fc5a04079991e2c7a038c65b0cf900364ed8d231305002600480bf00e201e400f835d22ba00342ff8454801b003405686e30e62141203cc00d00121e7400b80ad15b21b8c03880af00f21cc42074079801a1e740388009019e02fc00b86c108aa008461787970f3e007c8ae834d0c1a130435a80a31a9603441ec83d305620dcc8e2807881a31e4c4d440af81b603640578b4480e302fc03840cf817e0034056921100e20154398861080e300343ce80ad0012005c37180710301030e15f8f48815b0024006879d15b2030c22780ad08be31a4139800d0186117405f89990c1a002421c879701a1030e00686e30186033c006879d15b2002405686c10f2e02fc21c86b50d9a11ac01a855b0c1a03464df80a31aaa22b46a640cf80b21cc428440c3817e0024006879d002e1b043cb879f087213440388455003e30bc8ae835d0186403475a40c38c1a0f6435a80a311f64bdc6aa40ad80621b0a038c00d0f3a1e7c3c1800908aa2b642c9862709a230bc63492830eee2532006c0090dc601c4056800c816b1d8489240ad838e030a006c6e3001201c494686c1001a02d40568c2f01871e243a7904281734ac45ee40ad80121b0403886e3251a003436691d50dc602b45278504816b1b8c94684551fee180a056c6e30aca293c096850a80e31b0403840ab8cf60f3a040c7890e9e0f3a038c6b500e2002437180810a1202ac20787890e9a19b2055c10513d5026e7148bdc810301c42b4853b0d961ad48d7807d8c5a3aea038c6e300e24a3422a85ff1ce2459a03cca8b14563b9467c40718dc601c400480790f1247b4267874f22ba0afc04d81ff23ca1b8c742833480f317fc3c4876508a901c6371878901361b8c2f784df0e9a497c30180710a12142c2ae856d23ca30ec8778e2305de1c5c35a900100fa37046f68de71ba2379411786bf00f101f603e8dd91b16375c6df8eaf10ee125203ec07d01023cc46c94081845e0204400881700f242146cc408190721f1c75784951b2901f66e78dc91b8e14849ab40718e9a18241e5866d24be01c42b4856d044e32ec11140718e9a19b400486e3081e141406d80af0ec60b0401a896680131b8c038800924ca01f45e98ea722d60cf404082ed05ce02d415d8e2323ca1ce2040c0090dc601f43c48bd31d4e45ac439926500e24be404082bb05b62d5a040c33d0e9e45ac30686e305d20f3c05a83d91f2e1ce42b2855d23321ad4061407d801249943c1879d15b2020405d807d039602ac05690d5101a02e413a9157152502e6055878300121e7456c8081016a499403880ad21f2435440680bb00fa072c05c89948193175452b40c391f6355468085a1192502e63c186e30e4a455c36682930a0a0c6422783c90b76499a056c009236102ae004879d15b21e0c0409265016a0aec8d880f080fb18243ad8e552125002603886e30bfe133c004807d01561e2203ec74f067a07fc1e883d521d602d42b6807c81570cf400484d1013a1b8c4ca801d85da333c05d82bd006d002605580710bfa134426785ff013a1b8c018801d06ca43fc0ff83d521d6435415d80b505da2d14004836503fe00743cf904d0f3a08940568188801300745e986cd001102b61b281ff003a1e0c3cf904d044a11d457087770ce6177c40240ab80e2134426785ff013a48340fc90d511964b9c11e87cb057600dc8f281590d9a167a038c071215a4b24301874d0b32020405d87a6810349943718509124e3ddc8f2407d8dc60ba41768611057a326a038c0bf08a9019e0e386f325fe41bc15884c111760f52029c2bb11d901463798294809f3af492140498ec2481a023c2bb07de0f4a00ac1b719e1004e02a812303be05c2006c035004209e2004c9d9149d001e671800918161b2c35c86c5000e336a004cce30d2e338c05f8b5907f2004c67080090019004e3658ce2801b1b1466d4009981600345dc835d00123392006d2db04aa094412992f70c9223d447c876d023e4ac420f81190f5a203c18e82b51d46337a004ca4519bd001e66e8ce519c2002456e800719c5002605f8fdf16b1001e66e86f70ed23e3c65c4005800a129c00a4005801a399400a80091f0a02540038efd000a02ac0098f81008e3e2428d804909263e1c2e085270c823ccc2bd811503de013c39a907d01f63de2024c0471f12001c77e800d1cca00ec00a80050102033a023c5b90029004e0038efd001a399401d8015000a004c7c380fd0b723e2483b80ce8027003400a80ab0a4e004c8ac81730aed004e00a84df12b2374c0558015008e3b3429380091f0a034c7c5851d0092004c7c44049801a399407a80071dfa00ec00281ef01e61fec7a787e303a23cea023c4ff00b2019a006c00d002a00240038efd000a02ac25481b3096a013476690f50a0e02fc0298991039e07440a38f4f13a207cc7f5856e801b005400384a50c8206cc25a800d1ff500560038dd3002a011c0248051033e12c425d80b880a3012402381cf002a))) (q (ReplayFast.packedGroup 6 0x42c449e892902da055c266847c82db29cc266847d074903a60b4802f03c602c42ea80110b52104c8ea82dd07a500b62e885d301d200b4209835f0e121b42016c0e902d200bc0f180bd00220ee42e880e90ba600b2074c58b005e16c40b481e3017a2a1421c85d30146063c137402f8baa05a42c58a1b02b205b42d7802f1d56174c2e885cf00221b048b5809703b6096c0d481e1113e13ec884875503be03a487a8c0719662ed46668f151955076e9b28bdb14ca1152017c5af0b9e174401786eb04ce07ca017c5cf02b2174c2c5816914361744266802f012e25944bc8a5d12dd00be2e985d10b9e15cc2d785d502d2162c50d81a902b2004401781df03b600bc3b9870d090a0e7a0efc1df047e096c45b81ea847f0854023830083e702f40b1936483d72fec64992e51755076e5f486d082d704442b986eb02c505a60ed81690132162c3b181c302d61bac76180bd05024654067416b8ba6173c0b4861d0ba20be20b4c58b0b62174c2e785d5002202642e8825b02d6071c0df818f03d611a41238ad316f20b94176889f163644241e586e50c5213343888169124628520f5c5cf0baa162c37580bd13f62de4067418f8ba6173c0c3cf2b11a505ae2ea8abf0b9e174c2c585b108720fac22981f3113e00842158033006a02643b181c70c5207ac13b4169962a12d423e40cfa1860bb204bc03718d23952008c5d1002100b675586d08023004415187630b161ddc1ae82fd002200b416880971c8e08fc8a18bdb0ba6097c21882a505261b448ab8399116e16f48f180cf0145025e01685d500220bf41ae87770b161d8c72382d1017e20942d8402d802209ac0088097051600b204bc0970dd60d743b182731cee021439785cf1ab1025e2c5835d0ec648e43bb8011047e175417e85d30b9e11a42d881691952409c06a8575012e33da0b4c35d0b9e0a2c2e982e30eee063c1ce83d902d500b61518596802317542e8802d0dd600442c585b106ba0bf421c8e470c8e173c2e9866705f500b6016835d1c8e1a4400885d30eee461c0b482e70672090c0c383d9216d091e8b985b084870d7472386910eee162c3b18e410d0e1ca41548596830f173c0b5c3fd185a2fec85d8c0682d3461c016835d1c8e1a44323858b05fa174c00885cf02d209cc0c3868702d61ddc85b41878022162c0c382ec82d70f641f683fd05f6193c33341698eee063c1b083cb073900b61ae801105fa174c36886e5067a0b9c3bb858b0ec6391c1238663225e16c2008c0110dd6173c2e986e505f10046008801f00420bf402a89110cc60bb40b5869105523022008c2fd06ba1ddc2c587631c8e05a40088243110900460b4802d00220d7472382fd0cc6162c3b1902a802300b40b5877706ba0e7472381690b161d8c330824709120bac17380ef01ba03b400882ef22dd00b60b5877706ba0e747238c0902d2173c17e85d30b161d8c8dd82030f12101c3d183030062091c1758ccf06123a0401643038d6a198a0b4c35d1c8e05ac3bb8763006610c43c4830318120e74203802d0eee0d741ce83f30b9e174c8dd87a30406227c0b44303817e17140f0829705d905ae2d785cf060605ac2de830b00e60c12185d36517b6232c29287351ffd0c16181816b0b7a17042e78191031e461c17e85d306ba1ddc2c58763142e475451c86d10e621c9419e8539199e325c0b443038b9e0644181805521ca0bb2181c18f00590bf62e782fd0ba62cdc1d38f2a85fb1ba42e9858b04da0bf423185cf0d822cdc2d880551d2a1e8a17ec35d1c8e196c374826d230e2bdc2e7818f240a174c59b86c107da1e8a170c2e102e10bee0c28d31217632f217cc4cd0c6634f46a28cb31a822b2c6394097813a025c1d388f085df102c59742e3874e277a170c2e1017e16bc0ba42e18066177c470876112350b7e75e836a85b7009c00b42c79b3e1e2215bca71153d0ad633d83d08567119423580590bf10a860348d2c852b32b43c8427f817e2e5a13cc58d2422310c304400f8246076c0074277814609be97b8cbd1a2a35345418d5484bb0e242d4425b817e0f1212acfdf04a31b140c2415782ae2722127c60f0f29055e4e686c5139a273c0ab879b07821ae436589c707621da41444157939e27340ab87691c35055e4e78185135e055c1d89253133a1bcc3c8921d07b228f2125c6cb0761055e36589cc81eb03d48f540ab95de02aa015c02b02ad08f63608eb28467197c150423183ee11ea045c10f011508ae8c9928a83eb0ea442441ed84ba092a0f5c7730775079e131903c83bf16d491641c1a28e387a092c045024906f616581d8837307048f08625038e011c1cd419f833e06b60c286c5035906ce577926d22b906b61ae86af1926322c0d0ca450145039601e80e51d15067e0c286c51755061663e86cb030a2fd40cf8ba3075631f20cfcc7d0ba606145fa80d71672315c63e85e1255627120c2c19f18de061463e8c7f174602fc0d08a49267618348f08b4e83432ce40e792b10ba621a20c2c3b1030a0d741e782b118f23a8c0d08c7c830b0f6463f83b1125a061463b41a19d4231da0cfc5d918f906261d391ca830b1ae463e418196fa02860c08a2b014206145ba864b16fe1bcc33493010dd61d045a441818d962dea050c18103122dec5158b77030a2dd40508a9883131ae45be41858d8a2df20c0c6cb16f9) (q (ReplayFast.packedGroup 6 0x24490389ba846f09340edc0bf06de03ca0b5c6b506b104663608a0913b61ad405186cd1cae055a048c0bf01e6283c0ed8a09046e0fe4048862303b6282411b80bf01e60fe44c1811913b645fc0b689e68233046450882430f3a05ac4fa8267251221cc4f34267817e097e2e78ebc848705ac4ff88c10c5d08fe1b78f3103b1076e08c81da846f04645088a0f0d82262c05f80f31452282208cc119047e23744c54119846e046211fca0f0dd608dc504911f142908de05f80f3046e08fc507824306d61cfc1a68743142a091e326922f12ad090e131813504563af211fca0f02d602bc10242379316283c357924901450816975809483b71b04508416b82d628520d5cee50e8a22a20b5c16b142206ac50488dd1316283c0ed81eb8dd6447a0efd06f232e1e3a0edc1ab02310706466906e835705ac5088a0f24a626ac0bfc35d148a02520b5c6c10012046605f80f307f2024204ac6af0145024e8f48ade8123276c5048a0f012245dc4f340919412283c4ed83670c9605b465a866b088217444e6408f96a628dc0528a9e811b09b40a54027a38e009a039d1370309009e08c802710f201cc43a81eb23b21b2c444407380e6024404a808d124208fc2e981ea811b023403981eb048e07ac0398095012622ac36f8267012a024c8fd86df04862342046c073004e024404a91c7112247dc4404073a38e01cc013889080e707ac0138073011a023c0ef825f1255023e8e891c710f9023603981eb011a11bc4ae408d811a07ac047846f012a024c8e28b371281023e3cb8799125d02360f58027011a1e5c8f7408d8b2607ac3b7875f012a024c8e686df0dba24ec32386b70eba0d5c44a91d50d5623940c290c911f901ce0f592f900e6009c8f74073804e077c8e38886804f009c4b181db004f046412f802680df050c0034027802e01bc039826f25f209ac0468c11004d023697c826b046e0244047809301b203b40df8ec503c643c410284dd11ee223c21385e903e5009e039806f04de4be413582370122023c04980271d8a078c81f924502fe02344a6819b27290236048808f153a3b1c78e81ab113d009e137875f167a01cc0478093004e0f2c3bf8ece804f009c0e1807300de09bc97c826b04c608dc04680db01de325c0e088d725ce326c461845903e502360e1807300de09bc11b808d26ca42cc492805d119617845bc408d811a070c47692f904d61d7c59e84f102d64b9c1e68fad0ef2228a135c263046e023404a808f01261424768858f057606fc1e592711ec63b8477590071dd21e34135426f8bc201bc139889f00e6023c04a858f01263b441e58ee1037e01bc237808f012a024c7688e750c523bac774878d04de25c2139c4d901da14bc13c406f80e60234048808f0126071c905858f1d8a0af415d806f113609dc44f85d3011a071c2c780910126023c76282bd057601bc05f808d2416071c2c780910126023c76282bd0576226c13b8895111e3cfc1394277912e0574269902680df482c11b8263099e134444b806f0ba609cc0fc8fe921f2416c2ee8e6c84e7071c90587b50c0a49643ad82ed1c860f42135c0950126252c8e2896880e711bc039423fa3862432039c0bd00e608fc135826f84de24e2135c073047e02f404a809304e602548e888df1c96239a11fc091012a24bc4b891f7122901ce11f80bd04ee09ac45f88eb12e217741d8854300e60f641ee9329117101ce14080b1016e024404a80931ebe3d447ac830f00e614bc10190f884d702f413542818af22042135c26f012a024c8e8826a84e747ec495423f838e08fa137d1d111e508fe11f8797012a024c13980bd012a023c1378281239225c2140c95123a2245213cce3909b509de04a809304e724ac49791fb127109be04a8093129d09ae8fd88e6847f1d7c11f878884bf02fc12f4119823217640f5425f912a3eca0f5c96303b747344a386c103d625b208cc25f03b6046448e8091012a47dc4bb42678d5624ea12fc1db126a091e48785d323ea001a0edc11903b5090e358893a847f02fc44a41db92c602fc0ed888d0122025400b81c7008e08540f5896d1932496c3a78dbb03fe14bc87c41eb92ee077e04a809323f5076e0ed80bf1161076e048808f03be22648eb890903ae076c93941df9fa624244bb809501263aac4b691fb12c5076e21c8095011e024c64389471faa11744774119817e225477740c5832a031408c86c10ece0fc43f2879f0d961b3435a81a90bda21cc2c8858b044640d45b6810303be076c0188035167e064c44e921108fa22dc26a8edb189d076e3b383f10f3e16445b686cd0d9606a435a86c1068e1f940ed41df8f3e21cc3f283471c8a076e64c8a1910a104663b383f107de043c1118e4f0c3a157c11c40c58ece0fc41f786cb018a3c642b540c5832a087c10c86c10c560d1c3cf83f90e2e1b3408c86e30dca1c8c06285cf21b605d475e84651e0a3c4478980011e1a2f7c28b84e710390466869873902ea3af408c41a98ec617b200dc01b1e51063e37b829482db00b40b4c5cf01d31754112402fa47a0602016c5d10022162c2ea8169005e173c2d881e3017a00b43b980e9162a24c42e6818f084a091a074c169005e078c05e801101d20ee40748169005e081c2e8802d0ee6078c05880bd0baa162c2d884b50b9e174c00882471a0e09e470b81932376) (ReplayFast.packedGroup 6 0x322c16983ce835b04841d88c93035a1bcc64541ad991601cc5fd81ad030a0d0c5d5835d243a0be6158843c835b0d0c332819e80e7035c5a082f9149a0d1c563835b18be01cc3328147256206b45d5435b82420ec41a38ac701ae2d0417c8a4d06b606140d68bab25624ad490a8135012209340aa85e7189e133463984eb25ea4a042e4435b81ae2d041a392e9158d0d1e1a38c8a86b34ac409e8354868f324c17c8a4d01ae2d0409083b10de60d041a343558baa02421a0d223002207d41588ebd1cf10be609083b104320be40c28c931916005c0288219002e322c6498c7302420ec4627845b068231aa17ccc8b0432005c1318219002e0be41a0c34123c10be610c8c73189e04841d88c6b08b6324a0f3c6af14f21c54051412186b21f9417c86c1030a02fc5a08121158e094c2e78c5f06de176c537412185f21b040c2835518d649fc62f858102420cf40f38b33189d04861aa8c6b05f249fc62f8581017e048217cc35917f60d5463588d518e6324c3078c8b09de0ff431881b707c22bf48fb840109860be21acc0ad06b62eac649876b06aa31ac1a783590b12317a1adc6c1222e06121acc35b0f3e1c241ac435b9756324c5fd83dd0ed60d54635913d06b21b046498bab0ed606141aa8c6b24fe317c2c08e5b19150d665d586c1030a2b1c05f8fd916810d56056835506b217ec00b43598d8229341aa8ac7030a44dc8858c5e86ab02b41b38c8b0d8206141aa8c9317f60d640e3925b0c1a4cec5d5835d164d0d6664586c106aa06140048c4f149a45fc0b68c5e86ab06140048c4f1d5645dc62f43418c1a187c312862719260d041d8835906aa29321acc1c7008e085487c435581ae2d049a180a323160d1e5d58343a56a242c04885d518bd0d0606b8b4111b200243608eab189e06e40c28c5f22fe2932139c1ef04e503de07b82cb06490cde4858be6866b0874048411382260602159ca4f056509a6897826884ef08bc13b4331a08e1bdc04a41bd837a0dba194c00915da1152113d00d23ba3a4c11384fb07ea0f42062c3c101890a3660a828d0d72303a190cf8f14090a3660b8c15051a3092181c7690dee192490f8e8b0d150a361468c130dee0c0c2ec8c1486070a341818c1286170a346098b9d06162fc41908c0f182a1d7c1948c0d06621e6460b86f725962ffc7f78aad017e3f64591433186162fc41468c13000e0c8460789bd182d0ca63628c1486431ae460a43198eb62532185c6cf18290a363658c1484cb21ec132828c860b1b9c57c4303a58e001a14ac2950a810c060ee8e2685431d2c3b0909e804f009c15042fd804e314a012c02700490bee013907885f3009c78742ef804e1eaa176c02717e50b8e01387a485a3009c9b04003804e000a162c02726190b060138e50852b009c3d44281804e1f6a13cc0270fb109de013906c84e7009c3d7426f804e419a135c02720d1099e2b98465099a1c1c7dd42439e0e1c2a05bc1c7042a098c65086e914f2220c13682bd016e0e8433e4237877e02420fdc6c513d9076e3628d1283af1ae45b541c18802308a0d5c03924dd0676694819d0d9e31b20cecd290bc234a44fb85d30d8a345c05f8b731dea3362098c6950da104a63fb83750b09047609481fb026217046f241198bb60242082d2b117d5037636080b319da32f468a92d50309024600680af142202445d78a0f14ba2852057c119012302bc04889bb2262283c05f80f314220e9406e8a0914521c6c980906f131614ec13740dd9422003406e8263002d0376507800d13fe02bc05f80f3023a04d42e8815706de3e541268b810145031e21c8b28815f02fc057898313ce06ac07940af801a005c04889bb018e130406e8263015e2cdc20688c681bb037405e80c7098246b421c819c81bb031c26091f3015d031e06382b1141e041450886c101b9041606382b1141e471475180951411031e04889bb018e279c0068105049a39240e08a090672203417289db175e027c84e41c1812226ec53c80c6820b031c082809114f226ea082c0911376031c5048339141e279c05f80f3116a276c1b792e71d7903768e28a08818f003400b80bf1d7a00340ed8cb50d8e17b2006c0bf046e090c13381c1015e075c4c5800d0b9e3af40ba8b67009e036c06e80c7020a136400f8f091df20b041628f0283af090c0e080af13b602444dd81d7009228246a786e514221744883815683af099c4c18091137602fc07989e703ae2824485808d1355075e0e089f513ce160413380bf1d7a090c42389da8383099c1218091137602fc0e08a110d82075c65a8eab15621b3475e817508ca1c1c6d041d7838228443608a09017e090c4ed8a0f116a279c30f899883832854507809113761e8437981d7166e070450441d79512099c121800d1316276c4c180bf01e6475c0eb89e7026a16342d885e3087226040ab4267812208644dd4243846e02444dd824311b6099c0598a0884cf024472f89ba84bf10e49ac4243846e02444dd80bf01e6099c121814b256226aa121c0911376397c13380bf01e632d41b74237812226ec10c80bf012226ec3d0825f04d63fc411b8135141e090c504824d1f363af2137c4c108724462135c2431412283c12689db116a173c4f3425f849a02fc079836f017e090c50480b304bd090e05f80f30486093404889bb242a28844d542438ec2))))) (q (q (q (ReplayFast.packedGroup 6 0x1ef43dc806500ee06546ef80a91b3a065c6d4811d03a2040c12e8de105fe00942de8dea83a301dc6da8d9d1b1a074456784b31bc5047603b874b0a9a04742de8de10a260b046f540a9832a01dc3b087630eca223c0ba81cf0442363401c8acf0152378c26f927a844306543b18765040101ee03b87610ec61d940e28de300f6468c70c807f010637046c6803b032a36746ef8129111e05d405e927a80f701dc0e28de30ec21d8c24584911bca10947908e6d1b3a01ec2e081971b51083601e810f00ee35fc6ed8de91b9641fc1538f9c807b043c01e8190840307840ba4191853237da01ec299052601dc0bc81910ec21d7c368848b1bbe370c01e84111bf506b63af87611aa21d8c3c387651962229c6f8850d069106460bc810f0d36064201ec03d0ebe1d9438c8b9705ee1d8465b819f84a635420c8c6bb053205ea0c2d0a71b9505ee0908066821f1d7c3b184b90c82043c0d185ec82f30a646ba410f821e4044320857b0a4e16aa0abc69319f104c60408d79009635b2088c2f3050a30aa07ec7610ebe128c09840cb9be213fc6c74081807e00f46e24077852e0aac040833302f61aec033807701c603b424380cb0552055a03bc0810e9e01dc577834480ef05ec35d8067055604440408077032a0efc2ed906501fa37da03bc17b0d7602041068076821b1e0c3af87630f0e1d940ba8184810305ec35a874f01020d2c08640fd853e19fc6ba80051b8603f424890971be61ee434a9081264e37ea086c17b0d76019c155829705520204086867f1bee35d400280fd092205e46f98def0d2a17046fd8dab0a2e0a1a0bcc37d248d0206040810d03ee0cb41fb4081855205ec08681911bde0b0c3a787830f0e0f4404082d505ae363c0d6820102f20aac14b8d751b8619fc3b0875f0ec6001417f822f05061aec40082670f8e137c4294179833e05e2100c7610ebe10bc61941ad8ebe1d8c60a83dd1a01067e35d817a82f31d843c1875f0ec61e1c3b28067088637c42328e21033e05e416385db1d79067e3a78aef065a04343a487870e9a0edc0df827104262afc2e541918ebe1d843c1878717d62f745f6808105a62f9a086c10d032205ec3a7819e821b1d243a7810d06120c1c85b410d821a044635a817a821b05ec3a787630eca043414586bb0292019c0888221049203c424382a90556055a088c7610ec61e1c08880cb01c605942bb40cb8e961d240658856833f0aa44c3417b8ebe1d840bd82ab05520a7c3688dc31aea00f40c7c4b90966129c6f98df713ca37c20bdc2ab02f5061675e82c682f70aa43b087630f0e35d439a86cd1bee019c24984911be237cc23282b91e421422056c0ad00cd055e6ba81219bee02b62488df280cf092c03340938c1e024a033c067024202b41a38c59136217840ab412180ce02fc05686b9167502b609080ad02f61da433f80670d9632e44378f8e815b19fc14483b110de02b41588151031e05ec5d393a117ed02b6090867f10de0ec405680670d8a061490f91b90e39063e144835d0cfe21bc0bd87690f220f6433f886f00ce1dc41bf817b0ed20ebc0cf827b072905ee0c780670ebe02b40bd418f8242063c5d680bf16860d3c5fe8c8d015a019c0d6879707623a8c1b482b1049a46cc20041ad80ce02b4797418f86fe067c6468121015a019c36586f1076104861a18185035a04847ef8ac8824306141008893031e019c97286cb0762048437b871d125a0c74191830307c241c413c4201830a3f7c0d6c18f017e2d0c54a80670d96452c1d8418f80ce06b43cd80d704022d0c3b483c10d96063c1d8424b8ba6019a100c0670bc206b403380d702ae031412883b10402224c56486f70ed21e4438d878f03e20dc438e82ff05d9080612a8066835b2aac1a18185017e3f7c59041218c921bdc3b486890a3e4d0a056c067049602fc0d68201024202b459086eb11ba2a52100c0ad16620c843748a2b04020612190c71714ea019a0d6cb43015b0d6c0d680ad035a04841908aab14522fda190c067049606b446e8ac30642494c5504321835a237456186f300ce1dc41d786b915821da419041ad80ce11bc37583b106be06b46268c710d7221fc5c541ad86c21bac62880670ba617840d6815686c3192c1af806708de0ec437586f306c2312483786b9189622b472e860f1fa10d86033846f0762080637981738c9605ca0d6cc610c264d2a090c067024206b423786e90dd606144648c4d0762019c97b820118b62acc2f28c70835b048406b81ad14550d7e2ec8066835b0d0c0c281ad02422e9c7ec8ac286b70d0c0c243478d72019a102c13d06dd0486102812085131b2c03342058512019c06b8343030a2d0c5148ac90dd608121a1c6c500cd0a260338251035a0a2406b80670d722e9459d876b1452255c62e8ac085131e14033876907820a22121c76912ad08166288ab30bb231d20d6c3ab00cd04861258066815b32345148ac880e7090c0c04067815a04841d8834300ce01cc6498185191617249784067835a29340398c93030a04841d88067191501ce09083b10686322c102834700e6048459b87a3035a17ec526434782420ec4039834717f508162e48204868704841d881ad149a01cc5fd834304c60d1a1a1c12100e62fec1d88343068f237456343439926061409083b1035a29340398bfb07fa26241ec8bab06ba) (ReplayFast.packedGroup 6 0xbea013c0030b56128401280770ec21e0c3b187871b56377c6f88f21084a11945278d8f1cda137c6e182c7059615c2012c025000616ac6ba84a110c10096001875f0ec600943209144804b069c6ba4003804a35d401280031ad617046bd8d7f0002009c6bc848d001d009e01280031ad6069c6bf8d810a2a00e400087170ec21d7c3b184b30bda1194710862b09be42bc2aa884d1aee21046b781f1004d0096001800100ee1e0c3c387390e2e1d843af876300ca41fc03d8081014e003c2458491092601fc2328e2101a6137c0908e0f1bca17b485785150c5637f40128554814f1704706800f1c26147c6fb80771bd241fc3b087630916123c7028e21109a42bc83d8ddb1bfe0dfc16088031d160442040c07700021e0c3c38739000601ec2ef85c1034e05ea03fc5c1008901ee3a4874d1b6205bc2d5806701a6124c6d6402590820bd401240459c0638142488d7880071d8c3c3807700021b3435a817d0b56486c3c1873901a614143b0875f0e0e000a01ec2f302f235ba001c07700021b343c187870e7205f42d5863f004200cc0698e051af2378c703851503de00f40018dd5053237c201ec7630eca06540cb81771b4100e603b907f01fe35ca007c6cd00cd000600781b5001e0114000807b007a043c3af87630eca02046ed807f1b4a05d401c81cf03c2372c3fa8d9680ff01ec087803d0102376c179800f00ee011483f80010ebe1d8c3b2803b00fe1ee43e082a30fda206c6e5820d01ca0dfc3b6825b1d7a0fe420281cf01ee37fc6cb838103ba36f408b81e905c606ec32985870e8d020e35d8066807301dc83f87610ec61d940ba8129039e078416180391b2d020600080670d7601ec0548719001e01dc087804520fe01940008067007a1d7c151808100fe1ee484084111bba373c17980e506fe096c2028e01004a4d1470a85bd1b65003e0548077021e011483f800100ce01ec01e87610ec61d9415786bb010637dc002871905e637ec066811d0f721eec3f087c7001e37e408681cf022a49640f08c811b1e0b0c05341158f061e1c16385bd0229003e28a800e822b00143a4874f1b560e6408a8197030637bc0fb9128823b043c000804500ce37dc0e284b31be1033603380770f061e1c1fc8417072237e428a800f0f72205470c807f064a363c01d82c320c60b1a007c0650f061d8c3c3906b1b6e003c163803b031d020e03b907f00ca1d843c187650e9a065404187b90f82206c08e83f9082e08441058df7000a1c641798dfb064a0e4406682c31bf2180c6408515039a41ac6db411d8f82206c03b907f023a1d7c3b2800505e60c9459687610ebe4ba4619411d849a1d7c05187610e921d3c3af876507fa487c1ec8b87072a48545ee41118546372a054c077021e011483f800100ce01ec01e80a90222020403f8cb70f820bd440d83fd06550206259808082231d843af8765058604746a8838b022104763af8765172e1d840cf8dbe81530a8c05440398072493470c41118ebe1d945cb87611aa204740928fd90221049601d938c823b1d843af921f1aa102a63af8765172e01dc087804520fe000403d803d0ec20abc00282f30152065404187c110360c9c1618d51035a08b47ec92cc81531e0c3c380a91d3e0b1a054c7610ec61d9402d817702ea32040f082c30356363a022c045030a07446b44045808a043c6bf80a91af204740c28d690ec61d940ba81cf1af604940f08d66808b00040878d7f015235e408e81851ad21d8c3b28175008a16e46c04045839e14540f08d6709ce01143464185823a061474f42019426050c67f41d1836235d20c2c0010bbe019a08ec00100ce01ec0878d7f0d761c642088d82819b01dc3c19101082d02a600084b300cd000603d803d021e1d843af848b000235fc6b780a91af204746b686d1045e19fc7cc910f1012359c41a8f211e9a35ec6be8513019904760008f70815300047b8810f000235fc2468d7b0ec21d7c24586d10d2a360c28b867f00f603fc01e8d6f00ee1d8c1578d6d0b820b446b581ef1b0218e48114001891601ec01e810f00ee1d843af87630eca41fc0008ddb015238142478e0d0da219fc6fb82a30b82372c6d88f9d221e42046cb87b9212e06540cb82011b4902a60878001091602a41518df681531d843af810f0da219fc0548e0d007a376c03d8dcb1f3a443c4048d97106a3d348a68e1081531d843b18465021e00f46ed807b0f0e10947908a4f2246365c6e5867f221d0006245807b007a1d843b18493092200046ea8dd708ca3c8476080d309be362c6df8ddd05ee1c6479840018922124c00082a31be21d8c7608df2800301ec1798493091600f408780770ec21d7c3b182af0da200040c28dc5084a3c8406985b90b8239b46c48dcf1b9a369c6cd851703de095a000c67f05e61244249807720fe122c7ce88011006420483887c70f72425c00093910d2a170470485b91b5a145c1628e06800306543b087630eca1194710882109be12540008da31b26065c7a68daf1c1616f485785111c1e0b046fe4001832a1d8c3b2876110423c8400085c1032e361a03dc03d021e01dc3b0875f0ec637a46b98dd120fe01ec3dc90810152122c24984911bc6379476080d30da237047db8cee815301dc0878de91ae600f46e8907f00ce02a403b81b51bbd02a6054875f012102a603d87bb0f8e)) (q (ReplayFast.packedGroup 6 0x112c05f80f4808b00040228d150dce067469086f3001a098c57980172006411c6114045833a0034028804480af191c333405180a2348201cc001001a25148f88d14801b00342ed8038801f110c007400d80ae00e400681fb00ae00e400685e500ae277401c800d12f602fc07988ff0d9e01ae221806680cb2f1c35e8bcc802b0ff400a81d280af01ac02b80bf16e2065403280bf0a6a015c73f8cd680d7173c01c406594da015e2ec803980721b2c02b40398072308c68580570d8202fc5b88a6d0072015c38b8d1503820ff417a806519ae051c8bf823e80cb02fc53680391a2a34841fe81c105ea0c6c5b8805700d62bcc03281bc80d702fc536803907fa0f645b8864b12320b0c03a82b10db247140ce8fab07c21e342778631036e074c0ea81451d7d019609e85d5015d015e032807700d6015c01c80bf00f60164592407b80720d3c02c8ee50ba60c2a03bc06b00ca015c01c80bf162e2e7c5e68bcb11ba0ff42008aa307b20c6c03a82b11d461ae45e44075879e0f4c1a681b701a20da2035c0570072308c0ce92e5179d019602b8a3b0072290402cd2e50339015e02b806514da1dc402c835d1789019602b8a6d00ca06741ec8a6b0de61e443b486b914d1015e032819d0072015c03b807518462abc03583d9183e00e437987910e7e3b94008828c80eb0d7403d8d0b0ee201d203dc07700ca067401c835d07fa0f641f083df07a20f3c0db82b100d6246469086f30db2074c0e0873b0caa195c0a2813906461bec177406b86ba0f447b7877100d501de01c80bf164a2dc43b8835d00eb0ff41ec83d11ede01ae1d7839680af00e405f805711ba2c9202bc03900d64ba446e805680d723746114065817e2dbc0328af1159a4ba468940659a4a0194367806680cb00e46108d25075e019489c878a80cb34941d7848b058600e46848771033a0d7468d8d1f08221bf4112900d23ba059c1138195031641647e680871dbe150c1bb8e8c80b30ebc53640578d8a306a01ec0011fdd00e601c819d00ae00f469080bf16e21f9469286f30681015e0ce8af3017e2dc401e80571a2a05fc690405784a6487c8c580a2807b00e401e8bcf14da02fc1ac8b70808b02fc5b892e915e500f601c80bf007a2dc201fc6c700ce1c3c04a403d94da2f3c4858cd6807317642f086cf00ce02fc2e980390142299c00388ff0886340a01cc5d30d9e019c05f8039007a3a740628b6e807b02fc3678067007a031474e81da807b02fc36780671d3a031477a8cd4807306742e986cf00ce1ae411c89ef137a27ca013c4470cb6197423181b28007014405940018006000403b87830f0e009c01c8739097a0a9415681a5053637ec00285c1007a1a146f94039804e00043b0875f00721b44156829b054a19fc0d2803c804f011401f860d0006000403b87830f0e12fc01387390c6a1ad400180770f061e1c39c853b0ebe01f2013c00300021d243af8026808b16e401fc03f000212f4033853b00ea16ac2388496807f000c00080770ec21e0c3af87870e7212fc36882ad05360a9433f800300ee370c6fd8dab1bf237dc6ef800505ee148c0f780ff04ed00f60008077009a370c6ef8005221e363a013c29b0541000e00182ad00010096085852b2589000e01c8067004e37dc01280010ec21d7c3688695000637ca01cc4bf0001009e00084bd0a560004085802500ee377c3b0875f0aee0a9407e86d11b8637cc14d867f000a443c7ce8d8f019620247fc841b106a45246fa40258e4e000425f80251be62f54010923a804b000425f80671bee000e24684b51be1000600186cd0001000e0128d75004a009c6bd8067000635e424688611afd000e0128003007216f46b540398ec21d8c2328025004e35ec03580771ae600043c18787007e011427f80591e9a1ce46bf846b00723dc401e8d6d1afa144403b8d730006000438b805700ca35c4186882710360bf46bb4065806a0c4202bc00300021c5c03b878705860cec173826f03ca388a022c0250ec21d8c23284df00ee35cc00087171ace01146c182f71e623dc46b640459ace1d843b1846509be01dc6b980010e2e1e1c3938509084e293c1598d6d1e620bcc1788d6f048235c201fc6b50001009e2dc8002804b000c2dc80670ec21d7c3b180250d1e019c3b0876308ca000c0458044804b019c01280270926123c70688611be5009e03387630006000403b875f008a378c701863501f61c9c2f68e090b7a065417b85211b5a2edc6dc80771bc600043938e0905ee065426f80030e2e009c0988dc5218e3cc41fc83011b21009e03b8de300021c9c70482f7032a03ec00187170ec61d940138d9100ae00fc16180bd064e3a6440c8da10f7a12da01fc05712f9009e3c3809f0b66142a012c4df000601dc3b0875f0ec61d940128de5004e18d427f85ed1b2606541bb82c3059629646e34027804e1d8c70690230159009e31c8002804b000c31c876300ce1244001875f0bda16f40128db100ce124403b80010f061e1c39c87610ec60594001807720fe06543a781911bb605243408dff1c62086c7cb4025800614a4000874f001207fc3144003804e00944308002804f12e400140258006009425c875f034619040d44025800616ac2508025004e00fc0008df900ee1d7c3b18dab1bbe07bc3938dfb05ee148c03281952455019603b8ddf01f6) (q (ReplayFast.packedGroup 6 0x5e61ab83b48113175467c816f016e007c09b86eb022a052c044416f82f217540b7417982022a2c05f8a2b049a0814048416f8202093463d8167949633e20b2c14b17cd040609b8965037102de09b8965016e05945458137017e0ce4046888304da29e43578a2b17ce04047f292b5046e0aba0b2c13702ce28ac0b781651e7905be131813504562c4a0b3c55908ae035a0b2c08d026d052684e801f0d8e03e209cc92d012904de05f81371a7a04e45458a2117ce28ac10880912556173c67c4141816647c400f4139826e34f45108be714564ad419a4137944231ec3158017151604dc19b8cf8826f2f9c1a7862b002e2a2c959835480cb2e6c0328b9680e31b9c228807082671ed400641318b1a0032094c35d007d0496303800c82430fe40b640879942021a088c44f0221018e5ad806280a706fc0e180bd0dd64b9c0678052823b180c006411783ee390c24141158b42019a07cc43f00cd03765f58be708b62ed205cc4430105007e00f80bf0171007e00f8c3301ba024405f8b8701f204cc54040f9803e04a48f340dd8bb6003400f8c331aaa34c42ea90c5023a33b2018c5f521be1e3a00fc115024a00340188ced0b02007c4548a80806300c4580801f15023f5c2264031824a007c5408d550062431499d8bdd002233b40a3801480630494006801f022e2a0200fcd5507f20484018802d01ba33b400f80bd007a19141098e87012210e49a540319aaa04840188d511602498c6aa8121006235445808d4d24a62f741ae87770de60494006894307b20f841ef8a0507a20f3c1d681b70562024418f871f1cf238b416782cd0db203e42888141026e108c11a82ee817304c40928c3315022e1c05c8091026704f495890e317b902e60988a81170e0494619813319da051c0fa80b88267065476a41259aaa0ff41ee8bdd06ba0f6405f8b87024a33b44d88f4b141104961fe83dd17ba02fc5c3813107f22a040088b01024a35440048cbd014a3cdc76a41319aaa17ec090412d8dc61e7c0224129843230ca090cd31024218ba06ec1310bf600340168ced0dd602f461981bf036e252405f8b8713120ff45ee83d92386488426082bb04e100c605680c50bf6175c2e780dc803f0dcc65e812d02523544372835d0b9e0f548ae80bf0482007c018814924e904a66aa8c330b2a17ec006835d07a20f64094412d8bf6003403e8d55186604c409683d907ba0f441ae8bdc826332f42fd8d4d0262173c6764131836e413c006412d80fe354465e81298c023532092c8dd18650486315860d23c2431208ec5811a9a414c2fa81b721ae2f743b589ad0f1e0f6436988f7203e2e1a08bc5cf1e8e33b208ac0bf170d044622f8132821f45941ae82651439043677d828c821704340fa810b24623402086c0bf1735042e1088a90806b019c01a843f19961af465f40fd9f7a3ee42f88f528003000413440fb8002476a07bc00112b50396000892681a7000445140d1800225d2066c0010ea5032e0008406818b000429f40af80022cf2056c0010d3902a60009102814f000464c40a180022eca045c0011605021e0008ada81030004462407f8002480203ec001200501ee000919480eb00048ab406d800244ba02cc001201101160008788807f00043ae403986de4ac404d403593aa019a019c02d000d003601986c5006600e401f8059000201140338039007e306c0198035001a15142a48c0118321e644a24035807200fc0368035184101b601c803f006601b435c8c1c807300e403a84df0066011403385d300fa150c01a857300f61994220812c80f700cc2e98075008a019c03d843f0d8a334203dc0350066174c03a84df008a0f0403d407d807200cc2e9807d00ea011406b806703022a5c003407d8066178403e80330ba6277203ec03900ea137c019804500ce167421f807d078208e403dc6c508ca01ea03ec5e1006501ee01c807509be011403385731f76150c2a28d0880eb00cc2ec807480ef22dc0334075806a000403b800d00661e6c59e8c95194601142b986a10bc20f0402280d7168e274c0a1803300ce3c4442a8fbb088601d203bc5d3006501d63628ca480db267c0ce40598d963082028c45308c6258201fc0bf00a2016401f8b6880b302fc0288033033a1b2c5b780590dee075a02cc0510066075c0ce876904f6014402c8b1700661b2c5b783af033a24b4019877107b225aa032c6f31455014601985e100da4ba40ce92e500a201b401988dd00c901b6036803900ea0034016803f033a4b9403d8077000e050c9a5836f088a09344aa8ca280f701445e3407780ea0034016819d006600d403b83bd19a901de4d8806c80eb00e457580330bba019c74e86cb15e101b64f8819d00660ff41ec83dd1346484c75089ee80a300fc0ce835d1a2201445228d0e80a31ae401940458d9e00ca01fc6c5006500e62ec8032806b1b2c019c039006632ac01a8d15001a0114222803e808b00d468a93011a4100fe0168cd6807302fc5b88033195600d468a8af304a60da43a1866b0882111403385d119ad00d63608d25033a00cc01f8caa806700340228d250d82345401c891f1a42014405986c100663eb401a805f00ba01b201ac0011f5a02f4371920108d631a403a8ec90652249c0674033816600d4019802121661cdc5ae88ca80eb3eb4099846a80a302cc2b2936510da) (ReplayFast.packedGroup 6 0x32405e814f03e20ca422a80f506ca00847f490b283e300f43cf8023017a053c13186eb16ae2f6c28480ed037e15940f188971041049e6a28c2d25ca2f5a064c03d0f2e3b2406440a5807a02f437581a503c6084c31e8059001a049c9b2404f83d217640c4821903f6026c0278a21014a0762027c189013608643f3804e8137176410c81f5017e076c2ec818903fe07c404d41ff8312288204dc1e90135013e10c81890bb202fc047804e814b4ac455380a5176907ee2ec80bf146e06240f48a2103f506263d081ff07da06220ffc5d9017e002405381e903fb4ac41b58beb17da1d0c1a6873f048e022204dc36f1cbe026a0fdd2b1147d07d610c821f222507c60f492b083df4ac45f640498092202a0f4c5d903d107ae5cd8147152107a605f85cf0432087475e419d833a33220f3cedd1f4e0b2c7b5413d827a3f6451f41e19f9617c47ab417d953e29c40be41df96a64ba456b41298eee04a20edc5db0b9e28dc5b18ebd0b464a240e9857f03a1013e2e7804e80cb019440340198012076c0478a37173607541fe81b707b20f7400c41db83be076c5cb41df815a06040ed827f173642d422a80990239076e00488dd153d075e04c800c83a306dc00640678932019a0e6c48d00cd072e24780668393124403341c78926019a0e2c54900cd07062f784d8801b181400641bd8c1200320ddc60b001906e6267800c836b072400641b389a600320d8c4d1001906be310800c835b189400641ab8c4e00320d4c61f0019069e0e5800c834b071c00641a38b3200320cbc59b001902662c9800c80a7026402941618a3e09ca02ec05d05c1009625e8024829f1b940a740838dce1182024c66503f900260248009172d0126024801f17361c5c0b0808900ca020c051876925ee068c0ef90908107065c04141a38dd619a20cbcb9b0e2e0194024801f011241bc26092cb260229745a984390a7644620b0c08917360124006801f0de641bc26181eb16a501263608b970d5e01245cd808901462d4c0cb81a3030205848d441a38a8e267a0cbca83001901265cd80890d82065c0248b2d04c62e5c2e79253163e176c51b8ebd0029065e3608b970112065c0f38b2c832f1b041fc87a323e106469698066831f1abc00f41378d5a028a00cd329163d002604486c11736007c325813700320ac4004800d254a2d4c05680e5a16a0602004c0a7026e1b0400f8089165a00240c7812122ee2d8a00cc0a7003e28dc3258b2d17361b9402f83d3079e06dc1a6835d163e1dac1ee933b0e8e183400c8191001a478c00480e5049a45d40ea4191973638cc2c0818124fe2d8a09bc05f026e231c00680a7165a1b9403f81811736064478a8b1e8323017c09b88c7001a029c59686e500fe04845b181811736329c994413781122e6c26090dd026d04fe09a813f074602420c7c18f14aa06440cb419f87b6007a0cbcbb506b2242c64f419186ba064400f8ccd0112484c05185931439064652a819124460ac40448197014e332490e819d8de633320cbc0890c962b5c129836f1dc619ac09a9281193d064652a8191193e3a6c0db932907b20dea0c8c58d07b605b456b418f817e2d4a007c00f25ed062e2208066830b487400f41838b6206bc0d882ae82fb2a7c9588aa682f302fc064416f814e05b20b5c54300cd057e1fd8c06822f0d9446740e5803e0dec45a808681631b0400f408787fa0a32036d3010111017e19e805f0dca42e4062805f014e01b40fb80b126bd01b68b680c5014e1b940364075a52e022202fc0c5014e1b948b6805f00db40348ee806d022d017e02f830f198601b6360824d02d6007a02fd16d00ea03140fb80a70dca03940488229113e040c08b86e505d20f1c053861b017e1b04016816f02be017c043903680bf11543bb90f500be01b4236415f993e26c45a940e5818a01d48b6815f041e1b04053889702b60d740b780e5011200b40bc817d1c5600342ef801f00ce1c1c2328fb909864c0c64f417d8a661b340bdce6900cd05e6265801882df0ca443640e583ee0314053916d19a6225c0ad835d0536244a064c6c1005a022400f816f01ca032407a416f80220024006809f1eba390409a81d9005e42d454840e58dca142c072829082cf4b945da41378d6a028a044c167026e02240b64167826e17440338b09011230f40b78d5f02ce34f42a48fe682df2c2405f81651455059e2e7813799f204dc05f8a2b162639fa09bc13717ce02242624137826e003433783d902dd04de67c813702ce358c2f78f1b20a606dc678816f81121b220b3cd631a7a022461e8f1517cd04de63d813702ce007c0448c3d026e2c2436088dd1abd059e58482530166059a0b2c6c102934ba400f4137811230f46b1813725ca2f9a09bc08919f230f405f80c51abe0ff40448c3d14560d741618d6312be0f641f083df07a206dc82991c30c2e10041918281107e04dc20e8ead236a05242644137a6960406239809081130224006813702ca02fc515816f020202420b2c0bf14562a2c0b292b5012205be0b7821d1a7905be0448d63216a00320b2c0bf14562f9c86b81b703ea02440b29095151505965f381f5012202fc5158089001a04dc080c02d254633e205bc91720a1022663d8137020205bc0448091151604f49588164811305bc0808a8b016e007c2ea8cf9011233140bc917f1455)))) (q (q (ReplayFast.packedGroup 6 0xc7c93183d9079e0ac496c801f0d5e028c751808880ff000457380bf16c601fc67e802b00fa0a3418f8097003e094c90a8bc106ba3a0c000926315cd025e04a800115ce01fc67e8d010ed21bdc04e807d208e0a3203fc00115ce02fc5b18d0100a601fc3608007003e183c04b8837134d027600380531a02183c99a40978002014c5738d01134e0d3439f881307a1014e0d280528127008c02cc07d002d014e029809d01aa037c07080e30046032403e90f880a700ac02280530c7a0032029c02b00a600043ad83d522ba0afc80e4053835e075a015c001002d000e07884cb03ee24cc0064001811200ac001821900a60f2c0d281bf036e0314000815b07ee491c6b0831325ce070404985cf058602a402c86f309860e148e18fb11f3e3e4c30c8617051a2414191854e8127000c10c8001018a02166b28c4100f74b945f540018056014c1e4800304320f2c0e181a5036e031401185cf0eee000403d8cc9209e33f2000c6eb017a235c000899480f7000c2e7805307b200ac0d281b70152180400182190056014c1e483cb07b206940e180c50046057c03d831b019a07b48958a5a80a7000c2e78053079e0ac415d8097003e000c0628219005606940428089037e06dc0118fed0c961b7490e84c1033a00a443640858112160468092ff19f9014e01581a5000608641ae80530b02340414692e517810166666819d180e3e445da4053812e0d5c004802b079a0d741a681a5036e007c044864b06d23fb412688d7199a00ce80f8bb48057000c0628097003e00ac02983d311ee0f4415882bd06ca022432580330dd602f402c81e30426143485991711631014e001863900a501ee04480a304b246940f840538006173c0018097003e014c37580bd017e01640f182130a1a142458c84c1022e0ac48e2808880a70f64001821900a6021c00180970432007c222837a80a7000c04b802b018a007c02980030432084c015809702b6096c0e080fd09661192029c35d07aa0224158864b00671b64952819c8057075c0018219004600cc1048217035e00ac8cc8319037900ce1e983d105761d6c80e81af001900ae00182190046025c01580c5003e06bc79f843b0406022484d9199139610d4078894d00660c4c3aa8d65199a1a9c12c81728057000c05f80a48007000c02986eb015e00ac3d18415010a053a029c097003e02243258003034a014c02f83d10eb606f4260908680a7000c0d281e10006069401187a3008a014c1e988f707a20aec16e875b06ca078c0de800d1e7e14bc0108897005a05da029c003034a014c01982bd05ba0f1c0f184fb03ee024c06481bd2222068c0cb807a8127022426090dd01461dd40698f3f09ae04cc03dc89f02ba409a019c089034a0f543ad87550eb20d740de800d0982426c0d68e3121ba0c4c35380a2800701ec0018053012e007c0448033014e017c99480930986059c60340938c96421a019c097003e0224325807b0066000c0298d411992130c0498beb06ba3d141ea40939992130c04b801f0c961dac5a6809280f700cc00180af00561e8c4b780ce8067000c38b80330dd602bc3d18415010a033a019c0530006025c00f80890de600cc58e8cb2806702243798097003e04ec307871707a60f541ec835d0f261dac06e4003836e000c03d8cb30066022203dc07b00060ce402981371a82025c00f92e705a6022203dc003026e1e8c01e807b1965024e3a38581005a33f2001c00300f706dc03d4003805a04dc0db8053012e007c08880890126000c67e41118c1e044209bc1b700a600ac03d8cb30c1e00b4088d053193d01ee0298089098647dc019d04f0065014e04b801f00a63334088805f0112192c09b84c3210e06dc044802d00f504de0888097003e06940c3411180a633346a28097003e35940888137013200b40de89d70bed07860238215035702640d5800c826f014c6b28d45011233342618097026e007a0b1c0bf001104de666884f005a275a088c1a5036e014c044802d0153333403dd04f1a01014e4bc802b015e1e8c06781c30dd604dc206821500f60b6c97388cb00a60f340f987730151033e05e8207005602fc05786eb03c6011c10a84150422103411d80cf07a23e340b1836502222c620a7c207034a011c10a85eb01e206e40644137826e06940a78ccd0dd602f4057802b03c61e8c05f8211081a01ec01683d12236232a0a7c137034a025c00f81871aca053c773418780be0f4c1e882b10eb602240b6d0d1037904de04480a3012e007c09b8ccd0dd600ac3788d64826f025c00f84c3026e029c02f816d014619246808581017e00244d88091146211cc5f64137803e028c32482590dad025e13186c10112078404b81fb030e07d46b28d45199a3404261884f01f24bac09b41f581121abc05182590ca22a0c1d981f483f71abc04b86c10112098c0518259234a07ea0facccd0ed207d20fdc651199a1da436c82b10b9e07d664f81f10b020f64778874683e3418466641ad87aa0f4c1019228812f1b040f08097166e18f43d141ab835606b487c41e1812a1b0433f8259011219441d98a78829f09f46b240f583c23f2204bc1a5019204cc006809d0eae10cc374809704ea43a433e40c9834a0492015c03d017a1e5c3cf805f029e008c16d80c90056171c47b90b3037e4792064c03d0f2e017c16d879f0046) (q (ReplayFast.packedGroup 6 0x4aac10980908027022400885db0122494c9558cfc801f004c011800f002201440168a3f1782015c0968bb480af289c55340518022003c1b3802300a201e451f8ba1089a2a9a028c013001e0044016c34f005a2c2c4d380b0805b4ac400740138026008c5f58011001e24dc95840238026003c1b3801100462c2c0b283fe8047004400787770ffa02a4009800f005a1b04011402d951e1134620401380a2004c016835d0e2e003c1b3808900ae4e3400f8ac506de28cc73c405780223af4919818d075a2ae49314051944200b60168051154e2c449728ab680a3003c1b3801100a2014e01781ee80a3003c016804f00a2014c0088bc1226e007a029c331174101461b3801125ca48cc958404f952228fc9728a4680730efc027402d807200b404440398072022201fcc9f028e295201cc00f002207a479a836700f200bc3798c670c1e0264306803901460474260906f031d00e632892eb146213042bf93430c1a183c08e402f83d63402016c00f005a00663a1834d0e7e0062016c36b001d00661a7824717d9004e008800f161602a2007c0bf00261ad40088b6301461b04007801e80272e5c0098a37173600640f481db03a618340db90d71c6a022200cc011146e2e6c0c080e5013218bc30680191d7a07440e9401983022e5c31985df0389004e59680190c1a2a7c5cd933b163e0d7400988dd172d004e00983fd07b23d2a009c011003218345b18a371d7a18bc0ec8181013e023c75880c70351004601f80510ba6004c01680bf001200e401785d1002217540488053098e0412029c1c5022648f2009c5d30ba200bc01c803f00a2004c58681c515f5004e00980bf0ba617440178039007e01440a48181038a2e5a028c5e7009d00fe2ea80528073175405f80532262174c009816f003e174401f818b03bd00be2ea802f017e174c00980530136014402b805d014e00e202ec5d30026007c008817d04a6015201cc5d30026007c0088089260210e4720813500b605f401c80650715016e0fe800880af01d400f40558c660602029c5d3002602cc04b402f817e004c2e980b30ba6004c2ea802f003e174400885cf00a618cc02e405381223ae415b818b027a4bd451b402f8ba60244009801f0ba2004401685cf005e3ae40c5806c805f18cc017403f8d6a014a009c5d30ba2004c2e792090d8213342b980110b1616c42ea86710122015412d803e80ab004c2c585b10cea0154209804480ab174c00985d50122162c2d886710ba2173c90486c1099a15cc008803f896a11f4068812b2089004e2e9803f002619dc014403f802600fc2ea904100b617442e7822501ae2cfc0b8812322b900fe13680138d82014401f85d10ba6004c373845d02aa173c5c08bd900e2028c3ac875116a202248dd860d00aa15f4260809280ab174422e85cf0dce0894130900f020e142c4418c2f22b9004e2e7801300a203a2009c5d300260d5200dc2b100f5004e0ca804f0ba2174c2c58573099a004c00d80b500ad006e2e985d1002616bc06b8051032a006c2e281350b160d343aa87590db60c5402a807f00f9004e2e985d1099a15cc0ca80d700a204d42d786af002608f412c834d0eb220f418a80551dda01fe1b5808e8027174c04485d1032a004435784cd0ae6035c0288b3f026a08f412c8f7300fe004c7768883011e05f41648e7880ff45741e886e90195015e12c8a7c80a300b42b1403f8022066a011d38d003d004602b86c500460044510402380ae004401185cf007e015404580510a760c1404a40518d8201fa01fc0570046118c720402380ae1ddc2c585d50046173c0b485b119ee01445aa803e8047008c0ac8168812f173c11240958d821332049d0dd0c5e3512013cfbb1d12072c7e140238baa015c05f81710022162c0948023004d022e3638057817e174c02b405d95f64e340c0405380a6028a02bc5cf0166162c0948057026a01742e885d5104a462c04480910022007c9808199038e01fe31980cd15f501762e8858b011602cc2c581290c8e007c02b807f0baa0174333801115f6175404880b3144a007c0c58ad71e6e18cc04f853b0c21015e2e98056811706045cd862f0c1a183c22a811c8107071431940578b1616c421c801f00ae04a203fc58b033d01f626685731db901ee04180a280b302242618b630b023fb40db92eb01461abc064801e80a74bdc00f4037a6960242014c0370052014c02c807f0b0202cc044807b17da02fc5cd834f25ae025203dc0b300a6016403f803700520224000801700fa160403d8ba1012a29141a692d680f700dc014808900563db403d40378d8202ca014c35d00520f441ec802b0166435c01b92631aca0d7401483d107b202cc35780a3250a022201bcc4502723102014c03706ba022c0144083811209640a84037838606dc1ae805900fe00040498053016643f45af8097238613040414029838606fc0db805900fe014c0008093016602848f886c101ce1e8c8e184c1010600dc061802904be1412050c1b7017e025e00080a1002e01f4044805300b201fc2c0802b1fda301c5a980971991009e3ac802680b3000402c91d50ac202ca066cc2d11ba3502064c445108e278c27640b3803e0004059402b800200ac05f8a9f0bb6173c08f80a99cfe2b9a052c7850002050204ec3fb07b20f441e781b7034a0ac47f9409786ba) (ReplayFast.packedGroup 6 0x7c3cd80af0ae5008e2f08000803f084400c8011043208e200ec6c50001006e2ec800080331b3c000401780021b3c00880bf0bb2060400b81c50032006c3718b610dce2e1403593011455006e00080bf0bb21b3c00b86cb00e500667778000802f000405f85d900a900563078098802700043b7860d0c1e173490d811c801f01bc0c0400b82860662004c6b90001000e36580018022003c0b18015001e002c00980010006001c53b890b17ad000e0008015001e002c1b3800901120064001801b05bd000e00a800f001600240448019002e160c89d8002802f003c0008367005e25e400b401b803a0224004801500361bcc085401d80020d9c307802f2512340200dc0150216093c57e8a7b14a1005e1b6824d0005002600486c1002e002400a80a7017e216200bc0090d9a1b0401140099aca33f40098d41001e005c5f5876b0012183c2c080b7069a00c40444009801e005c5f5801b003a25bc001824d017e00245cb40138026005200dccc919fa022400d801f116a00a405f838a805302fc0148cfd0036007c1a48015172e4d2c0c480910d760efc13340299992022467e801b003e22d41268d650692005405182590052054405f833907b20ac45cb8ccf078600da00dc015001e29e4357801a8053028c12c90608047045400f402180d6199a00ec0a500510006000800e802b005400740178016005a006c0f51ca607247e28f550be23f02005d18b0756029c911825901120ac4046818480130ffc7d74003802a00240da80d901da0ad43ad80eb000606f2004c00901b6005419782bb101a000417280c100420fbc173848101de02ac01c800a8013005400980150012008c19c800b802a00743ad8001005a1e14005800d079200aa016c75b05ce0f34006402b8786088a006c1bd1e7e0032011c02d004200243ad80010056002c07880c10366008c172400b802a0224005801f0066040c17240338eb60ac41e6816c805b0ce400a402b80121d6c00a86eb003a06c40de83cd06720b9a00ec03d0dd60d943ad8c69003a02ec19f82eb0372008e1e681bc80171d6418a836306ca1d6c53c8883079a002c0de4009817e008c0048001002a029c0448a45014600441ff918b00b5002600a8009014e008c04480010de600ac019801f0c961bcc00a8001243a0ac41239223079e1dac1ec8011191e00b45e040339e5a1ab438d8439038a133453b845d11fe001a015c089002a029c1fc82c30056007c37480890de61c7418d801b05cd00ae05186510de6090c5169297062e1c7472e806905e63f8c07f8513103209ac40183e310bd008e0048015029600540538d65011200045488d4507f20b0c5f68019256a0244011802b003e3cb43568439038a1c6c39083690dea38bc033402b802a029c6b280890c960ce435d81ed038a199c38d8439031601ac0ce81570dd62034030833b0262018c0c18c3b04663ada011c0a71aca351412c807b05620ce44068b8b1999005605f802b0132008c00f80890002005c01580c500120044019805f19f600540938a77000e0d74994921322fe23fc1e781a7036a028c659843905762e5407b40158002002402f8015148e298c97289b1020228fa00ac001003e0224004864b00be0104972862f0c66183401f801480830a349198e7e807f115474d81b70375005600482c3120a2f041ae9329002a10041fe83cf036e051417a83e10562075475f86dc8067311409080bf0066000402980088067340462280011522010400a402b8002012c0db802b007e00cc5488d0103a6010609f802e807f005c01f80ad02f100ce01f801700be00ac1ae83cf05620004011801f0112012c0db80ad243a1c0c26f82c3009e01445318905000e00cc04381d507c20104396901a80a3005c02f802b06ba0f3c1588023003e022402581b7243a3c04829404f821a30b201fc01700be00ac1ae83cf0562012c0db808900023fcc60380bf0012048452a803f03a500ae05f802a8067074c531402b809606dc011801f0112005c0008009002200ac01980ad024e07bc3078be28067192c0f78e7d1fda00ca025c011002e000402f88f7265200241e8834d06d600ae03c923325ca00ba00bc0110056022405f8016805b41843c880a30e7a02e42d2402b80560224000802d1522311405f802f002900b6011801f00020d74325864d048e0ac439f83d5079e06dc1ec808707fa291c7728009027e074a015c001151e310404280bf0012004449b80148047058c011859d00561b04016402380020224011804b02fe2a42025c6c10112008c027805106ba0dfc0a38ee51dc623fc1a983510e861cfc126804b0872091c7968c4512e6028c12c92eb0d160c7420e829480a300045478d651dc623fc909824d08723cb4051404f804602240bf8d00804702241b386c1002f005c011402b8d820d9c044802b06ba043c0d0402d9a0202fc0048d65011231141b3802b06ba043c05182f91d4500ae00b80890022008e67e828d1a02494c5e0401780020024027814703f9004e0c4800f801e039c00780170052008c05986e10dce004400980bf16a601645cb4013801e02cc01486e10dce02240158011002600b467e828d1782327c18f835d013900b6007801713620462011c0990352069400640138022003c00b80130bb602449558d008027003c05980290dc2005c0088013051a))) (q (ReplayFast.packedGroup 5 0x5400940558dd61432005c00b1635014e0058b7880a3002c0a9404f8016339a025c00b113d01260059098808f002c614404580160a32021c00b180901060058c30807f002c613403d801626e201dc00b136500e60058b2a806f002c4da4035801630da019c00b156900063be8000804f1e04000401f80021b3c00085e10016000400f80010d8a00040138011006a3eec02486b9006601dc15280368067486c2dc80330a0d00de7b58035004e00447dd804926ca073c026829b05563b740028fa703ce0bcc021911d1e3e4b944c64035802200d478884b51d1200ec00084b51d12073c013877d0d8a119426f8037029a3b72019c1dd006500de2818044806b000405f80351f761dec01b80270d8a1ae490d80110092141c07d8a5e806f04d405f802701e600d403b804d054a0aac76e829b1ed63e9c002804325623a2a01acba912fe00043bd8671010100ce07a8124804f002c00080bf0032009c019847d032a00442ec888f113e1df402280350cea25fa01ad26100ed009e00085d9002200d401980190b82009c3be801d015e119201ac00b032a0892019c0010bb200040ca8ce900660a6c00240338016339c7a0819519a607dc7da838305fe227c0848b1b1d263d5c08d81f91f9607940198f6b053a49ac86d84a902c23f0a019c38321ce4d12018c1c511c500b600880010d8a001c699806b00021ae497b8d3880570004005801f8bb2089200bc225001700041e080010d9e0004008801b003e005c05f802302ea08e4362802b0b86002c5308a7f271a01ac5118f0d120e1192005c0010056006c00880230d8a08e400b802d140e33ac69786330016071c47f402d817e004400f801b004608e401585c30062005c01692b1177d00b605f8011003e006c0118239005a00ae01581150066000400f802300361b14015801707f207145218b8313f100ce000801f0046006c00886c5017e219c11c8175160e3c42015c01b002200aa018c3ab000100be0e2899e805b01ac2e185a6805301ac97b401f805e007c85a80290002086400880070f360064057806b01f21b146574029843200440039359005d007e0008019003e1e6c10c80af0052084405f8011005a001c7ee8a0106f2003c7dd88551e2100b600c8083003f000436780010022007c0168cff07562efc3b5879b043202bc64e8007005205ac017860f1c663f2c1ec85bd082e0a5c122402f842a086401780e6805b08641088215003e005c073802d005e160485a92a113f900be0d28047035500b600082190f3608440088019015e00a400f8017017e350c01a8201199605ac09788551f7500ae04180068053000436780010432) (q (ReplayFast.packedGroup 4 0x3b5c0e692bf003e009476f400f804600aa006c00d003210c42448023009500362da8129000d002e00f8023000e08c402440078006007400380230012002c0c9812b20920342005c00700462afc2de85c10032006c00580eb01b203b4832807703560b64006400b800e006c0274007803a008c003800300320084004801b001600dc01d802f0079002e00380190042004497289a5022a2682003c01b00320044005800f002a001a007c02100320024009862e8017002c00c802100121dac1ee800f00261e4a007c0bf00360044007400b8032006c0088009008a002c0238029007d002e0088045003600840018019001200c40098017007200d402092e90c9200cc95e800b008500e600c8190806302fc01c893f038a1c6a007c181001e4ac2016c57302f5008600d8019005a000c01080831aa5008600d8019000600c402b8059032a0084008802b001601445548bc300d6398a028cfd925562ba2005c011001500c601685730062007a005c009003602fc37580bd00a2002c02a850923be38844bf84b519360a3c02982ae80b3006402c8023141501660118011022a27a2010c01900ae02fc5c48649017e00440108b6480af006400480570022008c4f081151405015e00480bf1a922e3c0088cf500d64d2a00bc023002d005608a8bd08027) (ReplayFast.packedGroup 2 0x13801b0012000c152800080070014000c001001a000c00c8011003a005c057802c800b12d400c829b000a0aac006800f000e3e940058fa2800f073c00c80071ed23d9c005c1cd0015001e179802300320134003837f1e3e20043e3910d1db2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37711 : (runProg 6 (evenMask 217) (s37711,get4 s37711 0) p37711).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1.H3 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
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
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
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
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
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
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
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
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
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
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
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
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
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
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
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
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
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
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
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
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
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
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4505 := (m.poolC true [35, 59] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4701 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4713 := (m.poolC true [52, 59] [2] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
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
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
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
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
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
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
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
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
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
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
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
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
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
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 23] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 39] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  intro h28 h30 h46 h54 h58 h61 h64 h80 h84 h93 h94 h107 h108 h110 h116 h117 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
  have u20 := (R u84 Z970 84)
  have u29 := (R u93 Z1447 93)
  have u43 := (R u107 Z2189 107)
  have u44 := (R u108 Z2242 108)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u190 := (R (R u62 (R (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) u61 61) 62) u64 64)
  have u206 := (R u190 Z3873 190)
  have u207 := (R u190 Z3874 190)
  have u208 := (R u207 Z3875 207)
  have u210 := (R u190 Z3876 190)
  have u212 := (R u190 Z3877 190)
  have u214 := (R u190 Z3878 190)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3882 u208 208)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3433 u208 208)
  have u142 := (R Z3456 u213 213)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u160 := (R Z3615 u208 208)
  have u164 := (R Z3653 u208 208)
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
  have u60 := (R (R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64) u188 188)
  have good : Claims4 f s37711 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3500,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u71 Z748 71),(R Z4888 u127 127),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R (R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64) u160 160),Z5600,(R (R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64) u160 160),(R (R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2339,Z6598,Z2339,Z2339⟩⟩,⟨⟨(R Z165 u20 20),Z4091,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R Z938 u20 20),(R Z5045 u60 60),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u107 Z1799 107),(R Z5698 u117 117),(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨Z2629,(R Z6839 u28 28),Z2629,Z2629⟩⟩,⟨⟨(R u71 Z361 71),(R Z4575 u117 117),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u7 Z1148 7),(R Z5301 u60 60),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z1966,(R (R Z5788 u60 60) u127 127),Z1966,Z1966⟩,⟨Z2839,Z7102,Z2839,Z2839⟩⟩,⟨⟨Z499,Z4748,Z499,Z499⟩,⟨Z1352,Z5403,Z1352,Z1352⟩,⟨(R u57 Z2089 57),Z6018,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u116 (R u108 Z3117 108) 116),(R Z7589 u28 28),(R u116 (R u108 Z3117 108) 116),(R u116 (R u108 Z3117 108) 116)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3609,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u80 Z805 80),(R Z4933 u117 117),(R u80 Z805 80),(R u80 Z805 80)⟩,⟨(R u1 Z1672 1),Z5629,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2429,(R Z6721 u28 28),Z2429,Z2429⟩⟩,⟨⟨Z263,Z4272,Z263,Z263⟩,⟨(R u84 Z1010 84),Z5210,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u108 Z1849 108),(R Z5716 u127 127),(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨Z2657,Z6875,Z2657,Z2657⟩⟩,⟨⟨(R u65 Z415 65),(R Z4647 u127 127),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1198,Z5340,Z1198,Z1198⟩,⟨(R u7 Z1996 7),(R (R Z5833 u60 60) u117 117),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R (R (R Z2904 u52 52) u54 54) u64 64) u184 184),Z7153,(R (R (R (R Z2904 u52 52) u54 54) u64 64) u184 184),(R (R (R (R Z2904 u52 52) u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u80 Z578 80),Z4803,(R u80 Z578 80),(R u80 Z578 80)⟩,⟨(R u84 Z1422 84),(R Z5441 u60 60),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R (R (R (R Z2157 u44 44) u46 46) u58 58) u170 170),Z6138,(R (R (R (R Z2157 u44 44) u46 46) u58 58) u170 170),(R (R (R (R Z2157 u44 44) u46 46) u58 58) u170 170)⟩,⟨(R u126 Z3306 126),Z7679,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3689,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u65 Z849 65),Z4983,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1724,(R Z5650 u60 60),Z1724,Z1724⟩,⟨(R u108 (R u80 Z2498 80) 108),Z6745,(R u108 (R u80 Z2498 80) 108),(R u108 (R u80 Z2498 80) 108)⟩⟩,⟨⟨Z295,(R Z4462 u60 60),Z295,Z295⟩,⟨(R Z1072 u117 117),Z5253,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z1871,(R Z5745 u60 60),Z1871,Z1871⟩,⟨(R u116 (R u84 Z2705 84) 116),Z6910,(R u116 (R u84 Z2705 84) 116),(R u116 (R u84 Z2705 84) 116)⟩⟩,⟨⟨Z454,Z4683,Z454,Z454⟩,⟨Z1223,(R Z5361 u60 60),Z1223,Z1223⟩,⟨Z2038,(R Z5850 u60 60),Z2038,Z2038⟩,⟨(R u57 Z2945 57),(R Z7252 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z629,Z4841,Z629,Z629⟩,⟨(R u84 Z1438 84),(R Z5471 u60 60),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u108 (R u107 Z2224 107) 108),Z6358,(R u108 (R u107 Z2224 107) 108),(R u108 (R u107 Z2224 107) 108)⟩,⟨Z3357,(R Z7748 u28 28),Z3357,Z3357⟩⟩⟩,⟨⟨⟨Z87,Z3955,Z87,Z87⟩,⟨(R u84 Z894 84),Z5018,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1757,(R Z5671 u127 127),Z1757,Z1757⟩,⟨(R u121 Z2548 121),Z6806,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u71 Z325 71),Z4526,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1118,Z5272,Z1118,Z1118⟩,⟨Z1925,Z5771,Z1925,Z1925⟩,⟨(R u126 Z2809 126),Z7003,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨Z479,(R (R Z4714 u60 60) u117 117),Z479,Z479⟩,⟨(R u121 Z1277 121),Z5379,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2064,(R (R Z5870 u117 117) u127 127),Z2064,Z2064⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7491 u28 28),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u80 Z689 80),Z4863,(R u80 Z689 80),(R u80 Z689 80)⟩,⟨Z1563,(R Z5501 u60 60),Z1563,Z1563⟩,⟨(R u108 (R u107 Z2278 107) 108),Z6498,(R u108 (R u107 Z2278 107) 108),(R u108 (R u107 Z2278 107) 108)⟩,Z3422⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3506,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u80 Z788 80),(R Z4892 u60 60),(R u80 Z788 80),(R u80 Z788 80)⟩,⟨(R u80 Z1640 80),Z5609,(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R (R Z2346 u110 110) u125 125),Z6626,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩⟩,⟨⟨(R u84 Z187 84),Z4111,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R u84 Z947 84),(R Z5051 u117 117),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1814,(R Z5702 u117 117),Z1814,Z1814⟩,⟨(R (R Z2634 u52 52) u179 179),(R Z6843 u28 28),(R (R Z2634 u52 52) u179 179),(R (R Z2634 u52 52) u179 179)⟩⟩,⟨⟨(R u80 (R u71 Z365 71) 80),(R Z4583 u60 60),(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨(R u71 Z1163 71),(R (R Z5308 u60 60) u117 117),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z1974 u110 110),Z5820,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨Z2858,Z7122,Z2858,Z2858⟩⟩,⟨⟨Z522,(R Z4780 u117 117),Z522,Z522⟩,⟨Z1373,(R Z5407 u127 127),Z1373,Z1373⟩,⟨(R u57 Z2102 57),Z6046,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126),(R Z7594 u28 28),(R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126),(R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3641,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u80 Z809 80),Z4941,(R u80 Z809 80),(R u80 Z809 80)⟩,⟨(R u65 Z1694 65),Z5633,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2451 u127 127),Z6725,(R Z2451 u127 127),(R Z2451 u127 127)⟩⟩,⟨⟨Z269,(R Z4298 u117 117),Z269,Z269⟩,⟨(R u116 (R u84 Z1014 84) 116),(R Z5221 u127 127),(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,⟨(R u108 Z1853 108),Z5729,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u116 Z2693 116),Z6887,(R u116 Z2693 116),(R u116 Z2693 116)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4658 u117 117),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1207 u20 20),(R Z5348 u117 117),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u71 Z2012 71),(R (R Z5837 u60 60) u127 127),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u116 Z2911 116),Z7166,(R u116 Z2911 116),(R u116 Z2911 116)⟩⟩,⟨⟨(R u80 Z583 80),Z4810,(R u80 Z583 80),(R u80 Z583 80)⟩,⟨Z1426,Z5451,Z1426,Z1426⟩,⟨(R u108 Z2164 108),Z6190,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z3319,(R Z7696 u28 28),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3756,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u65 Z856 65),Z4996,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1734,Z5656,Z1734,Z1734⟩,⟨(R u57 Z2509 57),Z6753,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R u7 Z304 7),Z4486,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1082,(R Z5257 u127 127),Z1082,Z1082⟩,⟨Z1894,(R Z5750 u60 60),Z1894,Z1894⟩,⟨(R u116 Z2709 116),Z6926,(R u116 Z2709 116),(R u116 Z2709 116)⟩⟩,⟨⟨Z460,(R Z4688 u60 60),Z460,Z460⟩,⟨(R u84 Z1227 84),Z5366,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2047,(R Z5856 u127 127),Z2047,Z2047⟩,⟨(R u121 Z2949 121),Z7272,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u93 Z641 93),(R Z4845 u117 117),(R u93 Z641 93),(R u93 Z641 93)⟩,⟨(R u93 Z1485 93),Z5483,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u107 Z2232 107),Z6378,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3375,(R Z7754 u28 28),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4002,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z901 84),Z5031,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1761,Z5684,Z1761,Z1761⟩,⟨(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178),Z6811,(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178),(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178)⟩⟩,⟨⟨(R u71 Z329 71),Z4542,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1126 u94 94),(R Z5276 u127 127),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R (R (R Z1945 u46 46) u54 54) u166 166),(R Z5775 u117 117),(R (R (R Z1945 u46 46) u54 54) u166 166),(R (R (R Z1945 u46 46) u54 54) u166 166)⟩,⟨(R u126 Z2816 126),Z7024,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z483,(R (R Z4719 u117 117) u127 127),Z483,Z483⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z5391,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2070,Z5958,Z2070,Z2070⟩,⟨(R u57 Z3029 57),(R Z7524 u28 28),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u7 Z719 7),(R Z4867 u127 127),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1578,(R (R Z5505 u117 117) u127 127),Z1578,Z1578⟩,⟨(R u108 Z2282 108),Z6514,(R u108 Z2282 108),(R u108 Z2282 108)⟩,Z3428⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3522,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u80 Z796 80),(R Z4901 u60 60),(R u80 Z796 80),(R u80 Z796 80)⟩,⟨Z1650,(R Z5613 u117 117),Z1650,Z1650⟩,⟨Z2405,Z6654,Z2405,Z2405⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4119 u127 127),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z998 84),(R (R Z5056 u60 60) u127 127),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1825,(R Z5706 u127 127),Z1825,Z1825⟩,⟨(R u116 Z2643 116),Z6856,(R u116 Z2643 116),(R u116 Z2643 116)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4635 u117 117),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u71 Z1171 71),(R (R Z5312 u60 60) u127 127),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u7 Z1981 7),(R Z5824 u117 117),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R Z2875 u117 117) u127 127),(R Z7132 u28 28),(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩⟩,⟨⟨(R u107 Z538 107),Z4788,(R u107 Z538 107),(R u107 Z538 107)⟩,⟨Z1386,(R Z5412 u117 117),Z1386,Z1386⟩,⟨(R u121 Z2119 121),Z6070,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R (R Z3233 u61 61) u64 64) u191 191),Z7613,(R (R (R Z3233 u61 61) u64 64) u191 191),(R (R (R Z3233 u61 61) u64 64) u191 191)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3647,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u1 Z817 1),Z4947,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u65 Z1701 65),Z5640,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R (R (R Z2478 u16 16) u46 46) u64 64) u176 176),Z6734,(R (R (R (R Z2478 u16 16) u46 46) u64 64) u176 176),(R (R (R (R Z2478 u16 16) u46 46) u64 64) u176 176)⟩⟩,⟨⟨Z287,(R Z4307 u60 60),Z287,Z287⟩,⟨Z1023,Z5241,Z1023,Z1023⟩,⟨Z1857,(R Z5734 u117 117),Z1857,Z1857⟩,⟨(R u116 Z2697 116),(R Z6891 u28 28),(R u116 Z2697 116),(R u116 Z2697 116)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4665 u60 60),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1212,Z5352,Z1212,Z1212⟩,⟨(R u71 Z2019 71),(R Z5841 u60 60),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u116 Z2921 116),Z7210,(R u116 Z2921 116),(R u116 Z2921 116)⟩⟩,⟨⟨(R u108 Z588 108),Z4830,(R u108 Z588 108),(R u108 Z588 108)⟩,⟨Z1430,Z5458,Z1430,Z1430⟩,⟨(R Z2187 u110 110),Z6214,(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨Z3323,Z7722,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3825,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z873,Z5007,Z873,Z873⟩,⟨Z1744,(R Z5662 u127 127),Z1744,Z1744⟩,⟨(R u57 Z2518 57),Z6759,(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4499 u117 117),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),Z5263,(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨Z1902,Z5762,Z1902,Z1902⟩,⟨(R u116 Z2713 116),Z6976,(R u116 Z2713 116),(R u116 Z2713 116)⟩⟩,⟨⟨Z467,Z4699,Z467,Z467⟩,⟨(R u57 Z1244 57),Z5370,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2052,(R Z5860 u60 60),Z2052,Z2052⟩,⟨(R u121 Z2955 121),Z7338,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z657,Z4849,Z657,Z657⟩,⟨(R (R (R u93 Z1496 93) u94 94) u125 125),Z5488,(R (R (R u93 Z1496 93) u94 94) u125 125),(R (R (R u93 Z1496 93) u94 94) u125 125)⟩,⟨(R u108 (R u107 Z2270 107) 108),Z6406,(R u108 (R u107 Z2270 107) 108),(R u108 (R u107 Z2270 107) 108)⟩,⟨Z3382,Z7798,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4038,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z905 84),Z5037,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1765,(R Z5689 u117 117),Z1765,Z1765⟩,⟨(R u116 Z2589 116),(R Z6819 u28 28),(R u116 Z2589 116),(R u116 Z2589 116)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4548 u60 60),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u7 Z1132 7),Z5289,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1951,(R Z5779 u117 117),Z1951,Z1951⟩,⟨Z2826,Z7046,Z2826,Z2826⟩⟩,⟨⟨Z487,(R Z4727 u127 127),Z487,Z487⟩,⟨Z1317,(R Z5395 u60 60),Z1317,Z1317⟩,⟨Z2076,Z5982,Z2076,Z2076⟩,⟨(R u121 Z3048 121),Z7547,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u7 Z725 7),(R Z4879 u117 117),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u93 Z1582 93),Z5588,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2310,(R Z6538 u28 28),Z2310,Z2310⟩,Z3445⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3547,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u80 Z800 80),Z4926,(R u80 Z800 80),(R u80 Z800 80)⟩,⟨Z1659,Z5625,Z1659,Z1659⟩,⟨Z2417,Z6714,Z2417,Z2417⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4247 u60 60),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u116 (R u84 Z1005 84) 116),Z5201,(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨(R (R (R Z1844 u44 44) u52 52) u164 164),Z5711,(R (R (R Z1844 u44 44) u52 52) u164 164),(R (R (R Z1844 u44 44) u52 52) u164 164)⟩,⟨(R u116 Z2647 116),Z6862,(R u116 Z2647 116),(R u116 Z2647 116)⟩⟩,⟨⟨(R u1 Z396 1),(R Z4641 u60 60),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1177,Z5320,Z1177,Z1177⟩,⟨(R u7 Z1990 7),(R Z5828 u117 117),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2888,Z7145,Z2888,Z2888⟩⟩,⟨⟨(R (R (R (R Z572 u16 16) u28 28) u44 44) u140 140),Z4796,(R (R (R (R Z572 u16 16) u28 28) u44 44) u140 140),(R (R (R (R Z572 u16 16) u28 28) u44 44) u140 140)⟩,⟨Z1391,(R Z5416 u127 127),Z1391,Z1391⟩,⟨(R u121 Z2126 121),Z6098,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 Z3302 126),(R Z7647 u28 28),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3663,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u65 Z840 65),(R Z4951 u127 127),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1712,(R Z5645 u60 60),Z1712,Z1712⟩,⟨(R u108 (R u80 Z2487 80) 108),Z6740,(R u108 (R u80 Z2487 80) 108),(R u108 (R u80 Z2487 80) 108)⟩⟩,⟨⟨Z291,Z4359,Z291,Z291⟩,⟨(R Z1049 u29 29),(R Z5246 u127 127),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨(R u116 (R u108 Z1861 108) 116),(R Z5739 u117 117),(R u116 (R u108 Z1861 108) 116),(R u116 (R u108 Z1861 108) 116)⟩,⟨(R u116 (R u84 Z2701 84) 116),Z6895,(R u116 (R u84 Z2701 84) 116),(R u116 (R u84 Z2701 84) 116)⟩⟩,⟨⟨Z446,(R Z4671 u127 127),Z446,Z446⟩,⟨(R u84 Z1219 84),Z5357,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2024,(R Z5846 u127 127),Z2024,Z2024⟩,⟨Z2928,Z7241,Z2928,Z2928⟩⟩,⟨⟨(R Z620 u29 29),Z4835,(R Z620 u29 29),(R Z620 u29 29)⟩,⟨(R u84 Z1434 84),Z5466,(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R u108 (R u107 Z2220 107) 108),Z6262,(R u108 (R u107 Z2220 107) 108),(R u108 (R u107 Z2220 107) 108)⟩,⟨Z3351,(R Z7742 u28 28),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3895,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z887 u20 20),Z5013,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1751,Z5667,Z1751,Z1751⟩,⟨(R u121 Z2535 121),Z6797,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4508 u60 60),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1106,(R Z5267 u127 127),Z1106,Z1106⟩,⟨(R Z1921 u117 117),(R Z5767 u127 127),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R (R (R Z2741 u54 54) u61 61) u181 181),(R Z6994 u28 28),(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R (R Z2741 u54 54) u61 61) u181 181)⟩⟩,⟨⟨Z473,(R Z4704 u60 60),Z473,Z473⟩,⟨(R u121 Z1270 121),Z5375,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2057,(R (R Z5865 u117 117) u127 127),Z2057,Z2057⟩,⟨(R u121 Z2962 121),Z7365,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R (R (R (R Z678 u16 16) u30 30) u46 46) u142 142),Z4856,(R (R (R (R Z678 u16 16) u30 30) u46 46) u142 142),(R (R (R (R Z678 u16 16) u30 30) u46 46) u142 142)⟩,⟨Z1553,Z5494,Z1553,Z1553⟩,⟨(R u108 (R u107 Z2274 107) 108),Z6426,(R u108 (R u107 Z2274 107) 108),(R u108 (R u107 Z2274 107) 108)⟩,⟨Z3388,Z7820,Z3388,Z3388⟩⟩⟩,⟨⟨⟨Z159,Z4071,Z159,Z159⟩,⟨Z915,(R Z5041 u127 127),Z915,Z915⟩,⟨Z1788,(R Z5694 u117 117),Z1788,Z1788⟩,⟨(R u116 Z2602 116),Z6831,(R u116 Z2602 116),(R u116 Z2602 116)⟩⟩,⟨⟨(R u7 Z338 7),Z4563,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u7 Z1141 7),(R Z5294 u117 117),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1957,(R (R Z5784 u60 60) u117 117),Z1957,Z1957⟩,⟨Z2832,Z7089,Z2832,Z2832⟩⟩,⟨⟨Z491,(R (R Z4732 u60 60) u127 127),Z491,Z491⟩,⟨(R Z1337 u94 94),(R Z5399 u117 117),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2080,Z5998,Z2080,Z2080⟩,⟨(R u116 Z3102 116),(R Z7578 u28 28),(R u116 Z3102 116),(R u116 Z3102 116)⟩⟩,⟨⟨(R u80 (R u71 Z740 71) 80),Z4883,(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨Z1606,Z5595,Z1606,Z1606⟩,⟨(R (R (R Z2319 u46 46) u61 61) u173 173),(R Z6558 u28 28),(R (R (R Z2319 u46 46) u61 61) u173 173),(R (R (R Z2319 u46 46) u61 61) u173 173)⟩,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3501,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u71 Z751 71),Z4889,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1637,Z5602,Z1637,Z1637⟩,⟨(R (R Z2342 u110 110) u125 125),Z6602,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩⟩,⟨⟨(R Z166 u20 20),Z4098,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R Z940 u20 20),(R Z5046 u127 127),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1803,Z5699,Z1803,Z1803⟩,⟨Z2630,(R Z6840 u28 28),Z2630,Z2630⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),Z4578,(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨(R u7 Z1149 7),(R Z5302 u127 127),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z1969,Z5817,Z1969,Z1969⟩,⟨Z2840,Z7112,Z2840,Z2840⟩⟩,⟨⟨Z514,(R Z4749 u60 60),Z514,Z514⟩,⟨Z1358,(R Z5404 u117 117),Z1358,Z1358⟩,⟨(R u57 Z2091 57),Z6026,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u126 Z3200 126),(R Z7590 u28 28),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3611,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u80 Z806 80),Z4934,(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R u1 Z1678 1),(R Z5630 u60 60),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2431,Z6722,Z2431,Z2431⟩⟩,⟨⟨Z265,Z4274,Z265,Z265⟩,⟨(R u116 (R u84 Z1011 84) 116),Z5214,(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨(R u116 Z1850 116),Z5725,(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨Z2658,Z6877,Z2658,Z2658⟩⟩,⟨⟨(R u65 Z418 65),Z4649,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1202,Z5342,Z1202,Z1202⟩,⟨(R u7 Z1997 7),(R (R Z5834 u117 117) u127 127),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u116 Z2905 116),Z7155,(R u116 Z2905 116),(R u116 Z2905 116)⟩⟩,⟨⟨(R u108 (R u80 Z579 80) 108),Z4805,(R u108 (R u80 Z579 80) 108),(R u108 (R u80 Z579 80) 108)⟩,⟨Z1423,Z5448,Z1423,Z1423⟩,⟨(R (R (R (R Z2159 u44 44) u46 46) u58 58) u170 170),Z6142,(R (R (R (R Z2159 u44 44) u46 46) u58 58) u170 170),(R (R (R (R Z2159 u44 44) u46 46) u58 58) u170 170)⟩,⟨(R Z3315 u127 127),(R Z7689 u28 28),(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3691,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u65 Z851 65),Z4984,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1726,(R Z5651 u127 127),Z1726,Z1726⟩,⟨(R u108 (R u80 Z2499 80) 108),Z6747,(R u108 (R u80 Z2499 80) 108),(R u108 (R u80 Z2499 80) 108)⟩⟩,⟨⟨Z296,Z4470,Z296,Z296⟩,⟨Z1076,(R Z5254 u117 117),Z1076,Z1076⟩,⟨Z1879,(R Z5747 u117 117),Z1879,Z1879⟩,⟨(R u116 Z2706 116),Z6912,(R u116 Z2706 116),(R u116 Z2706 116)⟩⟩,⟨⟨Z456,(R Z4685 u60 60),Z456,Z456⟩,⟨Z1224,(R Z5362 u127 127),Z1224,Z1224⟩,⟨Z2041,(R Z5851 u127 127),Z2041,Z2041⟩,⟨(R u57 Z2946 57),Z7258,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u93 Z631 93),Z4842,(R u93 Z631 93),(R u93 Z631 93)⟩,⟨(R u84 Z1440 84),(R Z5472 u127 127),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R u108 (R u107 Z2225 107) 108),(R Z6362 u28 28),(R u108 (R u107 Z2225 107) 108),(R u108 (R u107 Z2225 107) 108)⟩,⟨Z3359,(R Z7749 u28 28),Z3359,Z3359⟩⟩⟩,⟨⟨⟨Z88,(R Z3967 u60 60),Z88,Z88⟩,⟨Z895,(R Z5019 u60 60),Z895,Z895⟩,⟨Z1758,Z5680,Z1758,Z1758⟩,⟨(R Z2556 u117 117),Z6807,(R Z2556 u117 117),(R Z2556 u117 117)⟩⟩,⟨⟨(R u71 Z326 71),Z4530,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1121,(R Z5273 u117 117),Z1121,Z1121⟩,⟨Z1928,(R Z5772 u60 60),Z1928,Z1928⟩,⟨(R u126 Z2812 126),Z7009,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨Z480,(R (R Z4715 u60 60) u117 117),Z480,Z480⟩,⟨(R u121 (R u93 Z1279 93) 121),(R Z5380 u60 60),(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨Z2067,(R (R (R Z5871 u60 60) u117 117) u127 127),Z2067,Z2067⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7505,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R Z4864 u117 117),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨Z1572,(R Z5502 u127 127),Z1572,Z1572⟩,⟨(R u108 Z2279 108),Z6502,(R u108 Z2279 108),(R u108 Z2279 108)⟩,Z3424⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3517,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u80 Z790 80),(R Z4893 u127 127),(R u80 Z790 80),(R u80 Z790 80)⟩,⟨Z1641,Z5610,Z1641,Z1641⟩,⟨(R Z2347 u125 125),Z6630,(R Z2347 u125 125),(R Z2347 u125 125)⟩⟩,⟨⟨Z189,(R Z4114 u60 60),Z189,Z189⟩,⟨(R u84 Z952 84),(R (R Z5052 u60 60) u117 117),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1818,(R (R Z5703 u60 60) u117 117),Z1818,Z1818⟩,⟨(R (R Z2635 u52 52) u179 179),(R Z6845 u28 28),(R (R Z2635 u52 52) u179 179),(R (R Z2635 u52 52) u179 179)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4586 u127 127),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u71 Z1165 71),(R (R Z5309 u117 117) u127 127),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z1975 u110 110),(R Z5821 u60 60),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R (R Z2872 u117 117) u127 127),Z7123,(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩⟩,⟨⟨Z525,(R Z4782 u60 60),Z525,Z525⟩,⟨Z1374,Z5409,Z1374,Z1374⟩,⟨(R u121 (R u107 Z2112 107) 121),Z6050,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨Z3228,(R Z7596 u28 28),Z3228,Z3228⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3642,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u80 Z810 80),Z4942,(R u80 Z810 80),(R u80 Z810 80)⟩,⟨(R u65 Z1695 65),(R Z5634 u117 117),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2454,Z6726,Z2454,Z2454⟩⟩,⟨⟨Z270,(R Z4299 u117 117),Z270,Z270⟩,⟨(R u116 (R u84 Z1015 84) 116),Z5235,(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨(R u116 Z1854 116),(R Z5730 u60 60),(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u116 Z2694 116),Z6888,(R u116 Z2694 116),(R u116 Z2694 116)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4659 u117 117),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1208 u20 20),Z5349,(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨(R u71 Z2013 71),Z5838,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u116 Z2916 116),Z7181,(R u116 Z2916 116),(R u116 Z2916 116)⟩⟩,⟨⟨(R u80 Z584 80),(R Z4811 u60 60),(R u80 Z584 80),(R u80 Z584 80)⟩,⟨Z1427,(R Z5452 u60 60),Z1427,Z1427⟩,⟨(R u108 Z2166 108),(R Z6194 u28 28),(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨Z3320,Z7705,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3757,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z859,(R Z4998 u117 117),Z859,Z859⟩,⟨Z1739,Z5658,Z1739,Z1739⟩,⟨(R u57 Z2512 57),(R Z6754 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨(R u7 Z309 7),Z4490,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1088,Z5258,Z1088,Z1088⟩,⟨Z1897,(R Z5751 u127 127),Z1897,Z1897⟩,⟨(R u116 (R u84 Z2710 84) 116),Z6960,(R u116 (R u84 Z2710 84) 116),(R u116 (R u84 Z2710 84) 116)⟩⟩,⟨⟨Z461,(R Z4691 u127 127),Z461,Z461⟩,⟨Z1232,Z5367,Z1232,Z1232⟩,⟨Z2048,(R Z5857 u117 117),Z2048,Z2048⟩,⟨(R u121 Z2951 121),Z7273,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u93 Z644 93),Z4846,(R u93 Z644 93),(R u93 Z644 93)⟩,⟨(R u93 Z1487 93),(R Z5484 u117 117),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u107 Z2233 107),Z6382,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3376,(R Z7760 u28 28),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4006,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z902 84),(R Z5032 u117 117),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1762,(R Z5685 u60 60),Z1762,Z1762⟩,⟨(R (R (R Z2585 u54 54) u58 58) u178 178),Z6812,(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R (R Z2585 u54 54) u58 58) u178 178)⟩⟩,⟨⟨(R u71 Z330 71),Z4543,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1127 u94 94),Z5285,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R (R (R Z1948 u46 46) u54 54) u166 166),Z5776,(R (R (R Z1948 u46 46) u54 54) u166 166),(R (R (R Z1948 u46 46) u54 54) u166 166)⟩,⟨(R u126 Z2818 126),Z7026,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z484,(R Z4722 u60 60),Z484,Z484⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z5392,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2071,Z5962,Z2071,Z2071⟩,⟨(R u57 Z3031 57),(R Z7526 u28 28),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u7 Z720 7),Z4876,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1579 u29 29),(R Z5506 u60 60),(R Z1579 u29 29),(R Z1579 u29 29)⟩,⟨(R u108 Z2283 108),Z6522,(R u108 Z2283 108),(R u108 Z2283 108)⟩,Z3430⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3524,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u80 Z797 80),(R Z4902 u127 127),(R u80 Z797 80),(R u80 Z797 80)⟩,⟨(R u80 Z1651 80),Z5614,(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨Z2409,Z6678,Z2409,Z2409⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4205,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u116 (R u84 Z1000 84) 116),Z5195,(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨Z1831,(R (R Z5707 u60 60) u127 127),Z1831,Z1831⟩,⟨(R u116 Z2644 116),Z6857,(R u116 Z2644 116),(R u116 Z2644 116)⟩⟩,⟨⟨Z387,Z4638,Z387,Z387⟩,⟨(R u71 Z1172 71),Z5315,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u7 Z1984 7),Z5825,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R Z2876 u127 127),(R Z7136 u28 28),(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨Z540,Z4789,Z540,Z540⟩,⟨Z1388,(R (R Z5413 u60 60) u117 117),Z1388,Z1388⟩,⟨(R u121 (R u107 Z2121 107) 121),Z6074,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R (R (R Z3234 u61 61) u64 64) u191 191),Z7622,(R (R (R Z3234 u61 61) u64 64) u191 191),(R (R (R Z3234 u61 61) u64 64) u191 191)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3649,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u1 Z819 1),(R Z4948 u117 117),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R u65 Z1703 65),(R Z5641 u60 60),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R (R (R (R Z2480 u16 16) u44 44) u46 46) u64 64) u176 176),Z6735,(R (R (R (R (R Z2480 u16 16) u44 44) u46 46) u64 64) u176 176),(R (R (R (R (R Z2480 u16 16) u44 44) u46 46) u64 64) u176 176)⟩⟩,⟨⟨Z288,Z4322,Z288,Z288⟩,⟨Z1030,(R Z5243 u117 117),Z1030,Z1030⟩,⟨(R u116 (R u108 Z1858 108) 116),(R Z5736 u60 60),(R u116 (R u108 Z1858 108) 116),(R u116 (R u108 Z1858 108) 116)⟩,⟨(R u116 Z2698 116),Z6892,(R u116 Z2698 116),(R u116 Z2698 116)⟩⟩,⟨⟨Z436,(R Z4666 u60 60),Z436,Z436⟩,⟨(R u84 Z1213 84),Z5353,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u71 Z2021 71),(R Z5842 u127 127),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u116 Z2922 116),(R Z7217 u28 28),(R u116 Z2922 116),(R u116 Z2922 116)⟩⟩,⟨⟨(R u108 (R u80 Z590 80) 108),Z4831,(R u108 (R u80 Z590 80) 108),(R u108 (R u80 Z590 80) 108)⟩,⟨(R u84 Z1431 84),(R Z5460 u117 117),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R u108 (R u107 Z2216 107) 108),Z6230,(R u108 (R u107 Z2216 107) 108),(R u108 (R u107 Z2216 107) 108)⟩,⟨Z3324,(R Z7734 u28 28),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3854,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z882,(R Z5008 u117 117),Z882,Z882⟩,⟨Z1746,Z5664,Z1746,Z1746⟩,⟨(R u57 Z2521 57),(R Z6769 u28 28),(R u57 Z2521 57),(R u57 Z2521 57)⟩⟩,⟨⟨(R u7 Z317 7),Z4502,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),(R Z5264 u117 117),(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨Z1908,(R Z5764 u117 117),Z1908,Z1908⟩,⟨Z2731,(R Z6982 u28 28),Z2731,Z2731⟩⟩,⟨⟨Z469,(R Z4701 u60 60),Z469,Z469⟩,⟨(R u57 Z1245 57),(R Z5371 u60 60),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2053,(R Z5861 u127 127),Z2053,Z2053⟩,⟨(R u121 Z2956 121),(R Z7354 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R (R (R (R Z675 u16 16) u30 30) u46 46) u142 142),Z4851,(R (R (R (R Z675 u16 16) u30 30) u46 46) u142 142),(R (R (R (R Z675 u16 16) u30 30) u46 46) u142 142)⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),(R Z5490 u117 117),(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩,⟨(R u108 (R u107 Z2271 107) 108),(R Z6410 u28 28),(R u108 (R u107 Z2271 107) 108),(R u108 (R u107 Z2271 107) 108)⟩,⟨Z3384,Z7800,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4042 u60 60),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z907,(R Z5038 u117 117),Z907,Z907⟩,⟨Z1768,(R Z5691 u60 60),Z1768,Z1768⟩,⟨Z2596,Z6821,Z2596,Z2596⟩⟩,⟨⟨Z334,(R Z4551 u127 127),Z334,Z334⟩,⟨(R u7 Z1135 7),(R Z5290 u60 60),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1953,(R Z5781 u60 60),Z1953,Z1953⟩,⟨Z2827,Z7048,Z2827,Z2827⟩⟩,⟨⟨Z488,(R (R Z4729 u60 60) u127 127),Z488,Z488⟩,⟨Z1322,(R Z5396 u127 127),Z1322,Z1322⟩,⟨Z2077,Z5986,Z2077,Z2077⟩,⟨(R u121 (R u107 Z3058 107) 121),Z7560,(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R u80 (R u71 Z733 71) 80),Z4880,(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨(R u93 Z1590 93),Z5590,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2313,(R Z6542 u28 28),Z2313,Z2313⟩,Z3446⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3550,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u80 Z801 80),Z4927,(R u80 Z801 80),(R u80 Z801 80)⟩,⟨(R u1 Z1663 1),Z5626,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2423 u43 43),Z6717,(R Z2423 u43 43),(R Z2423 u43 43)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4248 u60 60),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u116 (R u84 Z1006 84) 116),Z5202,(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨Z1845,(R Z5713 u117 117),Z1845,Z1845⟩,⟨(R u116 Z2649 116),Z6863,(R u116 Z2649 116),(R u116 Z2649 116)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4642 u60 60),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1182,Z5321,Z1182,Z1182⟩,⟨(R u7 Z1992 7),Z5829,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R (R (R Z2899 u52 52) u54 54) u64 64) u184 184),Z7147,(R (R (R (R Z2899 u52 52) u54 54) u64 64) u184 184),(R (R (R (R Z2899 u52 52) u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u80 Z573 80),(R Z4797 u60 60),(R u80 Z573 80),(R u80 Z573 80)⟩,⟨Z1392,(R (R Z5417 u60 60) u127 127),Z1392,Z1392⟩,⟨(R u121 Z2128 121),Z6114,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 Z3303 126),Z7660,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3665,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u65 Z843 65),Z4958,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1718,(R Z5647 u117 117),Z1718,Z1718⟩,⟨(R u80 Z2489 80),Z6741,(R u80 Z2489 80),(R u80 Z2489 80)⟩⟩,⟨⟨Z292,(R Z4362 u60 60),Z292,Z292⟩,⟨(R u93 Z1051 93),Z5250,(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨(R u108 Z1862 108),Z5740,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R u116 (R u84 Z2702 84) 116),Z6896,(R u116 (R u84 Z2702 84) 116),(R u116 (R u84 Z2702 84) 116)⟩⟩,⟨⟨Z450,Z4675,Z450,Z450⟩,⟨(R u84 Z1220 84),Z5358,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2030,(R Z5847 u117 117),Z2030,Z2030⟩,⟨(R u57 Z2939 57),Z7243,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z621,(R Z4836 u60 60),Z621,Z621⟩,⟨(R u84 Z1435 84),Z5467,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u108 (R u107 Z2221 107) 108),Z6270,(R u108 (R u107 Z2221 107) 108),(R u108 (R u107 Z2221 107) 108)⟩,⟨Z3352,(R Z7743 u28 28),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3915,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z888 u20 20),Z5015,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1752,(R Z5668 u117 117),Z1752,Z1752⟩,⟨(R u121 Z2541 121),Z6798,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4510 u127 127),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1108,Z5269,Z1108,Z1108⟩,⟨(R Z1922 u117 117),Z5768,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R (R (R Z2743 u54 54) u61 61) u181 181),(R Z6995 u28 28),(R (R (R Z2743 u54 54) u61 61) u181 181),(R (R (R Z2743 u54 54) u61 61) u181 181)⟩⟩,⟨⟨Z476,(R Z4707 u127 127),Z476,Z476⟩,⟨(R u121 Z1271 121),Z5376,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2058,(R Z5866 u60 60),Z2058,Z2058⟩,⟨(R u121 Z2963 121),Z7370,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u80 Z679 80),(R Z4857 u60 60),(R u80 Z679 80),(R u80 Z679 80)⟩,⟨Z1558,(R Z5495 u117 117),Z1558,Z1558⟩,⟨(R u108 (R u107 Z2275 107) 108),Z6430,(R u108 (R u107 Z2275 107) 108),(R u108 (R u107 Z2275 107) 108)⟩,⟨Z3390,Z7824,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4074,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z917,Z5042,Z917,Z917⟩,⟨(R Z1789 u43 43),Z5695,(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨Z2605,Z6832,Z2605,Z2605⟩⟩,⟨⟨(R u7 Z340 7),Z4566,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u7 Z1143 7),(R Z5296 u60 60),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1960,(R (R Z5785 u117 117) u127 127),Z1960,Z1960⟩,⟨Z2833,Z7090,Z2833,Z2833⟩⟩,⟨⟨Z492,Z4743,Z492,Z492⟩,⟨(R Z1339 u94 94),Z5400,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2081,Z6002,Z2081,Z2081⟩,⟨(R u116 (R u108 Z3105 108) 116),Z7581,(R u116 (R u108 Z3105 108) 116),(R u116 (R u108 Z3105 108) 116)⟩⟩,⟨⟨(R u71 Z742 71),(R Z4885 u117 117),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R Z5596 u60 60),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),(R Z6566 u28 28),(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3503,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u80 Z785 80),(R Z4890 u117 117),(R u80 Z785 80),(R u80 Z785 80)⟩,⟨(R u80 Z1638 80),Z5605,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R (R Z2344 u110 110) u125 125),Z6610,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩⟩,⟨⟨(R u84 Z181 84),(R Z4106 u117 117),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R Z942 u20 20),(R Z5047 u117 117),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u107 Z1805 107),(R Z5700 u60 60),(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨Z2632,(R Z6841 u28 28),Z2632,Z2632⟩⟩,⟨⟨(R u71 Z363 71),(R Z4581 u60 60),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u71 Z1158 71),(R Z5305 u60 60),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z1971 u110 110),Z5818,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨Z2848,(R Z7118 u28 28),Z2848,Z2848⟩⟩,⟨⟨(R Z515 u43 43),Z4771,(R Z515 u43 43),(R Z515 u43 43)⟩,⟨Z1370,Z5405,Z1370,Z1370⟩,⟨(R u57 Z2093 57),Z6030,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u126 Z3201 126),(R Z7591 u28 28),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3613,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u80 Z807 80),(R Z4935 u60 60),(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R u65 Z1689 65),(R Z5631 u127 127),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u107 Z2438 107),Z6723,(R u107 Z2438 107),(R u107 Z2438 107)⟩⟩,⟨⟨Z267,Z4290,Z267,Z267⟩,⟨(R u116 (R u84 Z1012 84) 116),Z5217,(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨Z1851,Z5726,Z1851,Z1851⟩,⟨Z2659,Z6884,Z2659,Z2659⟩⟩,⟨⟨(R u65 Z421 65),Z4650,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1203 u20 20),Z5344,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u71 Z2007 71),(R Z5835 u60 60),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u116 Z2909 116),Z7158,(R u116 Z2909 116),(R u116 Z2909 116)⟩⟩,⟨⟨(R u108 Z581 108),Z4807,(R u108 Z581 108),(R u108 Z581 108)⟩,⟨Z1424,Z5449,Z1424,Z1424⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),Z6150,(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,⟨Z3317,(R Z7690 u28 28),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3696,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u65 Z853 65),(R Z4987 u117 117),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1729,(R (R Z5652 u60 60) u127 127),Z1729,Z1729⟩,⟨(R u80 Z2500 80),Z6750,(R u80 Z2500 80),(R u80 Z2500 80)⟩⟩,⟨⟨Z297,Z4474,Z297,Z297⟩,⟨Z1077,Z5255,Z1077,Z1077⟩,⟨Z1885,(R (R Z5748 u60 60) u117 117),Z1885,Z1885⟩,⟨(R u116 (R u84 Z2707 84) 116),Z6920,(R u116 (R u84 Z2707 84) 116),(R u116 (R u84 Z2707 84) 116)⟩⟩,⟨⟨Z457,(R Z4686 u60 60),Z457,Z457⟩,⟨(R u84 Z1225 84),Z5363,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2042,(R (R Z5852 u60 60) u127 127),Z2042,Z2042⟩,⟨(R u57 Z2947 57),Z7265,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z632,Z4843,Z632,Z632⟩,⟨Z1443,Z5481,Z1443,Z1443⟩,⟨(R u107 Z2226 107),Z6370,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3372,(R Z7751 u28 28),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3974,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z897,(R Z5020 u127 127),Z897,Z897⟩,⟨Z1759,Z5681,Z1759,Z1759⟩,⟨Z2560,(R Z6808 u28 28),Z2560,Z2560⟩⟩,⟨⟨(R u71 Z327 71),Z4531,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1123 u94 94),Z5274,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z1931,(R Z5773 u127 127),Z1931,Z1931⟩,⟨(R u126 Z2813 126),Z7011,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨Z481,(R (R Z4716 u60 60) u117 117),Z481,Z481⟩,⟨(R u121 (R u93 Z1280 93) 121),(R Z5381 u127 127),(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨Z2068,(R (R Z5872 u60 60) u127 127),Z2068,Z2068⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z7522 u28 28),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z705,Z4865,Z705,Z705⟩,⟨(R Z1574 u29 29),(R Z5503 u117 117),(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨(R u108 Z2280 108),Z6506,(R u108 Z2280 108),(R u108 Z2280 108)⟩,Z3425⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3519,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u80 Z794 80),(R Z4896 u60 60),(R u80 Z794 80),(R u80 Z794 80)⟩,⟨(R u80 Z1642 80),Z5611,(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨Z2401,Z6634,Z2401,Z2401⟩⟩,⟨⟨Z194,(R Z4115 u60 60),Z194,Z194⟩,⟨Z958,(R (R Z5053 u117 117) u127 127),Z958,Z958⟩,⟨Z1819,(R (R Z5704 u117 117) u127 127),Z1819,Z1819⟩,⟨(R u116 Z2640 116),(R Z6847 u28 28),(R u116 Z2640 116),(R u116 Z2640 116)⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),(R Z4587 u127 127),(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨(R u71 Z1167 71),(R Z5310 u60 60),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z1976 u110 110),(R Z5822 u127 127),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R (R Z2873 u117 117) u127 127),(R Z7129 u28 28),(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩⟩,⟨⟨(R u107 Z529 107),(R Z4783 u127 127),(R u107 Z529 107),(R u107 Z529 107)⟩,⟨Z1375,(R Z5410 u60 60),Z1375,Z1375⟩,⟨(R u121 Z2115 121),Z6058,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3231,Z7605,Z3231,Z3231⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3644,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z811,Z4944,Z811,Z811⟩,⟨(R u65 Z1698 65),(R Z5636 u60 60),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R (R (R Z2475 u44 44) u46 46) u64 64) u176 176),Z6728,(R (R (R (R Z2475 u44 44) u46 46) u64 64) u176 176),(R (R (R (R Z2475 u44 44) u46 46) u64 64) u176 176)⟩⟩,⟨⟨Z272,Z4303,Z272,Z272⟩,⟨(R u116 (R u84 Z1016 84) 116),Z5237,(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨(R u108 Z1855 108),(R Z5731 u127 127),(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R u116 Z2695 116),Z6889,(R u116 Z2695 116),(R u116 Z2695 116)⟩⟩,⟨⟨(R u65 Z428 65),Z4662,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u84 Z1209 84),(R Z5350 u60 60),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u71 Z2016 71),(R Z5839 u117 117),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u116 Z2917 116),(R Z7205 u28 28),(R u116 Z2917 116),(R u116 Z2917 116)⟩⟩,⟨⟨(R u108 (R u80 Z585 80) 108),(R Z4812 u127 127),(R u108 (R u80 Z585 80) 108),(R u108 (R u80 Z585 80) 108)⟩,⟨(R u84 Z1428 84),(R Z5453 u127 127),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨Z2171,Z6202,Z2171,Z2171⟩,⟨Z3321,Z7707,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3823,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z864,(R Z5000 u60 60),Z864,Z864⟩,⟨Z1740,(R Z5659 u117 117),Z1740,Z1740⟩,⟨(R u57 Z2515 57),Z6756,(R u57 Z2515 57),(R u57 Z2515 57)⟩⟩,⟨⟨(R u7 Z312 7),Z4494,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),Z5260,(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨Z1898,(R (R Z5752 u60 60) u127 127),Z1898,Z1898⟩,⟨(R u116 (R u84 Z2711 84) 116),(R Z6961 u28 28),(R u116 (R u84 Z2711 84) 116),(R u116 (R u84 Z2711 84) 116)⟩⟩,⟨⟨Z462,(R Z4695 u117 117),Z462,Z462⟩,⟨Z1235,Z5368,Z1235,Z1235⟩,⟨Z2049,(R (R Z5858 u60 60) u117 117),Z2049,Z2049⟩,⟨(R u121 Z2952 121),Z7275,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z647,(R Z4847 u60 60),Z647,Z647⟩,⟨(R u93 Z1490 93),Z5485,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u107 Z2241 107),Z6390,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3378,(R Z7762 u28 28),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4010,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z903 84),(R Z5034 u60 60),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1763,(R Z5686 u127 127),Z1763,Z1763⟩,⟨(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178),Z6813,(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178),(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4546 u60 60),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1128 u94 94),Z5286,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),(R Z5777 u60 60),(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,⟨(R Z2821 u117 117),Z7030,(R Z2821 u117 117),(R Z2821 u117 117)⟩⟩,⟨⟨Z485,(R Z4723 u60 60),Z485,Z485⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),(R Z5393 u117 117),(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,⟨Z2072,Z5974,Z2072,Z2072⟩,⟨(R u57 Z3033 57),Z7539,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u7 Z722 7),Z4877,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u93 Z1580 93),(R (R Z5508 u60 60) u127 127),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u108 Z2294 108),Z6530,(R u108 Z2294 108),(R u108 Z2294 108)⟩,Z3441⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3545,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u80 Z798 80),(R (R Z4903 u60 60) u127 127),(R u80 Z798 80),(R u80 Z798 80)⟩,⟨(R u80 Z1652 80),(R Z5615 u60 60),(R u80 Z1652 80),(R u80 Z1652 80)⟩,⟨Z2411,Z6706,Z2411,Z2411⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4239 u117 117),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z1001 84),Z5196,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R (R (R Z1839 u44 44) u52 52) u164 164),Z5709,(R (R (R Z1839 u44 44) u52 52) u164 164),(R (R (R Z1839 u44 44) u52 52) u164 164)⟩,⟨(R u116 Z2645 116),Z6858,(R u116 Z2645 116),(R u116 Z2645 116)⟩⟩,⟨⟨(R u1 Z389 1),Z4639,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u71 Z1174 71),Z5317,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u7 Z1986 7),(R Z5826 u60 60),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R Z2877 u117 117) u127 127),Z7138,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨Z546,Z4791,Z546,Z546⟩,⟨Z1389,(R (R Z5414 u117 117) u127 127),Z1389,Z1389⟩,⟨(R u121 (R u107 Z2123 107) 121),Z6078,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R (R (R Z3235 u61 61) u64 64) u191 191),(R Z7644 u28 28),(R (R (R Z3235 u61 61) u64 64) u191 191),(R (R (R Z3235 u61 61) u64 64) u191 191)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3651,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u1 Z821 1),Z4949,(R u1 Z821 1),(R u1 Z821 1)⟩,⟨(R u65 Z1704 65),(R Z5642 u127 127),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u108 Z2485 108),Z6737,(R u108 Z2485 108),(R u108 Z2485 108)⟩⟩,⟨⟨Z289,Z4342,Z289,Z289⟩,⟨(R Z1044 u29 29),Z5244,(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R u108 Z1859 108),(R Z5737 u127 127),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u116 (R u84 Z2699 84) 116),Z6893,(R u116 (R u84 Z2699 84) 116),(R u116 (R u84 Z2699 84) 116)⟩⟩,⟨⟨Z440,(R Z4667 u60 60),Z440,Z440⟩,⟨(R u84 Z1215 84),Z5355,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u71 Z2022 71),(R Z5843 u117 117),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u116 Z2923 116),Z7220,(R u116 Z2923 116),(R u116 Z2923 116)⟩⟩,⟨⟨(R u108 (R u80 Z591 80) 108),Z4833,(R u108 (R u80 Z591 80) 108),(R u108 (R u80 Z591 80) 108)⟩,⟨Z1432,(R Z5462 u60 60),Z1432,Z1432⟩,⟨(R u108 (R u107 Z2217 107) 108),Z6250,(R u108 (R u107 Z2217 107) 108),(R u108 (R u107 Z2217 107) 108)⟩,⟨Z3326,(R Z7736 u28 28),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3866,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z884,(R Z5010 u60 60),Z884,Z884⟩,⟨Z1749,Z5665,Z1749,Z1749⟩,⟨(R u57 Z2524 57),Z6772,(R u57 Z2524 57),(R u57 Z2524 57)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4505 u60 60),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1103,Z5265,Z1103,Z1103⟩,⟨Z1919,Z5765,Z1919,Z1919⟩,⟨Z2735,Z6987,Z2735,Z2735⟩⟩,⟨⟨Z470,(R Z4702 u60 60),Z470,Z470⟩,⟨(R u121 Z1265 121),(R Z5372 u127 127),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2054,(R (R Z5862 u60 60) u127 127),Z2054,Z2054⟩,⟨(R u121 Z2957 121),(R Z7355 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R (R (R (R Z676 u16 16) u30 30) u46 46) u142 142),Z4852,(R (R (R (R Z676 u16 16) u30 30) u46 46) u142 142),(R (R (R (R Z676 u16 16) u30 30) u46 46) u142 142)⟩,⟨(R (R (R u93 Z1498 93) u94 94) u125 125),Z5491,(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R (R u93 Z1498 93) u94 94) u125 125)⟩,⟨(R u108 (R u107 Z2272 107) 108),Z6418,(R u108 (R u107 Z2272 107) 108),(R u108 (R u107 Z2272 107) 108)⟩,⟨Z3385,Z7809,Z3385,Z3385⟩⟩⟩,⟨⟨⟨Z141,Z4055,Z141,Z141⟩,⟨Z909,Z5039,Z909,Z909⟩,⟨Z1771,(R Z5692 u127 127),Z1771,Z1771⟩,⟨(R u116 Z2598 116),Z6822,(R u116 Z2598 116),(R u116 Z2598 116)⟩⟩,⟨⟨(R u7 Z335 7),Z4561,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u7 Z1137 7),(R Z5291 u127 127),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1954,(R Z5782 u127 127),Z1954,Z1954⟩,⟨Z2829,Z7061,Z2829,Z2829⟩⟩,⟨⟨Z489,(R (R Z4730 u60 60) u127 127),Z489,Z489⟩,⟨Z1328,Z5397,Z1328,Z1328⟩,⟨Z2078,(R Z5990 u28 28),Z2078,Z2078⟩,⟨(R u121 Z3059 121),(R Z7568 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u80 (R u71 Z736 71) 80),(R Z4881 u60 60),(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨(R u93 Z1591 93),Z5592,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),(R Z6546 u28 28),(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,Z3447⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3551,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u80 Z803 80),Z4931,(R u80 Z803 80),(R u80 Z803 80)⟩,⟨(R u1 Z1666 1),Z5627,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2426 u43 43),Z6718,(R Z2426 u43 43),(R Z2426 u43 43)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4251 u127 127),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u84 Z1008 84),(R Z5204 u117 117),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u108 Z1846 108),Z5714,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2652,Z6864,Z2652,Z2652⟩⟩,⟨⟨(R u1 Z401 1),(R Z4643 u60 60),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1191,Z5324,Z1191,Z1191⟩,⟨(R u7 Z1993 7),(R Z5830 u60 60),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R (R (R Z2900 u52 52) u54 54) u64 64) u184 184),Z7149,(R (R (R (R Z2900 u52 52) u54 54) u64 64) u184 184),(R (R (R (R Z2900 u52 52) u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u108 Z576 108),Z4801,(R u108 Z576 108),(R u108 Z576 108)⟩,⟨Z1393,Z5433,Z1393,Z1393⟩,⟨Z2136,Z6126,Z2136,Z2136⟩,⟨(R u126 Z3304 126),Z7668,(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3666,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u65 Z845 65),(R Z4962 u117 117),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1720,(R (R Z5648 u60 60) u117 117),Z1720,Z1720⟩,⟨(R u80 Z2490 80),Z6742,(R u80 Z2490 80),(R u80 Z2490 80)⟩⟩,⟨⟨Z293,Z4422,Z293,Z293⟩,⟨(R u93 Z1054 93),Z5251,(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨(R u116 Z1863 116),(R Z5741 u60 60),(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R u116 Z2703 116),Z6898,(R u116 Z2703 116),(R u116 Z2703 116)⟩⟩,⟨⟨Z452,(R Z4679 u117 117),Z452,Z452⟩,⟨(R u84 Z1221 84),(R Z5359 u117 117),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2035,(R (R Z5848 u60 60) u117 117),Z2035,Z2035⟩,⟨(R u57 Z2940 57),(R Z7249 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R Z625 u29 29),Z4838,(R Z625 u29 29),(R Z625 u29 29)⟩,⟨Z1436,(R Z5469 u117 117),Z1436,Z1436⟩,⟨(R u108 (R u107 Z2222 107) 108),Z6274,(R u108 (R u107 Z2222 107) 108),(R u108 (R u107 Z2222 107) 108)⟩,⟨Z3353,(R Z7745 u28 28),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3927,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z891 84),Z5016,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1755,Z5669,Z1755,Z1755⟩,⟨(R u121 Z2542 121),Z6800,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u71 Z322 71),Z4514,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1112,Z5270,Z1112,Z1112⟩,⟨(R Z1923 u117 117),Z5769,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R (R (R Z2744 u54 54) u61 61) u181 181),(R Z6996 u28 28),(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R (R Z2744 u54 54) u61 61) u181 181)⟩⟩,⟨⟨Z477,(R Z4711 u117 117),Z477,Z477⟩,⟨(R u121 (R u93 Z1274 93) 121),Z5377,(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨Z2059,(R (R Z5868 u60 60) u127 127),Z2059,Z2059⟩,⟨(R (R u121 Z2964 121) u125 125),Z7372,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u80 Z680 80),Z4860,(R u80 Z680 80),(R u80 Z680 80)⟩,⟨Z1560,(R Z5497 u60 60),Z1560,Z1560⟩,⟨(R u108 (R u107 Z2276 107) 108),Z6446,(R u108 (R u107 Z2276 107) 108),(R u108 (R u107 Z2276 107) 108)⟩,⟨Z3413,Z7826,Z3413,Z3413⟩⟩⟩,⟨⟨⟨Z163,Z4079,Z163,Z163⟩,⟨Z932,(R Z5043 u117 117),Z932,Z932⟩,⟨(R Z1790 u43 43),(R Z5696 u60 60),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨Z2611,Z6833,Z2611,Z2611⟩⟩,⟨⟨(R u7 Z341 7),Z4567,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u7 Z1145 7),Z5298,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z1962,(R Z5786 u60 60),Z1962,Z1962⟩,⟨Z2836,(R Z7097 u28 28),Z2836,Z2836⟩⟩,⟨⟨Z493,Z4745,Z493,Z493⟩,⟨(R Z1340 u94 94),(R Z5401 u60 60),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2082,Z6006,Z2082,Z2082⟩,⟨(R u116 (R u108 Z3114 108) 116),Z7583,(R u116 (R u108 Z3114 108) 116),(R u116 (R u108 Z3114 108) 116)⟩⟩,⟨⟨(R u71 Z745 71),Z4886,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R (R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64) u160 160),(R Z5597 u127 127),(R (R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64) u160 160),(R (R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2332,Z6574,Z2332,Z2332⟩,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3505,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u80 Z787 80),Z4891,(R u80 Z787 80),(R u80 Z787 80)⟩,⟨Z1639,(R Z5606 u60 60),Z1639,Z1639⟩,⟨(R (R Z2345 u110 110) u125 125),Z6618,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩⟩,⟨⟨(R u84 Z184 84),(R Z4107 u117 117),(R u84 Z184 84),(R u84 Z184 84)⟩,⟨Z943,(R Z5049 u60 60),Z943,Z943⟩,⟨(R u107 Z1808 107),(R Z5701 u127 127),(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨Z2633,(R Z6842 u28 28),Z2633,Z2633⟩⟩,⟨⟨(R u71 Z364 71),(R Z4582 u60 60),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u71 Z1161 71),(R Z5307 u117 117),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z1972 u110 110),(R Z5819 u117 117),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨Z2850,Z7121,Z2850,Z2850⟩⟩,⟨⟨(R Z519 u43 43),Z4776,(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1372,(R Z5406 u60 60),Z1372,Z1372⟩,⟨(R u57 Z2100 57),Z6034,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u126 Z3204 126),(R Z7592 u28 28),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3633,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u80 Z808 80),(R Z4936 u127 127),(R u80 Z808 80),(R u80 Z808 80)⟩,⟨(R u65 Z1692 65),Z5632,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u107 Z2440 107),Z6724,(R u107 Z2440 107),(R u107 Z2440 107)⟩⟩,⟨⟨Z268,Z4291,Z268,Z268⟩,⟨(R u84 Z1013 84),(R Z5220 u60 60),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R u116 (R u108 Z1852 108) 116),(R Z5728 u117 117),(R u116 (R u108 Z1852 108) 116),(R u116 (R u108 Z1852 108) 116)⟩,⟨Z2665,Z6885,Z2665,Z2665⟩⟩,⟨⟨(R u65 Z422 65),Z4651,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1205 u20 20),Z5345,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u71 Z2010 71),(R Z5836 u127 127),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u116 Z2910 116),Z7164,(R u116 Z2910 116),(R u116 Z2910 116)⟩⟩,⟨⟨(R u108 Z582 108),(R Z4809 u117 117),(R u108 Z582 108),(R u108 Z582 108)⟩,⟨(R u84 Z1425 84),(R Z5450 u117 117),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R (R (R (R Z2162 u44 44) u46 46) u58 58) u170 170),Z6178,(R (R (R (R Z2162 u44 44) u46 46) u58 58) u170 170),(R (R (R (R Z2162 u44 44) u46 46) u58 58) u170 170)⟩,⟨Z3318,(R Z7692 u28 28),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3754,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u65 Z854 65),(R Z4989 u60 60),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1732,Z5655,Z1732,Z1732⟩,⟨Z2507,Z6751,Z2507,Z2507⟩⟩,⟨⟨Z298,Z4482,Z298,Z298⟩,⟨Z1079,(R Z5256 u60 60),Z1079,Z1079⟩,⟨Z1893,(R (R Z5749 u117 117) u127 127),Z1893,Z1893⟩,⟨(R u116 (R u84 Z2708 84) 116),(R Z6922 u28 28),(R u116 (R u84 Z2708 84) 116),(R u116 (R u84 Z2708 84) 116)⟩⟩,⟨⟨Z459,(R Z4687 u60 60),Z459,Z459⟩,⟨(R u84 Z1226 84),Z5365,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2044,(R Z5855 u60 60),Z2044,Z2044⟩,⟨(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),Z7267,(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩⟩,⟨⟨(R u93 Z635 93),Z4844,(R u93 Z635 93),(R u93 Z635 93)⟩,⟨(R u93 Z1484 93),Z5482,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u107 Z2230 107),Z6374,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3373,(R Z7753 u28 28),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3986,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z899,Z5029,Z899,Z899⟩,⟨Z1760,(R Z5683 u117 117),Z1760,Z1760⟩,⟨(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178),Z6810,(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178),(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4539 u117 117),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R Z1124 u94 94),(R Z5275 u60 60),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z1937,Z5774,Z1937,Z1937⟩,⟨(R u126 Z2815 126),Z7017,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z482,(R (R Z4718 u117 117) u127 127),Z482,Z482⟩,⟨Z1288,Z5390,Z1288,Z1288⟩,⟨Z2069,Z5954,Z2069,Z2069⟩,⟨Z3018,(R Z7523 u28 28),Z3018,Z3018⟩⟩,⟨⟨(R u7 Z716 7),(R Z4866 u60 60),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1577 u29 29),(R (R Z5504 u60 60) u117 117),(R Z1577 u29 29),(R Z1577 u29 29)⟩,⟨(R u108 Z2281 108),Z6510,(R u108 Z2281 108),(R u108 Z2281 108)⟩,Z3427⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3521,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u80 Z795 80),(R (R Z4899 u60 60) u117 117),(R u80 Z795 80),(R u80 Z795 80)⟩,⟨(R u80 Z1649 80),Z5612,(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨Z2404,Z6642,Z2404,Z2404⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4118 u127 127),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z969,(R Z5054 u60 60),Z969,Z969⟩,⟨Z1822,(R Z5705 u60 60),Z1822,Z1822⟩,⟨(R u116 Z2642 116),Z6849,(R u116 Z2642 116),(R u116 Z2642 116)⟩⟩,⟨⟨(R u80 (R u71 Z369 71) 80),Z4623,(R u80 (R u71 Z369 71) 80),(R u80 (R u71 Z369 71) 80)⟩,⟨(R u71 Z1169 71),(R Z5311 u127 127),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z1977,Z5823,Z1977,Z1977⟩,⟨(R Z2874 u117 117),(R Z7130 u28 28),(R Z2874 u117 117),(R Z2874 u117 117)⟩⟩,⟨⟨(R u107 Z535 107),Z4787,(R u107 Z535 107),(R u107 Z535 107)⟩,⟨Z1379,(R Z5411 u127 127),Z1379,Z1379⟩,⟨(R u121 Z2117 121),(R Z6062 u28 28),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R (R Z3232 u61 61) u64 64) u191 191),Z7607,(R (R (R Z3232 u61 61) u64 64) u191 191),(R (R (R Z3232 u61 61) u64 64) u191 191)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3645,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u1 Z814 1),Z4946,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1700 65),(R Z5639 u117 117),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R (R (R (R Z2477 u16 16) u44 44) u46 46) u64 64) u176 176),Z6731,(R (R (R (R (R Z2477 u16 16) u44 44) u46 46) u64 64) u176 176),(R (R (R (R (R Z2477 u16 16) u44 44) u46 46) u64 64) u176 176)⟩⟩,⟨⟨Z286,(R Z4306 u60 60),Z286,Z286⟩,⟨(R u84 Z1017 84),Z5239,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u116 Z1856 116),Z5732,(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R u116 (R u84 Z2696 84) 116),Z6890,(R u116 (R u84 Z2696 84) 116),(R u116 (R u84 Z2696 84) 116)⟩⟩,⟨⟨(R u65 Z430 65),Z4663,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1210,(R Z5351 u127 127),Z1210,Z1210⟩,⟨(R u71 Z2018 71),Z5840,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2920,Z7208,Z2920,Z2920⟩⟩,⟨⟨(R u108 Z587 108),Z4826,(R u108 Z587 108),(R u108 Z587 108)⟩,⟨(R u84 Z1429 84),Z5454,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u108 Z2177 108),Z6206,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z3322,Z7713,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3824,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z869,Z5006,Z869,Z869⟩,⟨Z1743,(R Z5661 u60 60),Z1743,Z1743⟩,⟨(R u57 Z2516 57),Z6757,(R u57 Z2516 57),(R u57 Z2516 57)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4498 u117 117),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),Z5261,(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨Z1899,Z5761,Z1899,Z1899⟩,⟨(R u116 (R u84 Z2712 84) 116),(R Z6972 u28 28),(R u116 (R u84 Z2712 84) 116),(R u116 (R u84 Z2712 84) 116)⟩⟩,⟨⟨Z464,Z4698,Z464,Z464⟩,⟨(R u57 Z1239 57),(R Z5369 u117 117),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2050,(R (R Z5859 u117 117) u127 127),Z2050,Z2050⟩,⟨(R u121 Z2953 121),(R Z7322 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z652,(R Z4848 u127 127),Z652,Z652⟩,⟨(R (R (R u93 Z1495 93) u94 94) u125 125),(R Z5486 u60 60),(R (R (R u93 Z1495 93) u94 94) u125 125),(R (R (R u93 Z1495 93) u94 94) u125 125)⟩,⟨(R u108 (R u107 Z2269 107) 108),Z6398,(R u108 (R u107 Z2269 107) 108),(R u108 (R u107 Z2269 107) 108)⟩,⟨Z3380,Z7769,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4022,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z904 84),Z5036,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1764,Z5687,Z1764,Z1764⟩,⟨(R u116 Z2587 116),Z6818,(R u116 Z2587 116),(R u116 Z2587 116)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4547 u60 60),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1129,(R Z5288 u117 117),Z1129,Z1129⟩,⟨(R (R (R Z1950 u46 46) u54 54) u166 166),(R Z5778 u127 127),(R (R (R Z1950 u46 46) u54 54) u166 166),(R (R (R Z1950 u46 46) u54 54) u166 166)⟩,⟨Z2825,Z7045,Z2825,Z2825⟩⟩,⟨⟨Z486,(R Z4724 u60 60),Z486,Z486⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z5394,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2075,Z5978,Z2075,Z2075⟩,⟨(R u121 (R u107 Z3047 107) 121),Z7541,(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R u7 Z723 7),Z4878,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u93 Z1581 93),Z5587,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2295,(R Z6534 u28 28),Z2295,Z2295⟩,Z3443⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3546,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u80 Z799 80),Z4921,(R u80 Z799 80),(R u80 Z799 80)⟩,⟨(R Z1654 u94 94),(R Z5616 u127 127),(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨Z2415,Z6713,Z2415,Z2415⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4246 u60 60),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u116 (R u84 Z1003 84) 116),Z5197,(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨(R (R (R Z1843 u44 44) u52 52) u164 164),Z5710,(R (R (R Z1843 u44 44) u52 52) u164 164),(R (R (R Z1843 u44 44) u52 52) u164 164)⟩,⟨(R u116 Z2646 116),Z6860,(R u116 Z2646 116),(R u116 Z2646 116)⟩⟩,⟨⟨(R u1 Z392 1),Z4640,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u71 Z1175 71),Z5319,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u7 Z1987 7),(R Z5827 u127 127),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2878,Z7140,Z2878,Z2878⟩⟩,⟨⟨Z548,Z4793,Z548,Z548⟩,⟨Z1390,(R Z5415 u60 60),Z1390,Z1390⟩,⟨(R u121 (R u107 Z2125 107) 121),Z6082,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u126 Z3301 126),(R Z7645 u28 28),(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3661,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u1 Z823 1),(R Z4950 u60 60),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1706,Z5644,Z1706,Z1706⟩,⟨(R u108 Z2486 108),(R Z6738 u28 28),(R u108 Z2486 108),(R u108 Z2486 108)⟩⟩,⟨⟨Z290,Z4358,Z290,Z290⟩,⟨Z1046,(R Z5245 u60 60),Z1046,Z1046⟩,⟨(R u116 Z1860 116),Z5738,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u116 Z2700 116),Z6894,(R u116 Z2700 116),(R u116 Z2700 116)⟩⟩,⟨⟨Z443,(R Z4670 u127 127),Z443,Z443⟩,⟨Z1217,Z5356,Z1217,Z1217⟩,⟨(R u71 Z2023 71),(R Z5845 u60 60),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2924,Z7222,Z2924,Z2924⟩⟩,⟨⟨Z599,(R Z4834 u117 117),Z599,Z599⟩,⟨Z1433,Z5465,Z1433,Z1433⟩,⟨(R u108 (R u107 Z2219 107) 108),(R Z6254 u28 28),(R u108 (R u107 Z2219 107) 108),(R u108 (R u107 Z2219 107) 108)⟩,⟨Z3328,(R Z7741 u28 28),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3868,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z885 u20 20),(R Z5011 u127 127),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1750,Z5666,Z1750,Z1750⟩,⟨(R u57 Z2525 57),(R Z6796 u28 28),(R u57 Z2525 57),(R u57 Z2525 57)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4506 u60 60),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1105,(R Z5266 u60 60),Z1105,Z1105⟩,⟨(R Z1920 u117 117),(R Z5766 u60 60),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R (R (R Z2740 u54 54) u61 61) u181 181),(R Z6993 u28 28),(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R (R Z2740 u54 54) u61 61) u181 181)⟩⟩,⟨⟨Z472,(R Z4703 u60 60),Z472,Z472⟩,⟨(R u121 (R u93 Z1268 93) 121),Z5374,(R u121 (R u93 Z1268 93) 121),(R u121 (R u93 Z1268 93) 121)⟩,⟨Z2055,(R (R Z5864 u60 60) u117 117),Z2055,Z2055⟩,⟨(R u121 Z2961 121),(R Z7357 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),Z4853,(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨(R (R u93 Z1499 93) u125 125),(R Z5492 u60 60),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u108 (R u107 Z2273 107) 108),Z6422,(R u108 (R u107 Z2273 107) 108),(R u108 (R u107 Z2273 107) 108)⟩,⟨Z3386,Z7818,Z3386,Z3386⟩⟩⟩,⟨⟨⟨Z156,Z4058,Z156,Z156⟩,⟨Z910,(R Z5040 u60 60),Z910,Z910⟩,⟨(R Z1787 u43 43),Z5693,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R u116 Z2599 116),(R Z6829 u28 28),(R u116 Z2599 116),(R u116 Z2599 116)⟩⟩,⟨⟨(R u7 Z337 7),Z4562,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u7 Z1139 7),Z5292,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1956,(R Z5783 u117 117),Z1956,Z1956⟩,⟨Z2830,Z7088,Z2830,Z2830⟩⟩,⟨⟨Z490,(R (R Z4731 u60 60) u127 127),Z490,Z490⟩,⟨(R Z1336 u94 94),Z5398,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2079,Z5994,Z2079,Z2079⟩,⟨(R u121 (R u107 Z3060 107) 121),Z7577,(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨(R u80 (R u71 Z739 71) 80),(R Z4882 u127 127),(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨(R Z1604 u127 127),(R Z5594 u117 117),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),(R Z6550 u28 28),(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩,Z3449⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3606,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u80 Z804 80),Z4932,(R u80 Z804 80),(R u80 Z804 80)⟩,⟨(R u1 Z1668 1),(R Z5628 u117 117),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u107 Z2428 107),Z6720,(R u107 Z2428 107),(R u107 Z2428 107)⟩⟩,⟨⟨Z247,Z4266,Z247,Z247⟩,⟨(R u116 (R u84 Z1009 84) 116),(R Z5206 u60 60),(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨(R u116 Z1847 116),(R Z5715 u60 60),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨Z2655,Z6866,Z2655,Z2655⟩⟩,⟨⟨(R u1 Z402 1),(R Z4644 u60 60),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1197,(R Z5325 u60 60),Z1197,Z1197⟩,⟨(R u7 Z1995 7),(R Z5832 u117 117),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R (R Z2902 u54 54) u64 64) u184 184),Z7152,(R (R (R Z2902 u54 54) u64 64) u184 184),(R (R (R Z2902 u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u80 Z577 80),Z4802,(R u80 Z577 80),(R u80 Z577 80)⟩,⟨Z1421,Z5435,Z1421,Z1421⟩,⟨Z2145,(R Z6130 u28 28),Z2145,Z2145⟩,⟨(R u126 Z3305 126),Z7677,(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3670,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u65 Z847 65),(R Z4964 u60 60),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1723,(R (R Z5649 u117 117) u127 127),Z1723,Z1723⟩,⟨(R u108 Z2497 108),Z6743,(R u108 Z2497 108),(R u108 Z2497 108)⟩⟩,⟨⟨Z294,Z4459,Z294,Z294⟩,⟨(R u93 Z1060 93),Z5252,(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨(R u116 (R u108 Z1864 108) 116),(R Z5742 u127 127),(R u116 (R u108 Z1864 108) 116),(R u116 (R u108 Z1864 108) 116)⟩,⟨(R u116 Z2704 116),Z6900,(R u116 Z2704 116),(R u116 Z2704 116)⟩⟩,⟨⟨Z453,Z4682,Z453,Z453⟩,⟨Z1222,Z5360,Z1222,Z1222⟩,⟨Z2036,(R (R Z5849 u117 117) u127 127),Z2036,Z2036⟩,⟨(R u57 Z2941 57),(R Z7250 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u93 Z628 93),Z4839,(R u93 Z628 93),(R u93 Z628 93)⟩,⟨(R u84 Z1437 84),Z5470,(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R u108 (R u107 Z2223 107) 108),Z6350,(R u108 (R u107 Z2223 107) 108),(R u108 (R u107 Z2223 107) 108)⟩,⟨Z3355,(R Z7747 u28 28),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3931,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z892 84),(R Z5017 u117 117),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1756,(R Z5670 u60 60),Z1756,Z1756⟩,⟨(R u121 Z2547 121),Z6801,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u71 Z324 71),Z4523,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1114,Z5271,Z1114,Z1114⟩,⟨Z1924,(R Z5770 u117 117),Z1924,Z1924⟩,⟨(R (R Z2745 u61 61) u181 181),(R Z7000 u28 28),(R (R Z2745 u61 61) u181 181),(R (R Z2745 u61 61) u181 181)⟩⟩,⟨⟨Z478,(R (R Z4713 u60 60) u117 117),Z478,Z478⟩,⟨(R u121 Z1276 121),(R Z5378 u117 117),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2062,(R (R Z5869 u60 60) u117 117),Z2062,Z2062⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7383,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z683,Z4862,Z683,Z683⟩,⟨Z1562,(R Z5498 u127 127),Z1562,Z1562⟩,⟨(R u108 (R u107 Z2277 107) 108),(R Z6494 u28 28),(R u108 (R u107 Z2277 107) 108),(R u108 (R u107 Z2277 107) 108)⟩,⟨Z3418,Z7834,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4082,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z935,Z5044,Z935,Z935⟩,⟨(R Z1791 u43 43),(R Z5697 u127 127),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2613,Z6834,Z2613,Z2613⟩⟩,⟨⟨(R u7 Z344 7),(R Z4574 u117 117),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u7 Z1146 7),(R Z5299 u117 117),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z1963,(R Z5787 u127 127),Z1963,Z1963⟩,⟨Z2838,Z7100,Z2838,Z2838⟩⟩,⟨⟨Z496,(R Z4747 u117 117),Z496,Z496⟩,⟨Z1341,(R Z5402 u127 127),Z1341,Z1341⟩,⟨Z2083,Z6010,Z2083,Z2083⟩,⟨(R u108 Z3116 108),(R Z7588 u28 28),(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R u71 Z746 71),(R Z4887 u60 60),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R (R (R (R Z1630 u16 16) u30 30) u64 64) u160 160),Z5598,(R (R (R (R Z1630 u16 16) u30 30) u64 64) u160 160),(R (R (R (R Z1630 u16 16) u30 30) u64 64) u160 160)⟩,⟨Z2336,Z6582,Z2336,Z2336⟩,Z3498⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37711 ok37711)
