import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1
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
private def s18539 : Store4 := (node (node (node (node (node (node (lf 1106053) (lf 1008905279020417076) (lf 1106053) (lf 1106053)) (node (lf 12148056213) (lf 8191075019440519381000) (lf 12148056213) (lf 12148056213)) (lf 136905372803301) (lf 900814492534374444)) (node (node (lf 10537345173) (lf 1116998268757737530) (lf 10537345173) (lf 10537345173)) (node (lf 14161584323) (lf 104465014292542) (lf 14161584323) (lf 14161584323)) (lf 8121147479) (lf 131954281152576)) (node (node (lf 53330676293661) (lf 1026943867457142880) (lf 53330676293661) (lf 53330676293661)) (node (lf 114362766885004) (lf 1044942875756363798) (lf 114362766885004) (lf 114362766885004)) (lf 3244321) (lf 8264952076524132401176)) (node (node (lf 1044931881714614408) (lf 138001998233670) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 6510338135) (lf 127556906369086) (lf 6510338135) (lf 6510338135)) (lf 3449251) (lf 1026906483658801180))) (node (node (node (lf 13221666949) (lf 8412724202890844700724) (lf 13221666949) (lf 13221666949)) (node (lf 1482905) (lf 7674638242969750470664) (lf 1482905) (lf 1482905)) (lf 1957999) (lf 1035926879402246196)) (node (node (lf 13745439023113) (lf 136347495645242) (lf 13745439023113) (lf 13745439023113)) (node (lf 13490495621) (lf 7305586274501646270484) (lf 13490495621) (lf 13490495621)) (lf 25233924214) (lf 131955757547606)) (node (node (lf 8265006124671624741008) (lf 1130507969201946632) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 184724396580936) (lf 130853293473902) (lf 184724396580936) (lf 184724396580936)) (lf 3522869) (lf 83569997725720)) (node (node (lf 8707709976289488486564) (lf 16846225610) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 17248821457) (lf 14362402902) (lf 963856089278496796))) (node (node (node (lf 1187975) (lf 8855301946572114755638) (lf 1187975) (lf 1187975)) (node (lf 864795044384964764) (lf 1044949471886704648) (lf 864795044384964764) (lf 864795044384964764)) (lf 132507192074449) (lf 126456051843126)) (node (node (lf 10604478619) (lf 105560230543424) (lf 10604478619) (lf 10604478619)) (node (lf 8486466157489704943750) (lf 909831588266098708) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 210014640652350) (lf 131956428636256)) (node (node (lf 125905692565667) (lf 137999045279766) (lf 125905692565667) (lf 125905692565667)) (node (lf 52232641372183) (lf 7305793446681575456800) (lf 52232641372183) (lf 52232641372183)) (lf 3547567) (lf 9150620972045170425880)) (node (node (lf 167133284016172) (lf 5534689829625983565832) (lf 167133284016172) (lf 167133284016172)) (lf 195719848542276) (lf 109961363914776) (lf 7896026213243641315372))) (node (node (node (lf 14026940553) (lf 1116992771199811638) (lf 14026940553) (lf 14026940553)) (node (lf 175926222913568) (lf 1071939184082403350) (lf 175926222913568) (lf 175926222913568)) (lf 679987) (lf 9060565050)) (node (node (lf 846764701413228692) (lf 1117002666804461640) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 13490495625) (lf 6493974572352735019030) (lf 13490495625) (lf 13490495625)) (lf 3211529) (lf 6641530511643681980440)) (node (node (lf 15503515811) (lf 138001998102598) (lf 15503515811) (lf 15503515811)) (node (lf 1843401) (lf 891817191233077310) (lf 1843401) (lf 1843401)) (lf 3359083) (lf 819740897981153308)) (node (node (lf 3959857203) (lf 7305586267904576503816) (lf 3959857203) (lf 3959857203)) (lf 131407143526599) (lf 10469457948) (lf 94565114265644)))) (node (node (node (node (lf 1335431) (lf 7896071253637961613364) (lf 1335431) (lf 1335431)) (node (lf 11437512784544503578646) (lf 7674584199774221926408) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 16175145161) (lf 11543593004)) (node (node (lf 12147925125) (lf 1026930672914726970) (lf 12147925125) (lf 12147925125)) (node (lf 15235342531) (lf 130853293359214) (lf 15235342531) (lf 15235342531)) (lf 974903) (lf 109960223211592)) (node (node (lf 106113677910173) (lf 9150666049822886068324) (lf 106113677910173) (lf 106113677910173)) (node (lf 14027448523) (lf 8191246163922941165590) (lf 14027448523) (lf 14027448523)) (lf 3260711) (lf 9150395792063801491480)) (node (node (lf 11678343330) (lf 16846225578) (lf 11678343330) (lf 11678343330)) (node (lf 123160269340830) (lf 8191246189211708604484) (lf 123160269340830) (lf 123160269340830)) (lf 3187075) (lf 1116978477548388380))) (node (node (node (lf 1630343) (lf 900819985864540214) (lf 1630343) (lf 1630343)) (node (lf 2039961) (lf 1044939576281907208) (lf 2039961) (lf 2039961)) (lf 7449960551) (lf 1116991672695062580)) (node (node (lf 1261021641035644936) (lf 1080989262411497530) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 15369543813) (lf 999883789604470804) (lf 15369543813) (lf 15369543813)) (lf 17249018089) (lf 15301640282)) (node (node (lf 15235063971) (lf 1130525561388253192) (lf 15235063971) (lf 15235063971)) (node (lf 8855446076609906933904) (lf 936857584479633478) (lf 8855446076609906933904) (lf 8855446076609906933904)) (lf 3506487) (lf 9150449835259330035736)) (node (node (lf 8707709976289488437388) (lf 84671791693832) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 1859683) (lf 1106026) (lf 1008892085552283676))) (node (node (node (lf 1302663) (lf 8265042165009354391606) (lf 1302663) (lf 1302663)) (node (lf 4362592311) (lf 1071984263790706696) (lf 4362592311) (lf 4362592311)) (lf 141303419314385) (lf 136351656640566)) (node (node (lf 2214830101) (lf 1008911876761583680) (lf 2214830101) (lf 2214830101)) (node (lf 44535120453641) (lf 7674728321559367811092) (lf 44535120453641) (lf 44535120453641)) (lf 17248952545) (lf 131956697071716)) (node (node (lf 15369347237) (lf 1130507970141470742) (lf 15369347237) (lf 15369347237)) (node (lf 12618104419007622332438) (lf 1044942876427452448) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 3457353) (lf 6715389547731715719196)) (node (node (lf 132503030849709) (lf 7305577260705321746440) (lf 132503030849709) (lf 132503030849709)) (lf 1062977070778040516) (lf 123155503644696) (lf 900814488306401324))) (node (node (node (lf 10134659219) (lf 1026920777712959542) (lf 10134659219) (lf 10134659219)) (node (lf 17248559295) (lf 13557252236) (lf 17248559295) (lf 17248559295)) (lf 2023635) (lf 16643981370)) (node (node (lf 10805829787) (lf 1117002666804592712) (lf 10805829787) (lf 10805829787)) (node (lf 13826089154) (lf 8191075027137100775446) (lf 13826089154) (lf 13826089154)) (lf 3178773) (lf 8412417942723020161048)) (node (node (lf 127005875364007) (lf 16846225562) (lf 127005875364007) (lf 127005875364007)) (node (lf 1646745) (lf 127556100898878) (lf 1646745) (lf 1646745)) (lf 3539307) (lf 819740900128636956)) (node (node (lf 12148170899) (lf 1044917586049024008) (lf 12148170899) (lf 12148170899)) (lf 9076870068535266394310) (lf 117658213859356) (lf 1035922479409578028)))) (node (node (node (node (lf 1597603) (lf 8412616116499787612212) (lf 1597603) (lf 1597603)) (node (lf 9076653868811560468630) (lf 7674593206973476683784) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 24294309995) (lf 100067638165556)) (node (node (lf 152837887819799) (lf 1008923970718318650) (lf 152837887819799) (lf 152837887819799)) (node (lf 1613893) (lf 127556100653118) (lf 1613893) (lf 1613893)) (lf 16712130791) (lf 109960223342664)) (node (node (lf 123705863938201) (lf 1117024657037197418) (lf 123705863938201) (lf 123705863938201)) (node (lf 13893198023) (lf 1044957169407737878) (lf 13893198023) (lf 13893198023)) (lf 3457325) (lf 8412535036313332006936)) (node (node (lf 97318390292621) (lf 1130534360165761072) (lf 97318390292621) (lf 97318390292621)) (node (lf 1843297) (lf 127556906434630) (lf 1843297) (lf 1843297)) (lf 3383707) (lf 8265006121918684200988))) (node (node (node (lf 17717329929) (lf 1035927976698921014) (lf 17717329929) (lf 17717329929)) (node (lf 21072691259) (lf 909835985507368968) (lf 21072691259) (lf 21072691259)) (lf 131957436235950) (lf 105565330604086)) (node (node (lf 88520954912905) (lf 136347495776314) (lf 88520954912905) (lf 88520954912905)) (node (lf 179227241136199) (lf 7674566191972782178324) (lf 179227241136199) (lf 179227241136199)) (lf 2056429) (lf 868442)) (node (node (lf 12013887651) (lf 16845717644) (lf 12013887651) (lf 12013887651)) (node (lf 1728707) (lf 8191102054232423186464) (lf 1728707) (lf 1728707)) (lf 3473723) (lf 1116976278525394968)) (node (node (lf 11745452199) (lf 93467884716040) (lf 11745452199) (lf 11745452199)) (lf 15504023779) (lf 94568200896536) (lf 1080949679992946716))) (node (node (node (lf 1695903) (lf 8412679167994082541622) (lf 1695903) (lf 1695903)) (node (lf 105565935550622) (lf 936830095749414932) (lf 105565935550622) (lf 105565935550622)) (lf 9445818464107210014896) (lf 117656804573242)) (node (node (lf 103914654638235) (lf 8855464081656258527296) (lf 103914654638235) (lf 103914654638235)) (node (lf 1477224663142154248) (lf 1044943975133790228) (lf 1477224663142154248) (lf 1477224663142154248)) (lf 3187075) (lf 1080990363466727526)) (node (node (lf 99517413499013) (lf 1130517865746268182) (lf 99517413499013) (lf 99517413499013)) (node (lf 1843415) (lf 936859783905542176) (lf 1843415) (lf 1843415)) (lf 3490139) (lf 8264916049926136627228)) (node (node (lf 16174686381) (lf 1044916486537379848) (lf 16174686381) (lf 16174686381)) (lf 1892455) (lf 10201415704) (lf 1080958476085575724))) (node (node (node (lf 7748434236364146507923) (lf 1080963973644107830) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 106115557105825) (lf 891800696545394720) (lf 106115557105825) (lf 106115557105825)) (lf 2056371) (lf 105562176700480)) (node (node (lf 10671579287) (lf 8855464093750886432854) (lf 10671579287) (lf 10671579287)) (node (lf 15906463941) (lf 8191102048734865047574) (lf 15906463941) (lf 15906463941)) (lf 3227927) (lf 8412490000317058220056)) (node (node (lf 1368201) (lf 1130512368859136032) (lf 1368201) (lf 1368201)) (node (lf 1117015867253129368) (lf 7305793455477668479024) (lf 1117015867253129368) (lf 1117015867253129368)) (lf 3457393) (lf 819740901202378780)) (node (node (lf 1482805) (lf 111061010284552) (lf 1482805) (lf 1482805)) (lf 9076870068535266164902) (lf 10469851164) (lf 8264961099116549947444)))) (node (node (node (node (lf 13221568645) (lf 8265105214304626065460) (lf 13221568645) (lf 13221568645)) (node (lf 1499289) (lf 891806193835098120) (lf 1499289) (lf 1499289)) (lf 16175177901) (lf 963869285364187188)) (node (node (lf 6715326495144419672198) (lf 125351037190202) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 15369543875) (lf 936857583540109382) (lf 15369543875) (lf 15369543875)) (lf 16577650871) (lf 123159664394326)) (node (node (lf 123708011454617) (lf 1130491476527284232) (lf 123708011454617) (lf 123708011454617)) (node (lf 16040714439) (lf 104465014407230) (lf 16040714439) (lf 16040714439)) (lf 3309873) (lf 864774695634288664)) (node (node (lf 103915728511117) (lf 138004280098878) (lf 103915728511117) (lf 103915728511117)) (node (lf 15101321425) (lf 1071984269562069086) (lf 15101321425) (lf 15101321425)) (lf 3539327) (lf 8855301932278463594524))) (node (node (node (lf 10537246853) (lf 7896071254737473241142) (lf 10537246853) (lf 10537246853)) (node (lf 12953559197) (lf 936859782294929416) (lf 12953559197) (lf 12953559197)) (lf 62129856716849) (lf 1008906381149601846)) (node (node (lf 10805780617) (lf 8412679173491640680512) (lf 10805780617) (lf 10805780617)) (node (lf 7896134315035445444742) (lf 7674593213570546450452) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 1941693) (lf 1035951068658057312)) (node (node (lf 55528894341157) (lf 138004682342510) (lf 55528894341157) (lf 55528894341157)) (node (lf 1613973) (lf 7231916398394055458848) (lf 1613973) (lf 1613973)) (lf 3408193) (lf 1026904285038542872)) (node (node (lf 16040583343) (lf 936825697434468360) (lf 16040583343) (lf 16040583343)) (lf 15504007331) (lf 10201022488) (lf 7379508371979579588652))) (node (node (node (lf 10805715085) (lf 1008906378532306998) (lf 10805715085) (lf 10805715085)) (node (lf 1581121) (lf 891795198987255830) (lf 1581121) (lf 1581121)) (lf 9445818463007429755056) (lf 15033172026)) (node (node (lf 88521223348365) (lf 9150620994035402981440) (lf 88521223348365) (lf 88521223348365)) (node (lf 14027399367) (lf 882790199426842646) (lf 14027399367) (lf 14027399367)) (lf 3482023) (lf 136348502524010)) (node (node (lf 1368103) (lf 16845717658) (lf 1368103) (lf 1368103)) (node (lf 15101255881) (lf 7674737338654227218470) (lf 15101255881) (lf 15101255881)) (lf 3514795) (lf 810733698726395932)) (node (node (lf 132504104607889) (lf 765694409152053256) (lf 132504104607889) (lf 132504104607889)) (lf 128108608643271) (lf 94568469331996) (lf 8412679162496524402732))) (node (node (node (lf 151736094523413) (lf 105559156588602) (lf 151736094523413) (lf 151736094523413)) (node (lf 141300197630113) (lf 93469629579302) (lf 141300197630113) (lf 141300197630113)) (lf 1126035161941164210) (lf 1035933476472012864)) (node (node (lf 14966841503) (lf 123152416637018) (lf 14966841503) (lf 14966841503)) (node (lf 14027366541) (lf 7305793441184017317910) (lf 14027366541) (lf 14027366541)) (lf 3424537) (lf 7084360455804573614104)) (node (node (lf 1908901) (lf 1130512369261789222) (lf 1908901) (lf 1908901)) (node (lf 794653) (lf 1044942878440718398) (lf 794653) (lf 794653)) (lf 3252619) (lf 900805692213379100)) (node (node (lf 169328347742228) (lf 7231844327605877866504) (lf 169328347742228) (lf 169328347742228)) (lf 15638257893) (lf 98967589650476) (lf 8855256909476329340980))))) (node (node (node (node (node (lf 1335429) (lf 1035926877187293236) (lf 1335429) (lf 1335429)) (node (lf 846776247694688404) (lf 1044923083607244808) (lf 846776247694688404) (lf 846776247694688404)) (lf 132506789388489) (lf 963864887317676076)) (node (node (lf 12147957909) (lf 963880277192015930) (lf 12147957909) (lf 12147957909)) (node (lf 15235326147) (lf 108863060803654) (lf 15235326147) (lf 15235326147)) (lf 8121147447) (lf 1116998269764829248)) (node (node (lf 53330676293657) (lf 8855473108646722584676) (lf 53330676293657) (lf 53330676293657)) (node (lf 129756332376204) (lf 8781532967083465801750) (lf 129756332376204) (lf 129756332376204)) (lf 3277089) (lf 8412526029114077249560)) (node (node (lf 95669055742114) (lf 16845979818) (lf 95669055742114) (lf 95669055742114)) (node (lf 6376087639) (lf 1044949475510583358) (lf 6376087639) (lf 6376087639)) (lf 3473785) (lf 1035913683047759900))) (node (node (node (lf 1122439) (lf 8486511179185817124916) (lf 1122439) (lf 1122439)) (node (lf 2039989) (lf 7231979435594699227144) (lf 2039989) (lf 2039989)) (lf 62129856929895) (lf 126455917625396)) (node (node (lf 18143619768329) (lf 1026943867054456890) (lf 18143619768329) (lf 18143619768329)) (node (lf 125907571875973) (lf 7674521155976508391444) (lf 125907571875973) (lf 125907571875973)) (lf 25233924214) (lf 1117010364392734806)) (node (node (lf 8265006124671490523280) (lf 1130512367248523272) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 16174948553) (lf 111063426351166) (lf 16174948553) (lf 16174948553)) (lf 3359031) (lf 7896071238244798824472)) (node (node (lf 8707655931444491223180) (lf 138004280361054) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 15101206689) (lf 15033491552) (lf 85769021243420))) (node (node (node (lf 1302673) (lf 9150449851752004452406) (lf 1302673) (lf 1302673)) (node (lf 1564735) (lf 8781587002582412951560) (lf 1564735) (lf 1564735)) (lf 141303419363537) (lf 12214681654)) (node (node (lf 10470252690) (lf 1080969471202115648) (lf 10470252690) (lf 10470252690)) (node (lf 1646665) (lf 7674701299961603538964) (lf 1646665) (lf 1646665)) (lf 210014640521278) (lf 136354475212896)) (node (node (lf 125906229436579) (lf 1130491477466808342) (lf 125906229436579) (lf 125906229436579)) (node (lf 65426780905495) (lf 909834887606337568) (lf 65426780905495) (lf 65426780905495)) (lf 3162439) (lf 1080947480969691160)) (node (node (lf 167133284139057) (lf 5903624711100845686792) (lf 167133284139057) (lf 167133284139057)) (lf 195719848542244) (lf 963853892201398296) (lf 8264961094718503436332))) (node (node (node (lf 11879587985) (lf 8412724203990356328502) (lf 11879587985) (lf 11879587985)) (node (lf 12953575613) (lf 11409768588) (lf 12953575613) (lf 12953575613)) (lf 1666396739890462770) (lf 868410)) (node (node (lf 846764701413228684) (lf 9150593976835685220424) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 15638077641) (lf 7231844335302459260950) (lf 15638077641) (lf 15638077641)) (lf 3227913) (lf 7895909108658213191704)) (node (node (lf 12282355879) (lf 16845979802) (lf 12282355879) (lf 12282355879)) (node (lf 2040033) (lf 111063426482238) (lf 2040033) (lf 2040033)) (lf 3391851) (lf 7084369465202851627036)) (node (node (lf 3959873587) (lf 909809597227909128) (lf 3959873587) (lf 3959873587)) (lf 127008828350631) (lf 105563585773596) (lf 1116987273641672748)))) (node (node (node (node (lf 1597575) (lf 864790090541957172) (lf 1597575) (lf 1597575)) (node (lf 11437512780695877238806) (lf 8781388844198808289288) (lf 11437512780695877238806) (lf 11437512780695877238806)) (lf 9150666052579048063176) (lf 1116987274648551468)) (node (node (lf 6641530511650192507012) (lf 109958276907066) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 14161633475) (lf 891809492638416944) (lf 14161633475) (lf 14161633475)) (lf 7986798679) (lf 1008916276754251848)) (node (node (lf 123705863954589) (lf 1080990361923174502) (lf 123705863954589) (lf 123705863954589)) (node (lf 14027448519) (lf 1044943975268007958) (lf 14027448519) (lf 14027448519)) (lf 3309863) (lf 819738698957897752)) (node (node (lf 1417261) (lf 138004682588270) (lf 1417261) (lf 1417261)) (node (lf 123160269275294) (lf 1044943978355015748) (lf 123160269275294) (lf 123160269275294)) (lf 3219847) (lf 7379562406379015110684))) (node (node (node (lf 1122313) (lf 100061598400566) (lf 1122313) (lf 1122313)) (node (lf 1116998272919437464) (lf 8191237149027105013768) (lf 1116998272919437464) (lf 1116998272919437464)) (lf 132507192058063) (lf 136351522422836)) (node (node (lf 1261025489527685128) (lf 126450951569466) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 1630279) (lf 6125039689778361270292) (lf 1630279) (lf 1630279)) (lf 2105593) (lf 126452897726554)) (node (node (lf 11476983971) (lf 138004279656456) (lf 11476983971) (lf 11476983971)) (node (lf 1728595) (lf 999907979262935110) (lf 1728595) (lf 1728595)) (lf 3359035) (lf 9150485864056349065240)) (node (node (lf 11879702699) (lf 720652915320291336) (lf 11879702699) (lf 11879702699)) (lf 6913040483) (lf 16107233392) (lf 9150593952646429409308))) (node (node (node (lf 1433735) (lf 8412616117599299239990) (lf 1433735) (lf 1433735)) (node (lf 4228341815) (lf 882786900220870676) (lf 4228341815) (lf 4228341815)) (lf 132506789224625) (lf 12885426234)) (node (node (lf 156132798865428) (lf 9150593972437638709312) (lf 156132798865428) (lf 156132798865428)) (node (lf 44535120437257) (lf 909835986312675348) (lf 44535120437257) (lf 44535120437257)) (lf 17248952513) (lf 1117018060974129252)) (node (node (lf 12148056197) (lf 1130511268676403222) (lf 12148056197) (lf 12148056197)) (node (lf 12618104422856248573974) (lf 7674737335355692335136) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 3244369) (lf 774704901707366428)) (node (node (lf 132504104607919) (lf 909808497716264968) (lf 132504104607919) (lf 132504104607919)) (lf 1062977070778040484) (lf 1026904286984699928) (lf 1008900880973905964))) (node (node (node (lf 10403094675) (lf 8855464076158700388406) (lf 10403094675) (lf 10403094675)) (node (lf 106115691323553) (lf 122056126595166) (lf 106115691323553) (lf 106115691323553)) (lf 2023603) (lf 900825487650652224)) (node (node (lf 10805829783) (lf 9150666034429723279432) (lf 10805829783) (lf 10805829783)) (node (lf 14027415749) (lf 1044923084546768918) (lf 14027415749) (lf 14027415749)) (lf 3195157) (lf 702645111867277336)) (node (node (lf 1368229) (lf 138004682457198) (lf 1368229) (lf 1368229)) (node (lf 2039961) (lf 891820489767960644) (lf 2039961) (lf 2039961)) (lf 3285391) (lf 8264961085922410414108)) (node (node (lf 12282388643) (lf 720660611901685768) (lf 12282388643) (lf 12282388643)) (lf 9076870068535266394278) (lf 10469720092) (lf 7379517383576880857140)))) (node (node (node (node (lf 873787397950718084) (lf 8855337974269622157364) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 12953510069) (lf 8191102041038283653128) (lf 12953510069) (lf 12953510069)) (lf 24294285410) (lf 12080070708)) (node (node (lf 152837888065559) (lf 1026938369496236090) (lf 152837888065559) (lf 152837888065559)) (node (lf 13490495683) (lf 891820487754694724) (lf 13490495683) (lf 13490495683)) (lf 16712130775) (lf 1080973870792310856)) (node (node (lf 106113677893777) (lf 137998105640968) (lf 106113677893777) (lf 106113677893777)) (node (lf 14966972619) (lf 93469227040800) (lf 14966972619) (lf 14966972619)) (lf 3522861) (lf 8486322012608304431128)) (node (node (lf 95119232770189) (lf 1130512370872401982) (lf 95119232770189) (lf 95119232770189)) (node (lf 6510338081) (lf 8191291226307494019142) (lf 6510338081) (lf 6510338081)) (lf 3408255) (lf 8412580074508629049372))) (node (node (node (lf 7379382255801213173892) (lf 100062672142390) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 21072666674) (lf 7674737322161552801800) (lf 21072666674) (lf 21072666674)) (lf 131957436039342) (lf 900819990092513334)) (node (node (lf 10805780629) (lf 8412616123096857378880) (lf 10805780629) (lf 10805780629)) (node (lf 127007083520195) (lf 8191075026037589147668) (lf 127007083520195) (lf 127007083520195)) (lf 2056381) (lf 136348502523994)) (node (node (lf 15235113123) (lf 138001461116990) (lf 15235113123) (lf 15235113123)) (node (lf 1728659) (lf 1044926383752790048) (lf 1728659) (lf 1728659)) (lf 3506491) (lf 8412724187497681911832)) (node (node (lf 12819226795) (lf 882782501905924104) (lf 12819226795) (lf 12819226795)) (lf 15369789635) (lf 810731504870522904) (lf 1116978477548781596))) (node (node (node (lf 1695919) (lf 8486466144289054965814) (lf 1695919) (lf 1695919)) (node (lf 105565935485086) (lf 720658413146865686) (lf 105565935485086) (lf 105565935485086)) (lf 8892402629997261095088) (lf 14362001466)) (node (node (lf 86322065875085) (lf 9150611986836148224064) (lf 86322065875085) (lf 86322065875085)) (node (lf 1477224663142137864) (lf 936859783100235796) (lf 1477224663142137864) (lf 1477224663142137864)) (lf 3252619) (lf 1117019160485757030)) (node (node (lf 125906229502117) (lf 138004279771158) (lf 125906229502117) (lf 125906229502117)) (node (lf 1761481) (lf 1044957170078826528) (lf 1761481) (lf 1761481)) (lf 3318163) (lf 774704904928591900)) (node (node (lf 106114751766673) (lf 8781316786604770230280) (lf 106114751766673) (lf 106114751766673)) (lf 61029808365639) (lf 1080947482513244184) (lf 864785693569187884))) (node (node (node (lf 1220629) (lf 1116992771199942710) (lf 1220629) (lf 1220629)) (node (lf 12953460897) (lf 111061412970528) (lf 12953460897) (lf 12953460897)) (lf 1859795) (lf 12885639232)) (node (node (lf 12819095707) (lf 1035945569153761366) (lf 12819095707) (lf 12819095707)) (node (lf 13624713357) (lf 882798995519864854) (lf 13624713357) (lf 13624713357)) (lf 3277079) (lf 774702705905336344)) (node (node (lf 1908903) (lf 138002266587168) (lf 1908903) (lf 1908903)) (node (lf 190221820584018) (lf 909835988191723568) (lf 190221820584018) (lf 190221820584018)) (lf 3482023) (lf 8855256896282189807644)) (node (node (lf 29140480991253) (lf 999883788799164424) (lf 29140480991253) (lf 29140480991253)) (lf 9076870067985174806694) (lf 131951865233436) (lf 8412535051706494795828)))) (node (node (node (node (lf 10000375941) (lf 8486466143189543338036) (lf 10000375941) (lf 10000375941)) (node (lf 2039991) (lf 936842190108885000) (lf 2039991) (lf 2039991)) (lf 1941733) (lf 98965106933812)) (node (node (lf 7896026202252887867526) (lf 126450683035706) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 15369543875) (lf 127556637524038) (lf 15369543875) (lf 15369543875)) (lf 1117028512710705334) (lf 1035945571099918422)) (node (node (lf 7084274890716363292816) (lf 1130494775062216712) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 16040845519) (lf 114360619057232) (lf 16040845519) (lf 16040845519)) (lf 3375413) (lf 900803493190123544)) (node (node (lf 130304007577741) (lf 1130517868833275972) (lf 130304007577741) (lf 130304007577741)) (lf 17248821471) (lf 10201653272) (lf 9150449837458353291292))) (node (node (node (lf 11610988677) (lf 8412580088802280210486) (lf 11610988677) (lf 11610988677)) (node (lf 12685058221) (lf 999910177078231048) (lf 12685058221) (lf 12685058221)) (lf 202317723713616) (lf 123157516910646)) (node (node (lf 1319065) (lf 963875880487796800) (lf 1319065) (lf 1319065)) (node (lf 8486430125394151096454) (lf 8191102047635353419796) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 140754267504828) (lf 126458870415456)) (node (node (lf 11611185315) (lf 1130491477332590612) (lf 11611185315) (lf 11611185315)) (node (lf 14094467220) (lf 7305703374689027883040) (lf 14094467220) (lf 14094467220)) (lf 3440961) (lf 8855464059666025971736)) (node (node (lf 1450033) (lf 999876092217769992) (lf 1450033) (lf 1450033)) (lf 1035953273856082082) (lf 864774700399067160) (lf 8855247897879028072492))) (node (node (node (lf 11879456909) (lf 1026920777310224438) (lf 11879456909) (lf 11879456909)) (node (lf 35738356162593) (lf 111060741881878) (lf 35738356162593) (lf 35738356162593)) (lf 974947) (lf 15301640250)) (node (node (lf 103914654638229) (lf 1080969471202246720) (lf 103914654638229) (lf 103914654638229)) (node (lf 114912455614601) (lf 891797398681600022) (lf 114912455614601) (lf 114912455614601)) (lf 3514795) (lf 16643981418)) (node (node (lf 19730448423) (lf 138000521707568) (lf 19730448423) (lf 19730448423)) (node (lf 16711950551) (lf 8191246172719034187814) (lf 16711950551) (lf 16711950551)) (lf 3391845) (lf 810733700873879580)) (node (node (lf 8855301943827497320592) (lf 6493929528659879837704) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 128108608643239) (lf 98966515908636) (lf 963864885371519020))) (node (node (node (lf 10537312403) (lf 1026926274868150330) (lf 10537312403) (lf 10537312403)) (node (lf 9445602264933595480224) (lf 882796795825520678) (lf 9445602264933595480224) (lf 9445602264933595480224)) (lf 2023543) (lf 126456722931776)) (node (node (lf 1318945) (lf 1117015860944044122) (lf 1318945) (lf 1318945)) (node (lf 15906513037) (lf 909834886935248918) (lf 15906513037) (lf 15906513037)) (lf 3490073) (lf 7379508360984463310872)) (node (node (lf 1450121) (lf 138002266636326) (lf 1450121) (lf 1450121)) (node (lf 1826911) (lf 7674737351848366751806) (lf 1826911) (lf 1826911)) (lf 3375481) (lf 963856087936090140)) (node (node (lf 12148170901) (lf 7305631303900850290696) (lf 12148170901) (lf 12148170901)) (lf 136905372803303) (lf 100067101294636) (lf 900818886352912436))))) (node (node (node (node (node (lf 1597573) (lf 1080962874132086836) (lf 1597573) (lf 1597573)) (node (lf 1499191) (lf 6125057697579801018376) (lf 1499191) (lf 1499191)) (lf 16175145189) (lf 117659287601196)) (node (node (lf 10537312389) (lf 109957203165242) (lf 10537312389) (lf 10537312389)) (node (lf 13624729795) (lf 13557383308) (lf 13624729795) (lf 13624729795)) (lf 974951) (lf 136352327729216)) (node (node (lf 1297071879269613592) (lf 1080989262411546724) (lf 1297071879269613592) (lf 1297071879269613592)) (node (lf 129755929673868) (lf 909835986446893078) (lf 129755929673868) (lf 129755929673868)) (lf 3162407) (lf 8486313005409049673752)) (node (node (lf 11678351531) (lf 138002669322320) (lf 11678351531) (lf 11678351531)) (node (lf 123160269340878) (lf 1071984267414585406) (lf 123160269340878) (lf 123160269340878)) (lf 3506553) (lf 85769020981276))) (node (node (node (lf 1237127) (lf 8855446060660679245876) (lf 1237127) (lf 1237127)) (node (lf 1581209) (lf 7305766411889671651336) (lf 1581209) (lf 1581209)) (lf 7584211051) (lf 98965107064884)) (node (node (lf 18143619751945) (lf 123152416636986) (lf 18143619751945) (lf 18143619751945)) (node (lf 1876165) (lf 8191029990041315360788) (lf 1876165) (lf 1876165)) (lf 3080313) (lf 136353804124246)) (node (node (lf 11476967587) (lf 138002266390536) (lf 11476967587) (lf 11476967587)) (node (lf 16175079633) (lf 891820488694218820) (lf 16175079633) (lf 16175079633)) (lf 3408183) (lf 8412580072309605793816)) (node (node (lf 8707709976289488486540) (lf 666609719791747080) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 17248821409) (lf 15301927012) (lf 1116978477548650524))) (node (node (node (lf 1433745) (lf 7896107283534492270646) (lf 1433745) (lf 1433745)) (node (lf 35738356244535) (lf 1044957168468213768) (lf 35738356244535) (lf 35738356244535)) (lf 132507191877809) (lf 1080963975187660854)) (node (node (lf 10604470418) (lf 1116998268757950528) (lf 10604470418) (lf 10604470418)) (node (lf 44535120453701) (lf 7305793440084505690132) (lf 44535120453701) (lf 44535120453701)) (lf 17249018097) (lf 15301689444)) (node (node (lf 12148121765) (lf 138000119021590) (lf 12148121765) (lf 12148121765)) (node (lf 12618104422856248672326) (lf 7674728328156437577760) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 3260743) (lf 1116976278525526040)) (node (node (lf 11879702701) (lf 6124985639985762959368) (lf 11879702701) (lf 11879702701)) (lf 195719848296484) (lf 83571944144920) (lf 8486322023603420708908))) (node (node (node (lf 14027071633) (lf 1008906379203444790) (lf 14027071633) (lf 14027071633)) (node (lf 12953575601) (lf 104463940550718) (lf 12953575601) (lf 12953575601)) (lf 2056439) (lf 16107044922)) (node (node (lf 846763051944411276) (lf 1026930673317609544) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 14027399305) (lf 7305631311597431685142) (lf 14027399305) (lf 14027399305)) (lf 3260681) (lf 702645110793535512)) (node (node (lf 15503581351) (lf 138002669191248) (lf 15503581351) (lf 15503581351)) (node (lf 1843353) (lf 936853187506864190) (lf 1843353) (lf 1843353)) (lf 3441003) (lf 7379517370382741323804)) (node (node (lf 12282405043) (lf 7674521149379438624776) (lf 12282405043) (lf 12282405043)) (lf 135805726941383) (lf 900805696441352220) (lf 1008900881645305900)))) (node (node (node (node (lf 1335443) (lf 8265006135112823734324) (lf 1335443) (lf 1335443)) (node (lf 12282388631) (lf 7231871349203642138632) (lf 12282388631) (lf 12282388631)) (lf 199018987479138) (lf 136350985551916)) (node (node (lf 47832447000599) (lf 1080973869248479290) (lf 47832447000599) (lf 47832447000599)) (node (lf 15235375299) (lf 891817189219811390) (lf 15235375299) (lf 15235375299)) (lf 7986798647) (lf 1026930675263766600)) (node (node (lf 123708011454623) (lf 1117019159479009382) (lf 123708011454623) (lf 123708011454623)) (node (lf 14966989007) (lf 936859783234453526) (lf 14966989007) (lf 14966989007)) (lf 3375405) (lf 7084369463003828371480)) (node (node (lf 20133052461) (lf 1130507971886301232) (lf 20133052461) (lf 20133052461)) (node (lf 1008928926440472734) (lf 8191291225207982391364) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3416479) (lf 7896071240443822080028))) (node (node (node (lf 17716936713) (lf 1008906378532044854) (lf 17716936713) (lf 17716936713)) (node (lf 172627486793778) (lf 1044942874816839688) (lf 172627486793778) (lf 172627486793778)) (lf 132507192058031) (lf 100064618299446)) (node (node (lf 1261025489527668744) (lf 1117019159478976570) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 56630687899719) (lf 7231844334202947633172) (lf 56630687899719) (lf 56630687899719)) (lf 2040041) (lf 15435874394)) (node (node (lf 12013854883) (lf 137998776762390) (lf 12013854883) (lf 12013854883)) (node (lf 6107619411) (lf 7305658338692754096160) (lf 6107619411) (lf 6107619411)) (lf 3391803) (lf 1008889885857890328)) (node (node (lf 12819243183) (lf 738667313829806088) (lf 12819243183) (lf 12819243183)) (lf 7181475939) (lf 16644104312) (lf 1026906484061798428))) (node (node (node (lf 1695879) (lf 8855337975369133785142) (lf 1695879) (lf 1695879)) (node (lf 864796144030826654) (lf 891794099475628052) (lf 864796144030826654) (lf 864796144030826654)) (lf 141303419117745) (lf 109960223064122)) (node (node (lf 88521223397525) (lf 8486529200181396406336) (lf 88521223397525) (lf 88521223397525)) (node (lf 1477224663142154308) (lf 7674737328758622568468) (lf 1477224663142154308) (lf 1477224663142154308)) (lf 17248821441) (lf 136354743648356)) (node (node (lf 15369412773) (lf 1130512368188047382) (lf 15369412773) (lf 15369412773)) (node (lf 14967038151) (lf 8191246169420499304480) (lf 14967038151) (lf 14967038151)) (lf 3359063) (lf 7895981168451274506268)) (node (node (lf 12953460909) (lf 7674512142180183867400) (lf 12953460909) (lf 12953460909)) (lf 1062975421309026468) (lf 1035911486239457304) (lf 1035922479140782124))) (node (node (node (lf 10403111059) (lf 1035927976967716918) (lf 10403111059) (lf 10403111059)) (node (lf 12953559217) (lf 130852219617390) (lf 12953559217) (lf 12953559217)) (lf 2056419) (lf 963875882433953856)) (node (node (lf 12819112095) (lf 1008923971389489238) (lf 12819112095) (lf 12819112095)) (node (lf 15906513099) (lf 7231871356900223533078) (lf 15906513099) (lf 15906513099)) (lf 3227925) (lf 9150287705672744402968)) (node (node (lf 15637733541) (lf 138000119103520) (lf 15637733541) (lf 15637733541)) (node (lf 16711950537) (lf 127556503552068) (lf 16711950537) (lf 16711950537)) (lf 3375473) (lf 8412535038512355262492)) (node (node (lf 12282388627) (lf 882790198487318536) (lf 12282388627) (lf 12282388627)) (lf 8781695141208057757862) (lf 123155772080156) (lf 7896026217641687826484)))) (node (node (node (node (lf 9463472261) (lf 9150485879449511854132) (lf 9463472261) (lf 9463472261)) (node (lf 1499317) (lf 1044926382142177288) (lf 1499317) (lf 1499317)) (lf 16175177957) (lf 105565196386356)) (node (node (lf 118209782145171) (lf 117654858416186) (lf 118209782145171) (lf 118209782145171)) (node (lf 125907571876035) (lf 936856484028481604) (lf 125907571876035) (lf 125907571876035)) (lf 16577781975) (lf 1117002667811340360)) (node (node (lf 123705863938193) (lf 1130485978969063432) (lf 123705863938193) (lf 123705863938193)) (node (lf 16040714443) (lf 882796796765044774) (lf 16040714443) (lf 16040714443)) (lf 3178801) (lf 819738702179123224)) (node (node (lf 103915460059277) (lf 138002266832958) (lf 103915460059277) (lf 103915460059277)) (node (lf 53332689952801) (lf 1044949476047454278) (lf 53332689952801) (lf 53332689952801)) (lf 3441023) (lf 8486367050803601473564))) (node (node (node (lf 10537279629) (lf 1116992771199549494) (lf 10537279629) (lf 10537279629)) (node (lf 12953559221) (lf 8191246156226359771144) (lf 12953559221) (lf 12953559221)) (lf 131407076245678) (lf 963870384875814966)) (node (node (lf 10268876937) (lf 900825485704495168) (lf 10268876937) (lf 10268876937)) (node (lf 127008023044291) (lf 7674584206371291693076) (lf 127008023044291) (lf 127008023044291)) (lf 2105581) (lf 16643981402)) (node (node (lf 8338730055520019054755) (lf 138001863770180) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1728709) (lf 855777398426681376) (lf 1728709) (lf 1728709)) (lf 3522875) (lf 1008889886529028120)) (node (node (lf 16040452267) (lf 891789701160681480) (lf 16040452267) (lf 16040452267)) (lf 15369789603) (lf 819738704125280280) (lf 9150666010240467468316))) (node (node (node (lf 927837191354318982) (lf 963870382929657910) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 864796144030826654) (lf 747680010911137814) (lf 864796144030826654) (lf 864796144030826654)) (lf 9445818464107209818288) (lf 737338)) (node (node (lf 103914386186389) (lf 1035933474525855808) (lf 103914386186389) (lf 103914386186389)) (node (lf 114912455614661) (lf 8781587009179482718228) (lf 114912455614661) (lf 114912455614661)) (lf 3318163) (lf 136354877866086)) (node (node (lf 125906229436549) (lf 137999447965728) (lf 125906229436549) (lf 125906229436549)) (node (lf 2040023) (lf 909834888008990758) (lf 2040023) (lf 2040023)) (lf 3440993) (lf 8855211860285916020764)) (node (node (lf 132504104607917) (lf 5903633718300100444168) (lf 132504104607917) (lf 132504104607917)) (lf 61029808136231) (lf 131951596797976) (lf 900814490588217388))) (node (node (node (lf 29139004497941) (lf 9150666024534118629430) (lf 29139004497941) (lf 29139004497941)) (node (lf 17248559281) (lf 936836692819181600) (lf 17248559281) (lf 17248559281)) (lf 1859763) (lf 123158187999296)) (node (node (lf 14966579355) (lf 1080981565830152278) (lf 14966579355) (lf 14966579355)) (node (lf 15906463885) (lf 7231979443291280621590) (lf 15906463885) (lf 15906463885)) (lf 3293463) (lf 6715425574329711493144)) (node (node (lf 1450149) (lf 1130517866417356832) (lf 1450149) (lf 1450149)) (node (lf 794715) (lf 7305793463174249873470) (lf 794715) (lf 794715)) (lf 3359091) (lf 9150404801462079504412)) (node (node (lf 169328347856932) (lf 127553684701192) (lf 169328347856932) (lf 169328347856932)) (lf 132506789404901) (lf 1116978478555529244) (lf 8486322028001467220020)))) (node (node (node (node (lf 13221601413) (lf 8855401024664405458996) (lf 13221601413) (lf 13221601413)) (node (lf 16711606425) (lf 7231916385199915925512) (lf 16711606425) (lf 16711606425)) (lf 15906676909) (lf 12080332852)) (node (node (lf 1253401) (lf 7114276922) (lf 1253401) (lf 1253401)) (node (lf 1646789) (lf 122059347820638) (lf 1646789) (lf 1646789)) (lf 2039929) (lf 14362165334)) (node (node (lf 8264866511433774596240) (lf 138000118906888) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 1712209) (lf 122057200451678) (lf 1712209) (lf 1712209)) (lf 3391797) (lf 1008889885857628184)) (node (node (lf 103915460010125) (lf 138002266898502) (lf 103915460010125) (lf 103915460010125)) (lf 15101321377) (lf 12886007872) (lf 9150485866255372320796))) (node (node (node (lf 11611119757) (lf 8486367065097252634678) (lf 11611119757) (lf 11611119757)) (node (lf 12685058205) (lf 127556905926664) (lf 12685058205) (lf 12685058205)) (lf 202317723713584) (lf 125356540198966)) (node (node (lf 87421711769747) (lf 8855401031261475225664) (lf 87421711769747) (lf 87421711769747)) (node (lf 8486466154191170060422) (lf 7674638249566820237332) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 7449862207) (lf 15033253984)) (node (node (lf 12148056227) (lf 1130512368053829652) (lf 12148056227) (lf 12148056227)) (node (lf 1761367) (lf 7305766425083811184672) (lf 1761367) (lf 1761367)) (lf 3473729) (lf 9150611964845915668504)) (node (node (lf 62126769446957) (lf 127552745177096) (lf 62126769446957) (lf 62126769446957)) (lf 1876069) (lf 105563317338136) (lf 819749694074175532))) (node (node (node (lf 10805715081) (lf 100062672404534) (lf 10805715081) (lf 10805715081)) (node (lf 175926223028272) (lf 936831195261042710) (lf 175926223028272) (lf 175926223028272)) (lf 811091) (lf 126452897726522)) (node (node (lf 103914654638221) (lf 1116998268758081600) (lf 103914654638221) (lf 103914654638221)) (node (lf 13490512009) (lf 936833394955386902) (lf 13490512009) (lf 13490512009)) (lf 3383707) (lf 1117024658043895920)) (node (node (lf 19730841639) (lf 138001461231678) (lf 19730841639) (lf 19730841639)) (node (lf 16711868617) (lf 1044943976341749798) (lf 16711868617) (lf 16711868617)) (lf 3457381) (lf 8264952078723155656732)) (node (node (lf 1466419) (lf 7010438362724686807048) (lf 1466419) (lf 1466419)) (lf 131407277777095) (lf 819740903148535836) (lf 9150548925446248644652))) (node (node (node (lf 12147925139) (lf 1035933474257109050) (lf 12147925139) (lf 12147925139)) (node (lf 13356277955) (lf 891803995080278054) (lf 13356277955) (lf 13356277955)) (lf 991351) (lf 105562176831552)) (node (node (lf 35736342732825) (lf 136347495776346) (lf 35736342732825) (lf 35736342732825)) (node (lf 15906414733) (lf 7674728322658879438870) (lf 15906414733) (lf 15906414733)) (lf 3522841) (lf 7896017195049270280216)) (node (node (lf 1908913) (lf 138000521838640) (lf 1908913) (lf 1908913)) (node (lf 53332690034775) (lf 1044943977952362558) (lf 53332690034775) (lf 53332690034775)) (lf 3408249) (lf 85767947239452)) (node (node (lf 12685058213) (lf 909815094786129928) (lf 12685058213) (lf 12685058213)) (lf 16175145191) (lf 11543199788) (lf 963869282075623476))))) (node (node (node (node (node (lf 1204359) (lf 7379562419573154644020) (lf 1204359) (lf 1204359)) (node (lf 34638307581975) (lf 7305649318299359805448) (lf 34638307581975) (lf 34638307581975)) (lf 15638241481) (lf 123156845821996)) (node (node (lf 12147990677) (lf 1008916274136809530) (lf 12147990677) (lf 12147990677)) (node (lf 14161600707) (lf 122057200336990) (lf 14161600707) (lf 14161600707)) (lf 974935) (lf 963880280480464968)) (node (node (lf 1297089471455658008) (lf 1117018059967381604) (lf 1297089471455658008) (lf 1297089471455658008)) (node (lf 129756332327052) (lf 7674737329858134196246) (lf 129756332327052) (lf 129756332327052)) (lf 3227943) (lf 8855247886883911794712)) (node (node (lf 11544125602) (lf 138003608846430) (lf 11544125602) (lf 11544125602)) (node (lf 1008928926440472734) (lf 7674737355146901635140) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3539321) (lf 1080949679992553500))) (node (node (node (lf 1368199) (lf 9150593965840568942644) (lf 1368199) (lf 1368199)) (node (lf 2040001) (lf 7674701293364533772296) (lf 2040001) (lf 2040001)) (lf 7584211047) (lf 12080463924)) (node (node (lf 1261025489527685140) (lf 125351439925306) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 1613957) (lf 891797398547382292) (lf 1613957) (lf 1613957)) (lf 2040055) (lf 15033172058)) (node (node (lf 12013838499) (lf 1130517864806744072) (lf 12013838499) (lf 12013838499)) (node (lf 132506252353681) (lf 111063963222086) (lf 132506252353681) (lf 132506252353681)) (lf 3424567) (lf 864774698452910104)) (node (node (lf 8707709974640019669132) (lf 675616919046504456) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 1153045214564843680) (lf 15436144742) (lf 8412724189696705167388))) (node (node (node (lf 1695889) (lf 900819987072614454) (lf 1695889) (lf 1695889)) (node (lf 4362592315) (lf 8781650052977196253192) (lf 4362592315) (lf 4362592315)) (lf 132507057856721) (lf 1116992772206690358)) (node (node (lf 1286173) (lf 8412724209487914467392) (lf 1286173) (lf 1286173)) (node (lf 40136939708425) (lf 909834886801031188) (lf 40136939708425) (lf 40136939708425)) (lf 17249018081) (lf 1080989263955099748)) (node (node (lf 11611185285) (lf 1130500273559961622) (lf 11611185285) (lf 11611185285)) (node (lf 12618104422856248672278) (lf 8191237162221244547104) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 3293511) (lf 9150666008041444212760)) (node (node (lf 106114751783085) (lf 7231790284410349322248) (lf 106114751783085) (lf 106114751783085)) (lf 130307766132933) (lf 1008889888475185176) (lf 819749697295401004))) (node (node (node (lf 14027202705) (lf 8486529194683838267446) (lf 14027202705) (lf 14027202705)) (node (lf 12953575585) (lf 108861987061830) (lf 12953575585) (lf 12953575585)) (lf 2023651) (lf 136348502523962)) (node (node (lf 846764701413179532) (lf 9150611991234194735176) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 8560226109437932765320) (lf 7674566193072293806102) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 3293449) (lf 8264843990133075312664)) (node (node (lf 15503646887) (lf 138003608715358) (lf 15503646887) (lf 15503646887)) (node (lf 2040009) (lf 999903582290165822) (lf 2040009) (lf 2040009)) (lf 3457387) (lf 7896026204447548293148)) (node (node (lf 12148170915) (lf 8191029983444245594120) (lf 12148170915) (lf 12148170915)) (lf 135805189808295) (lf 963856091224653852) (lf 1026915280154820652)))) (node (node (node (node (lf 1597587) (lf 864790091615698996) (lf 1597587) (lf 1597587)) (node (lf 12819292311) (lf 7305658325498614562824) (lf 12819292311) (lf 12819292311)) (lf 199018987479138) (lf 819754097288069172)) (node (node (lf 152835740336151) (lf 1117002666804314170) (lf 152835740336151) (lf 152835740336151)) (node (lf 8338874188302428700867) (lf 111063426236478) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 7986667575) (lf 1035937874518523976)) (node (node (lf 106113677893785) (lf 9150666050922397696102) (lf 106113677893785) (lf 106113677893785)) (node (lf 16040730831) (lf 1044949472826228758) (lf 16040730831) (lf 16040730831)) (lf 3391789) (lf 7379517368183718068248)) (node (node (lf 20133027876) (lf 138002266718256) (lf 20133027876) (lf 20133027876)) (node (lf 122609909481630) (lf 1044949475913236548) (lf 122609909481630) (lf 122609909481630)) (lf 3359103) (lf 864776896402423836))) (node (node (node (lf 145140366901257) (lf 1026920777309962294) (lf 145140366901257) (lf 145140366901257)) (node (lf 172627486793778) (lf 8781532959386884407304) (lf 172627486793778) (lf 172627486793778)) (lf 131957436235982) (lf 12214288438)) (node (node (lf 88520954929301) (lf 131948912394298) (lf 88520954929301) (lf 88520954929301)) (node (lf 179226167279687) (lf 7305631310497920057364) (lf 179226167279687) (lf 179226167279687)) (lf 2105595) (lf 9060565082)) (node (node (lf 15235080355) (lf 137999447851040) (lf 15235080355) (lf 15235080355)) (node (lf 1761491) (lf 7674593220167616217120) (lf 1761491) (lf 1761491)) (lf 3440955) (lf 1080947480969560088)) (node (node (lf 16040468655) (lf 747674513084563464) (lf 16040468655) (lf 16040468655)) (lf 7181492323) (lf 702645113813434392) (lf 8855473069064303984668))) (node (node (node (lf 1433759) (lf 9150485880549023481910) (lf 1433759) (lf 1433759)) (node (lf 105565935550638) (lf 111060607664148) (lf 105565935550638) (lf 105565935550638)) (lf 9445818464107210014928) (lf 13422362682)) (node (node (lf 88521223397517) (lf 1026926275271098432) (lf 88521223397517) (lf 88521223397517)) (node (lf 1477220814650114056) (lf 8191246162823429537812) (lf 1477220814650114056) (lf 1477220814650114056)) (lf 1157561459784024256) (lf 15435907174)) (node (node (lf 15369281669) (lf 138002266505238) (lf 15369281669) (lf 15369281669)) (node (lf 9076798001593970114710) (lf 1044943975939096608) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3490135) (lf 774704903854850076)) (node (node (lf 11879686289) (lf 8191020976244990836744) (lf 11879686289) (lf 11879686289)) (lf 1062977070777794724) (lf 83571944275992) (lf 94565114003500))) (node (node (node (lf 14161240211) (lf 8855473083357955145782) (lf 14161240211) (lf 14161240211)) (node (lf 12953559201) (lf 882793497290637344) (lf 12953559201) (lf 12953559201)) (lf 2056403) (lf 117660629778496)) (node (node (lf 14966595743) (lf 1026938369899003990) (lf 14966595743) (lf 14966595743)) (node (lf 14027415693) (lf 7674593214670058078230) (lf 14027415693) (lf 14027415693)) (lf 3162391) (lf 6641602569237720039448)) (node (node (lf 1450151) (lf 1130507970812559392) (lf 1450151) (lf 1450151)) (node (lf 16711753881) (lf 909831590145146928) (lf 16711753881) (lf 16711753881)) (lf 3408241) (lf 8486322014807327686684)) (node (node (lf 819754100241744018) (lf 891797397742075912) (lf 819754100241744018) (lf 819754100241744018)) (lf 9076843046387410583718) (lf 125354795368476) (lf 819754094268170292)))) (node (node (node (node (lf 10000343173) (lf 963869282344288308) (lf 10000343173) (lf 10000343173)) (node (lf 1581239) (lf 882798994580340744) (lf 1581239) (lf 1581239)) (lf 1974509) (lf 900818890580885556)) (node (node (lf 118209782210711) (lf 123151745499194) (lf 118209782210711) (lf 118209782210711)) (node (lf 1614019) (lf 111063963107398) (lf 1614019) (lf 1614019)) (lf 16577781943) (lf 117656804606038)) (node (node (lf 123708011454621) (lf 137999045165064) (lf 123708011454621) (lf 123708011454621)) (node (lf 14966972615) (lf 891803996019802150) (lf 14966972615) (lf 14966972615)) (lf 3244337) (lf 9150404799263056248856)) (node (node (lf 130303739125901) (lf 1130525565012131902) (lf 130303739125901) (lf 130303739125901)) (node (lf 1585320401457250336) (lf 1044957172628963398) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3473791) (lf 864776897476165660))) (node (node (node (lf 11611021453) (lf 7379562420672666271798) (lf 11611021453) (lf 11611021453)) (node (lf 12953559213) (lf 1044943974328483848) (lf 12953559213) (lf 12953559213)) (lf 1974385) (lf 12214550582)) (node (node (lf 1253525) (lf 9150485886046581620800) (lf 1253525) (lf 1253525)) (node (lf 127008023109831) (lf 7305658332095684329492) (lf 127008023109831) (lf 127008023109831)) (lf 2105533) (lf 125359358771296)) (node (node (lf 1351717) (lf 16845979788) (lf 1351717) (lf 1351717)) (node (lf 1728661) (lf 999892586502799392) (lf 1728661) (lf 1728661)) (lf 3375425) (lf 9150593950447406153752)) (node (node (lf 12819226791) (lf 111060070760456) (lf 12819226791) (lf 12819226791)) (lf 15504007363) (lf 83571943882776) (lf 6715425585324827770924))) (node (node (node (lf 9731940489) (lf 9150548930943806783542) (lf 9731940489) (lf 9731940489)) (node (lf 105015575691422) (lf 882787999732498454) (lf 105015575691422) (lf 105015575691422)) (lf 9445818464106941382832) (lf 123154362794042)) (node (node (lf 103914386186381) (lf 8855473088855513284672) (lf 103914386186381) (lf 103914386186381)) (node (lf 13490512069) (lf 1044957169273520148) (lf 13490512069) (lf 13490512069)) (lf 3449251) (lf 131950455947370)) (node (node (lf 8412526040113556504708) (lf 137999850618918) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1761433) (lf 909835987520634918) (lf 1761433) (lf 1761433)) (lf 3490145) (lf 6715425576528734748700)) (node (node (lf 16174817457) (lf 6124994647185017716744) (lf 16174817457) (lf 16174817457)) (lf 13208400242012121219142) (lf 1116976279532273688) (lf 9150485875051465343020))) (node (node (node (lf 151734483877909) (lf 900825483422728250) (lf 151734483877909) (lf 151734483877909)) (node (lf 17248559265) (lf 999887087602483232) (lf 17248559265) (lf 17248559265)) (lf 1728691) (lf 125357211287616)) (node (node (lf 12819095703) (lf 9150666042126304673878) (lf 12819095703) (lf 12819095703)) (node (lf 15906513093) (lf 7305766419586253045782) (lf 15906513093) (lf 15906513093)) (lf 3408153) (lf 810731499703140376)) (node (node (lf 1351817) (lf 138000119152678) (lf 1351817) (lf 1351817)) (node (lf 745501) (lf 7674728344649111994430) (lf 745501) (lf 745501)) (lf 3391859) (lf 864776894657544220)) (node (node (lf 169328347856916) (lf 6125039683181291503624) (lf 169328347856916) (lf 169328347856916)) (lf 128108608659657) (lf 136349911810076) (lf 819754095341912116)))) (node (node (node (node (lf 11074183301) (lf 1008905279020679220) (lf 11074183301) (lf 11074183301)) (node (lf 1581237) (lf 7305703361494888349704) (lf 1581237) (lf 1581237)) (lf 1941677) (lf 125356405981236)) (node (node (lf 18143619768341) (lf 131948912263226) (lf 18143619768341) (lf 18143619768341)) (node (lf 15369576645) (lf 7231799298206673846292) (lf 15369576645) (lf 15369576645)) (lf 25233924214) (lf 1080981567373705302)) (node (node (lf 8265006124671624773784) (lf 1130500272620437512) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 62128917192777) (lf 15570649242) (lf 62128917192777) (lf 62128917192777)) (lf 3424565) (lf 1026904284635545624)) (node (node (lf 6936768500368374268044) (lf 138002669584464) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 123710025113761) (lf 13422878792) (lf 8265105201110486532124))) (node (node (node (lf 774704907479523460) (lf 864791191127326774) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 12684992669) (lf 8191291192222633558024) (lf 12684992669) (lf 12684992669)) (lf 202317723467824) (lf 1035927978913873974)) (node (node (lf 86871888846994) (lf 1008911876090445888) (lf 86871888846994) (lf 86871888846994)) (node (lf 8486466157489772093574) (lf 7305766418486741418004) (lf 8486466157489772093574) (lf 8486466157489772093574)) (lf 210014640652382) (lf 1080987064931844192)) (node (node (lf 15369281699) (lf 138002266488852) (lf 15369281699) (lf 15369281699)) (node (lf 47834326425623) (lf 909831589071405088) (lf 47834326425623) (lf 47834326425623)) (lf 3522881) (lf 1035911484293300248)) (node (node (lf 167130062790700) (lf 1071933686255829000) (lf 167130062790700) (lf 167130062790700)) (lf 55531981545509) (lf 900803497418096664) (lf 7379517379178834346028))) (node (node (node (lf 11879456905) (lf 1080963973643976758) (lf 11879456905) (lf 11879456905)) (node (lf 175926223028256) (lf 127553416298518) (lf 175926223028256) (lf 175926223028256)) (lf 811059) (lf 15435874362)) (node (node (lf 103914386137229) (lf 9150548940839411433544) (lf 103914386137229) (lf 103914386137229)) (node (lf 15638012101) (lf 6125039690877872898070) (lf 15638012101) (lf 15638012101)) (lf 3178761) (lf 136355548954736)) (node (node (lf 161635054829607) (lf 138001863884868) (lf 161635054829607) (lf 161635054829607)) (node (lf 16711868569) (lf 8191291208715307974694) (lf 16711868569) (lf 16711868569)) (lf 3457383) (lf 8412526031313100505116)) (node (node (lf 3691421747) (lf 7231799291609604079624) (lf 3691421747) (lf 3691421747)) (lf 135805324288199) (lf 85770967138332) (lf 1008900880974168108))) (node (node (node (lf 99516339658901) (lf 105560230330426) (lf 99516339658901) (lf 99516339658901)) (node (lf 13624713411) (lf 111061815623718) (lf 13624713411) (lf 13624713411)) (lf 8121147495) (lf 12885770304)) (node (node (lf 53328528777241) (lf 1117024657037197402) (lf 53328528777241) (lf 53328528777241)) (node (lf 129756332376260) (lf 8191237156723686408214) (lf 129756332376260) (lf 129756332376260)) (lf 3440925) (lf 810731501850624024)) (node (node (lf 1908873) (lf 138001461362750) (lf 1908873) (lf 1908873)) (node (lf 6510338139) (lf 999910180702109758) (lf 6510338139) (lf 6510338139)) (lf 3424633) (lf 1008892084880883740)) (node (node (lf 12685058197) (lf 7674566185375712411656) (lf 12685058197) (lf 12685058197)) (lf 15638257865) (lf 105564659515436) (lf 98962086772788))))))
set_option maxRecDepth 524288 in
private def p18539 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x20cc1038941013200340c48c1b03413056331899b12ae03dc4ad895d0a4230ac10282470a0f06fc28b85790a0e056a4d0c25b0cfd266e07b8c1712b6266c0c98c01180e01444d08bc112c5266e4cd8c01096612c4135c93902d6068207bc52101ee300460a826a81ef09ac07b847108ca01b40b78211185230ac0e68c3584961f1a615c24b048e20fa614c17d133103de3e781cd038a21fc07b826b00da11c4232816f02fa08444198249133109ae0be896881ef094c079826b12aa3004614817b01ee30ac3904c33849220ca186c30d06260c0a078c13701e130be5f081f489c715e4271802c8a4314843314c2b9282028c48b4989890e0e0426145218a4230040c58bef13111486290895d031630aa616c1e103e930ae3fb897e984304940c3480f81e6095a290c24b0a411fde0c38185001a013c06245218a4214ac2c8857b048e1fdc10b821b17ba23723fbc83f044e2f744394521846208cc0f181e1048e1fdc4078215107d03c60fa85210a82161c5d0406d81e201b260cc06b01a6030a3fbc217043e1fda60bcc01182b03cc6034c01837206b40c94bed83c6092c11747e380b22fb226ec1e1045e137429547dd8fc60e0c3ee49a188da119421a843307fa0fba107c30f00a903de07b820e933f015c60c499d80d62ff24cdc98117de06e44c4cc0701e625624c0c1bb03251b3e0f086ce92fb260c5e0898092eb15e428349718a0224d62bc84e289a324945e08922832730040c9897b09a225da367c1f5025e08ba269c5910a55064e0c989a1131213460d9818900220ba40288c06832730a43678c15032625f40bf89351782253c492897112ea134c0e081bf084609640ae850509a2137c01680a312e603b428c44d38a2a145c26884d30a0a138c0ad802d040a028c127826712e525d64cf8439038214542688505085205724b8c18b17de260a49ac17f1269252e60b815c926b064c60a894b1852300449a8925184226740ae8505182e134416484df133e00b4051897301da099c28c4935832630544a586cf085230a4258815d0a0a134426f8935124600b405180a112e224f40768bff04ce0114029811b02420ba406c83a304fe0c1a49ac50509a2145449a897505de244a4bac19312fa249c21c81c103162fbc48e49358a0a134426f8c17005a0b2416380a3126a25d44cd8bff04fe254602982e8926b0bbc17589349297253c48a894d07aa057460b82c9058e2544175894a8d9f300460a8c2b185e1b3c4c181b304a603cc4b146cf832611b42328bc107e630b40d9897713020f543674c2d978211bc232825300a203e4174834f002206246168976985f253c4a281b30312094c008805105d130ae60a8c2b129e30cc4a24c2b982a30040c9846d08ca30ac5e083f3185e25dc619c1b30312004417482171863014412b4c2f842e30bc02981b305d2003c5fe8958985f2f04237846504ae014407c82e9069e00440c48c2d9302261c1ea834111e530ae4c181b3031200345fe89629853089410c824e984f07d4612cbe1094102c600b80b0984721c4213886c984325ec1ea899c983f0bbc22a4c1d92ae258c1ea8bc112c1306e0bc89689833005401f4c1581ee01b460a8958982f141426884df0061305607b81b3041d304e06c811a92fb25f4079895a92fb256c4be80c50366304600681888a3301941d1812089e315e427844d589aa14620b6c16d12d10a6614c83c897db03645f64c0f8b1213ba600c1b7127226460b98988927304ac0c441938326264460089390322262a0c9c193180212cc25881bb034206cc0c4800d17fa25aa0c9c9391802064c4c54c0d8176046a5fbcbf70a09302e06780c0981316242824c0784ae085c1294265835a09941294c05896612c40d281a90366300e09281888a8716242a1426b81da06b4135825298032fbc4c54bff81da099c1294bfd81e603125fdc06901312fe62778bf78b12137a5fac58b09d5083e107825697e713542854bf1822e0e9a2b1c58d0ac52fbe0d9818480db01b40624bed803600fa2b8c043008a095a26cc4d90ae12e9e15283c884a311f45d3424f84a2013c1274bd5837210d40288252825f2f54295412d825a04bc23c4be788fa2f9c2c7c4dd0b1d2fae01a830697d311fc24f4be788fa130a5e8cbd10a552f960f08be3894607dc5f0c57d0a3b163428e44dd89ba15ec2514bdf80e607da5eec47d09452f6e093801297b312242614bd78206097a29bc4dd0a6e097a291c25f041214dc28fc5910a45135e28f825f09ae14ea5eac5910a352f4e0ef81f689f7023410444db89b613ea5e8c5910af52f3e26b8527041115362c8854c83b3160428f41cb83b2072c02a4bcd801a003c1dd4bcb891e0d1e0468346979311b45d84bc78362060a5e2c4bf0876163c2c8856c978715fc2c0855497830c4414282e8977f08dc25d40b180460174058803289e715ac279412987b20f7c23c4127824e04a423c4bbd80520c4415c4bbb86260ba2170c31b00a9048e02e802301720b84019411f8246010c08f4bb9873e0c341944389899a12ea1c2c38900a20e125dbc0ef073e0c341c54bb5847e12ea5d9c46f176308e425d4baf836a06125d6c4a107862eae2be855b8b1a156a5d4c41f09752e9e25084c10af62e962c8858e974712042514ba18906128a5cfc3310666004a5cec1bd087d2e6e0f182450459) (ReplayFast.packedGroup 6 0x132c0eb84508cf7132425d4235846a12ea320c2a50799188e2128410846708cc5f6823103c219041238623042619ea4b7c1b304a525b626584ba92d70a441e04969810a0cea4b3c3b50766004a35dc3750d75042e08583a6822b06c412f410b822a042c02a4965810e080a4b1c1bd0319258628885308a27144c0c7495f83c208ca4aec49f12b704342b24959821a128a4abc3ad0825203e0d9880e8a8f151c5f9815c85af09f416b82b8929f107c182494d808e01142194949840e023a0cdc0630336304a1f2c03d01c50f861f083e508f125161dd847883371f8c0cd827085130a241438478927f2fdc0ae427981760482138c27904e212ea49ec30b05750e7e1cf812084db09b425d4933882e12ea170c0f903720b822c8c971020d16360f0822c8b030c2c15c45798892111c25d426984d212ea276c10709da14022bac0ed04a515ce102824c8ad724d401841a3874a12ea0cfc1a30972067a2acc259049913b62768076850714fc12f428185060a0423c4541837209520cec01b01b2067226ec48309b9149e2c0852689f3160427c450f8b1a143a276c57909d914fe2a0853e8a6b150429a45138a82144a27ec54109f9155e2ac85568aa315642a8454f8ab2153a2b3c5730acd157e2b9855e8a9315cc2a4455d8ae61572231c59108c515862c885608a0715ac28144638aea118a495cc01180d24a60328bb8857700a415d4033804600ca04dc02501350af601482bc857f00a415f42b980520ae2268c15909a1249e1428bbc82470064091492582b224a2491c159124d24860ac8922923f056448f491d82b2247248dc159123524660ac8918922b056448a491382b2244a48bc159122d1fde0ac89208ec30bec25d458b883612ea29dc53b005902be0758025015e2fea275c02d09c2162c27580768a2315cc288419d80b200fc08d819d083e08dc0d04389899a2efa0cec059007e047408d841f033a0e222c4c23b083e068228ac41f05fd0b0601482c08a0b0c8c17f415b84d6056c0748c0b126d056e135876102b224940b8897b132a01b44a7820702b614142c48515131e25cc12d81bf03161fdc4c14777813e023a3b0c17b0cc30564492454382b224aa135c159122e05fc4b442658ec209243bb415984ca05640c9894902b10996132815982b209ac4ae80c5001e2654174805312b509ae49f866102da05642a18959018a003c1748313128a261c4988c0b04d5198649f8bc102b219844b0897900da0314035893c8cc324fc4a681590cc20314007893305d119864a6896b12ae307433082e904fe257c163894a8cc30c4c330494d82b20c544a182e9001e03144ac493f927e05b44c1493d929a259449e493f92c601b40ac80c500d625ec4a7893f12cb081c050850a89df13bc2c484e900ed24ce499831300a62592499c05302b2031400681891265150e0368958855f0abc2a184de92b705644ae895b12fd25960ac89631306256e60880c492ab2f041f9426582b209924a4c1b902b2301a4a3c2070a15250e0da818900220c541744941861e11b4232816d036a10cc21a844107dd24ce4bf8933130d24ee051809082b30144027815912b2062400882e912c524e60eb827a926712f44c5492f810e0cea2bbc58d0aee118a271c4e30a0109ae23284af08de25b4498898312fa2f041778341069e0e9c4c283950d3105660ac8051009e09ac4bb818900220ba44bd492d84b6070a135c16d13210566036804f04d624b403680f304d625240748943126611c42328159042212cc257827b128e096c318426b926603a4036850b04d6028c49d8c19125d154e051850b9272154c285815a9273139c0164933928203a4079806d096612bc4a18949126609ec49c825b0496192a499c06d009e24b64a289331259250607480f3040e25bc051802d09be162427780f301d225bc05180f5132e02441a089931782265249cc98d040e251a499c191030915fe0d7844e84d70284135453b92e2041229bc0f3035b06b4129452d848e0972295c5930a431634296426b814a250a0dbc0f3036e094a0d8c10d0a7505b609581b10311058e29b852a821b16042bf40f783c207da04cc52101ee266c04c810d02c6013c028897f03120044174899482c704340b184b3018a030403580e712fe00f43fb4163821a03a46058932821b01b4259846d08ca12bc258816d021a250460b827b01d203140608c0b001a045c0d281a9031205ac0bc8053036a0fac1c5845102c6092c42e886518460dfc5cc4163913a22941bf89a2821b12cc2388465096208440b1893902d6085c0d0810c82db12cc238846509620964086816d0422058c1354099933625744aa809902db09646158c328133256425784b301ee266c4ae8955182e09ec04c81b502da092c3214955813203dc4ad899b12ba085c4ac81b512ca26844aa496582da091c33f416d92d6256c25784b1097a259c5db896508aa10e4457410d8f9e091c3e940999336257407b8521096612bc0b68957182a026413d8217021905b64ae8939183605b43e78247042e1f4a0b6c4b3096205b260dc95d096612c44a0816d82da068260bcc2b10fd250661a87ce8133056460a8217044a0262086c0eb01de04344a08967040e21741bf886481330264321466192d612f44b340998132266c125895c813303dc4cd895d0a4212cc25887cf0cc2)) (q (ReplayFast.packedGroup 6 0x5e450449ad8d96008c00380010af207fc04580df02f226b22a3c5470561155625285d689f30e5c2aa84f9015a043425280b70bad1976059896c889b0fc432e844c8a770ec41e5444d858614ec60b804d00820ca44d7844d0d96008c0038001016e12ec0ff808b01aa27d24d7c027026e008c0c0465d8586013402083f10a760ca436584ab064202dc2bc81ff004e008c0038001011608fc06f840507fa182c252857d0a3a19744d7802307aa26fa32ec62101ee197229dc023078e30d451f43f1878e0b0c01283f10a760ce405b8a4f058e2a6455a8a4b15f92ad636584ab009a012c0208027000e000400483290af207fc0458c23047e03541028183162a00942a98af2953302dc19c86cb000e000454c8a95182e15e44b681ff0116037c5374a95816e01240208a94953302dc026804900820ca454acb45023a036454a4a4f895602dc1b8833d009a01240208029149e2ad41948b4b023a036454c4ab5816e1b2c0148ab51696105c4b64ab5816e1b2c01480070002305c2bc896d03fe022c06f8a70949f1b2c2558029004e001c0008a4f156a15e40ff808b01be308c06a8205162e2af601480250aa6296255ac029004a2c1c051802d09be303c49d4a4f809a010401480250652292c5834a4d86f217d229dc3f1078e14ec1618029172a305c02680410652009458586cb016e25b44f9ca4b169d14ee1f883c705861b2c0268041004a0b1c29d89f3171e02dc1948c1712da2d24525c0a30b3525b613c8c1b12d927ce19c83f08a770ce458043f18a7630d456b41f98a3a07e21f6c3f108ce0fb229dc3c70a7627ca359c3750d6527ce0148acd126b2b2c1778a4c8a770f1c16386d715920a9429d8179156914ee4f980250d9612ac2a08259126a14ec10f860a8a7712942c28557072e152c1bc853a926b09640c5841f046e06fc25d851704ee24d4558854b005915060138ab9004a2a8c02482791562152c2a9802d128e081426f8ac3181215040ae83d515a909e6024804104f127ce0be8abc8daf1b5c56382ef14951b5e17582f9149d172e06f803e878f0f1c4f986d7009a012401485cb071a2b3a2e5c9f3187a172c04e80490052001c62084eb018e02fc5954c41878e153a4bfc3ad180d1b5e05b85cb878e0b0c2c5c4ab06e10f1e61e82cb13e60c7c01480250b9602741e3858b06722be4363c0a31681162e36584ab0092010460d812104ee162c36343c78b96027461e82cb13e60c7c3658049008200a4012897f187e306c09082770dae028458583c715f11b5e4f98c3d0b9600944bf8c3f00920274020812104ee306c165831f0d9600a45a98ad1078f1b5c1e384ba92ff0294051897e987f00a40128ae50dbb028455746d78d9612ac02480411836048413b86c78976105c36b86dd0d8e0eb44bbcc070949172e61e8c3f06ae0b2c25585d7094a15f42ad85ca8b9f0cbc4bb45cb865e0cec15285cb07820eb42e74c3f895601cc05b85d7094a15f428e83790b5e021c2d980f70b6d30f64f98023005230d451a4c3b867a0e3261cc41f007a0c1a61bc357071930d60268049071527ce164804d0092008c1c589f31867012400380c4985705f422a4c2984c60952611c1ff0472020411546cb809a0124011838b1249182e305862902721b2a60ec51d03e92c461d583c09347268c252456b817e26a22a7c04d00920e32255c4ad06aa15ac255854f162202341b3821b0c652c462558b108a9f12ac0248227008215ac04e81210a9e01340248025071a2ba2588c3670d0d153e1b3854e89570124255804d071a2c42608c025004627a236bc4170dad2e5e1658af896a700a45a982c905962b125a9c0290046272416289c6962300a40118b97059229124bdc41d097512ae026804912f6304404e804900823054608836716a612ac2568023124a2c4451f8c1709752d4e256809d0046306c5228b119622028c5a94c1b8092010409082390239305e0268041082e0ca2588c0251621304e012802313ce304c5004c15844e0482609c09f139d3046256856b86d615aa4bdc3550719164e29f85988ad7009c0118223044e086c2d985bb0b6a077c12484890986164c2cc851d0a7e07d42b5825c8d1708fc4bd456b826e06ec0c0454f8d1616fc081866a8a97028c0528aa28a53153c29444578b9a16fc15685c2888300a401383b107dd0c8602680410881015e190856b0a95005600a805700650a36146847888a7114c25a84569817040c08ac1150949301e2be855b07812fee197849908f12fde1d683c087ef0ec41fb4bf383d201f41014bcf88460ebc20642a3847e107c01e81a4852b0a541518012977f092412f43f787ee0f22220c44106512ef65d284c09773105425d4b99829a0f2a4d1c57d0a3a03da4d0c1df00ea07da4cdc24b04a1265e1d683c289f7123c27d49958ace14c2292c5210a49148e5e785948267120c0f182450a4504c6098813308f1264e24284c093230eb45d6498f878a26365d584a0931713642c14985822a2e824c1c3ab075e21a205cc1791481017602e80b900650aee18882ba92ff2a941a68aa092fb03cc0d9824c92f700f407346bb87560f0a356c425098108ce35682330d751b5626289328cbf0ea4209423384660d8c36a42bb850a0aea1b9c38306e508ce5ee857d0a4208cc32f4979848e08c24bbc2a5067525ce24c834e92e3) (ReplayFast.packedGroup 6 0x154c4a38205049a2afa49ac4ad02b2001c00080b7097607fc4d7808b0b16308c1028abc8cbb05640148aaf016e12ec4d7858b14e108d60d182cd0a82056422080b906f60b0c026804100520ca411a893515a219745a74935805224d455789d3816e111a49ac04d00820ca422480490176048408e844717660cea11ac1a305860b342a080b9005224d40268041065205641bd8029004a02dc2238b0b0146171c11a8355139f170c4dfc37d0b8908d605b85c7005200941b88235066e16ec1a78101093216bc043822a83470b3406682cb0a82056422080b906f60b0c0258049005200945668b07172a02dc256817903460dc419b89bf069e0f3424a8499081608d44b6825516962dec2d4c2070aa5068e0128029160e0564025804901662d2c1d380a30aa613344a3820504aa2dea059c0b303451646051859100590b3606682cb0a820b340148acd05da2b2a166c0cd059615041618029004a02dc1668b0b172a16944f942cd895a106c16645a58746305a166c5ad0b4a12942be856312ae16a2066c0b9088215040148ac5059a03344e78b4102b20e9405984bb00522dac54981970fc5273e0148b8b095a2e1c56280b7004a2be41bd80fb0146175c1d384cd099205f42dd85d316e21b5e21c825b04a103360148b87016e009457c80cd0a960e5405185c6819b00a40248041023a033459242cd805211042a08ac5016e056405c837b05860b34223802917150b3622085410052009457c83a31682028c18e8ac5016e2e2c16684ad0d7f15242eb869f8b0612922a0c54105920b1c05c8441004a1a7c57e85a186820d442d0469f8a821b5c1638441004a0e8c34f8a9f01462ab234fc54107420e8c19283910dae02741638159088202e400380010d7e0d040518b49139e12ec0ff89af06a21a7c045817d0c0608e459c81bd0cd9273e16384410a820e8c36b80a305da2d0a35fc0250d7e0bec52b46bf804a12ec4d7858b14ad150636b809d05920b1c0ac844101720dec16180250d7e15040518afd088e2c022a0ca95009a01041948c170a82111e0268041065212b422383708daf110416382c90b3602dc35f4447805200942568337069e111c2bc849903fe08aa35fc6d71591169e1ea85a688830ce4220444d894a0d44351444188820a4436b8a5105e62b4a136c27504d9110622682c90881151e20583d10a8d110601184408d3f1afc1a8869e938b109c1eb49bf805200942398467069d264e21382491325113619c8c33089926ee026804b00160ba45ff815a935f001c000823b047e022a491c3d502b91b2e014802714f9036e12d859c816702cc003800103fe036c04545cb817e27ba2c5c0410002172a2a7c04b004600240c5839b830626c21a2c48301ab30945e940b9817203541a2839b07320e842a74447888e08d22a7c0b70046249400380010a9e12ec0ff808b01be26ea2a7c02305da28ea1cdc34501aa008c2a7839b147e0b1419c8a2a8737035405c83450a9e0e6c2c582c506ca1b2c19c8023142e012c01180090306065c4d946cb8096008c00486cb03122472365c4bb0096008c0038001001207fc0458339047e060c50b46c7809a008c005860b85d219822c5c0b9073603541a28023000e000449180b70b1612ec0ff808b01be26e22c5c3450046012c004841f0306286a2a7c345004600a405c8a35009a01241a8838e89f3094c5124345817200a4013802509f20b2c163835106ca0d8c1a28b9316b22c1c1ce8b4b0146175c2e18481093e15ec5d2894709850d16014802507320e8c5848b4d0146175c2e18481093e15ec2a68345065a171227cc0d509f202e22a5cb4105922d1227cc4f9067200a4012854b05922e2457c839d0d8d152e2a58b8d15fa0e740518b448a970e641d18aff01462d1a2a0c96d169102e605c85a281ab02e42d180d506ca008c01489c9004a2a84567839d14962aba226c029154d035606a82c70172113436b82c900920104013802515462ae42a085c701462ac40908267042e2b0c10386388a8308942a0444d81aa0b24012844d07320e7455885458a9613e61b2859a889b30cc55440d5817203541a885a281ab008c4e782c301aa162c0118399139a2d4c220c9a505e6272a1f8c49f08c615ea06ac3650046153c4e740b9809a01240118391078e0fc425580b9139a273c61b80d48563009401189c1004e271401489c90642274c1ea82b10a8a13cc04840d58586008c1b8832f06760bac4e540b987221b2c25583f1078e0b0c02680410052009c01180b909f228cc1948c17016e0dc411a844d01aa15e422083ed0b9a040c33c40d58052008c003800103fe022c06a89ee889b008c014804d072201041618a33065202dc0038001089a022c4d681790af210141688a07047e1524305858317d126b60148023146d1136026839100820b0c1948023005207fc2bc8a36846b001c00084cb097608d411c808a817311341f883c7016e02e44df83d5135902e6161804d0082008c4d78329017228224d7c2c30956008c4d783711492290436584ab182e1106026804b004e008c00380010012111422184bb03fe022c11f8c23093206040ab8441086926be01189af00460c840bc8a0a937f009c0118a1502f228124d6c0b7078e0fc422682c3009a010401189bf135a0ca44d749bf884200a401383ed0b4d26b601189ad135f))) (q (q (ReplayFast.packedGroup 6 0x112c26a82eb004e29fa26ac02714f5112e01382f905de2d5205cc077017602741b2844102ba00b41648027009a012426f8c0f017224ec61d8b5e82bb00b426f8c0f181224ec156815c88830b1c16480290a9629d41798b5087370e5c05c837909dd04761a883650b8503361a085c281730d04048407780ee02cc05c80cd005200941cd80a114b200a401189210176110402480410002046c08e803f05fa0e22220c0250052033c56d439b819a02ec2cd42d18142166a03bc0cd017200a40118921058601dc15881c280ef03340598073058612b405d854100520334168802312420e9403b808f897609bc0df830680ef02e405980cd05a202ec1cd80a100ee045c2d783770b8901de25c80cd017202cc16884ad01760e6c05080730092010408d80c700ee0cec2748477181e023c102822b02f2080a1e3c1bd04c10e6e0148025172e2c1a168c0290046248416182b1809a010405d85a5074625b419441c397160b2c5ca41bf8092010405d827902360e9406ec0dd0975033601480cd037e2cec014817d169d06fe0598029019a02e402480070386031c15880b30172033401481c3018e00945728073187e009c596802d09be303c4a48b3d09ce13540208001007e062c0df8259004e00a45968c3f009601242b9850a838701cc61f84ea83230e4416840cd819a02e405980a509d5033606680490052001c0638191017e2ca20c8c007018e012405c82cb017e00a45338b2505e62c9a082c049000e035c05f40cd858601340208191065202e405980cd020a112c21b80a5009601240148025005a137c2738c0f09aa29645458777125a070c10285591519041606680291535033602680410586064419480b90166029417780cd005a1394273850309aa0414014839b08962e421cdc4370052009c1e38b57009600240e0818b03060e6a1e3c02916e50e6e12c80a504b6012c02480290a1615cc5b04191817202cc05284e3072202e405980a5009200a40038107018e0644158c0bf14cd065e1d084ba83230bbc066c0c7009200a400380bf164d02e60148023016602e40cb89fb03220e440118029004a278404f809109e214040248007019a041a0c8c023005200944f080b30172065c4fd809f012213c428082b114660b4408380c7032226d2168c395078d06460118029004a278404f809109ea135450c8191063e168a0c8c041000200fc0c58029004606440e08a1e8563008c01489b505de28c20cbc0230052065c4f780cf1369065e01480230092001c2e540b9804600a405c80b3004a278449082b1013a027c4fd83a505a212ec20f804b0052008c004819685a300a40118049008209bc08d80dd13690ac62cd83650171033606385ca817302cc011802912420b0c02680410172033418e8329135a12b416885490b0615e42528219004e00a40118a0f004a278402580490c8e081c6148a2484ab0a941e480db88e60cea066c023005228cc05980b9017627ec0668395004e00a40118a0f004a278402580490432089412a8639040e2892066c02900460cf40268049071a28d205cc33d004600a401289e1058601240208371095602e451980cd182a27ea066c09f072a171a05cc33d0052008c1b884ab004a2784490804d00820ca460b896d13f6027c4df85c681670b0c014802301720dec22080cd0166036c15889211392274c4d642b185860ac4363804d0082305c19480270046274405b8a150a9e110c25d839b1379153e014802700460fb42d38a4885631b1c1bd8025004612b44e989c106820ac404e854186e208d6197833a81b7110406680b3017200a401180db09f208d451983950b4508d622080cd046a067405b84ad058602e41bd8029004a02cc1b88337069e12542a080db09f2009c011854f058a0e545068a2f07aa1ae22a7c027004628442d38a428a830134025843489f300a401189f913fe0b144fd419d8052008c51b8159945a0b1452040db819a008c2208235016e01240598041023a03640ac80da83370b14508415993720b144d940df943a0b1451040db8052008c4da40b3819a110405c80490052008c06d8159124227ec4e480bb0166037c4da4197830628620acc04900461b1c0ac89c713f202dc05980df136505660118025032e0e8c4ea8341138602dc1d086c7033612ec1cd81588337008c17689fc832f0b143638049004608d44ff80b7016626e406fc19b0fc6065c0ce40db819a02e4014802301be272451b89b5016e008c014892101f60dec02580490736111c1d384cd02fa287c06d84f8888f0e843b0439b935e162a06fc0b906f603ec06680df096a0e9c02580230012107c17d839a81bf02e43638441019a037c25d83a10b420b36012802313be0b144f2423580462d4c4e641a3804a008c4d340df804a008c0d189c103fe164406f89a683470d041bd80fb096e0e9c0ac82ef034607fc06f85908347008c4e541598a9e008c0ac823f047616444d2415986a2180a066c0b906f60b0c014802702b2150406682cb03462adc5ac8b5d016e111c1d0823509760bec3654235816e009c01489af0b1629f20d1c541059a068c11a83a30742154c32e4591800e00041b2808a8aa70e841c881590052009400380010aa62b4458584bb016e07fc04580c70b21154e1d08159009601240148025126a2a8425d80a30aa6098c2d48abe8aa7) (ReplayFast.packedGroup 6 0xfde00882e8874b11fc4ae8bce87470a7c1fb439d80ca0ca21cdc31508650e662b2810d821a12921cbc56f08750dce2428427097d0d6e24883e8869b257c0978c2c86870ab41eb4335884a02e2190c1cd03510bc61fc83ca85a7109412842d18c461094166c5670b2e1302158c405079509be12386ce84b7001c30b424d88fa2eb20e7c0ff0e49070e00385e4837f256c31141a387fe0fb20cec1cf0351066e212899a833314ac2604195890a2712066c31d01990646196837280ef03d403b40c384922f62060c0c3001e030402882e901e6056a0c1c0f500dd05762f885d9020a17ba0acc95f0cb504ae20482e6823b0c5c1a682d6820b255c09c85130ad1037e23a83ee81a310fc4c584a4805f2fe401740cd8592070a05fc3b9002502e623e8182816709f42c0409189961152047c12b178d01be03780c480ef0c4c1c5402d885e014c218401d803a00fa005c47f0756301c2504007804a008c005891500ee0b0c003802d012202cc4ea82b10172023c06884ba81670b0c0128023122a013402080bf059202cc0128023122a023c57382fd017212ea059c2c3004a008c48a804d008202cc05fc329056215e457540b38592009452e4091805a001c012800b00ee0b0c04882c9016629740128023122a013402083290af2297a059c2c3058e00940118915009a0104059832905f215e458040b38592009404782f316190246011800b004a001c016809103222792048c023004a2454161804d00820ca42bc89e8805b002c03b802d058e02fa016c007001601dc05980bf059200b40128a5d020a2b72016c0250046245416182b101220be452982c3004a0be452f82f9064202940138025005a137c6048a5512462982048c02500462454158802715c62bb458080a506422c0c01683d5127d001e00580770122001c16380cd0742009401189150976111c17b8a56819b0b1c01280cd14ae041456c40cd804a0be41758a5a800f02440128023001624540668007032d033617d81a281230094011800b00ee023c04880cd01a30bc44f140cd804a002c011809113ca245460884ad02fa276c06684bb017f012c01280230012276405f89a6819b008c01283a5099213344ea85ad0b3a1b5c2d5409180ee002c0478025016601cc16480910a8a2b9a048c025074a024417e8a5c812300940118915097609bc0df8a5c811f009416682c705922bf2005c00b01660b44059807700160244066809f01be03441268023023a13e41ce8159058a023c5154159873a008c51f808f8682066c0ce82c3011e105c20d8546811f0e94047411d80460e8c61989ea81bf034416180df06e1034612682c3004612b40ac831d03310336048800b00ee02cc16180d1019a037e0398234819b03341b840d18122002c03b802301a2175c256835b02b2170c1cc815c81a3002c0488077016601cc1618029004e0d442e1845706820d0c19d849f08d211cc2bd83f3174a108425f40918122037c0594091812212b400580b301a20cd40ca8291023a1afc169411d816601dc0688335032a110417c825b023a0e641a08a7684b702cc03b800b01a2024419a8195095a096a19ac00b01660b4419a425b84b62f0c2aa43358586093404882b1095a0344148800b00ee008c16985490b060cd41ce8a3f0682113219ac2b1004602e460d84bb05fa26e212dc39b0b8d065601180a113fe0be44d5409181a20b0c0598091032a02840cc824d804626ec48c4199804629041588a02832b002c03b819506c60d54066c0cd0955065600585d7012203441618029004a0cd40ca85c706e215542be85850a42155c1cb837b069e12642da8bed0b6d02460688291001602cc161809f03320e4412683710aaa0cf42c180910a9213cc272802d05a509360cc8391072612aa0ccc0b3013e002c2e383630166027c00585c70bae06560058077058600a40138351023a115c1a0834307da10840c1c58f097d034605980d101bf027c005859a81a301dc164800b0046034406f8c1b017226ec01181950975034603b82c90016060c1d2802301a2065617e82f1136d03464dd80490082008c25d826f023606fc06889a88307008c16480df93560bcc4fe40b984ee09e2005c3650172037c05d802313fa02e400580df030606460c885a28307008c51c802305f226da06fc00b05e60bac05c80bb004626e44d5819106ca168a005c0b90016037a05fc1950305002e02680230016182c05f800705860134020802305de0bec25d84470652112451e40bf800e0b0c02680410046244c4db89bd0af20bb40cb8328800f012c0248023000e00240cc89a91362060c11f80be8333008c08282ef13e1037e06f8107844a167206fc0230172066403b80df017613e412d8259013a02cc0248007049a0b140c88a230896041c06380bf13d9112e011850109e21ddc50b89ed040a25f2126c0bb09f2096c0118a2704b2012c02482190499066605c8077033205f40ce419b804e008c0cd8a0c8333008c0be8199088a2924013802907da008c01385a714290666161804d00820ca422583a1083e0662225c04b008208940ed41998d8e012c02480410046001c13684bb03b608fc0cc856a82bb0d0452240b9817601dc16380b902ba112c17c82ef1685112e0ae80b908960bac05d8a728897057403b82c7017629ba0aec077013a057405c8077058e)) (q (ReplayFast.packedGroup 6 0x18ca336c66d08f6128c2bd8ba5018519b62dd800906d211322ddc5a30012013402480410052009c01181210b76001c33e86ab093219b41c686ae8cfb002424e822b0092125c2dd8009008204842d180b9000e0134024833d071a00a401380230d5e19e4214867c8d5f040c5988b4d1402186630c894a8b7700242dd8be7048e16da355c0090b2b127411540098012168c2ca8029004e02e421086ab07da0dd400383ff0d111aae05c83750d5610a435746518a42163230dc029004628d41ea8a468013186c2d18595137e11ec2348007001219440f08be300e6276e14e833a8bbb0de42ee49d986d2096a30dc5a306ea186a4e9c421017118661ea80b88b2b26fc2d185950c5218641c084aa93a30b1c5c749cd8b460e041bf86969397001c0044595937e168c003859512e312ac0abc36700130e0434340018046075c0138181000200244b889b9082a055a2cac9bf042e191c11285d703be1a8c323808d0b46001c34a847b0052009c4e3849b07fe0fb421084bf0b2a149c10489c98496199a4e3c3810d4527161c08634937f26fc24989c386a6115a4dfc495000e26fc1a9868e937f12644df800708f60d4c31981df138616a411a49c386a627061488007054a002c34649bf86a6096a4c5c98b094126f628e81e10b4e118a4ddc3ff07dd26e620c84cb03aa11424dbc479066e080a4dac029004e009424b898d08ea08424d9c1310311253e01e894e85670ffc159496d899a2fc2320c41b0c81074e20e896c838f2f040ad405583a6071c02a4017802e00ca1e4c3c90ab20a524d8c23b175126be11d84ba93570194107497d847e2ea232ec13707890ac620a82b08a8b01d45f1444f87622e6221ac04f00a210ca025c415080a012c11e814d079611d44b24299854a105426483250a8a113c1fa843505fd012e32e8415080a15644d582a505320f3c1e4813708e611d4233833b00f6004c01280490096094c4d7897c927b0aec49e82fe935f05ac10849ad86ea238a4d5c405082a132c5e48ba69353125c0b385aa85330ecc14c49a7848e1fea32ec415055219724d2c239022e039a385c2470e15266e07c8252931b125c1f7497d84b6115c00384e90c65244e154891292e725bc07680f301c525b61da814107952576216818881d303a406241c9834e06a40e4818892b712dc2284951923a056a4a4c3ed0f22249a26bc6c701c6039c26b806b133a00840ad894784fe004a49fc1d5035106ce0d98188923b2fbc48e44d7802200340628bfd00a20e3e174815a81d7135c0fa40bd80860e3a038c0bd01c203ac038493b848e097a47dc497123211e241ac83511f524d61238828925b09f4491c1e703d2004a489c23d0536244a48cc1eb03da004a48acbd502b5244e04388b091f72204125884291f3091c261852b046122c65f9820303ce004a456c8b1085222b242dc03d0605066612381990461215e123822c906b092412388348caf025c4b9443188fa10c2328c6570702194240bc42517891e9612482508f47156c5fb4791892a0faa3c7c83f0e4e023445d4601800e18023b0c27d05790cb61c1832c8ebb092412e432d865a0d1a3adc29100150d0e2118342872f156c1cb4431890e122442b428384920a0c218438f808e0e3a399c49508f202fe1db80be8a0b105c14e85048e630cc436b410d931204342ca4725973e1b5e14b833a8d9f04f40a580128567125c0b383b705660fba34fc417060d15762ae869e8d971b2c25243f189060fc2365cbab132d15b65de856c807300e407342cd859a1afe1d6840e8a7b06f45ce853d04b91ae61ba880a89ef147427b4315862a0a2c174453d89b214f21bec32d06fa2f2a21ec1bd087919ae20a83ce89df1054277465d880a18e60a783ce8b7f001c2df461786ea1cc2305c48309021fb22c8c591067505961f783e902ca10ca301c38106fe205a2f7c0ed01c1138e27183048b970a3c00945c7822609ea2e1c49702ce0ec41fc83ea8b4f0cac23085a681e3077c07845ab87de0fac18c82b88747106c1d145a980e62f8a2d3cbdf0675065615681948b4b04e42d0c47d17ba2eb42be845f1839153e2d083790a9d168647c83770f5116763e389a10de5165e12489888b2302041b8458f892e0ee423c458b80b600fa2bfc57f11f60ddc3d5457f86ea0de43d245798af21d741bb881e8af30dd41bc875a8ae7218c1ba885a8ad71e3c1ba87908acb0a4419d4559876a04fc1e543f5882a0ec41fa83c88aaf125423c413582c20ee409a455584922e84225857b07262e945ec4553931a2fda281c1bb0a05153e1ba87a28a9710a424284be87e3077c1f84547855a128c2c1855f07ad12360ef848d08c51106210844108a915162bf84588a83101422c4513827213a62748ba08123075c048450b864a0e9a281c0fb04c11406192844e89f304e4146c1df03e90a2e145828c89df04dc27744f5875e10a420644f183be04dc0fa44ef87620fd41e544eb86120c5422a435b87f60d6a21ac31508690a0e141859889d3077c61744e7820203f439944e5892a0fca190c2370641138e1748309060d073e0e7879289bf040437544d581fa112a260c2a712d112b6122898488af001c34a444d800e19aa225c24913091126006800f12a20622217c04f00a210ba223c0f304a511060dd82608863122412484c0825f04bc2c6442f8312) (q (ReplayFast.packedGroup 6 0x24fe1258988926b092c5ec4917820604522a0c4150a81171e11c85c6873f03bc1cf430f80ce0c3a0a8c23b02a1111603384448867105c21942e58832245a00bc2e5002d0bc6232846d005a0fbc18c8bc105e2056a0e4c419039124b6240854689af12cc26b432d890e0cb248bc237127d163e0f5858e850f09f41434467803e2f6a1c7c46708ea11b41c74911810a01ec05f44df89be03fc081879689bf137c393490f8842170a486c24510f91b6604686d8917f0cbc1a74897824a0f4a43ec1e309f5164e24382470a5a164c2614295880e0a5242dc9270a290f5e16283d6906305ac2d54115848e04520d8c0fd174606c449d450b8992142a310c2a507e90f5e1d583d6884f109c48784291221109e212842712190c3e18786208adb0ee40c4419f87a6067a1cbc425072e2fda21dc56d0875018e03181208787078c2bb41f58272156c28e81f507851f0e1238bdd17ce161c1c9853f12751eee12389888397072c26586248eff04b40f74253837203e4129877f0472267407345cb810a0ce42e5477f8372266a3bec25108ad094e16a82528eef003c1dd8bcd0006022a14fc29f079d1abe23f8c2686270c4c3574725805224b2144c289057119e621286be87cf221c0818876855f0abc1f3422d881e2654116415392ce054c33c47238476054c45844f780ea029c27b8bd2871f0a2415e40b592460e3c23c4017816a005a31cc4170cf5156612280fd13090f26197833113510a561e4855912ce0a5431c4719899610640ea84588e1b08ec458470b854e0cea371c0fd02291b6625280a709b61612369c32508b11abe13f82e8801f003c002808a8d570a741b846a393b60dc234bc0f501891a2614e83068a8b077c2a24683884610ea33ecc0104a519e620e83cc8ccf092c32ecbdd0afa14843364651847a2592323c2910cb905460a880890405191652685a28c7f1c940094629883e216a083c41d0292041a307c60f0492092c38c4625847209ea222c1af088a076a1f3c2c90061083e033820e87c70f8c1f38478841f06bc1074621888a0ca230dc41903a212fa30cc6191076092c43d46198492091c4174409881209241238830850f0a1c19d460f8e161c322ebc7f10f8604e4431401780c2005a2e9c2491269171607e82828b770b241628a2c8aaf0cbc2ab444f8836113a1b7cba117a22e6a061c36f018516ce235847507d116b60b883ee81bf11ac06f459b8022003c0f7421982ce074420c83fd0302086400a81a9033e12dc22c845100c22574001803281b70a9406d86408ad715ac44b83790ef915ae1bb83750efd152e2b5837906ee22fa291c10f01021a2a0a0c3b50282190225fc23b028a06820fac45f03e90ec61fc83b10957106c5d343cb829210741e544a78972038a230c38f04fe056a21fc425081d0f3e20d83ce88670c9417f41b5836a26aa204c87d049620f21e9c1b503110e3618582be86e711841a4436f8b262efa19fc98b087d0bc60dc843285ab08e407142c18182245a059c2d5016508be0ee822e84f31eec07b87d084171c041c086fc83470c4414282c082af055c08181010dc5055e39180ff0f19041e1d882f080d301a404d40bb88fe10a425f40b7846e0754265827a813b12242918bd8805f211c1ba88488013194429c40018012168c0148027004a055c1b78ba30af62e940008381131202e41218421005e183c108847507e618842a58624805f00042d1815706de27642d98381174615ec2a6820b08c22f2a000c36f02ae0134024838d0b46041c0d18001013a02dc05d8219138a00ba000c15706de002408381a30b462e8c2bd8ba5093a0134024838d06e20e041b9833f0172191411584210001068e2d1849d009a01241c683d3042e086413c8371000e00a40138023070202e421081a30cf21abc2e643d3800e2714319863f017210840d1433f974615ec5d2857d0a3a12040148027004a0e044c480b90486108410881dd067e0f5430d8b090b3602840fb402f93a6001c013802500460e0405c83d315e22cc4509802f15750f4e014802507aa186c5a68b09159e00be0178776820f055c1b785a3174615ec5d281df0b2e041c105433f8052009c0128b5b15e20f4c19f84628417055c2d1836f070202e42108205174615ec5d28007093a0134024838d0052009401183710456082c0d185cd06e6174c000c4090001068e01480270345082e5d1857b0702147c240808d0416279c30c8b0886df168c1ba869682af0dbc35184ab02ae168a1b7c5a3000e25c41b785ad094e168a2d6c5ad06de0134024838d0b4616ec4e38647042e1712051c0251826175c55980a31549175e05080a515d1171604e85a30092010401281210d06304c0818ab301422ba22ddc5a30956086c4e245ad8b4616b40ab89c68b5b0dbc03980090b4600a40138025095618a424384a70c8e199c07b851b174a262425f82430842084423a83f30da6152c36c44a78c52077c04689c9090e148c4c4436f894e16ec2d184ab06de272a253c5a30bae273c255449386f2168a004c009092612ac2d644938012168c25385c50926055e00381568b8b270c35144a78012168c19e84a7138d16ee1b484568013168c1ba85bb0b46001c00485c506d21a222e2c37f0b8900262dd867d093a002404e822a8cfb12644e6466d83c608ba2ddc5bb0432001c2dd866d06d2) (ReplayFast.packedGroup 6 0x2f742be85210b1a1faa117c22f0cce129a117c3f1043e08ba27ec33b0c8e0392117c22f094e128c32e422f894e213410f84a317ba161c29f857d0a4220dc29681bd0f7e08bc36844a7911a087c25184a689ef133408b862489c315f42908bec894f0b4c44544a38ba620dc2e9824b10ed124e42788371052211c422838312c9119e098818688c70cbc107445781fa0f1a22ac76506f22122226c77906f2221a1f8c76506ee211a1e4c77906ee221205ac47708ea1b5c38580b48237011c028811a8723031416a4387851a2f4c09b807305110db614885a707e10d7626081e085131a2c281881e809b08fc026412388e60f22085c47308ee0a22073c123002a039a076c04f00a203cc076810b05f6129a1acc0f30bdd0006000845486870004233433180020cc2190c00112e10b860008910855f00042e5429580021c8a12dc0010e19054e00081528217000408540bf800202fa107c0010e6502d600080b4839700040e542078002083a0f0c0010c7d076e00088fa839300044b341b5800206d202ac00100a9070e0008294826700044a341218002248a074c0011225039600088b08157000448c40a780020b82009c0010025028e0008b9e80af04dc02b40a188421afa03fc07f0d1501e609b832080af073440f404d883e00f40d3402580b6076a011c49506e1003601e868b01ca072400680e88003008c1138000800f0ebc1a14001804a115c0118001039a1b1c10f821704da001c300825b0c66144c4b5404983c21aba020c137103d00060008025808216ea000c00108ae0d441b280410046001c2df825b0d0e009410b8632804b2e8c2bd851f0902001c01184cd03be151404684fb0bca009412186248083087c01140018046001c22b8217043e18cc000825b09060cbc0ef85a9000e008c10b8633090608942df821f04b615142f2833b00820a9440f868d0a261802020c023000e085c319821f01e2096a018c62d040500a6043864c804b008c07d811709ee1792011c35d089a17d42cf80230b9a11fc251857d0a42009410a85b70b69009e211843c804b16ec0e1402383860d8422685a3020601242cf804102420094099803100ae009c01480230dba27ea013c5a3089a040c018859f000204cc02b8027004a01240208121009a0d041c380a2804f009c012835d089a0854103863480630d4c0e14027804a04cc2cf8007089a01240208029004e008c1ac85a30242040c59689f701422aac0188b2f055e0cf402bc087000100c6024859f0082048401381c305c62cca012c027004a008c01889d70b3e001c024804100f22b7c09085190722015c5774079889a01e40e14031814e00c4055435986c2070a055c0071295029e018844d038601e41ae81c30bea167c0248041004a008c05589d509fa04842c3835917461a6a018c1c3089a00c403cc1030ce100c61ae847f0946161426d80a7015604cc06381c3000e16ec0f8803109c22fd403c435d83860d741b086b30b450d761ae81c28267070c1a981c306c20d9c32281c30b7608541b085a30bba0db422681c306c2168c2cf85e70b5e023408181330bbd0db624981c38b3e001c22685bf06da085411186330d2a118c0e180fd0ec5118e003836d044617d4347859f0d261df42314693800e17d4347869306d91df604383510ef91a4e00382150c6611341118695174215ec5d289930d2525ae20d868c8c9b1944316c4770675118e11e86c70c720dc21b6c5f5000e1a3c12d836d0c5a01cc003869508fe128c2bd857d0a3a156c3268c2d03c204dc06d847f000e1a341d5846312d6169a3bec0070d2a167c1b8832f13820cea316c0070bea1a3c1b6869508fe128c2be851d04b603dc32645f58c5a17d422b822306d90d76111835c8beb19c41a9862d072200041bc8989044617d404389da8da30514328469186f602e2316c02700521a441f6842104a2009c01483ed089a090c4da84210f4a091c316469187fe1a4424e8007089a1df4123864c8d23001c1e883fd0d221a4c1ff86d0933703f436c459f800e0da42cf498b80e6036a4c4c47308d200a401389ba903f08fc01e841f035116de5cd85b68b770d4c2dd4207840e26123b1c4ad0c991a46212869086db0d8c1aa800086bb0db41ae80008e5b10644d7467186c2168a226c44d0b460dd4338444d86c21132249c361092516ee1b08000878b15941e240cd819a29044e88b94884f109c5c240cd819a16ec51b425588360952367c16d0341180e30186cf103d11565cf833a881f12842be8563081d0c9e193845481bb0bd406e46cf87062062033c06706510cc623b833106661b3c328401d8606007417f428985120fca372c3790e01074e0e98351047e0d542bf4163848a058c5cd466b848a2f5a0e9c6e50cd6268c0e946e586a208fc11d85788cd70d4411d823f0af208dc11f83510a960d5c0e9866b122e08fc396866b06ea1b92396c3790cd70d4411f866b0e5a0ddc373466b86a208fc0398075065e0cec33582a50f4d19ae11f835100e601d4197833b052212942be855b17ee1ea22a0c77900ea1c6a228c3791001074e11f83510ad5067e0a481d10cd611440e9854105f2067a132c76304c925c609d814700251d8e123824b0ec51cd61238bd689bf137c46487a901fa1cd2137c13704dd25961238be692bb11d4235847108ee04c40b683d307d5))))) (q (q (q (ReplayFast.packedGroup 6 0x122c00342f18ab616941d68bf70f821ef4148848113790b9e5cd88a6838f12942bd851f0b4a071c3e942db851204dc27841c78de61f1c3ed890d0f9d07163c986e902061e9a0d8c4a50afa14742ad83ad06da2fda0cec59d0ea50626015859482a31dc43d085970f5100de234810a805708840154021883e00dc0ce4005800a00ec01084e2817f2df451482c716f100ae10f802a80fb06a403e81a68153013440f807d838a0622015c07d005602a410a824f065e125411d814517e60b6c0be81e90b12054405f8463038e0b9a054c02b07fa01f410a8107028a05f40f4881f0476080c039847d094215f42b18521036202a44ab86c88363188c0d88bed112a1e14390899b10fd06c638a88550ee220cc0d8883e83d311dc0f442e788f214041f942d385d20bfa132c4b5097d00be1e983ec8057087c03e802b005d09461a8819705fe04ae49380cc805f0b6c20f823b028a04ac10a8107093a00bc5f9824f04ca00c404481fb017e0b4c1978251041d0b4e19b837105a625240ad819705fd0b6e0a2816d02de1622169c94d0066150c0cb83e1019909960a28297054e0ce412d425185e21e42095c41903a202d61508015035102a627088708057087c03e8215047605141a98107093a093c23e829d006200a40398361016a133c30d81d105b605b40c084530056108424f857d0b0a158c26d80a904a102d611d814517e60a740188089017e26c4232815b0a862f0400b82e680fb01f41fc844e80fb0854110821f00fa0b4c1fe8361016a08f404383310676039c2a18638816b11f424f857d0ac60ff405a822f0842094430c82650d7e0ddc42e40b588fa127c2c3853f0afa158c29084c9045e0cb421081bb016a094422a824b0d7e21fa05ac2610946097203ec07d093a02d404383310d4502d603e849d06e20b4c20b829d06461414183899f178204aa03ec07d010e0cbc16983fd049e1254252857d0ab614841e2847507d202d21e2c651078a173203ec2d307fa01f2251c5650c1d01f6127832f03d212942be855b0b5e01f42ab854b0ad6091c4cc435d8c32128a169c215043e0b4c23e84a10afa156c2a085bf010e0cc419d829117ee0d7443845bf88fa12842be852108860ddc2df44e188fa0d7627088ae83cf021c328833117e6079c1ae45bf9186217c1b7889e824300a4090865085a7085416943c5826e08041e243b784920ffc5ce87530dc61bca169c21f08fa127c2c3853f05a60edc23e849f0b0e14fc270887f0b7e1f3a270c4e1093d159607e826487830de446442d397ba15f42b182d3084a1afc30c43b79066172c3e3407d87520edc1dc83c100fa15922d7c42b0cce16ba2e6c57317da228c1ba889883d3079c0f481fb0e161b5c00945cb907e06f429645bf837a1d722d6c8c911da243445244fb8906127c21cc57d0ac619e21ffc75d08721e921b9c08d06e613ea173c3ff0b5a0b9a2ddc4a50b6f15f42dac56312ad01ae08b89a500d60b522d7c78106f2228a2d4c4250f49168e25a84b70341167e043833113b50556043802901470cec0aa80a28aab241448184290f490a7e0a6829e88871dcc3cc8b9b0f0d02b63af8379104102a630c82650c1e1afc05480ad01fa1e3a16dc41903a2051430d82a102da0b6c1f68941088626ba278cc2d051a20ba150c6cf03010a4e40487fd17361fb212bc47f09e1048615082930241072e274880c8087011402180470226095c0e544f18902120c429419f89e2207a0a1c419033d028e0a180a28a8b1274017454190d622a41b788d08a5302f41d3451397da2012281c72d0c3614064a1815a894f00540c044a3894e128a276c83b10c61c4448b882e894f261433381030e3d128e33388a28927148422acbed10f511363c985550f4d10b61bc88c688571db41bc886284ab10d412b413f866604fa0e1c25500f6070a1dac3650b210ece2668bb0829f10741c4413f829e04fc009426987660ed403e426384c609a2206c11b074d0c6e11e867a80a3014418d8c0d074d05a624b842d02d20faa1f8c22f084210321f4c42b056e0fa21f3c29d00010f9625c895a8793074c0d3407d811201f2117c4c9082e1402112c47701560a844b4407d80fa004a097c07b000104361238250813f043445c409d813e13b202bc02f013a00bc11280fb00ae132c017884f111e092c473821f102a075c27b822f0fae04bc27c422f88322ed401e8c04844b238c1ba88e081f708bc017c02f044a03ea196c4170da508965ee857d0a422fb41e440fb87e200be07d802f0cce221c1ba888481f703ec02b832d022e08945f3432d8486075c27b40fb865a199c02b84a3065a21dc07d8887021a220c1ab871b07ce261207dc87708962f9c07d8224870708fc1f2432d894620a441b832d1092245c086870f06ae2112196c351092508961bd850a813b1e741bb88e080af015c447884f065a089439581e30496238404e88df06a226b204ec08d07060272196c057045f223c470822f06ea0d94471422f916e213c395822f11be0d44471810306fe030a117c24b065a14a443e405780ae08bc2268667089a1fac3b289a308aa01d41b2870e889b20a43fd848303be2f8c22683650a81015e11784a70a06144c33387eb0b4a168402b87be8a27212c40884dd84961372281c8890ff616942d080570f91129e11784a317ba15f4290864f0cda) (ReplayFast.packedGroup 6 0x106010814110d20624436814d000e095c24f85870a7e15f42ad81570c4e0d8402041578eb6039a020c8650e2a040c43481c704c206ec02086ba82830084003814102ae0d84215415783120a6a0a6c0210312095c41e883f1306127c2be8563082500860108141800e12742cf822a814b09a45fb80a50522039e198892e80b709146054021800e0084013c407093a0a7c11540218312001c010802705361e4c1b0842c804f009c12b849f0af6147c5d2857d0a420d8402d80e706f22e6c38e40e78b2e1b9a02dc90d0ad5009e12b8361093e15f4290815706f22e6c4484021800e062412b849f0af61534010805b0e4e009c464837d1181016e0c480070042095c24f857b0a9a147c01384df095a1c842d6837d1139009e1b0800680431e841bc836111d9001e010849d000e1514074822a800f001c24e822b0042062412b849f0b06157c2be855b093a0cc4043823d01d20cec148876106e2039c013805b17ee214417f82be80b7160c2af885510d20ab41678250804f219c5fb886c800f0084003814d004e201c45a84e9068a06c409b807301b622ca013c49d031200840a08007029a095c24f82330526151402583af0b06136402d87b9004e204a149c257093e15f428e87d50c4e16942748bd3022a23920a6c0e90a89001e010818904ae001c14c8595093e15f42ad8331010e03a419d829117ee233445c83af0529001e24e8007045502960d88292800f02940a681410042062412b849f0afa14842ad8583093a0cc4043823d01d20cec148876106e22fdc073800705fe09a65cd8892800f13642af8269000e1552134c7d9004e23c20a6c189046502960a080210312095c24f85870a7e15ec28f85830a921274115849d0662021c11e833b05221d841b880e704d203a4052814d05ff0ab4167c9210c71053600588ee81d3053407440a5893a102c005873911de24143f382ad078e0b3c0528ad08533095c24f857b0a9a147c393878f11762354156837306920d2c22e84bd0a8d0506010849d053208aa054c149028202a2154c3870c4d0a660f486d084d323cc39f890d1155008624e80210455065620283ce82a713a41a28115826e262a02dc2a500b50286202829880b715f428e857b0b4e1232010c02100af053401fc64104d2036a010c49d06e200840c48257093e15f42b1803f00ae016c26480a1106e20ec41e8839075a151c2108325082e30ac1f840a184ae127c02b80a10b0e14fc2be8563022a15141d784c912ae1c444288325082e03f4220892c822b1c4c20486e28143095c24f857d0ac6255c3b6405b84ae127c2c184d90abe15f42ad8545057e2fdc02d80a1107a0c4442040a184ae127c2c1855f09b215f42ad8bf70b0e14fc1bb80a10622217a050c7c50e26115c437405b8ee61d9c003876e80af1dc438a883f01fa0454419403f8042062402b81530552065412b849f0afa124c12b849f0afa156c5fb8291075a158c1bb887907860cac19d8089082e0bfc01f805b01420c9a154c257093e15f40ca8521053613545cd871e8537095c0e7c5b7093d065612b81950f161e4c3ca878d075a0a520cac257093e15f40ca8545093e15f41d7852117361dec214892c832b14845cd878282a7095c24f85830abe15140a98195039e0db41d7849f0b0613642af857d0ab62fdc18888bd052b10a42a341cf91ae13ec46641958a8a095c24f858309b20ddc0ca81cf052a1bc4013873a852b127c2c184d90abe15f42ad8bf706221cba0e7c257093e15f42a2856301fa255c2aa85870a7e160c2af8007078e1f620cac257093e15f42908b9b06ee226a0a9c1530f2a0e943cc415384ae127c2c18153032a13642af8423000e10f43a64195893e15f4290844282a716a43d740578042062412b849f0af615340a98057116a22ec46a88cf0f1e0ab4005834b06920a441bd832b05fe142c3f1833a80af095c24f81950afa148402b8b9b0e41015e12b849f0af6153424e855901fa015c45588a7112a002c156808d0db20a441a4807306560cea0cac57b0a3e1e5c37587a1121a1e120a9c0210312095c24f85870a7e160c26c85450be2054c0ca855901fa1f3c1e388ae832b0edc3a141538b06157c45d88d5119e065446d4021893a08ac010849d02a60dc20abc79f02ae112a0a9c419028a074411d81a9099219ec127815b0a06307a010c49d045600840a4815305360aa419c829482a708ec5f98153011200c2010c49d045615140c4849d04ae127c2c1855f039e0afc0108370857f21ac4338869000e2142010c545093a102c12b849f0b06157c2be855b00420946436887110aa06561d58194839f12741288370838b071427381cf118d09462a2818904a2095c24f85830abe0afc19688cd06db234400388b8865b16a436442bf8f5a1ce44678559114d09460a28545031212742058257093e15f42ad82bf00432fdc1488145047600c40448021083e00cc2a182508623108c1eb8682857f08ec5f9809b0a8a12742058257093e0cb445d88d50f1e0ab40058b0b05220afc188838d0a290cb611d832d12161d0c3d888f5001603f414886d900e600c2196c57b174a0cb44c9873e865b161c29f832d011a254c4d883a107fe2c3a196c57b174a264c4794143880a050a006c23f00190c9e264832681d303a40aa42ff864a1a7a032c065073d0abe19b82ae800f)) (q (ReplayFast.packedGroup 6 0x2e0200ec21f044608840aa807f01ce013400e8145047600c419c8351040611ac23a895d008e037c2d9816502de25341328050808f09f403485ab096a05bc1504031803a039c1a8804d10b6033200ec0e702aa01341108223043e01fc0188351049e20d40c4892705ae01a402384b5003901a608e840d05ad00c610f82230442055403f80e7009a0d44066809f00d200c414384b705720c5c206406981ce0d44026821f044608840aa807f019a249c127815b013e07ec044833700d101fe07488eb0f3a22dc42788e9084a1712034c3e30146060202cc181088a0fb2026c0e70442088c10f817902e601a40aa807f05220d4402c831d009a20d42188171072e053202cc3510e620a9c072825b097212dc0d2801d06060164294407f849e20d43fb835101f60cec0188333096e026c026808307ba03c40a9831d086201fa041c47308d2042c1f9831702360c2c1d3406982f2039c10f8223044207ec0ff8351067201a412780fb000e20d43fb81b101e20c740418431027d01fe03f808c827f093c003883501e21fdc0cb83a1063a0bb44d8813e83630f641ef89b6811b02343a3415395ea27741638af6827f054c003808d027e01fc3ee853d11b905c6484807f120d054e57d8b05058e278a09fc08d178a109446e87b310e603f406140e78446039c10f81568203040437640e7827e05fc0bb817102a6194407380df00321c9209fc223043e06c41278153000e20d4111821f099e08f43fb80e7027e26c40dccc2116d1054e111821f02a506c6111821f02f2054c11e81e682af00b4003824f02ad069613f82eb06261034174408381061d120abc83502ad067e3a282cd0e7906265148b8305922df20abc40b084d055610f800681ff03fc07e88ca82a7001c2bf41018e6e0404394408d90ea023447b4151800e20d2011c4910045020e0418746829b1ed41bb88fe828313dc48f80a5130104fe19c812b83d2080a088c2f308920692078c11101e20b1c1658b7a82232ddc51182c916e903b607c80ec81e328941628a26809b01343d940a38256028a074c5450e55035617680c9947a2db41638b90815b0c2c03340a583720952051c58b0601027e100833b050e11a423988310579020e218807f884a10ea02dc053186101361bb88fc807f158c35f402b88fa1094207400d88320032014c81f009a00860d589b2801b07440b383fd094e06a2003c09f001a001c432837510b9001e04f8021000e00a4010800d094a15f428e8007005600fc3b5837710b100fe1bc83750ed100ae04080db026e00ac1ba87f1185a20b2015c7ef185a20aa010c007044200840068007094a15f42bd803f06ae00aa01fc3750ae6175c365402b8a4200ac3f9895f105d00ae17887ee8043003400384a50afa158c02d8021094a161c29f857d0a3a0204015848106ae0204144860b10a204dc2d0402b839e0b6c3f94021894a15f42b18957107500360068007004200a6041803e804300a43138483094215f428e828d026e077c5f1807301b600360158029001a00843138483094215f429082e70b4a1822010c029000e233c1108029001a1f4c2d28626801b00a40068007004201fc1b28483094215f42908b9b029901fe1ab8365090612842bd8ba502a100863cb8365078100360148483000e0034250857d0b0e147429f83870442189a006c0290906001c00688c9022201fc010868a801b00a400688db0906127c2be851d000e0da411088b50c4e0c7c19f81bb033d003601480070102088400680f10c4d00a60148357000d01fe088807e805300a4015c221000d00a60038365005600a40038579054a127404083690b22036c398813e8057054c014c00706ca00ac01480a3015a120c250857d0a3a2f4c05287a70192112a052c3790899028e0d88578805700a40038365090600ac250857d0a42156c05280a306de120c250857b174a165c45140a3890612842be849d075a154c0d88291076a0cac1e1880106ea1ffa014c029013f0d94003403f854a028c01f40298052152a015c369000d00a60038365000e00a4040802b054a036c0aa8137039500ae04082a501b6055409b84e90d7100a6241849f0afa158c0148957118d00a60148619013d00a624181b11322154c09b829106ea00a440540218c4e01cc06a400b810a01ec0e44007800e002c010883f00560d44432402b8f8620ca010c0210b2a015c005802b094a15f42b1805b92ae10aa015c00706a200aa020c4290d7d00ae005859501d2039c14884a512fe13b2010c351000d002e00383510042055c02081570042120c24f857d0ab6001c02d800b02ae0084241849f0b0e14fc2be85210a3a001c3138bd300e60502005c1570042120c24f857d0a42062401580e91736002a0c4c1570042120c24f85870a7e15f428e82a882af0084003835111920dd4460414d86f2229202dc32f01d20d440a687391202016c453414d81ce021c11e84c1052e13f20a0c351028213e45cd85cf114d05063f286f30cd61f3a020c4df0895002e0738291114e002c45540218042015c2ca4021800e0d442ca8141029a0084020414d82822e842be855b000e039c1a8829117ee0d720a0c00702820d442a541418906127c2be85210ab6039c1488bf708a901060e2844a804f0de437040218906073a003c007004e0084003814100821dc41bc836110c9) (ReplayFast.packedGroup 6 0x8c183830506120e72011c03f0002045c08784a50afa15ec5d28073006a0cbc1a980af01b2021403d8113096200dc01182e1041e03fc2cd8043056e0ca417483008087139445f84210d2100de01f8001022e1274252857d0af62e94039803506a60ef42a2832f0ab6102c0248137006e0aec07d830b073900de05880cd04e60bb40c0808f019100d628e8121013e028c034819b13461eda000c03f008600d40008291067211f44d2849f05fa15f41d987a3013100060218351007e0d9411c83610072018402d80370e620cec070800100be11a4239843501cd016e1d9804f00de05f40a0403780c2010c1a8847d007e0d841de8545096200dc02d892700be166c02184cd007e0d9403983bd04720d842a28039066e127c2be855b0a3a03a44cb8bf7026e0f8c034807f006605ec2b885c680ff060451e81bb05960342034c09f04f1017e15c8581062e25b202dc2e100e60d9411c83610072127c2be855b01d2265c09b805b01060bb406680690065016e0b080df07da2ebc09a403789620d441b0817302fa05e427b8bef00b6029403f803700be04a42cd82b880bf0b841f9846b026a020c17a805e80c3010c1a8803f06ca08e41b083bd0a8a00e424e840b00de018439889a5057a005417d80cc80df0ecc027854280c31274021803f096201cc03783bd06c2102c1a8849b0a8a0cdc23384790b360af4030406f877a127402184cd007e0d84205835109361514239846d071e2f2419d846700e60186030824309ee05ec06a80cc80c3010c23e849f06ca0224078404f80c200ca021c04f007e042c021806f094a0a442be855b17ee189c0fa87cf09ba1f1a021c35306ae08e401c84cb008624cc01980bc821700fc027835306ae08e401c81190522042c2658043126600cc26b82f312a1042e2ae810a823300fc027835306ae08e401c806f0996010c499803303ae247413d406f88fa013c24f823500e6046c2be4039810a00e2027c06f007e08e402784cb1271013e01f8239094a15f42bd855b174a046408e80390242265c5fb81370522038419d8001009e11dc0c281348243189c0fa87e50f9e1f6c49f87c6823b12942be847d00e6046e074857d0a3a027c21c8278823312942be855b0af611f4024810b05220efc08c81f5137a17f208cc09f0bf1042e5888bf7013e1fa2037c49d007e08e4037810b06b21aac070410b80e611f424f857d0b6a03a207fc77f08f1038607680e080df11f401f823901020d64070824300de0cec148849f0afa14842a9862703ea16343e740fb8602036419d40e782c20fca044c2570afa03a41d2857b0a3e15f428e827903ea039c3fc8089103903c62bd851f0afa03c438287f5103621f440140f18a4207d42c687cc81db01bc19d40e98c4e07d45f287ce81cf158c0fa86270e0e2f3c38240e582f21c640da89b8817f10d4103839b0c5102de16f82e31871029e01e82d503aa02dc40782a280c301845f5409188ca12ea024c9970c4e16940244035822e142c192841703ae024427b80a7006a094a05ec3fd0a8500fe0038bdd0afa16d401f854e813b0dd444e403f807e08dc2668099175100fe00e809d007e2f742bd857d0a4211f41bb809f0fc20eb42a9829101462fb44de87b681472f742be83ad0ac610fc3e8409f97ba15f429085a50c4e0eb401585130ff1027601f801d17ba15ec5d2847d013a027c12580bd0ea61ab43aa403f803a00fc07380bf01ca028a073c03f013e02f405140e597ba15f429085a506f22fb43f840bf817e0de43e540bf8b4a114205ecbdd0afa14842d28bed0ead00fe20b8325007e1084048403f97ba15f428e80b9007e0dec313850b0b4a04640ce40a381460dd41bb875081471f7c1bc874e813f1d2c2d28758813b1d242d2875681370274104408d82ce0eea044c87d1009021e40e87f9068e1c1a041c07b055d01fe25a80ec80931f3c02487e880d713a4432400b88e6002c19d4069899a0e9c1a880bc80bf045c035839080b3017c0d440578516253a028c281024e2512026c4470aea038a00ec21500ae087c00e822302a10076026821f049e0074028841709920c6c3fb832502fe05ec22c405184460554028877506ee2182028c06900b2088c0aa801d009a01442fb80fd02c501463c480fd0506108402888ac80d308841118155009a007438b84890e8a067c2108429045e0ff43a04059843e088c0aa88d3108622040f1804d003a23741d6822d084210a446c805187fa08ba026c21f0446001c3618051009a087c111800700b201a41ba886080d3040c0b14059843e088c11080070c2d014610f8223000e0dd4450404d843e088c00388cb06ea2312023c0ff008e040c3d540478e5203fc3cd4031882e0c8c344401d80ae0072017c16d005d0076018814b027a08041f3801c80630074090821f000e088c00e83610afd0076111821f02ae0884111821f003a05fc00a8007049e20d4548401d803a08f40188145008e080c23b847108d600a2018c01d047a088c10f8031008e001c1278835037204aa023c087003900c600e823d02f2079a00ec04d003a00c417c8051028a08ec02c804712ba080a02cc23b028a0bdc0d34051803a00c410f822302aa0134073835101660bdc12788350582065c0fe8059011e2da2023c3390063088c0aa80e706a2087c110807f009a093c41a80bf124e))) (q (q (ReplayFast.packedGroup 6 0x14205841903a206840d4800d0676085c179815b122a016a006c499065e2fec09883bb05020cea002c00306a2002c1aa80130932074c197841f0e6200145fd8ba9077604c40d0826d006d001600181d3065e12c42a1833b003200ca001c41f000a000c0e9801b00f90016005801309320cbc0088bfb001e0014096808c800b003c009801117f6074c01983390016001400f83bb001a004c5fd800b07760adc197812906a20b4c0568180803f0014009801117f6003c19c83b9127900160028499002608440088bfb001e074c1a8800b06aa0cbc45f80f90976098c267801f026206b42d1401f801a0eea007c011002612641458339003a253c0074011800a074c019801f002201f460c826a803f007c5dd815b01f224aa00fc499065e0d3c5e08660800b00141a8803d012e074c0d4806d01c609cc0314005800a0254033400b8b9e002c1a881d302920d5419c897b042e0654267401383ca07ac0f680390052007c1ab82350026022c142894e80530d5c01c802903da07ac0f2832f003e08d40458041070500e601c83390e6202aa01cc1eb003d00a60f58029003f074c197841f00761c2c00f807c805311c40e98ba906a207b40f5847109320cbc13b801306ae00e4014811e807300e414b827706ae253c08f403983d60d5c1a98177041a07b40f281dd09320cbc099828506760d541a7807306f6019409b821702f203342e08039116e00fc40a88e3020603aa01cc4a517c207dc01c8be6808307b434b8657018900ce00a80590065005e197833b06a2074c01e868b03c201c428c8063002e0c0a01bc1d1099d00c60238100805b074c5d4402b89062562013c2270436093a00bc41f0221002e257802c800f196400588270436089c11487f1101a001c03483551031002e005882308fe005c41284a10afa158c01b40178af21274005882308fe12842be8563004e005c4104027882a0132005c3b11042002c2bc40178082189a005cbdd0afa158c00b88250cf2189a003c00b0e0e009c37d802b0e02001c37e820b090e00c4313400786aa001a015c363000f1c240058707000e0114381402780161c1c1b38709000e01ac381400b8086009c1b3800b0df61c0c037802a804f1c24003870301420a941fa870517ba15ec5d28027041602ec31340438dc2010c372402b8586010c10584170096189c005870300561b5423783850982249402e801509ae013a005c4010015012e384804b000e1c0a021c0a10e06001c02140278e0201bc381835306aa012c013406f800e0d543844007893a1c2400386f9042e0002003c0070e1101161d8804480d70e8c022c0450e0900de5e78626801712ac152800a80630c7c40b402b80561084214870500621c2400b806a806312cc20b83fb045e0f9438081bb04da1be437b803706aa1bf2015c02b0dc20de438080310df2001c021c3630e1100ae25984b7047225f437c86ef0dee1afc2b485630a6a15bc5cd843d0dea1c1c10d802a8063189c1d686f70086085c37a402b8e1200ac37c80b906f600c4192896d00d71b841bb86fe80631c041bf86fe805701ac384400784b2189c5ee857d0ac6001c27a8704800f189c5ee857d0df2001c2b1806f0e060eb40158707000e125c5ee857d0c4e1be42b1806f0e060eb41fe80310c4e1b841bc83f10e0101be03787050b861084035406f89ea189a035c10d0ded01a648685251735010e0f1804280cf0074045406580ca132c494406181ee146c269895e809301240d780be8093207c44b82a2805b1074237846508da11c42598107028605241e5802d0092016c0ad82f300bf05f40d4405b82fa064a02ac42f0189002612380090a5a06ec137881e809b012c20181c280930f342588478808b0e943134043849608b201fc8b7048e223a01cc9a7100d00de1c08592802f005c24b8031802e12740188473006e0b8419d40378522127400b8031075225da018c3fd042e059c0b48031131a0fac14e82a7052e0c644d4812306ae076c259854308c20054026403187fa059c018846f08ee048c01b850480630ff40b3898d082e130419d80810062150c16e804e806313041fe8167131a11e40ed8031050a10cc14b828f056a164201bc31512a900d6127815a80630acc112402f8ada05b44c640238276051c0978320802f001c000c01d007e08e40008523007a107c0118017022e0e2401c836109ae016a011c03d03aa0b9405382a30212039200bc4a50afa005c01182910ab62fdc01f8001083e11f404c8271103e04dc4c74023807e005c0848001094a15f42b1851d129e30e41848055103e04dc4ab862700d630b404e4017807e0004252857d0ab61a2c039801705222fdc20f803d0c4e01e40fc4017807e000424e8c39129e0c2400b835300ce0ca4151881f008a300a00bcc390d16253c00b833700f6164405b82d90a8625f4011849b04ea0a8c40f8125005d008e0148127068607bc1454001807e08e424e8001022e008c20b84cb126602445d9803104ce09cc0ad84eb08c100c620b833b01b202bc018869f060a16445db8bc1117d008e01f8001022e008c14884a50afa156c5fb862703ea1f941ba87e0804700fc0008117094a15ec2a68ba50afa043c011823506760cac23e855b006a04841d689970aee07cc3018335010d008e000803f01b201cc08b84a50af62e942be803506a6) (ReplayFast.packedGroup 6 0x15f428e850f0c861b14304801d0c4e2f4c08a818e801b000c2be800d0426158c4ab852100230054313400f802e0042006c01d0afa003400786270afa148400ac95f0cc5003e2b18005074a10444878232801b148400e800982b2187a001c0030bfe192c00e8020800f00140df8bdc8007001c002800909421204001866e801300640f88631000a00ac2978026800f15f4290801d004d00160048007000a00341bc801a801300341b58015000a00241bc85c88013005400e80090af2001407e8015001a01d406584ff03b226841bc821b0c750016004801f0012001c2f180230bb2003400284c50be6258c28684d3001d0016004800703e2008c0088005048212ea011c023004a00541bb86a6804f18544af864a804b002401185ed004e15440124027801a131c00485eb0022064401685e8804b14cc007402380120de41ba85ea803f00742ed401b86c619d200ac3630019004e33289790d01003e00480070bc225e42f1400d801e00260068669000e0034342801d0c56004c004860c802700340038685003a18ac334895f069a14c409b81390a22159c36689630dbe0ac432f86da801b001c1b1821b001a007c01a824f002600542fe862f04922c8c5b18a8f01ae1b5433281bd16de06ac0124015803e0034009824f006a25e4123853516462d8c547859901a6033c5608b3f002a2dfc261818308f6119a00ac0150c760dd431b401592f214bc2938247018e12240f183930135004e33a83750ce50036009837b04360034325863117da14ac49a400d803a086c009837b002a184c0068610802b007c009837b0436005412780770036196431780c3020608a42dc401b803e25e447c8247069a14d4242848914ca04dc09c8599046618ec17a863d00360fec29d4015802a17f2010c61500c20d3409c8073026e036c33b401b848e1eec0134013803e008c009801b130e2a1c06b80210cea19640148979098a2ee429886b70ace255c35e40218026006c0118a87019e2cdc010864b020616e410e824f0c5e09245b340218036004c010848711f2086c017402180420d54337402f849e18c41258b668043007c00d802300262a1c0678b37005e25e447c82470a62148424285670a7208cc0108026805f181c2ff85fd020623e42d8848706be181200dc01f0036181c2ff85fd070225e430285210a720d7c39a85b08037006c32c838106aa194a00dc01b005e08cc00f82310a6214442b3803100521af44ab818f09de1ada018c02f0466006c1c082310a4214e42988567004200c2013c2310a4214e4298851112c624ec12e81030d420d7c01340318726097c34086230cfd0086010841308220ea4210835b06aa0d9c49340218cfe1cd434e835f0ba1006e1aa801b070212f4010402f86aa00bc0108381090a194c0cc866e805f0f440d18013004600bc0678031097a2cd41778b65072a10a435e40318026008c1e881a3005e034c07982f301d900be54183d514f212f40db8a808027004c01140278b6216f40de85d48047007c0118185030e014c1fb4023963a008c01340298cea196430386c112f225844b14027964212f40138b1880472c7401184a9163d008e2108a6304d60bbc58d8021072a037458940218cea196435e8979132a104200fc01f007a29a40368a5b00422a74542823f083e0c0c4a78973151e0d5400d80b306822a5a00fc03d0046007c11f89310daa012200fc03d14c6007c29b82a2803f00f4010801e8047250c217896f0026008401e8a6b14da12f45324021807a08fc01080f501de038a010c03d083e0c341c5401f95122a1c25e8a80803719bc12386528033007430a401784d600f44988013126d00562fd800d891223e2003c00706c60032009c44900a90046060826a801b0034007c5f706ee1ad2006c6db003a18ac00686cd12ae15a429a895f0cd10036054860d0db600341218007003a18ac08286cd01421b7c10b864906a21a9424782d0801b001c27b81cd0c1a001c27b81bb03ae1b7c0c6850d0ac2188c36d4007800e00741ba861d0caa257c1a6852f0a6204dc0ec856701ee01cc06d86b112ae1aa2003c6c3003a1a9c1aa8699000e19644af85330aa20642005c3790bc1001620d815c80070014001800b0026126419781790022000c0bc800d001e1264009800300ae008a008c00d00a1003e00283570006002c0098499065e003c5fd8051003a1ddc19d400f82f200360bb8542800b000c0a38167065e004c00284990006049c20f800f012a084413180110932004c04a8211083e098c1ab8351023e000c005817517f605e40e98ba9075204dc1aa8205099e00341e8818b086e0cf4599815f0a1225d42798517012607045704011883e0d5c009807b002d003e002801308c50036018824d03890016001800508da12640b5817907dd001600182ab02ee1342001c35706a6085c20f832f00060cec0e9800d016a074c002801505e6003c33084ba801f0d441aa8036800b0cbc006800506a20f2400784990041003e1e481ab08da05b4017879117820c3c181400d800a000c0e9832f001a12c419d805f040a003c179815b0cfa016c10c8434801f12c40c58259039a06840d4816d002a246c283891e801b107c0e9800d02fa0682006c00500262fec1ed832f0b1e000c006870b08c5003624c809503660842002c1d30026000c0058355065e)) (q (ReplayFast.packedGroup 2 0x12000c0030002002c2be801d0ac6148400489570021002e2be82170a42002c33280a10cb20dd432a400b803a257c5f686108003000c006857d000a0004290800b0c7a2fb432d400b802a15f42908017001e053c0054017803a18445f68612801715f4290895f0cb202a400540158afa158c31180050002) (q (ReplayFast.packedGroup 1 0x14844bc8662800700141cc8007000a000412c800317ba15f429080128007001427a82330826116c22f84a10afa1484310800110ae196a000c001094a) (ReplayFast.packedGroup 0 0x600142dd8005000e0002001c0050002000c003cbdd0afa))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18539 : (runProg 6 (evenMask 217) (s18539,get4 s18539 0) p18539).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1.H3 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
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
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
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
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3951 := (m.poolC true [49] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3959 := (m.poolC true [52] [2, 4] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4003 := (m.poolC true [11, 35] [4] 0 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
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
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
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
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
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
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h3 h5 h28 h30 h46 h52 h63 h64 h84 h92 h93 h102 h106 h108 h109 h117 h127
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := posOk (f:=f) (i:=5) ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mpr h5)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u5 (R u1 Z4 1) 5)
  have u9 := (R u5 (R u1 Z12 1) 5)
  have u17 := (R u5 (R u1 Z13 1) 5)
  have u33 := (R u5 (R u1 Z14 1) 5)
  have u69 := (R u5 Z194 5)
  have u7 := Z300
  have u71 := Z301
  have u8 := (R u7 (R u5 Z302 5) 7)
  have u15 := (R u7 (R u5 Z308 5) 7)
  have u23 := (R u7 (R u5 Z309 5) 7)
  have u39 := (R u7 (R u5 Z310 5) 7)
  have u20 := (R u84 Z970 84)
  have u38 := (R u102 Z1924 102)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u6 := (R u7 (R u5 (R u1 Z195 1) 5) 7)
  have u13 := (R u7 (R u5 (R u1 Z205 1) 5) 7)
  have u21 := (R u7 (R u5 (R u1 Z206 1) 5) 7)
  have u37 := (R u7 (R u5 (R u1 Z207 1) 5) 7)
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have good : Claims4 f s18539 := ⟨⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z5333 u93 93),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u92 Z1328 92),Z6790,(R u92 Z1328 92),(R u92 Z1328 92)⟩,Z2703,Z4206⟩,⟨⟨(R u106 Z479 106),(R Z5519 u93 93),(R u106 Z479 106),(R u106 Z479 106)⟩,⟨(R u65 Z1694 65),(R (R Z6973 u6 6) u21 21),(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u57 Z3021 57),(R u5 Z4459 5)⟩,⟨⟨Z774,(R Z5839 u117 117),Z774,Z774⟩,⟨(R (R u102 Z1972 102) u110 110),(R Z7270 u52 52),(R (R u102 Z1972 102) u110 110),(R (R u102 Z1972 102) u110 110)⟩,Z3471,Z4792⟩,⟨⟨(R u84 Z1019 84),(R Z6468 u21 21),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u63 Z2407 63),(R (R Z7785 u37 37) u52 52),(R u63 Z2407 63),(R u63 Z2407 63)⟩,Z3861,(R Z4973 u93 93)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5397,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u92 (R u84 Z1434 84) 92),Z6834,(R u92 (R u84 Z1434 84) 92),(R u92 (R u84 Z1434 84) 92)⟩,Z2825,Z4294⟩,⟨⟨Z548,(R (R Z5564 u93 93) u109 109),Z548,Z548⟩,⟨(R u106 Z1753 106),Z7046,(R u106 Z1753 106),(R u106 Z1753 106)⟩,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R u5 Z4611 5)⟩,⟨⟨Z809,Z5996,Z809,Z809⟩,⟨(R (R (R Z2052 u8 8) u38 38) u39 39),(R (R Z7342 u13 13) u21 21),(R (R (R Z2052 u8 8) u38 38) u39 39),(R (R (R Z2052 u8 8) u38 38) u39 39)⟩,Z3570,(R (R Z4822 u93 93) u117 117)⟩,⟨⟨Z1124,(R (R Z6668 u37 37) u52 52),Z1124,Z1124⟩,(R u108 Z2497 108),(R u5 Z3939 5),(R Z5025 u117 117)⟩⟩,⟨⟨⟨(R u71 Z319 71),Z5440,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z1547 u93 93),(R Z6876 u52 52),(R Z1547 u93 93),(R Z1547 u93 93)⟩,Z2910,(R u5 Z4351 5)⟩,⟨⟨(R (R (R Z649 u69 69) u93 93) u109 109),(R (R Z5628 u109 109) u117 117),(R (R (R Z649 u69 69) u93 93) u109 109),(R (R (R Z649 u69 69) u93 93) u109 109)⟩,⟨Z1817,(R Z7139 u37 37),Z1817,Z1817⟩,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R u5 Z4663 5)⟩,⟨⟨Z897,(R Z6172 u13 13),Z897,Z897⟩,⟨Z2207,Z7461,Z2207,Z2207⟩,Z3620,Z4896⟩,⟨⟨(R (R (R Z1205 u8 8) u20 20) u23 23),Z6731,(R (R (R Z1205 u8 8) u20 20) u23 23),(R (R (R Z1205 u8 8) u20 20) u23 23)⟩,(R (R (R Z2581 u52 52) u54 54) u58 58),(R u5 Z4003 5),Z5213⟩⟩,⟨⟨⟨(R u71 Z367 71),(R Z5486 u109 109),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z6916 u6 6),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,(R u57 Z2947 57),(R (R Z4406 u93 93) u117 117)⟩,⟨⟨(R Z701 u110 110),(R Z5685 u109 109),(R Z701 u110 110),(R Z701 u110 110)⟩,⟨(R u108 Z1859 108),Z7191,(R u108 Z1859 108),(R u108 Z1859 108)⟩,Z3352,Z4735⟩,⟨⟨(R u84 Z947 84),(R Z6268 u13 13),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u108 (R u106 Z2279 106) 108),(R Z7653 u21 21),(R u108 (R u106 Z2279 106) 108),(R u108 (R u106 Z2279 106) 108)⟩,Z3801,(R Z4952 u93 93)⟩,⟨⟨(R u57 Z1242 57),Z6757,(R u57 Z1242 57),(R u57 Z1242 57)⟩,Z2651,(R (R u5 Z4067 5) u93 93),(R (R Z5288 u109 109) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z5343,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1364 u28 28),Z6801,(R Z1364 u28 28),(R Z1364 u28 28)⟩,(R u84 Z2711 84),(R (R u5 Z4239 5) u117 117)⟩,⟨⟨(R u106 Z486 106),(R Z5526 u93 93),(R u106 Z486 106),(R u106 Z486 106)⟩,⟨(R u65 Z1701 65),(R (R Z6981 u6 6) u21 21),(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R u63 (R u57 Z3031 57) 63),(R Z4482 u109 109)⟩,⟨⟨Z787,Z5860,Z787,Z787⟩,⟨(R u71 Z2007 71),Z7275,(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z3503,Z4797⟩,⟨⟨(R (R (R Z1075 u69 69) u93 93) u117 117),(R (R Z6488 u21 21) u52 52),(R (R (R Z1075 u69 69) u93 93) u117 117),(R (R (R Z1075 u69 69) u93 93) u117 117)⟩,⟨(R (R Z2450 u109 109) u127 127),Z7800,(R (R Z2450 u109 109) u127 127),(R (R Z2450 u109 109) u127 127)⟩,Z3866,(R Z4977 u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z5419 u93 93),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u92 (R u84 Z1440 84) 92),(R Z6854 u52 52),(R u92 (R u84 Z1440 84) 92),(R u92 (R u84 Z1440 84) 92)⟩,(R u63 Z2836 63),Z4306⟩,⟨⟨(R (R Z570 u28 28) u44 44),(R Z5574 u93 93),(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,⟨(R u106 Z1758 106),(R Z7065 u13 13),(R u106 Z1758 106),(R u106 Z1758 106)⟩,(R u108 Z3114 108),(R (R u5 Z4627 5) u109 109)⟩,⟨⟨(R u65 Z847 65),Z6020,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z2081,(R Z7378 u13 13),Z2081,Z2081⟩,Z3578,Z4836⟩,⟨⟨Z1128,(R (R Z6715 u6 6) u13 13),Z1128,Z1128⟩,Z2507,(R (R u5 Z3959 5) u117 117),(R Z5038 u117 117)⟩⟩,⟨⟨⟨(R u71 Z327 71),Z5447,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u63 Z1560 63),(R Z6883 u52 52),(R u63 Z1560 63),(R u63 Z1560 63)⟩,Z2921,(R u5 Z4363 5)⟩,⟨⟨(R u46 Z665 46),(R Z5634 u117 117),(R u46 Z665 46),(R u46 Z665 46)⟩,⟨Z1825,Z7147,Z1825,Z1825⟩,(R u126 Z3304 126),(R u5 Z4683 5)⟩,⟨⟨(R u84 Z903 84),Z6200,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R Z2213 u44 44),(R Z7466 u52 52),(R Z2213 u44 44),(R Z2213 u44 44)⟩,Z3656,Z4922⟩,⟨⟨Z1212,Z6741,Z1212,Z1212⟩,(R Z2607 u122 122),(R u5 Z4023 5),(R Z5223 u93 93)⟩⟩,⟨⟨⟨(R u65 Z415 65),(R Z5495 u117 117),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u92 Z1639 92),(R (R (R Z6926 u6 6) u13 13) u37 37),(R u92 Z1639 92),(R u92 Z1639 92)⟩,(R u121 Z2956 121),(R (R u5 Z4415 5) u93 93)⟩,⟨⟨(R u71 Z733 71),(R Z5703 u117 117),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R (R (R Z1923 u69 69) u109 109) u117 117),Z7199,(R (R (R Z1923 u69 69) u109 109) u117 117),(R (R (R Z1923 u69 69) u109 109) u117 117)⟩,Z3412,Z4745⟩,⟨⟨Z961,(R (R Z6288 u13 13) u52 52),Z961,Z961⟩,⟨(R u108 (R u106 Z2283 106) 108),(R (R Z7658 u21 21) u52 52),(R u108 (R u106 Z2283 106) 108),(R u108 (R u106 Z2283 106) 108)⟩,Z3809,(R Z4958 u109 109)⟩,⟨⟨(R u121 Z1271 121),(R Z6762 u52 52),(R u121 Z1271 121),(R u121 Z1271 121)⟩,Z2660,(R u5 Z4087 5),(R Z5303 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z5357,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1393,Z6813,Z1393,Z1393⟩,(R (R (R (R Z2743 u21 21) u37 37) u54 54) u61 61),(R u5 Z4255 5)⟩,⟨⟨(R (R (R Z515 u3 3) u9 9) u15 15),(R Z5552 u93 93),(R (R (R Z515 u3 3) u9 9) u15 15),(R (R (R Z515 u3 3) u9 9) u15 15)⟩,⟨Z1712,(R (R Z7007 u6 6) u52 52),Z1712,Z1712⟩,(R u121 Z3046 121),(R Z4498 u117 117)⟩,⟨⟨Z797,(R Z5869 u117 117),Z797,Z797⟩,⟨(R u71 Z2016 71),(R Z7290 u52 52),(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3531,Z4807⟩,⟨⟨Z1105,Z6532,Z1105,Z1105⟩,⟨Z2454,(R (R Z7821 u37 37) u52 52),Z2454,Z2454⟩,Z3881,Z4984⟩⟩,⟨⟨⟨(R (R (R (R Z164 u2 2) u3 3) u8 8) u20 20),(R Z5426 u93 93),(R (R (R (R Z164 u2 2) u3 3) u8 8) u20 20),(R (R (R (R Z164 u2 2) u3 3) u8 8) u20 20)⟩,⟨(R (R (R (R Z1471 u13 13) u21 21) u30 30) u61 61),(R Z6863 u37 37),(R (R (R (R Z1471 u13 13) u21 21) u30 30) u61 61),(R (R (R (R Z1471 u13 13) u21 21) u30 30) u61 61)⟩,(R (R Z2873 u117 117) u127 127),(R u5 Z4319 5)⟩,⟨⟨Z583,(R (R Z5582 u93 93) u117 117),Z583,Z583⟩,⟨(R (R (R Z1791 u3 3) u33 33) u39 39),Z7077,(R (R (R Z1791 u3 3) u33 33) u39 39),(R (R (R Z1791 u3 3) u33 33) u39 39)⟩,(R u126 Z3197 126),(R (R (R u5 Z4635 5) u109 109) u117 117)⟩,⟨⟨(R u65 Z854 65),(R (R Z6056 u6 6) u21 21),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u121 (R u106 Z2117 106) 121),Z7420,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,Z3594,(R Z4881 u109 109)⟩,⟨⟨(R u71 Z1167 71),(R (R Z6719 u6 6) u21 21),(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R u121 Z2535 121),(R u5 Z3983 5),(R Z5051 u117 117)⟩⟩,⟨⟨⟨(R u71 Z331 71),Z5475,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R Z1602 u93 93) u127 127),(R Z6896 u6 6),(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,Z2926,(R Z4386 u93 93)⟩,⟨⟨Z681,Z5640,Z681,Z681⟩,⟨(R (R Z1843 u44 44) u52 52),(R Z7156 u52 52),(R (R Z1843 u44 44) u52 52),(R (R Z1843 u44 44) u52 52)⟩,Z3318,Z4698⟩,⟨⟨Z907,Z6216,Z907,Z907⟩,⟨(R u108 (R u106 Z2269 106) 108),(R Z7474 u37 37),(R u108 (R u106 Z2269 106) 108),(R u108 (R u106 Z2269 106) 108)⟩,Z3739,Z4930⟩,⟨⟨(R u84 Z1221 84),(R Z6746 u52 52),(R u84 Z1221 84),(R u84 Z1221 84)⟩,Z2613,(R (R u5 Z4035 5) u117 117),(R Z5232 u93 93)⟩⟩,⟨⟨⟨Z436,(R Z5503 u117 117),Z436,Z436⟩,⟨Z1646,(R Z6939 u6 6),Z1646,Z1646⟩,(R u121 Z2960 121),(R Z4438 u109 109)⟩,⟨⟨(R u71 Z742 71),Z5804,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u102 Z1956 102),Z7224,(R u102 Z1956 102),(R u102 Z1956 102)⟩,Z3425,Z4778⟩,⟨⟨(R u92 (R u84 Z1004 84) 92),Z6324,(R u92 (R u84 Z1004 84) 92),(R u92 (R u84 Z1004 84) 92)⟩,⟨(R u108 Z2293 108),Z7705,(R u108 Z2293 108),(R u108 Z2293 108)⟩,Z3829,(R Z4962 u117 117)⟩,⟨⟨Z1288,(R (R Z6773 u13 13) u37 37),Z1288,Z1288⟩,Z2664,(R (R u5 Z4107 5) u117 117),Z5320⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z5383,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u92 (R u84 Z1428 84) 92),(R Z6822 u21 21),(R u92 (R u84 Z1428 84) 92),(R u92 (R u84 Z1428 84) 92)⟩,(R u126 Z2813 126),Z4278⟩,⟨⟨Z540,(R (R Z5560 u93 93) u109 109),Z540,Z540⟩,⟨(R u102 Z1744 102),(R Z7017 u6 6),(R u102 Z1744 102),(R u102 Z1744 102)⟩,(R u121 Z3060 121),(R u5 Z4595 5)⟩,⟨⟨Z803,Z5972,Z803,Z803⟩,⟨(R u71 Z2022 71),(R (R Z7334 u13 13) u21 21),(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3550,(R Z4813 u93 93)⟩,⟨⟨Z1116,(R Z6596 u52 52),Z1116,Z1116⟩,⟨(R u108 Z2485 108),(R Z7852 u52 52),(R u108 Z2485 108),(R u108 Z2485 108)⟩,Z3886,Z4988⟩⟩,⟨⟨⟨(R u102 Z291 102),Z5434,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R u126 Z1542 126),(R Z6869 u37 37),(R u126 Z1542 126),(R u126 Z1542 126)⟩,Z2888,Z4342⟩,⟨⟨(R u108 Z590 108),Z5619,(R u108 Z590 108),(R u108 Z590 108)⟩,⟨Z1813,Z7102,Z1813,Z1813⟩,(R u126 Z3208 126),Z4654⟩,⟨⟨Z882,(R Z6100 u6 6),Z882,Z882⟩,⟨(R u108 (R u106 Z2177 106) 108),Z7436,(R u108 (R u106 Z2177 106) 108),(R u108 (R u106 Z2177 106) 108)⟩,Z3615,(R Z4890 u117 117)⟩,⟨⟨(R u71 Z1175 71),(R Z6726 u6 6),(R u71 Z1175 71),(R u71 Z1175 71)⟩,(R u121 Z2548 121),(R (R u5 Z3995 5) u93 93),Z5196⟩⟩,⟨⟨⟨(R u71 Z362 71),(R Z5481 u109 109),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1606,(R Z6910 u6 6),Z1606,Z1606⟩,Z2930,(R (R u5 Z4395 5) u93 93)⟩,⟨⟨Z689,Z5645,Z689,Z689⟩,⟨(R u108 Z1849 108),(R Z7180 u13 13),(R u108 Z1849 108),(R u108 Z1849 108)⟩,Z3335,(R Z4714 u117 117)⟩,⟨⟨Z917,(R (R Z6248 u13 13) u21 21),Z917,Z917⟩,⟨(R u108 Z2273 108),Z7613,(R u108 Z2273 108),(R u108 Z2273 108)⟩,Z3763,(R Z4938 u93 93)⟩,⟨⟨Z1228,(R Z6752 u21 21),Z1228,Z1228⟩,Z2642,(R u5 Z4055 5),Z5279⟩⟩,⟨⟨⟨(R (R (R Z465 u2 2) u9 9) u42 42),(R (R Z5513 u93 93) u109 109),(R (R (R Z465 u2 2) u9 9) u42 42),(R (R (R Z465 u2 2) u9 9) u42 42)⟩,⟨Z1652,(R (R Z6959 u6 6) u21 21),Z1652,Z1652⟩,(R (R u121 Z2964 121) u122 122),Z4450⟩,⟨⟨(R u71 Z751 71),(R (R Z5819 u109 109) u117 117),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u102 Z1963 102),Z7265,(R u102 Z1963 102),(R u102 Z1963 102)⟩,Z3434,Z4786⟩,⟨⟨(R u92 (R u84 Z1011 84) 92),Z6424,(R u92 (R u84 Z1011 84) 92),(R u92 (R u84 Z1011 84) 92)⟩,⟨(R u62 (R u46 Z2364 46) 62),(R Z7774 u52 52),(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,Z3854,(R Z4967 u93 93)⟩,⟨⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z6785,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,(R u84 Z2696 84),(R u5 Z4191 5),Z5324⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),(R Z5335 u93 93),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1339 u122 122),(R Z6791 u52 52),(R Z1339 u122 122),(R Z1339 u122 122)⟩,Z2704,Z4218⟩,⟨⟨(R u106 Z482 106),(R Z5523 u93 93),(R u106 Z482 106),(R u106 Z482 106)⟩,⟨(R u65 Z1695 65),(R (R Z6975 u6 6) u21 21),(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R u57 Z3022 57),Z4462⟩,⟨⟨Z777,Z5854,Z777,Z777⟩,⟨(R (R u102 Z1974 102) u110 110),Z7271,(R (R u102 Z1974 102) u110 110),(R (R u102 Z1974 102) u110 110)⟩,Z3472,Z4793⟩,⟨⟨(R (R Z1072 u69 69) u117 117),(R (R Z6472 u21 21) u37 37),(R (R Z1072 u69 69) u117 117),(R (R Z1072 u69 69) u117 117)⟩,⟨(R u63 Z2413 63),(R Z7789 u52 52),(R u63 Z2413 63),(R u63 Z2413 63)⟩,Z3862,(R Z4974 u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z5398,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u92 (R u84 Z1435 84) 92),Z6848,(R u92 (R u84 Z1435 84) 92),(R u92 (R u84 Z1435 84) 92)⟩,Z2826,(R u5 Z4295 5)⟩,⟨⟨Z551,(R Z5566 u93 93),Z551,Z551⟩,⟨Z1754,Z7048,Z1754,Z1754⟩,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),Z4614⟩,⟨⟨Z810,Z6004,Z810,Z810⟩,⟨(R u102 Z2068 102),(R (R Z7364 u13 13) u37 37),(R u102 Z2068 102),(R u102 Z2068 102)⟩,Z3572,Z4829⟩,⟨⟨Z1125,(R Z6704 u52 52),Z1125,Z1125⟩,(R u108 Z2498 108),(R u5 Z3947 5),(R (R Z5032 u109 109) u117 117)⟩⟩,⟨⟨⟨(R u71 Z320 71),Z5441,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1553,Z6877,Z1553,Z1553⟩,Z2912,(R (R u5 Z4355 5) u117 117)⟩,⟨⟨(R (R (R Z650 u69 69) u93 93) u109 109),(R Z5629 u109 109),(R (R (R Z650 u69 69) u93 93) u109 109),(R (R (R Z650 u69 69) u93 93) u109 109)⟩,⟨Z1818,Z7140,Z1818,Z1818⟩,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R u5 Z4667 5)⟩,⟨⟨Z899,Z6176,Z899,Z899⟩,⟨Z2209,(R Z7462 u37 37),Z2209,Z2209⟩,Z3642,(R Z4898 u117 117)⟩,⟨⟨(R (R (R Z1207 u8 8) u20 20) u23 23),Z6733,(R (R (R Z1207 u8 8) u20 20) u23 23),(R (R (R Z1207 u8 8) u20 20) u23 23)⟩,(R (R (R Z2582 u52 52) u54 54) u58 58),Z4014,Z5215⟩⟩,⟨⟨⟨(R u71 Z368 71),Z5488,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u92 Z1633 92),(R (R (R Z6920 u6 6) u13 13) u21 21),(R u92 Z1633 92),(R u92 Z1633 92)⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u5 Z4407 5) u93 93) u117 117)⟩,⟨⟨(R Z702 u110 110),Z5691,(R Z702 u110 110),(R Z702 u110 110)⟩,⟨(R u108 Z1861 108),Z7194,(R u108 Z1861 108),(R u108 Z1861 108)⟩,Z3353,Z4742⟩,⟨⟨(R u84 Z948 84),(R (R Z6272 u13 13) u37 37),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u108 (R u106 Z2280 106) 108),(R (R Z7654 u21 21) u37 37),(R u108 (R u106 Z2280 106) 108),(R u108 (R u106 Z2280 106) 108)⟩,Z3803,Z4953⟩,⟨⟨(R u57 Z1248 57),(R Z6758 u37 37),(R u57 Z1248 57),(R u57 Z1248 57)⟩,Z2655,(R u5 Z4071 5),(R Z5290 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z5344 u109 109),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1365 u28 28),Z6805,(R Z1365 u28 28),(R Z1365 u28 28)⟩,Z2713,Z4246⟩,⟨⟨Z487,(R (R Z5528 u93 93) u117 117),Z487,Z487⟩,⟨(R u65 Z1703 65),(R Z6985 u6 6),(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u57 Z3032 57),Z4486⟩,⟨⟨Z788,(R Z5863 u117 117),Z788,Z788⟩,⟨(R u71 Z2010 71),(R Z7276 u52 52),(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z3505,(R Z4799 u93 93)⟩,⟨⟨Z1076,(R Z6492 u21 21),Z1076,Z1076⟩,⟨(R (R Z2451 u109 109) u127 127),(R Z7801 u52 52),(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,Z3868,Z4979⟩⟩,⟨⟨⟨Z141,(R (R Z5423 u93 93) u109 109),Z141,Z141⟩,⟨(R u92 Z1443 92),Z6860,(R u92 Z1443 92),(R u92 Z1443 92)⟩,Z2857,(R u5 Z4307 5)⟩,⟨⟨(R (R Z571 u28 28) u44 44),(R (R Z5577 u93 93) u117 117),(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,⟨Z1765,Z7069,Z1765,Z1765⟩,(R u108 (R u92 Z3116 92) 108),(R Z4630 u109 109)⟩,⟨⟨(R u65 Z849 65),(R Z6024 u52 52),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z2083,(R Z7380 u13 13),Z2083,Z2083⟩,Z3589,Z4847⟩,⟨⟨(R u71 Z1158 71),(R Z6716 u6 6),(R u71 Z1158 71),(R u71 Z1158 71)⟩,(R u57 Z2509 57),(R u5 Z3963 5),Z5040⟩⟩,⟨⟨⟨(R u71 Z328 71),Z5448,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u63 Z1566 63),(R Z6893 u6 6),(R u63 Z1566 63),(R u63 Z1566 63)⟩,Z2923,(R (R u5 Z4371 5) u93 93)⟩,⟨⟨(R (R (R Z673 u6 6) u13 13) u30 30),Z5636,(R (R (R Z673 u6 6) u13 13) u30 30),(R (R (R Z673 u6 6) u13 13) u30 30)⟩,⟨Z1831,(R Z7152 u37 37),Z1831,Z1831⟩,(R u126 Z3305 126),Z4686⟩,⟨⟨(R u84 Z904 84),Z6204,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R Z2214 u44 44),Z7469,(R Z2214 u44 44),(R Z2214 u44 44)⟩,Z3691,(R Z4923 u93 93)⟩,⟨⟨Z1217,(R Z6742 u37 37),Z1217,Z1217⟩,(R Z2608 u122 122),Z4026,(R Z5228 u93 93)⟩⟩,⟨⟨⟨(R u65 Z418 65),Z5496,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1640,(R (R Z6929 u6 6) u13 13),Z1640,Z1640⟩,(R u121 Z2957 121),Z4422⟩,⟨⟨(R u71 Z736 71),Z5705,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u102 Z1951 102),(R Z7200 u52 52),(R u102 Z1951 102),(R u102 Z1951 102)⟩,Z3413,(R Z4747 u117 117)⟩,⟨⟨(R u92 (R u84 Z998 84) 92),(R Z6292 u13 13),(R u92 (R u84 Z998 84) 92),(R u92 (R u84 Z998 84) 92)⟩,⟨(R u108 (R u106 Z2284 106) 108),(R Z7660 u21 21),(R u108 (R u106 Z2284 106) 108),(R u108 (R u106 Z2284 106) 108)⟩,Z3823,Z4959⟩,⟨⟨(R u121 Z1276 121),(R Z6764 u13 13),(R u121 Z1276 121),(R u121 Z1276 121)⟩,Z2661,(R (R u5 Z4091 5) u109 109),Z5315⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z5360,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u92 Z1421 92),Z6815,(R u92 Z1421 92),(R u92 Z1421 92)⟩,(R (R (R (R Z2744 u21 21) u37 37) u54 54) u61 61),(R (R u5 Z4259 5) u93 93)⟩,⟨⟨(R (R (R Z519 u3 3) u9 9) u15 15),(R Z5553 u93 93),(R (R (R Z519 u3 3) u9 9) u15 15),(R (R (R Z519 u3 3) u9 9) u15 15)⟩,⟨(R u106 Z1740 106),(R Z7009 u6 6),(R u106 Z1740 106),(R u106 Z1740 106)⟩,(R u121 Z3047 121),Z4502⟩,⟨⟨Z798,(R Z5956 u6 6),Z798,Z798⟩,⟨(R u71 Z2018 71),(R (R Z7295 u13 13) u21 21),(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3534,Z4808⟩,⟨⟨Z1108,Z6576,Z1108,Z1108⟩,⟨(R u46 Z2458 46),Z7824,(R u46 Z2458 46),(R u46 Z2458 46)⟩,Z3882,Z4985⟩⟩,⟨⟨⟨Z189,(R (R Z5427 u93 93) u117 117),Z189,Z189⟩,⟨(R (R (R (R Z1472 u13 13) u21 21) u30 30) u61 61),Z6864,(R (R (R (R Z1472 u13 13) u21 21) u30 30) u61 61),(R (R (R (R Z1472 u13 13) u21 21) u30 30) u61 61)⟩,(R (R Z2875 u117 117) u127 127),Z4322⟩,⟨⟨(R u92 Z584 92),Z5592,(R u92 Z584 92),(R u92 Z584 92)⟩,⟨Z1794,Z7079,Z1794,Z1794⟩,(R u126 Z3199 126),(R Z4642 u109 109)⟩,⟨⟨(R u65 Z856 65),(R Z6068 u6 6),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u121 (R u106 Z2119 106) 121),(R Z7421 u52 52),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,Z3595,Z4883⟩,⟨⟨(R u71 Z1169 71),(R Z6723 u6 6),(R u71 Z1169 71),(R u71 Z1169 71)⟩,(R u121 Z2541 121),Z3986,(R Z5052 u117 117)⟩⟩,⟨⟨⟨(R u71 Z332 71),Z5476,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R Z1603 u93 93) u127 127),(R Z6902 u6 6),(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,Z2927,(R (R u5 Z4387 5) u93 93)⟩,⟨⟨Z683,Z5641,Z683,Z683⟩,⟨(R (R Z1844 u44 44) u52 52),(R Z7158 u37 37),(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,Z3322,Z4702⟩,⟨⟨Z908,(R Z6228 u52 52),Z908,Z908⟩,⟨(R u108 (R u106 Z2270 106) 108),(R Z7486 u52 52),(R u108 (R u106 Z2270 106) 108),(R u108 (R u106 Z2270 106) 108)⟩,Z3756,(R Z4933 u117 117)⟩,⟨⟨Z1222,Z6747,Z1222,Z1222⟩,Z2625,Z4038,(R Z5243 u117 117)⟩⟩,⟨⟨⟨Z440,(R Z5504 u117 117),Z440,Z440⟩,⟨(R u92 Z1649 92),(R (R Z6940 u6 6) u37 37),(R u92 Z1649 92),(R u92 Z1649 92)⟩,(R u121 Z2961 121),(R (R u5 Z4439 5) u109 109)⟩,⟨⟨(R u71 Z745 71),(R Z5807 u117 117),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u102 Z1957 102),(R Z7230 u21 21),(R u102 Z1957 102),(R u102 Z1957 102)⟩,Z3427,(R Z4780 u117 117)⟩,⟨⟨(R u92 (R u84 Z1005 84) 92),(R Z6328 u37 37),(R u92 (R u84 Z1005 84) 92),(R u92 (R u84 Z1005 84) 92)⟩,⟨(R (R (R Z2321 u13 13) u37 37) u61 61),(R Z7712 u37 37),(R (R (R Z2321 u13 13) u37 37) u61 61),(R (R (R Z2321 u13 13) u37 37) u61 61)⟩,Z3830,Z4963⟩,⟨⟨Z1296,(R Z6776 u13 13),Z1296,Z1296⟩,Z2665,(R u5 Z4111 5),Z5321⟩⟩⟩,⟨⟨⟨⟨(R u65 Z66 65),Z5385,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u92 (R u84 Z1429 84) 92),(R Z6824 u21 21),(R u92 (R u84 Z1429 84) 92),(R u92 (R u84 Z1429 84) 92)⟩,(R u126 (R u102 Z2815 102) 126),(R Z4282 u109 109)⟩,⟨⟨Z543,(R (R Z5561 u93 93) u109 109),Z543,Z543⟩,⟨(R u106 Z1746 106),(R (R Z7020 u6 6) u52 52),(R u106 Z1746 106),(R u106 Z1746 106)⟩,(R Z3069 u127 127),Z4602⟩,⟨⟨Z805,Z5980,Z805,Z805⟩,⟨(R u71 Z2023 71),(R (R Z7338 u13 13) u21 21),(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3563,(R Z4814 u93 93)⟩,⟨⟨Z1118,Z6612,Z1118,Z1118⟩,(R u108 Z2486 108),(R u5 Z3895 5),Z4989⟩⟩,⟨⟨⟨(R u102 Z292 102),Z5437,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R u126 Z1544 126),(R Z6871 u37 37),(R u126 Z1544 126),(R u126 Z1544 126)⟩,(R (R (R Z2899 u52 52) u54 54) u64 64),(R u5 Z4343 5)⟩,⟨⟨(R u108 (R u92 Z591 92) 108),(R Z5621 u117 117),(R u108 (R u92 Z591 92) 108),(R u108 (R u92 Z591 92) 108)⟩,⟨Z1814,Z7104,Z1814,Z1814⟩,(R u126 (R (R Z3210 u110 110) u122 122) 126),(R u5 Z4655 5)⟩,⟨⟨(R u84 Z891 84),Z6112,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R (R (R u106 Z2187 106) u110 110) u122 122),Z7437,(R (R (R u106 Z2187 106) u110 110) u122 122),(R (R (R u106 Z2187 106) u110 110) u122 122)⟩,Z3616,Z4891⟩,⟨⟨Z1182,(R Z6728 u6 6),Z1182,Z1182⟩,(R Z2556 u117 117),Z3998,Z5205⟩⟩,⟨⟨⟨(R u71 Z363 71),(R Z5482 u109 109),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1614,(R (R Z6911 u6 6) u37 37),Z1614,Z1614⟩,(R u57 Z2939 57),(R (R u5 Z4399 5) u93 93)⟩,⟨⟨Z690,(R Z5647 u117 117),Z690,Z690⟩,⟨Z1851,(R Z7181 u13 13),Z1851,Z1851⟩,Z3337,(R (R u5 Z4715 5) u117 117)⟩,⟨⟨(R (R (R (R Z938 u3 3) u17 17) u20 20) u23 23),(R Z6252 u13 13),(R (R (R (R Z938 u3 3) u17 17) u20 20) u23 23),(R (R (R (R Z938 u3 3) u17 17) u20 20) u23 23)⟩,⟨(R u108 Z2274 108),Z7615,(R u108 Z2274 108),(R u108 Z2274 108)⟩,Z3776,(R Z4944 u109 109)⟩,⟨⟨Z1232,Z6753,Z1232,Z1232⟩,Z2643,(R u5 Z4059 5),(R Z5281 u117 117)⟩⟩,⟨⟨⟨(R u106 Z473 106),(R Z5515 u93 93),(R u106 Z473 106),(R u106 Z473 106)⟩,⟨Z1656,(R Z6963 u6 6),Z1656,Z1656⟩,Z3018,(R u5 Z4451 5)⟩,⟨⟨Z758,(R Z5821 u109 109),Z758,Z758⟩,⟨(R u102 Z1966 102),(R Z7266 u37 37),(R u102 Z1966 102),(R u102 Z1966 102)⟩,Z3437,Z4787⟩,⟨⟨(R u92 (R u84 Z1013 84) 92),(R Z6428 u37 37),(R u92 (R u84 Z1013 84) 92),(R u92 (R u84 Z1013 84) 92)⟩,⟨Z2401,Z7777,Z2401,Z2401⟩,Z3858,(R Z4970 u93 93)⟩,⟨⟨(R u92 Z1317 92),Z6786,(R u92 Z1317 92),(R u92 Z1317 92)⟩,Z2697,(R u5 Z4195 5),(R Z5328 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),(R Z5337 u93 93),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1341,Z6793,Z1341,Z1341⟩,(R u84 Z2705 84),(R u5 Z4219 5)⟩,⟨⟨(R u106 Z484 106),(R (R Z5524 u93 93) u109 109),(R u106 Z484 106),(R u106 Z484 106)⟩,⟨(R u65 Z1698 65),(R (R (R Z6976 u6 6) u21 21) u37 37),(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u63 (R u57 Z3029 57) 63),(R u5 Z4463 5)⟩,⟨⟨(R (R Z779 u8 8) u15 15),(R Z5857 u117 117),(R (R Z779 u8 8) u15 15),(R (R Z779 u8 8) u15 15)⟩,⟨(R (R u102 Z1975 102) u110 110),(R Z7272 u37 37),(R (R u102 Z1975 102) u110 110),(R (R u102 Z1975 102) u110 110)⟩,Z3498,Z4794⟩,⟨⟨(R (R (R Z1073 u69 69) u93 93) u117 117),(R Z6476 u21 21),(R (R (R Z1073 u69 69) u93 93) u117 117),(R (R (R Z1073 u69 69) u93 93) u117 117)⟩,⟨(R (R Z2448 u109 109) u127 127),(R Z7796 u52 52),(R (R Z2448 u109 109) u127 127),(R (R Z2448 u109 109) u127 127)⟩,Z3863,(R (R Z4975 u93 93) u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z5400,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u92 (R u84 Z1437 84) 92),Z6849,(R u92 (R u84 Z1437 84) 92),(R u92 (R u84 Z1437 84) 92)⟩,(R u63 Z2827 63),(R Z4298 u117 117)⟩,⟨⟨Z557,(R (R Z5568 u93 93) u117 117),Z557,Z557⟩,⟨(R u106 (R u102 Z1755 102) 106),Z7050,(R u106 (R u102 Z1755 102) 106),(R u106 (R u102 Z1755 102) 106)⟩,(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),(R u5 Z4615 5)⟩,⟨⟨(R u65 Z843 65),(R Z6008 u37 37),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u102 Z2070 102),(R Z7370 u13 13),(R u102 Z2070 102),(R u102 Z2070 102)⟩,Z3574,Z4832⟩,⟨⟨Z1126,(R Z6713 u6 6),Z1126,Z1126⟩,(R u108 Z2499 108),(R u5 Z3951 5),(R Z5034 u109 109)⟩⟩,⟨⟨⟨(R u71 Z321 71),Z5445,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1554,(R Z6881 u52 52),Z1554,Z1554⟩,Z2914,Z4358⟩,⟨⟨(R (R (R Z651 u69 69) u93 93) u109 109),(R Z5630 u109 109),(R (R (R Z651 u69 69) u93 93) u109 109),(R (R (R Z651 u69 69) u93 93) u109 109)⟩,⟨Z1819,Z7145,Z1819,Z1819⟩,(R u126 Z3301 126),(R (R u5 Z4679 5) u117 117)⟩,⟨⟨(R u84 Z901 84),(R Z6188 u21 21),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R Z2210 u44 44),Z7463,(R Z2210 u44 44),(R Z2210 u44 44)⟩,Z3647,(R Z4899 u117 117)⟩,⟨⟨(R u84 Z1209 84),Z6735,(R u84 Z1209 84),(R u84 Z1209 84)⟩,(R (R (R Z2586 u52 52) u54 54) u58 58),(R Z4018 u109 109),Z5217⟩⟩,⟨⟨⟨(R u71 Z369 71),(R Z5490 u117 117),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u92 Z1637 92),(R (R Z6923 u6 6) u13 13),(R u92 Z1637 92),(R u92 Z1637 92)⟩,(R u121 Z2954 121),(R (R u5 Z4411 5) u93 93)⟩,⟨⟨(R Z703 u110 110),(R Z5694 u117 117),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨(R u108 Z1862 108),Z7195,(R u108 Z1862 108),(R u108 Z1862 108)⟩,Z3355,(R Z4743 u109 109)⟩,⟨⟨(R u84 Z950 84),(R Z6276 u13 13),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u108 (R u106 Z2281 106) 108),(R Z7655 u21 21),(R u108 (R u106 Z2281 106) 108),(R u108 (R u106 Z2281 106) 108)⟩,Z3805,Z4954⟩,⟨⟨(R u121 Z1265 121),Z6759,(R u121 Z1265 121),(R u121 Z1265 121)⟩,Z2656,Z4074,(R Z5294 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z5345,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u92 Z1370 92),Z6810,(R u92 Z1370 92),(R u92 Z1370 92)⟩,(R (R (R Z2740 u37 37) u54 54) u61 61),(R u5 Z4247 5)⟩,⟨⟨Z503,(R Z5529 u93 93),Z503,Z503⟩,⟨(R u65 Z1704 65),(R Z7002 u6 6),(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R u57 Z3033 57),Z4490⟩,⟨⟨Z794,(R Z5864 u117 117),Z794,Z794⟩,⟨(R u71 Z2012 71),(R Z7278 u37 37),(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z3527,Z4800⟩,⟨⟨(R (R (R (R Z1100 u6 6) u21 21) u30 30) u54 54),Z6500,(R (R (R (R Z1100 u6 6) u21 21) u30 30) u54 54),(R (R (R (R Z1100 u6 6) u21 21) u30 30) u54 54)⟩,⟨(R Z2452 u127 127),Z7809,(R Z2452 u127 127),(R Z2452 u127 127)⟩,Z3875,Z4982⟩⟩,⟨⟨⟨(R (R (R (R Z162 u2 2) u3 3) u8 8) u20 20),(R Z5424 u93 93),(R (R (R (R Z162 u2 2) u3 3) u8 8) u20 20),(R (R (R (R Z162 u2 2) u3 3) u8 8) u20 20)⟩,⟨(R (R (R Z1469 u21 21) u30 30) u61 61),(R Z6861 u52 52),(R (R (R Z1469 u21 21) u30 30) u61 61),(R (R (R Z1469 u21 21) u30 30) u61 61)⟩,Z2858,(R Z4314 u93 93)⟩,⟨⟨(R (R Z572 u28 28) u44 44),(R Z5579 u93 93),(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨Z1773,Z7074,Z1773,Z1773⟩,(R u108 (R u92 Z3117 92) 108),(R (R u5 Z4631 5) u109 109)⟩,⟨⟨(R u65 Z851 65),(R Z6036 u6 6),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u57 Z2095 57),Z7416,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3591,(R Z4876 u109 109)⟩,⟨⟨(R u71 Z1163 71),(R Z6717 u6 6),(R u71 Z1163 71),(R u71 Z1163 71)⟩,(R u57 Z2512 57),(R u5 Z3967 5),(R Z5043 u117 117)⟩⟩,⟨⟨⟨(R u71 Z329 71),Z5451,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1600 u93 93),(R Z6894 u6 6),(R Z1600 u93 93),(R Z1600 u93 93)⟩,Z2924,(R Z4374 u93 93)⟩,⟨⟨Z679,Z5638,Z679,Z679⟩,⟨(R (R Z1839 u44 44) u52 52),Z7153,(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,(R u126 Z3306 126),(R u5 Z4687 5)⟩,⟨⟨(R u84 Z905 84),Z6208,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u108 Z2220 108),Z7471,(R u108 Z2220 108),(R u108 Z2220 108)⟩,Z3716,Z4928⟩,⟨⟨(R u84 Z1219 84),Z6743,(R u84 Z1219 84),(R u84 Z1219 84)⟩,(R Z2611 u122 122),Z4030,(R Z5230 u93 93)⟩⟩,⟨⟨⟨(R u65 Z424 65),(R Z5499 u117 117),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u92 Z1643 92),(R (R Z6931 u6 6) u13 13),(R u92 Z1643 92),(R u92 Z1643 92)⟩,(R u121 Z2958 121),Z4434⟩,⟨⟨(R u71 Z739 71),(R Z5798 u117 117),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u102 Z1953 102),Z7219,(R u102 Z1953 102),(R u102 Z1953 102)⟩,Z3415,Z4749⟩,⟨⟨(R u84 Z1000 84),(R Z6304 u21 21),(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨(R u108 Z2285 108),(R (R Z7665 u21 21) u52 52),(R u108 Z2285 108),(R u108 Z2285 108)⟩,Z3826,Z4960⟩,⟨⟨(R u121 Z1277 121),(R Z6771 u13 13),(R u121 Z1277 121),(R u121 Z1277 121)⟩,Z2662,(R u5 Z4095 5),Z5318⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z5361,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u92 (R u84 Z1422 84) 92),(R Z6816 u52 52),(R u92 (R u84 Z1422 84) 92),(R u92 (R u84 Z1422 84) 92)⟩,(R u126 Z2809 126),(R u5 Z4263 5)⟩,⟨⟨Z535,(R (R Z5555 u93 93) u117 117),Z535,Z535⟩,⟨Z1741,(R Z7011 u6 6),Z1741,Z1741⟩,(R u121 Z3058 121),Z4506⟩,⟨⟨Z799,Z5964,Z799,Z799⟩,⟨(R u71 Z2019 71),(R Z7324 u13 13),(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3545,(R Z4809 u117 117)⟩,⟨⟨Z1110,(R Z6580 u37 37),Z1110,Z1110⟩,⟨Z2463,(R Z7825 u52 52),Z2463,Z2463⟩,Z3883,Z4986⟩⟩,⟨⟨⟨(R u102 Z288 102),(R Z5429 u93 93),(R u102 Z288 102),(R u102 Z288 102)⟩,⟨(R u126 Z1539 126),Z6866,(R u126 Z1539 126),(R u126 Z1539 126)⟩,(R (R Z2877 u117 117) u127 127),Z4334⟩,⟨⟨(R u108 Z587 108),(R Z5594 u117 117),(R u108 Z587 108),(R u108 Z587 108)⟩,⟨Z1805,Z7090,Z1805,Z1805⟩,(R u126 Z3201 126),(R (R u5 Z4643 5) u109 109)⟩,⟨⟨Z859,(R Z6072 u6 6),Z859,Z859⟩,⟨(R u108 (R u106 Z2164 106) 108),(R Z7425 u21 21),(R u108 (R u106 Z2164 106) 108),(R u108 (R u106 Z2164 106) 108)⟩,Z3596,(R Z4885 u117 117)⟩,⟨⟨(R u71 Z1171 71),(R Z6724 u6 6),(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R u121 Z2542 121),Z3990,Z5054⟩⟩,⟨⟨⟨(R u71 (R Z333 u69 69) 71),(R Z5477 u117 117),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨(R Z1604 u127 127),(R Z6904 u6 6),(R Z1604 u127 127),(R Z1604 u127 127)⟩,Z2928,(R (R (R u5 Z4391 5) u93 93) u109 109)⟩,⟨⟨Z684,(R Z5643 u117 117),Z684,Z684⟩,⟨Z1845,Z7166,Z1845,Z1845⟩,Z3326,(R u5 Z4703 5)⟩,⟨⟨Z910,(R Z6236 u13 13),Z910,Z910⟩,⟨(R u108 (R u106 Z2271 106) 108),(R Z7606 u37 37),(R u108 (R u106 Z2271 106) 108),(R u108 (R u106 Z2271 106) 108)⟩,Z3760,Z4934⟩,⟨⟨Z1223,Z6749,Z1223,Z1223⟩,Z2632,(R u5 Z4039 5),(R Z5254 u117 117)⟩⟩,⟨⟨⟨Z452,Z5506,Z452,Z452⟩,⟨(R u92 Z1650 92),(R Z6941 u6 6),(R u92 Z1650 92),(R u92 Z1650 92)⟩,(R u121 Z2962 121),(R u5 Z4443 5)⟩,⟨⟨(R u71 Z746 71),(R Z5811 u117 117),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u102 Z1960 102),Z7257,(R u102 Z1960 102),(R u102 Z1960 102)⟩,Z3428,Z4784⟩,⟨⟨(R u92 (R u84 Z1007 84) 92),Z6332,(R u92 (R u84 Z1007 84) 92),(R u92 (R u84 Z1007 84) 92)⟩,⟨(R u62 (R u46 Z2351 46) 62),Z7769,(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,Z3833,Z4964⟩,⟨⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R Z6777 u13 13) u52 52),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,Z2693,Z4114,Z5322⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z5387,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u92 Z1430 92),Z6831,(R u92 Z1430 92),(R u92 Z1430 92)⟩,(R u126 Z2816 126),(R (R u5 Z4283 5) u109 109)⟩,⟨⟨Z546,(R (R (R Z5562 u93 93) u109 109) u117 117),Z546,Z546⟩,⟨(R u106 (R u102 Z1749 102) 106),(R (R Z7024 u6 6) u37 37),(R u106 (R u102 Z1749 102) 106),(R u106 (R u102 Z1749 102) 106)⟩,Z3071,(R (R u5 Z4607 5) u117 117)⟩,⟨⟨Z806,(R Z5984 u21 21),Z806,Z806⟩,⟨Z2030,(R (R Z7340 u13 13) u21 21),Z2030,Z2030⟩,Z3564,(R Z4819 u93 93)⟩,⟨⟨Z1119,(R Z6632 u37 37),Z1119,Z1119⟩,(R u108 Z2487 108),(R u5 Z3923 5),Z5000⟩⟩,⟨⟨⟨(R u102 Z293 102),Z5438,(R u102 Z293 102),(R u102 Z293 102)⟩,⟨(R u126 Z1545 126),(R (R Z6872 u37 37) u52 52),(R u126 Z1545 126),(R u126 Z1545 126)⟩,(R (R (R Z2900 u52 52) u54 54) u64 64),(R u5 Z4347 5)⟩,⟨⟨Z626,Z5622,Z626,Z626⟩,⟨Z1815,Z7123,Z1815,Z1815⟩,(R u63 Z3231 63),(R (R u5 Z4659 5) u117 117)⟩,⟨⟨(R u84 Z892 84),Z6144,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z2189,Z7454,Z2189,Z2189⟩,Z3617,Z4892⟩,⟨⟨Z1197,(R (R Z6729 u6 6) u52 52),Z1197,Z1197⟩,Z2560,(R u5 Z3999 5),(R Z5208 u93 93)⟩⟩,⟨⟨⟨(R u71 Z365 71),(R (R Z5484 u109 109) u117 117),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z6912 u6 6),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,(R u57 Z2945 57),(R Z4402 u93 93)⟩,⟨⟨Z692,(R Z5648 u117 117),Z692,Z692⟩,⟨(R u108 Z1853 108),(R Z7183 u13 13),(R u108 Z1853 108),(R u108 Z1853 108)⟩,Z3341,Z4722⟩,⟨⟨(R (R (R (R Z940 u3 3) u17 17) u20 20) u23 23),(R Z6260 u13 13),(R (R (R (R Z940 u3 3) u17 17) u20 20) u23 23),(R (R (R (R Z940 u3 3) u17 17) u20 20) u23 23)⟩,⟨(R u108 Z2276 108),(R Z7616 u52 52),(R u108 Z2276 108),(R u108 Z2276 108)⟩,Z3780,Z4945⟩,⟨⟨Z1235,Z6755,Z1235,Z1235⟩,Z2645,Z4062,Z5283⟩⟩,⟨⟨⟨(R u106 Z476 106),(R Z5516 u93 93),(R u106 Z476 106),(R u106 Z476 106)⟩,⟨(R u65 Z1689 65),(R Z6964 u6 6),(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u63 (R u57 Z3019 57) 63),(R Z4454 u117 117)⟩,⟨⟨Z770,(R (R Z5833 u109 109) u117 117),Z770,Z770⟩,⟨(R u102 Z1969 102),Z7267,(R u102 Z1969 102),(R u102 Z1969 102)⟩,Z3439,Z4790⟩,⟨⟨(R u92 (R u84 Z1014 84) 92),(R Z6452 u21 21),(R u92 (R u84 Z1014 84) 92),(R u92 (R u84 Z1014 84) 92)⟩,⟨Z2402,(R Z7780 u52 52),Z2402,Z2402⟩,Z3859,(R (R Z4971 u93 93) u109 109)⟩,⟨⟨(R u92 Z1325 92),(R Z6787 u37 37),(R u92 Z1325 92),(R u92 Z1325 92)⟩,(R u84 Z2699 84),(R (R u5 Z4199 5) u93 93),(R Z5331 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z5340,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1358,Z6799,Z1358,Z1358⟩,(R u84 Z2708 84),(R u5 Z4227 5)⟩,⟨⟨(R u106 Z485 106),(R Z5525 u93 93),(R u106 Z485 106),(R u106 Z485 106)⟩,⟨(R u65 Z1700 65),(R (R Z6979 u6 6) u21 21),(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u63 (R u57 Z3030 57) 63),Z4478⟩,⟨⟨(R (R Z780 u8 8) u15 15),(R Z5858 u117 117),(R (R Z780 u8 8) u15 15),(R (R Z780 u8 8) u15 15)⟩,⟨(R (R u102 Z1976 102) u110 110),Z7273,(R (R u102 Z1976 102) u110 110),(R (R u102 Z1976 102) u110 110)⟩,Z3501,Z4796⟩,⟨⟨(R (R (R Z1074 u69 69) u93 93) u117 117),(R Z6484 u21 21),(R (R (R Z1074 u69 69) u93 93) u117 117),(R (R (R Z1074 u69 69) u93 93) u117 117)⟩,⟨(R Z2449 u109 109),Z7798,(R Z2449 u109 109),(R Z2449 u109 109)⟩,Z3864,(R Z4976 u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z5401,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u92 (R u84 Z1438 84) 92),Z6851,(R u92 (R u84 Z1438 84) 92),(R u92 (R u84 Z1438 84) 92)⟩,(R u63 Z2830 63),(R (R u5 Z4299 5) u117 117)⟩,⟨⟨(R (R Z569 u28 28) u44 44),(R (R Z5573 u93 93) u117 117),(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨(R u106 (R u102 Z1756 102) 106),(R Z7061 u13 13),(R u106 (R u102 Z1756 102) 106),(R u106 (R u102 Z1756 102) 106)⟩,(R u108 (R u92 Z3107 92) 108),(R (R u5 Z4623 5) u109 109)⟩,⟨⟨(R u65 Z845 65),Z6012,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z2076,(R (R Z7377 u13 13) u37 37),Z2076,Z2076⟩,Z3575,(R Z4834 u117 117)⟩,⟨⟨Z1127,(R Z6714 u6 6),Z1127,Z1127⟩,(R Z2504 u110 110),(R u5 Z3955 5),Z5036⟩⟩,⟨⟨⟨(R u71 Z322 71),(R Z5446 u109 109),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u63 Z1557 63),Z6882,(R u63 Z1557 63),(R u63 Z1557 63)⟩,Z2916,Z4362⟩,⟨⟨Z652,Z5632,Z652,Z652⟩,⟨Z1822,(R Z7146 u37 37),Z1822,Z1822⟩,(R u126 Z3302 126),Z4682⟩,⟨⟨(R u84 Z902 84),Z6192,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R Z2212 u44 44),Z7465,(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3649,Z4901⟩,⟨⟨Z1210,Z6740,Z1210,Z1210⟩,Z2598,Z4022,(R Z5218 u117 117)⟩⟩,⟨⟨⟨(R u71 Z370 71),Z5494,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u92 Z1638 92),(R (R Z6925 u6 6) u13 13),(R u92 Z1638 92),(R u92 Z1638 92)⟩,(R u121 Z2955 121),(R Z4414 u93 93)⟩,⟨⟨(R Z704 u110 110),Z5696,(R Z704 u110 110),(R Z704 u110 110)⟩,⟨Z1867,Z7197,Z1867,Z1867⟩,Z3357,Z4744⟩,⟨⟨(R u84 Z952 84),(R Z6284 u13 13),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u108 (R u106 Z2282 106) 108),(R Z7657 u21 21),(R u108 (R u106 Z2282 106) 108),(R u108 (R u106 Z2282 106) 108)⟩,Z3806,Z4957⟩,⟨⟨(R u121 Z1270 121),Z6761,(R u121 Z1270 121),(R u121 Z1270 121)⟩,Z2659,Z4086,(R Z5299 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z5348 u117 117),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u92 Z1373 92),Z6811,(R u92 Z1373 92),(R u92 Z1373 92)⟩,(R (R (R Z2741 u21 21) u54 54) u61 61),Z4254⟩,⟨⟨(R (R (R Z514 u3 3) u9 9) u15 15),(R Z5530 u93 93),(R (R (R Z514 u3 3) u9 9) u15 15),(R (R (R Z514 u3 3) u9 9) u15 15)⟩,⟨Z1706,(R (R Z7003 u6 6) u37 37),Z1706,Z1706⟩,(R u57 Z3034 57),Z4494⟩,⟨⟨Z796,Z5866,Z796,Z796⟩,⟨(R u71 Z2013 71),(R Z7285 u52 52),(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z3528,Z4801⟩,⟨⟨(R (R (R (R Z1101 u6 6) u21 21) u30 30) u54 54),(R Z6512 u37 37),(R (R (R (R Z1101 u6 6) u21 21) u30 30) u54 54),(R (R (R (R Z1101 u6 6) u21 21) u30 30) u54 54)⟩,⟨(R (R Z2453 u109 109) u127 127),(R Z7810 u52 52),(R (R Z2453 u109 109) u127 127),(R (R Z2453 u109 109) u127 127)⟩,Z3880,(R Z4983 u109 109)⟩⟩,⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),(R Z5425 u93 93),(R (R (R Z163 u2 2) u3 3) u8 8),(R (R (R Z163 u2 2) u3 3) u8 8)⟩,⟨(R (R (R Z1470 u13 13) u30 30) u61 61),Z6862,(R (R (R Z1470 u13 13) u30 30) u61 61),(R (R (R Z1470 u13 13) u30 30) u61 61)⟩,(R (R Z2872 u117 117) u127 127),(R (R u5 Z4315 5) u93 93)⟩,⟨⟨Z573,(R (R Z5581 u93 93) u117 117),Z573,Z573⟩,⟨(R (R (R Z1787 u3 3) u33 33) u39 39),Z7075,(R (R (R Z1787 u3 3) u33 33) u39 39),(R (R (R Z1787 u3 3) u33 33) u39 39)⟩,(R u126 Z3195 126),(R (R Z4634 u109 109) u117 117)⟩,⟨⟨(R u65 Z853 65),(R Z6044 u6 6),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u121 (R u106 Z2112 106) 121),Z7418,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,Z3593,(R Z4880 u109 109)⟩,⟨⟨(R u71 Z1165 71),(R Z6718 u6 6),(R u71 Z1165 71),(R u71 Z1165 71)⟩,(R u57 Z2518 57),Z3974,Z5048⟩⟩,⟨⟨⟨(R u71 Z330 71),Z5452,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R Z1601 u93 93) u127 127),(R (R Z6895 u6 6) u37 37),(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,Z2925,(R (R u5 Z4375 5) u93 93)⟩,⟨⟨Z680,(R Z5639 u117 117),Z680,Z680⟩,⟨(R (R Z1842 u44 44) u52 52),Z7155,(R (R Z1842 u44 44) u52 52),(R (R Z1842 u44 44) u52 52)⟩,(R Z3315 u127 127),(R (R u5 Z4695 5) u117 117)⟩,⟨⟨(R u84 Z906 84),(R Z6212 u37 37),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z2241,(R Z7472 u52 52),Z2241,Z2241⟩,Z3722,(R Z4929 u109 109)⟩,⟨⟨(R u84 Z1220 84),Z6745,(R u84 Z1220 84),(R u84 Z1220 84)⟩,(R Z2612 u122 122),(R Z4034 u117 117),(R (R Z5231 u93 93) u117 117)⟩⟩,⟨⟨⟨(R u65 Z431 65),Z5500,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u92 Z1644 92),(R Z6938 u6 6),(R u92 Z1644 92),(R u92 Z1644 92)⟩,(R u121 Z2959 121),(R u5 Z4435 5)⟩,⟨⟨(R u71 Z740 71),(R Z5803 u117 117),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u102 Z1954 102),Z7222,(R u102 Z1954 102),(R u102 Z1954 102)⟩,Z3422,Z4768⟩,⟨⟨(R u92 (R u84 Z1001 84) 92),Z6316,(R u92 (R u84 Z1001 84) 92),(R u92 (R u84 Z1001 84) 92)⟩,⟨(R u108 Z2288 108),(R Z7699 u37 37),(R u108 Z2288 108),(R u108 Z2288 108)⟩,Z3827,Z4961⟩,⟨⟨(R Z1282 u93 93),(R Z6772 u13 13),(R Z1282 u93 93),(R Z1282 u93 93)⟩,Z2663,(R u5 Z4099 5),(R Z5319 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),(R Z5382 u109 109),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u92 (R u84 Z1425 84) 92),(R Z6821 u21 21),(R u92 (R u84 Z1425 84) 92),(R u92 (R u84 Z1425 84) 92)⟩,(R u126 (R u102 Z2812 102) 126),Z4266⟩,⟨⟨Z538,(R (R Z5559 u93 93) u109 109),Z538,Z538⟩,⟨(R u106 (R u102 Z1743 102) 106),(R (R Z7016 u6 6) u37 37),(R u106 (R u102 Z1743 102) 106),(R u106 (R u102 Z1743 102) 106)⟩,(R u121 Z3059 121),(R Z4590 u109 109)⟩,⟨⟨Z800,(R Z5968 u13 13),Z800,Z800⟩,⟨(R u71 Z2021 71),(R Z7325 u13 13),(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3547,Z4811⟩,⟨⟨Z1112,Z6592,Z1112,Z1112⟩,⟨(R (R Z2479 u44 44) u64 64),(R Z7830 u52 52),(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,Z3884,(R Z4987 u117 117)⟩⟩,⟨⟨⟨(R u102 Z289 102),Z5431,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨(R u126 Z1541 126),(R Z6867 u52 52),(R u126 Z1541 126),(R u126 Z1541 126)⟩,Z2878,(R (R u5 Z4339 5) u109 109)⟩,⟨⟨(R u108 (R u92 Z588 92) 108),Z5596,(R u108 (R u92 Z588 92) 108),(R u108 (R u92 Z588 92) 108)⟩,⟨Z1808,Z7100,Z1808,Z1808⟩,(R u126 Z3203 126),(R u5 Z4651 5)⟩,⟨⟨Z864,(R (R Z6080 u6 6) u37 37),Z864,Z864⟩,⟨(R u108 (R u106 Z2166 106) 108),(R Z7431 u21 21),(R u108 (R u106 Z2166 106) 108),(R u108 (R u106 Z2166 106) 108)⟩,Z3614,Z4887⟩,⟨⟨(R u71 Z1172 71),(R (R Z6725 u6 6) u37 37),(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R u121 Z2547 121),(R Z3994 u93 93),Z5193⟩⟩,⟨⟨⟨(R u71 Z361 71),Z5479,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R Z1605 u93 93) u127 127),(R Z6909 u6 6),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,Z2929,(R Z4394 u93 93)⟩,⟨⟨Z686,Z5644,Z686,Z686⟩,⟨(R u108 Z1846 108),(R Z7170 u52 52),(R u108 Z1846 108),(R u108 Z1846 108)⟩,Z3333,(R Z4710 u117 117)⟩,⟨⟨Z915,(R Z6244 u13 13),Z915,Z915⟩,⟨(R u108 (R u106 Z2272 106) 108),(R Z7612 u37 37),(R u108 (R u106 Z2272 106) 108),(R u108 (R u106 Z2272 106) 108)⟩,Z3762,Z4937⟩,⟨⟨(R u84 Z1226 84),Z6751,(R u84 Z1226 84),(R u84 Z1226 84)⟩,(R Z2634 u52 52),Z4042,Z5256⟩⟩,⟨⟨⟨(R (R (R Z462 u2 2) u9 9) u42 42),(R Z5509 u93 93),(R (R (R Z462 u2 2) u9 9) u42 42),(R (R (R Z462 u2 2) u9 9) u42 42)⟩,⟨(R u92 Z1651 92),(R Z6943 u6 6),(R u92 Z1651 92),(R u92 Z1651 92)⟩,(R u121 Z2963 121),(R u5 Z4447 5)⟩,⟨⟨(R u71 Z748 71),Z5814,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u102 Z1962 102),Z7258,(R u102 Z1962 102),(R u102 Z1962 102)⟩,Z3433,(R Z4785 u93 93)⟩,⟨⟨(R u92 (R u84 Z1010 84) 92),(R Z6404 u21 21),(R u92 (R u84 Z1010 84) 92),(R u92 (R u84 Z1010 84) 92)⟩,⟨(R u62 (R u46 Z2358 46) 62),Z7771,(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,Z3835,(R Z4966 u93 93)⟩,⟨⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z6780,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,Z2695,(R u5 Z4115 5),(R Z5323 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z69 65),(R Z5390 u109 109),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u92 (R u84 Z1431 84) 92),Z6832,(R u92 (R u84 Z1431 84) 92),(R u92 (R u84 Z1431 84) 92)⟩,(R u126 (R u102 Z2818 102) 126),(R u5 Z4291 5)⟩,⟨⟨Z547,(R (R Z5563 u93 93) u109 109),Z547,Z547⟩,⟨(R u102 Z1750 102),Z7045,(R u102 Z1750 102),(R u102 Z1750 102)⟩,(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),Z4610⟩,⟨⟨Z807,Z5988,Z807,Z807⟩,⟨Z2047,(R (R (R Z7341 u13 13) u21 21) u52 52),Z2047,Z2047⟩,Z3566,(R Z4820 u93 93)⟩,⟨⟨Z1123,(R Z6656 u37 37),Z1123,Z1123⟩,Z2489,(R u5 Z3927 5),Z5022⟩⟩,⟨⟨⟨(R Z294 u69 69),(R Z5439 u117 117),(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u126 Z1546 126),Z6875,(R u126 Z1546 126),(R u126 Z1546 126)⟩,(R (R (R Z2904 u52 52) u54 54) u64 64),Z4350⟩,⟨⟨(R (R Z646 u69 69) u93 93),(R Z5625 u109 109),(R (R Z646 u69 69) u93 93),(R (R Z646 u69 69) u93 93)⟩,⟨Z1816,Z7138,Z1816,Z1816⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64),Z4662⟩,⟨⟨(R u84 Z894 84),(R Z6148 u37 37),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z2204,(R Z7455 u37 37),Z2204,Z2204⟩,Z3619,(R Z4894 u117 117)⟩,⟨⟨(R (R (R Z1203 u8 8) u20 20) u23 23),(R Z6730 u6 6),(R (R (R Z1203 u8 8) u20 20) u23 23),(R (R (R Z1203 u8 8) u20 20) u23 23)⟩,Z2570,Z4002,Z5210⟩⟩,⟨⟨⟨(R u71 Z366 71),(R Z5485 u109 109),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z6915 u6 6) u52 52),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,(R u57 Z2946 57),(R (R u5 Z4403 5) u93 93)⟩,⟨⟨Z695,Z5678,Z695,Z695⟩,⟨(R u108 Z1858 108),Z7189,(R u108 Z1858 108),(R u108 Z1858 108)⟩,Z3351,(R u5 Z4723 5)⟩,⟨⟨(R (R (R Z942 u3 3) u20 20) u23 23),(R Z6264 u13 13),(R (R (R Z942 u3 3) u20 20) u23 23),(R (R (R Z942 u3 3) u20 20) u23 23)⟩,⟨(R u108 Z2278 108),Z7624,(R u108 Z2278 108),(R u108 Z2278 108)⟩,Z3789,Z4946⟩,⟨⟨(R u57 Z1239 57),Z6756,(R u57 Z1239 57),(R u57 Z1239 57)⟩,Z2647,(R Z4066 u93 93),(R Z5285 u109 109)⟩⟩,⟨⟨⟨Z478,(R (R Z5517 u93 93) u117 117),Z478,Z478⟩,⟨(R u65 Z1692 65),(R (R Z6965 u6 6) u37 37),(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u57 Z3020 57),(R (R u5 Z4455 5) u117 117)⟩,⟨⟨Z771,(R Z5835 u109 109),Z771,Z771⟩,⟨(R (R u102 Z1971 102) u110 110),Z7269,(R (R u102 Z1971 102) u110 110),(R (R u102 Z1971 102) u110 110)⟩,Z3454,(R Z4791 u109 109)⟩,⟨⟨(R u92 (R u84 Z1016 84) 92),(R Z6460 u21 21),(R u92 (R u84 Z1016 84) 92),(R u92 (R u84 Z1016 84) 92)⟩,⟨(R u63 Z2404 63),(R Z7784 u37 37),(R u63 Z2404 63),(R u63 Z2404 63)⟩,Z3860,(R Z4972 u93 93)⟩,⟨⟨(R u92 Z1326 92),Z6788,(R u92 Z1326 92),(R u92 Z1326 92)⟩,(R u84 Z2702 84),(R u5 Z4203 5),(R (R Z5332 u93 93) u109 109)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18539 ok18539)
