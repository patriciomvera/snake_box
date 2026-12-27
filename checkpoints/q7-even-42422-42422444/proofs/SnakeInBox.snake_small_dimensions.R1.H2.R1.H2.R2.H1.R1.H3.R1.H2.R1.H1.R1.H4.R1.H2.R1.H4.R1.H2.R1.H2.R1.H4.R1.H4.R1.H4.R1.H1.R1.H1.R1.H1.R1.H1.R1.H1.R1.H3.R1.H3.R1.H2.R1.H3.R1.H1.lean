import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H3_R1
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
private def s11061 : Store4 := (node (node (node (node (node (lf 548869) (lf 55531042054213) (lf 3277083) (lf 548869)) (node (lf 10403111059) (lf 13893198023) (lf 3441023) (lf 10403111059)) (node (lf 94569074278532) (lf 15772442787) (lf 828755801064947750) (lf 94569074278532)) (node (lf 4362477613) (lf 679987) (lf 4362477613) (lf 4362477613))) (node (node (lf 4630683653) (lf 1035941177416278210) (lf 3440961) (lf 4630683653)) (node (lf 14564139169) (lf 102762974726248130400632900) (lf 1638472) (lf 14564139169)) (node (lf 860197) (lf 131407277777095) (lf 909828291610361904) (lf 860197)) (node (lf 34638576050203) (lf 2007253) (lf 34638576050203) (lf 34638576050203))) (node (node (lf 774704907479523460) (lf 7047094345) (lf 3424597) (lf 774704907479523460)) (node (lf 86322065875085) (lf 66526426865737) (lf 134702523793446) (lf 86322065875085)) (node (lf 103915460059301) (lf 136904835916005) (lf 936857586492899398) (lf 103915460059301)) (node (lf 4362592315) (lf 2105533) (lf 4362592315) (lf 4362592315))) (node (node (lf 401425) (lf 15772246211) (lf 3359091) (lf 401425)) (node (lf 158333969637392) (lf 14564335777) (lf 7969876227838769135638) (lf 158333969637392)) (node (lf 4228243499) (lf 7315742821) (lf 8560262136579375169606) (lf 4228243499)) (node (lf 106115691421873) (lf 3326217) (lf 106115691421873) (lf 106115691421873)))) (node (node (node (lf 1597573) (lf 14295802051) (lf 3277089) (lf 1597573)) (node (lf 10182981046450943836164) (lf 184723389874192) (lf 1277980) (lf 10182981046450943836164)) (node (lf 125355869642884) (lf 128108474179749) (lf 7969786164642314584102) (lf 125355869642884)) (node (lf 97318457409680) (lf 2007219) (lf 97318457409680) (lf 97318457409680))) (node (node (lf 11074183301) (lf 1646665) (lf 3227973) (lf 11074183301)) (node (lf 1269787) (lf 1098997070630109380) (lf 1884262) (lf 1269787)) (node (lf 58827831877675) (lf 9076870068535266394310) (lf 1071957878195994672) (lf 58827831877675)) (node (lf 105015911276715) (lf 206716307144808) (lf 105015911276715) (lf 105015911276715))) (node (node (lf 1433745) (lf 128106595147973) (lf 3391845) (lf 1433745)) (node (lf 846764701413228692) (lf 14564368585) (lf 972878683977744396) (lf 846764701413228692)) (node (lf 103915728511117) (lf 128108541542600) (lf 1044949475108126800) (lf 103915728511117)) (node (lf 106115691405487) (lf 25636487230) (lf 106115691405487) (lf 106115691405487))) (node (node (lf 5436219409) (lf 13624713357) (lf 3408249) (lf 5436219409)) (node (lf 12953329821) (lf 14497218720) (lf 828753601907441700) (lf 12953329821)) (node (lf 11879702699) (lf 15906726061) (lf 11879702699) (lf 11879702699)) (node (lf 106115288670369) (lf 3260685) (lf 106115288670369) (lf 106115288670369)))) (node (node (node (lf 106663500726404) (lf 15369674949) (lf 3244331) (lf 106663500726404)) (node (lf 954848892909928580) (lf 1712329) (lf 116559775957036) (lf 954848892909928580)) (node (lf 15436464295) (lf 9003074085041038983332) (lf 909828290939273254) (lf 15436464295)) (node (lf 1466419) (lf 1859795) (lf 1466419) (lf 1466419))) (node (node (lf 598033) (lf 5436416071) (lf 3195211) (lf 598033)) (node (lf 12550643867) (lf 729111) (lf 8486367067296275890234) (lf 12550643867)) (node (lf 129205167038635) (lf 1908841) (lf 8560181059691454447664) (lf 129205167038635)) (node (lf 846779546229620890) (lf 136904835801273) (lf 846779546229620890) (lf 846779546229620890))) (node (node (lf 1695919) (lf 119311039013061) (lf 3457383) (lf 1695919)) (node (lf 10805829783) (lf 2040025) (lf 7969732112650693017622) (lf 10805829783)) (node (lf 8707709976289488486564) (lf 61030211084331) (lf 7969876249829001691198) (lf 8707709976289488486564)) (node (lf 105565935583390) (lf 3350935) (lf 105565935583390) (lf 105565935583390))) (node (node (lf 11879587985) (lf 15906513037) (lf 3539321) (lf 11879587985)) (node (lf 11476967587) (lf 6913040483) (lf 7231916400593078714404) (lf 11476967587)) (node (lf 11745452199) (lf 1957999) (lf 11745452199) (lf 11745452199)) (node (lf 5033730115) (lf 3244303) (lf 5033730115) (lf 5033730115)))) (node (node (node (lf 565253) (lf 1630279) (lf 3522871) (lf 565253)) (node (lf 12416458903) (lf 14295916739) (lf 1523770) (lf 12416458903)) (node (lf 7046832167) (lf 57731273252903) (lf 1071957877524906022) (lf 7046832167)) (node (lf 12550824083) (lf 958565) (lf 12550824083) (lf 12550824083))) (node (node (lf 1206988890464952324) (lf 5436416069) (lf 3244369) (lf 1206988890464952324)) (node (lf 18143888236557) (lf 1777753) (lf 126456722931776) (lf 18143888236557)) (node (lf 1417261) (lf 66527500738633) (lf 972881985465417790) (lf 1417261)) (node (lf 12953559213) (lf 9187586568371679461560) (lf 12953559213) (lf 12953559213))) (node (node (lf 2214731789) (lf 1663051) (lf 3441003) (lf 2214731789)) (node (lf 12819095703) (lf 1654938) (lf 7969786155846221561878) (lf 12819095703)) (node (lf 1433647) (lf 131407411765419) (lf 8560226106682844512324) (lf 1433647)) (node (lf 1581121) (lf 3178761) (lf 1581121) (lf 1581121))) (node (node (lf 1812111379) (lf 129755929673868) (lf 3416479) (lf 1812111379)) (node (lf 15235113123) (lf 15772459235) (lf 936849888569327652) (lf 15235113123)) (node (lf 16040452263) (lf 131407411994799) (lf 16040452263) (lf 16040452263)) (node (lf 14161600707) (lf 3195157) (lf 14161600707) (lf 14161600707))))) (node (node (node (node (lf 1161964990027153412) (lf 46734143692805) (lf 3178785) (lf 1161964990027153412)) (node (lf 1220629) (lf 16040714443) (lf 3473791) (lf 1220629)) (node (lf 125355869642914) (lf 1876069) (lf 828759099599880230) (lf 125355869642914)) (node (lf 106114751766673) (lf 1666395640378834994) (lf 106114751766673) (lf 106114751766673))) (node (node (lf 10000375941) (lf 126457260597442) (lf 3522881) (lf 10000375941)) (node (lf 972878685320429716) (lf 102762974726248130400632852) (lf 125358553464916) (lf 972878685320429716)) (node (lf 860209) (lf 131407277777063) (lf 936849889374634032) (lf 860209)) (node (lf 1414164371814629418) (lf 16712130791) (lf 1414164371814629418) (lf 1414164371814629418))) (node (node (lf 385041) (lf 7047159881) (lf 3490133) (lf 385041)) (node (lf 103914386186389) (lf 14564368585) (lf 134705745166440) (lf 103914386186389)) (node (lf 95119232770189) (lf 128108608659657) (lf 972886383511928902) (lf 95119232770189)) (node (lf 532543) (lf 1941693) (lf 532543) (lf 532543))) (node (node (lf 663569) (lf 1925323) (lf 3391859) (lf 663569)) (node (lf 10805829789) (lf 17248755873) (lf 828753601236353050) (lf 10805829789)) (node (lf 7449468971) (lf 7315693613) (lf 8560262142076933308496) (lf 7449468971)) (node (lf 106115691323553) (lf 3178765) (lf 106115691323553) (lf 106115691323553)))) (node (node (node (lf 1335443) (lf 15369543875) (lf 3326241) (lf 1335443)) (node (lf 14295408787) (lf 184723389874192) (lf 102265050841116) (lf 14295408787)) (node (lf 843815) (lf 9003074085041039229124) (lf 855785095410728998) (lf 843815)) (node (lf 864788446912544912) (lf 2023651) (lf 864788446912544912) (lf 864788446912544912))) (node (node (lf 13221666949) (lf 44535120453701) (lf 3162439) (lf 13221666949)) (node (lf 1270046982634954770) (lf 1098997070630109332) (lf 1917034) (lf 1270046982634954770)) (node (lf 10994520702001000833058) (lf 9076870068535266394278) (lf 7305793455477668479024) (lf 10994520702001000833058)) (node (lf 105015911211163) (lf 206716307144792) (lf 105015911211163) (lf 105015911211163))) (node (node (lf 1695889) (lf 119311039013063) (lf 3424613) (lf 1695889)) (node (lf 846764701413228684) (lf 16711885013) (lf 828753600833699860) (lf 846764701413228684)) (node (lf 103915460010125) (lf 136355080077512) (lf 1071971072872398928) (lf 103915460010125)) (node (lf 106115691405471) (lf 2105593) (lf 106115691405471) (lf 106115691405471))) (node (node (lf 10805715085) (lf 15906463885) (lf 3424633) (lf 10805715085)) (node (lf 1581217) (lf 17181638816) (lf 7305658340891777351716) (lf 1581217)) (node (lf 11879702695) (lf 1941733) (lf 11879702695) (lf 11879702695)) (node (lf 141300197630113) (lf 3326221) (lf 141300197630113) (lf 141300197630113)))) (node (node (node (lf 106501) (lf 14295801989) (lf 3408183) (lf 106501)) (node (lf 10604437650) (lf 1728595) (lf 125355869110316) (lf 10604437650)) (node (lf 319525) (lf 1892455) (lf 936849888703545382) (lf 319525)) (node (lf 483379) (lf 1728691) (lf 483379) (lf 483379))) (node (node (lf 145140366835716) (lf 5973286983) (lf 3342667) (lf 145140366835716)) (node (lf 837756402579759250) (lf 5973270551) (lf 116560715481146) (lf 837756402579759250)) (node (lf 837765199746654370) (lf 7047274597) (lf 882809992917844030) (lf 837765199746654370)) (node (lf 12953559227) (lf 9445854497302812360920) (lf 12953559227) (lf 12953559227))) (node (node (lf 113261375897744) (lf 128107132035269) (lf 3539303) (lf 113261375897744)) (node (lf 12819112095) (lf 16711885001) (lf 828753600967917590) (lf 12819112095)) (node (lf 8707655931444491223180) (lf 61030076604459) (lf 7969885257028256448574) (lf 8707655931444491223180)) (node (lf 864796144299262110) (lf 3449251) (lf 864796144299262110) (lf 864796144299262110))) (node (node (lf 14027071633) (lf 15906414733) (lf 3187075) (lf 14027071633)) (node (lf 12013838499) (lf 7181475939) (lf 7305703376888051138596) (lf 12013838499)) (node (lf 12819226795) (lf 7449960551) (lf 12819226795) (lf 12819226795)) (node (lf 5033746499) (lf 3260687) (lf 5033746499) (lf 5033746499)))) (node (node (node (lf 1409392645) (lf 6912811079) (lf 3359035) (lf 1409392645)) (node (lf 14563942551) (lf 14295916691) (lf 125357211287616) (lf 14563942551)) (node (lf 860199) (lf 13208364209916567371814) (lf 828759099868315690) (lf 860199)) (node (lf 170428463464486) (lf 958549) (lf 170428463464486) (lf 170428463464486))) (node (node (lf 10537279629) (lf 5973286981) (lf 3260753) (lf 10537279629)) (node (lf 15944730714125) (lf 5973385289) (lf 136352864600136) (lf 15944730714125)) (node (lf 26941055082509) (lf 8121032805) (lf 891820490707484740) (lf 26941055082509)) (node (lf 12953559197) (lf 9445854496202495295672) (lf 12953559197) (lf 12953559197))) (node (node (lf 3288473613) (lf 22146539586) (lf 3285391) (lf 3288473613)) (node (lf 1318945) (lf 14094516378) (lf 891813891356016662) (lf 1318945)) (node (lf 3288719403) (lf 1071986469458690250) (lf 8560262135479863541828) (lf 3288719403)) (node (lf 175926223028272) (lf 3211529) (lf 175926223028272) (lf 175926223028272))) (node (node (lf 1812127763) (lf 129756332327052) (lf 3441021) (lf 1812127763)) (node (lf 1351717) (lf 15369789635) (lf 972878685588357156) (lf 1351717)) (node (lf 16040583343) (lf 1076488969238724782) (lf 16040583343) (lf 16040583343)) (node (lf 15235342531) (lf 3227925) (lf 15235342531) (lf 15235342531))))) (node (node (node (node (lf 1204357) (lf 11953868501719538221060) (lf 3211553) (lf 1204357)) (node (lf 46731190509587) (lf 16040714439) (lf 3539327) (lf 46731190509587)) (node (lf 1026915284114751620) (lf 107598678076773038304280644) (lf 7010555472807673069606) (lf 1026915284114751620)) (node (lf 864788446912544912) (lf 2007267) (lf 864788446912544912) (lf 864788446912544912))) (node (node (lf 11074117765) (lf 126457663258823) (lf 3547567) (lf 11074117765)) (node (lf 118759605059732) (lf 102762974708232082422267924) (lf 1736788) (lf 118759605059732)) (node (lf 1333122667527847972) (lf 135805324288199) (lf 972878686393663536) (lf 1333122667527847972)) (node (lf 1414164371814629402) (lf 2039929) (lf 1414164371814629402) (lf 1414164371814629402))) (node (node (lf 18119770128) (lf 114912455614661) (lf 3318163) (lf 18119770128)) (node (lf 88521223348365) (lf 16711885013) (lf 828753600296828940) (lf 88521223348365)) (node (lf 130303739125925) (lf 136904835915977) (lf 1071965575314260038) (lf 130303739125925)) (node (lf 4228341807) (lf 140753864851644) (lf 4228341807) (lf 4228341807))) (node (node (lf 3288604689) (lf 14027415749) (lf 3252619) (lf 3288604689)) (node (lf 1319069) (lf 17248690337) (lf 936849887898239002) (lf 1319069)) (node (lf 7449468967) (lf 15906726117) (lf 7449468967) (lf 7449468967)) (node (lf 141300197744817) (lf 3195149) (lf 141300197744817) (lf 141300197744817)))) (node (node (node (lf 1597587) (lf 14295834821) (lf 3424553) (lf 1597587)) (node (lf 14295474325) (lf 22549241872) (lf 105564659515436) (lf 14295474325)) (node (lf 11678310562) (lf 9003074085041039229092) (lf 882806693175001126) (lf 11678310562)) (node (lf 105564995960976) (lf 2023635) (lf 105564995960976) (lf 105564995960976))) (node (node (lf 13221798021) (lf 4899528773) (lf 3227975) (lf 13221798021)) (node (lf 155033018785810) (lf 1098997070629994644) (lf 2031736) (lf 155033018785810)) (node (lf 102815948431523) (lf 9076843046387410583718) (lf 7969876242132420296752) (lf 102815948431523)) (node (lf 855787295844221098) (lf 141303956185305) (lf 855787295844221098) (lf 855787295844221098))) (node (node (lf 1433759) (lf 128107132035271) (lf 3539301) (lf 1433759)) (node (lf 846764701413179532) (lf 16711885001) (lf 936849887495585812) (lf 846764701413179532)) (node (lf 130303739076749) (lf 1925227) (lf 1044953873154637912) (lf 130303739076749)) (node (lf 864796144299262110) (lf 2105537) (lf 864796144299262110) (lf 864796144299262110))) (node (node (lf 11879456909) (lf 15906513093) (lf 3449251) (lf 11879456909)) (node (lf 1335331) (lf 17181573280) (lf 7969741127546529169444) (lf 1335331)) (node (lf 12819243183) (lf 15906676909) (lf 12819243183) (lf 12819243183)) (node (lf 1597507) (lf 3162383) (lf 1597507) (lf 1597507)))) (node (node (node (lf 172037) (lf 15369543813) (lf 3424567) (lf 172037)) (node (lf 10805764245) (lf 696403) (lf 126455380754476) (lf 10805764245)) (node (lf 7046750245) (lf 61029942616135) (lf 972878685722574886) (lf 7046750245)) (node (lf 417827) (lf 1108019663920054450) (lf 417827) (lf 417827))) (node (node (lf 1155085) (lf 7047028807) (lf 3178833) (lf 1155085)) (node (lf 1286173) (lf 680007) (lf 116561118134336) (lf 1286173)) (node (lf 1053937981860438178) (lf 8121032807) (lf 891817192172601406) (lf 1053937981860438178)) (node (lf 12685107373) (lf 9445854497302812360888) (lf 12685107373) (lf 12685107373))) (node (node (lf 1187857) (lf 128107668906181) (lf 3359083) (lf 1187857)) (node (lf 10671579287) (lf 1720522) (lf 828759098526138390) (lf 10671579287)) (node (lf 8707709976289488486540) (lf 13355938164705535475754) (lf 7969885260326791331908) (lf 8707709976289488486540)) (node (lf 105565935485086) (lf 3514795) (lf 105565935485086) (lf 105565935485086))) (node (node (lf 14027202705) (lf 129756332376260) (lf 3219847) (lf 14027202705)) (node (lf 11476983971) (lf 7181492323) (lf 7969786163542802956324) (lf 11476983971)) (node (lf 16040452267) (lf 7449960495) (lf 16040452267) (lf 16040452267)) (node (lf 13356277955) (lf 3293455) (lf 13356277955) (lf 13356277955)))) (node (node (node (lf 2483134469) (lf 1468229558448218178) (lf 3391803) (lf 2483134469)) (node (lf 12416458901) (lf 51133264076869) (lf 1572928) (lf 12416458901)) (node (lf 401445) (lf 13208337187768711561254) (lf 936849888971980842) (lf 401445)) (node (lf 16644571321) (lf 2040053) (lf 16644571321) (lf 16644571321))) (node (node (lf 11611021453) (lf 7047028805) (lf 3342673) (lf 11611021453)) (node (lf 18143888187405) (lf 8120901717) (lf 136353669906516) (lf 18143888187405)) (node (lf 97318390292645) (lf 7047258185) (lf 936856486981271620) (lf 97318390292645)) (node (lf 12684992669) (lf 208914994790492) (lf 12684992669) (lf 12684992669))) (node (node (lf 5435957261) (lf 181426532737090) (lf 3309935) (lf 5435957261)) (node (lf 1297071879269613584) (lf 6241820701) (lf 936849887629803542) (lf 1297071879269613584)) (node (lf 4228259887) (lf 1071986469458690218) (lf 7969930297422576746566) (lf 4228259887)) (node (lf 175926223028256) (lf 3227913) (lf 175926223028256) (lf 175926223028256))) (node (node (lf 12013707411) (lf 14027448519) (lf 3359103) (lf 12013707411)) (node (lf 6778363941) (lf 15369789603) (lf 1044936279626416164) (lf 6778363941)) (node (lf 3288719405) (lf 131407076245678) (lf 3288719405) (lf 3288719405)) (node (lf 1613893) (lf 3162395) (lf 1613893) (lf 1613893))))) (node (node (node (node (lf 1335429) (lf 11953940559313576148996) (lf 3244321) (lf 1335429)) (node (lf 1243008891726479364) (lf 1712209) (lf 125354795368476) (lf 1243008891726479364)) (node (lf 125355399856260) (lf 107598678076773038304280612) (lf 7305703377987562766374) (lf 125355399856260)) (node (lf 105564995961004) (lf 2007251) (lf 105564995961004) (lf 105564995961004))) (node (node (lf 13221601413) (lf 126457663250626) (lf 3195205) (lf 13221601413)) (node (lf 118759605141652) (lf 119311307415701) (lf 1867876) (lf 118759605141652)) (node (lf 1400875) (lf 128108608413863) (lf 1044936280431722544) (lf 1400875)) (node (lf 105016045559979) (lf 1693419988130267224) (lf 105016045559979) (lf 105016045559979))) (node (node (lf 1302673) (lf 119310502125765) (lf 3375461) (lf 1302673)) (node (lf 103914386137229) (lf 1777877) (lf 936849886958714892) (lf 103914386137229)) (node (lf 97318390243469) (lf 136904835899593) (lf 972891881070067792) (lf 97318390243469)) (node (lf 516155) (lf 909375) (lf 516155) (lf 516155))) (node (node (lf 5436088337) (lf 14027415693) (lf 3375481) (lf 5436088337)) (node (lf 10805813393) (lf 17181638864) (lf 828753601639006240) (lf 10805813393)) (node (lf 7449600047) (lf 1941739) (lf 7449600047) (lf 7449600047)) (node (lf 106115557105825) (lf 3244301) (lf 106115557105825) (lf 106115557105825)))) (node (node (node (lf 1597603) (lf 15369576645) (lf 3522857) (lf 1597603)) (node (lf 14295408773) (lf 184723389874192) (lf 1409068) (lf 14295408773)) (node (lf 15436406946) (lf 9003074083391570215076) (lf 891813892429758502) (lf 15436406946)) (node (lf 105564995944592) (lf 2023603) (lf 105564995944592) (lf 105564995944592))) (node (node (lf 598021) (lf 48933703852103) (lf 3162443) (lf 598021)) (node (lf 155035032051730) (lf 729159) (lf 7822284280641524072506) (lf 155035032051730)) (node (lf 129204227498147) (lf 9076870067985174806694) (lf 7969885249331675054128) (lf 129204227498147)) (node (lf 855787295844221082) (lf 141303956185273) (lf 855787295844221082) (lf 855787295844221082))) (node (node (lf 1695903) (lf 128107668906183) (lf 3424615) (lf 1695903)) (node (lf 10805829787) (lf 1777865) (lf 828752501456273430) (lf 10805829787)) (node (lf 6936768500368374268044) (lf 61030211084387) (lf 7305793463174249873470) (lf 6936768500368374268044)) (node (lf 105565935583406) (lf 3195139) (lf 105565935583406) (lf 105565935583406))) (node (node (lf 14026940557) (lf 14027366541) (lf 3506553) (lf 14026940557)) (node (lf 11208532131) (lf 140751985574048) (lf 828759099465662500) (lf 11208532131)) (node (lf 16040468655) (lf 1941677) (lf 16040468655) (lf 16040468655)) (node (lf 4765294659) (lf 3211535) (lf 4765294659) (lf 4765294659)))) (node (node (node (lf 303109) (lf 8412670170696942895236) (lf 3473719) (lf 303109)) (node (lf 14563860629) (lf 1745107) (lf 116560715481146) (lf 14563860629)) (node (lf 401447) (lf 61029942616103) (lf 1044936279760633894) (lf 401447)) (node (lf 12550824099) (lf 991349) (lf 12550824099) (lf 12550824099))) (node (node (lf 1206980094371930116) (lf 48933703852101) (lf 3211601) (lf 1206980094371930116)) (node (lf 18143888236565) (lf 581655) (lf 125357211287616) (lf 18143888236565)) (node (lf 1053944579064422562) (lf 7047274569) (lf 936853188446388286) (lf 1053944579064422562)) (node (lf 12685107357) (lf 9445854497302812229816) (lf 12685107357) (lf 12685107357))) (node (node (lf 139277) (lf 128107668971721) (lf 3391851) (lf 139277)) (node (lf 12819095707) (lf 1720474) (lf 7305703369191469744150) (lf 12819095707)) (node (lf 8707709974640019669132) (lf 13355929156955920744490) (lf 7969930296323065118788) (lf 8707709974640019669132)) (node (lf 105015844126878) (lf 3547567) (lf 105015844126878) (lf 105015844126878))) (node (node (lf 1543675923) (lf 129756332376204) (lf 3391869) (lf 1543675923)) (node (lf 12013887651) (lf 15504023779) (lf 891813892295540772) (lf 12013887651)) (node (lf 12819226791) (lf 1648378493627318318) (lf 12819226791) (lf 12819226791)) (node (lf 13624729795) (lf 3326223) (lf 13624729795) (lf 13624729795)))) (node (node (node (lf 4630618117) (lf 113263121064130) (lf 3350935) (lf 4630618117)) (node (lf 14564139157) (lf 48933972254741) (lf 116561655005256) (lf 14564139157)) (node (lf 7046832165) (lf 128108608643271) (lf 891813893100847152) (lf 7046832165)) (node (lf 1531963) (lf 2007269) (lf 1531963) (lf 1531963))) (node (node (lf 11611119757) (lf 5973352521) (lf 3391829) (lf 11611119757)) (node (lf 88521223397525) (lf 8120901705) (lf 136355146301546) (lf 88521223397525)) (node (lf 97318390292621) (lf 8121032777) (lf 972885284000301124) (lf 97318390292621)) (node (lf 4362592315) (lf 2105581) (lf 4362592315) (lf 4362592315))) (node (node (lf 270353) (lf 1695947) (lf 3482023) (lf 270353)) (node (lf 158331889221648) (lf 17248755921) (lf 1071957876451164182) (lf 158331889221648)) (node (lf 7449485359) (lf 1062978719843958954) (lf 8560226107782356140102) (lf 7449485359)) (node (lf 175926222913568) (lf 3260681) (lf 175926222913568) (lf 175926222913568))) (node (node (lf 14161191059) (lf 16040730831) (lf 3383707) (lf 14161191059)) (node (lf 125905692565637) (lf 15772475619) (lf 7969885242734605287460) (lf 125905692565637)) (node (lf 4362477615) (lf 811059) (lf 4362477615) (lf 4362477615)) (node (lf 46734143692867) (lf 3195163) (lf 46734143692867) (lf 46734143692867))))))
set_option maxRecDepth 524288 in
private def p11061 : Prog := (q (q (ReplayFast.packedGroup 6 0xbdc19445f3868217ca194c3a3065111ae0048106861f0a4416682e6842b11ac1d540ff842a03fc1874607819e014a302c3bd08d20e9a301c373095118062538361095504ee02f80de803b007409d45df86c2177a2ffc0e50b9504ae0b0812a8bef006c2fb45c386ca170a0d3c173034d17f605882d88b9b0ccc07e83630b9917ee0b581108bf3002c00281068ac303bc087455d85f20d9418644f38ac215721d6c0f10209088614b82d6828b0c841104141861200b4082834b028205141d683c4884f109c08b84f28b07009c02041a7834e160a16fc2df078913ce08984f28bef02f402c80368beb0b7c13883c4827704ec01c45f385ee0c2a1e8c3d1051917c628a81170a4915861198231046a158a2afc11309f115762ae823f048215822aec55d0486157a2f7c3d5074d17b61798361060d17ae17b830c8bd308b429e450784c60d6a275c36f007e09ea150c231047214ea10ec295054107be0f7821c884f13ac08e8506840b109c10245e783b6108c2424443837a110a277c117022613ba2f2c2f70659088614282208bc7057c02d83f08bc3096416c41b383660f122bfc3cd0afd177e100830585e60c122e8c0d30ba11776131827886870bdc1a141dd838607722e2c2c70b89176e286822d0a1d1766280851106a614621a1c343061515a61cb81c70ad116c61798306872b107420941a1802600cc0d085b081f3039406540f781ee03e41ca45d78246145a0d5c0d7035602ca0f4c1e9030d1756142822482d305a40c445d388920ea2055c013006d01ee03d80aa8ba305cc02943f986ce0d72044c23b053e00cc1fc80888307060c0dc836f007a05520fbc0d50102024a0c7c28103ed061e0c78049030d173e256833b094d173617883068b970b44175420d852e08322e4c17303a9171e14b82a883ef07dc11045c5852e0aaa2e1c2f906b5170613182d48b7f02c416b45bd852e0b522d9c1b5078911ae23581dc8b2f0234155447f82620d7223cc131035904d6078813488ef0bcc1ab41d782e606ac0eb447583ea091c10f447385fe0d6a215c05b003e165a10ec019045a0874215803288c30dbc13c41fb859e0ba20f5c36508c1079e0fd81f90729078e0f181eb03ce0f120f1c03f031d03ce0798106831b01d40c6407180e2078a236c36706bd119622e803283c7078c0c642e582920b92231c16d0319072e0e5805281b303642de4405806e0f94202446185f20d7a22fc463051111761ed83e5006d115e0078106878709f410f414d829a052c1e2417b87da115a0a9c17b06f9053e0a983c3029d116e0fa8249042d11560fa8216889f018c2d942a587360a92151c39b05450a861cd82a0860b0e64182430787320c1a225c46d089d10562368414885f11b422543bd88f20ef21fdc46507f50fb623983ec884b11cc2174423884a108a207c425081d114622f8450870711fc1c1443d88fe115220fc41f08791116222845c8813116c204442788ea109a1dec47707790e0e230838287770e741dd457b873a15ea186c39f06190ece1ce83b285570e84155430b873e0c2a188c39f06210c3e1cf830e855b0e8415642a987420aa21dac39d07690ee61ce83b8876f0e741db457d83ee15f22dec17b0b390b9613882e48ad70f340dc856a88670dbc13a43fd883e10ca1f9c47307f901161f980448b770b3c17745b78016024a2cbc597007110ae21583d887df01142db83ee886311d421845b982d2014a2dbc4750862096a2dac06d02d6014a2d9c239051116c600980388b5f012c0c6441187ba10422d6c23104391656114803287ef0fdc0224017802e00ca231c3dd08710fb61f68044879f11e423183828007000c0228595079d16ae21a828e8853119421445978b2e0112080c0f1020115e6022828f0af20fb20d0c3dd07cd04ae0d0812a83a705b40e9440d809a16aa1d4c3970751077e0c081de87a70f4c206441d88f210722d5c0470319168e03685a28b5309f42d3c1f5043d169603681470309166603681470b3111ae235842087a30f4421e45a3828e06222d0c3a9077a11a423c8476888700fc06643d587aa110a2cfc16b0b1911ae236846a87eb0fd4022443f88f210fa0ebc0d703ad0fe61fc847507b5167613f805287bb11941ee441b88fe106a2cdc04f03ad0f9623a83e48b330094020459787da11cc1f143d1808a0f441fb43f187e20112216c46508591646022859107b105de0bb810c8803116c20043ff88ea0ffa215c4730855165623a83ee8b270fbc02244578806037a084c47908ad040e08180070211164623983ec8b1f008c020458d81de0432237c3c90ace0e9a20cc1f504450746004800f0201073e0e8804d039d08361d0820d05510f5e1eb841887ab0f5423740e781ce106a2c5c08d01910f4e1e98420888311b422040e788fe119a01dc03b01ce032a2c4c36704c609d22c3c1c3033516161cd82bb052a0a82079c0f301e206c22c1c0f1028204ca1ddc3cb077516060da81b08aff06e41e2431f863e0c941ca447b877a112c236847a8afb0a0410f457b87460ee22bcc473086915de0b7837c85cb0b941e24575837a0f122b9c3870ae306ec1e2456f872e0ea4183844988d211e4224456d870e15ae1b783c48ad30ea41e4856788ce11f623f847c87570e5c1d5456585320a6c00841bf832606fc0d14125821604921d3c397074d) (q (ReplayFast.packedGroup 6 0xab401d40a38422171a01dc199041a00ec094836108f6129414e84ae807708340cc83a908d200ec0518487094618041cd40a3875211a41b084a50736122201dc4a70332028c01d80e6814704e4051420d85560afc10684a085570aac2534109811a0422155c2c703320aac18242ad852e0b1c2ee42ab83fa171a084c0e50885028e1d384690212028c247429981fa1232105c1cb0c11028e1b0844905e60c1407d81fd014506a617d820a811f06a4047415787961722080c3650201028e0ab80a308c108861c682c882a30efc1e081508397180c255419983320cd41d283430b9d070625981c1039504a615e84a281cf12ac247849d093204a4073420b84160c2a109c2f70bca07d41954209879a15c2082c00f001204120d2c1f50c29022e0d282ab0552082404541a5853215940458213055905560a8810702a9032e01f80ca8153071c20d81a5015208821aac447087a0d521c8c4d5023a133a0abc1bd02ad0b261c8839305910c3607e85cd03021134207830c82af0dbc01f815689b30be4283445b879a03ac2dd43d5856e13620b9c2bd07aa0b740b9421d8a0e0e442e04173857a0872047c173011d0c36199812485fb0bf4077830c86a70d4c290435d842e0dac2f5430185661502141c61b050611fa083c025020d04be1b48301025e0d72217c0670af10eae1d585670c110cbe0ad83f084eb09dc2c182748593079c197420d859208321c4c399085d02460068009012103de016830908b5016602c8038811f0e3c1c4839301ed022e045808f002113be08b85d68843015c2c540b7816e13ba0a0c0f1028107962be85a904ed02e602c80b883c307840f283c486b305d41ac8134882b0a842a0420f86d60a441078274833710540cd41df8b9a10840ef4597858e165a2d9c57d086511161b785b286ef11141bb4613868a184a2d0c0fd094d0d7e1af835b02ea0df219cc02b067112be1cb85a086a30d44257461d852e1702191c32309050c46107831083cf079c10f41b3879a06ca044c07901110f5e25d83d70bdd141e1b385068c2f070c30b461b86d204c41af404180de010230cc06707d905a6036813f02d1182e1b384728b3f03d42cf81568be707d42f9459d80ea16721f7c1f307dd181612683c28b3b05bc2ce413780be00ca07bc0f7026d17fe125857c8bfb07c412e416182c20fc22f9c249028912c60e184b08343015c0d045e1805602422e9c063047e115a08dc11b09fa044c28b411b8236048427445c985a20eca145c1c905150a8e003800f042d06fe14a82bd0545039e1d580e7037d15d61b78574817302e406f4339854e085a185c36b06150c162e98304832b0ce42e44003832a000a0a9c28302a5115e22f803288a700b422b821687af0f5c22945df87ca17da22cc06308b110be1b0842e825b04b42c0436d86da0c322eec211055112ee08584ba8b93177c16085d28347071c0c981a286230dac18844b1838e12c22dfc27d04490e6e1cd82dd077916c612285a88b17004c01941a5832606920b8c2f706820c3207ac0f502e204322bbc16f0b5e15da25fc365097d120e0bc811087ab0f541d543ff877e17ca067c451090502ce06780b2815b005403c80b700be02b41ff80328b0f089c007810e89df01e40564089802a022225fc2f906b912f617f847e8977064c0cd44af883a068a23cc1b508f111fe1b4847e88c300fc230435586c20d5207fc36f01fd0c161b08304803b016c00e447786ce17720a0c2530281078e03781e288b308e400c803287ff0ffc1ed444181ca0b1c1754357811a1712080c2f9061a0404016830a85b70e5c30242bb802a00ca0fdc1fb09de13a2080c2f906be040418641fb823a07ea152c515022613ea149c19d0a990a2e29381170a2d09ae07282e883f713bc28141cb838e12ba0e4c1230236140a0dbc10b0b0d06be0e481ca81f30a440fd40838576128201dc03b01060b1c1e680e905d5028e093826a810700ec0d78083033a039407c81f7011a028a07cc1b70b15020e01d861900760f2c0db860b035e0e8407c808284d709641ab41db8092011c0ea4083836e1724071808281f303e405f82ea835f0b1c01d40f9855a09b4173403b851600ea058c16d03a900ee01d81b7016206c409383ab0b6212aa064c1c303b5020e06480ca807700ec04184ac81930f1413882ec810706dc305839301620b6c13580f88077178425f84bd036e02c40d781b1024e05cc01d80e30b7e17f406480cb05260964133808308ee116422082a5040207ec25d42cd87460b322f0c3cb0bfd0c3e1e5830e859b0f2c166825f868a0eca01dc1b7016200ec12f45bb852216ea2b7c2f306c215ba2d8c4690212178423b444986c211222b7c33b0add0a2e1c985be80d301a41454449874e11242d846198726186212fc05304be17f230cc08d05960aaa1aac2f306a917be085831a8b9306c42e481ae8b0b17bc2c246178302076a19fc19703590cd619f84a083330cd42544197832e066400845e786820ee2196c5e707910cae196832b0c2b0a1410f434386d60d0a309c2d30af5184608b85128ba711241d3447b86c2174c182442f88f60c12210c42f084115be07e856e8c1f01ac02045df8672177a183c47b060d183613285c6809f013c0ea421583860852305c39d07960f1223bc36108ed18260e183c88687083c1a143298682) (ReplayFast.packedGroup 6 0x143a080c4210516046c2cc84c481c309bc26240ad80ce004c232407380ce10e421d807307ba1024210801701c213140bf84e90b32140a051c45907c2107c227407f87ba116203ec517043210b41ee842100661314000828b023616b40bd816f0b4501d62d1811a80df08e4250405b80fe01f40fa84c100b501b602f801d09d20474281818902b20112035c45903e208141ed40698b62143a02dc31f0445015604d84d2807b02b4271401d803a01542624027812a134a00ec06f0a1e016c00e851300da01ac28184e7007a009c28c815f085d009e28881f300d6139c0368503003a144c02d837100d2009c28640698032113c21c8437085e048c08e84290862056c10381bf0bf9009e03584e700da140c00e851300b6009c280804982b610ba013c02700da01240fd8143026a0eb41848100807b01b4281801d0a26016c034806b09ce0074289803d00e501be03780750a220154262803d80da140c0af815b0a32140401e835903f5015600e851300b6015422f805b084101d602d8075087210dc1ee84290862028c281806d08421312051c15f02b6175c28c805b066217cc286801903e217f4103811d037d01d602d801d0a26015414440738c3210d2037c05507da016c00e851300aa16aa02dc01d0a26012c114805b0a2a08dc117850d0b4e143a02dc05b009601bc23a850c80df007411c851280b705d400ec055098201d403780730a0613142738013026e146400e811d006613a4114821509de17c402d85db020a05041f2850102b6164a02dc1370a3201d4281806f098a0074277801300aa00cc11480a2803b04dc28c807309ce01bc26280750a060154025804907b20f6c1ee842507ca07ac11481d1099600742d8850d047a145c1908145031e0dec0f68511069a097200ec0130a1e176c11a802b00b6145c280801d061200e41d642158476090c119850d0a2e17cc28741eb80ea07ac28784a1049a0a2a0f5c1eb04230abc28a41eb80e6139c03784c503a2132c04b824b094107462ef83da812f143c15b809709a504de03784c500ea140c0af81370a1a178c1ee81230a2e10842ed81fb0c0a10ac09c81d0803b0074274413780ea140c0af806f098a004c03984e700aa16c428781eb0a2a08cc2c8813683d701d4281815f00de131403984e700aa09442c983e503f6041600984ef061207ac0828039827200e20f5c3390bee132a0c1c3b10a5d054e1d183b281ff0e8c2f340d785f203fc0da813108fe186c0f5833f032e054c0c180d681fb0e8c07e41d585ee0d041d1832b0b1a01440bc821f065106860ed8462813f027c25b419d829e14ba0cac299093505ce19982f10639028e19085d4808f011c02680a30319016e02d832e829f0ac415784d6826712440c084b4821301442d7400d81ea17ec0a74005800a003207ec3410769027e0c08492812707e416a408d8302123a042c0fd091d01062be81e504f1001e131858908ee04cc0038040807f00fc15c819501520e94042808d0b2e0a6c0ce8092810b027c1488085007d027e054803f057209aa01fc195015200fc1d280e5033a03e4108403f8152075401f81bd032a000c1b383a50606039408482cf013e06840b9833b09860b7a108c3a506060d2c19d854c83ab06540ea83a506060844148834b06760a4a108c0a904d607560ca8187074a0c0c167834b067606740818527023a13f20b9c36704ee09ec066826102e5068601f81390696075411481a10991027e050809f088506561e68195088202a20eac25504ae13aa0cac1d50956065425241d581520f341b385730b8106e6007846a835f122416e84a481530cec05480030752119c23e849d0c120dc410e40a9867602a20cac19503a902a624480a9035e0ea41b08469073612941d0856a835f06bc24740a9815212aa0d7c0a90ade12aa0c1c13108f20a0c0c181ae81530f3405481b90ada17020eac45b094102a61d48469073208341de80a905fe084410a82dd03aa187424b421583aa122a108c36703660e1c2e041d5875211a420e856903460dc409383f881530ea42348399041a0ef40ea848905ba0ea423384a5015212620eac36703660e140ea420d86c6123a06bc131097a0de406b420b838e1262101c2c10b09029e12a820a814b13ec08e85248127029c05280d101250756131850706be080c13f8274837f0d542f641b186ca043c0df82fc835b0bc418d40d7835a07540d680d70361082e12982ee809f014402742038092012c1be419b8792066c240413386ce11b4099835a83ff0e6418341eb84c207aa094c1290bb1045e0ff8243022d07fe08b823b047e1562006c00d042d045e08b8239047a158a0dfc0f5064612fa0bdc17b062e0c642a2417b8a1e0c5428c41758a1e08c4289413382ea04ca08bc55b0482155a089c17b0226045c27a417b8a12047427641738056085a094c1170a360d4c29440e180be0382073c415054217a2064c0cf0791028e2b5818880cb01442cd4003800612aa01dc2f506e617ba001c03b00060ae40518064810b0afc15e849e80cb0af42524003893a00ec09480e703320ea4238842308ce11a40bd8343094a10fc1cb848909420e6c16e829502e606fc10181ff010a0eac1ba821501920d3c0328003070505ee0cc83a908ce11f41054129893a02d40cc83a908e2108c1d58375042a0324032817a81cf))) (q (q (ReplayFast.packedGroup 6 0x640d783a705b6071c234835108dd00661ab82c7052e177405484a6802f00fc25340158302070c196400984921062000c009045200042658015003e005c28682450a26018c22b4017803a145400482290002132c00a801f0032139c00b851109820a7c0358513049a008c1ed842102021314010828a80470004265801d0a2a0a7c00b851103e2002400a8229040900760048229003e092c1238513003a1432004c0090056144c013850d0032139c11d82e10a2900260158513003e008c10f80090002132c00c84e7098200cc15d842100c21314281827103c60b943074033802e1444013850d03e20f64212825a8057009c0204023804e143400f827d0045009e00f81f5043e185420c801f0b62144c28c83130056009c1e3850b051607ec03281d7061200b40d380f28057018c28c80170a0217640b1837707e9009e28c801909ce009c1e3850a804f0144038402184e2078a00fc50f04220064273809b020a134a00ec45900c6117a00cc01f0a26019c1e880270a1a008400e802b034a14640af80190a0500ae00f817507ba007c289806700020aec265401d803e144c0338439051900660ac801f00321314013850d003a13040b381630a16140409f827303c2062a010c01f0a260104010850f003e0064262802b0a250086013850d00420842013c01f0047028c28940218452007c289806704aa01f421c8288803f0004265801f0a1a00840118027045200ca013c01f004e176c01180010996007c28680210067017c1f883dd0065009e00b80268047010c0ac801f0a1a00d4114803d0a1e07bc15782b70a2a134c12b8023006e145c281859d02f500f6114801d049609f428a82b109a600dc0294035803e143400b84c1094208f42ed851704fa089419083250a32182c0f3816702c6142c0478500804700740ae815f0a16036428c401f804616c4287801f09c6036c01a80170a22017c1f7403581020354000801d02b2014c13f851902be059c0b185030a1614040c681ab037605a4066401f80be0004265801f016e10041f980450806056406e81d902fe0634281402389a60adc034401f8002132c05e80e08033000426580bd0031005e00084cb0046007c2738035098a02f400c85ff006a131400f84e70002132c05e80170a1a00842ed811a806b099c2898035016a099c289801f09ce019c01e8073051100d600f84e700ce037c00b80350a1900f600b850d045208ac2be850e803f00f42628267002e1434011801d0a26018c22c83d907e6011c00f850f05020124029860701a6138c28583ed038a02ba024c0230a26007c28782810afa093c00b850d08b20f74031828b009a00740b685b90a160584280401f803e008a023c001099601dc02a403d802e00f4114857d0bb500f60008017099600f427180bb0a1a008408d403d8046026c269803d020a17fc011403d8046026c269801d0a26006402e80b5056e143c140857d0c0e08a412781590b22040200bc0230002132c13484c5002e143c1328019017a139c00fc09b003d008e12c85150a22000426580150046174c28940378002132c06880d5007a139a011c51505220994286801b8476128200cc0010996006403b84d300f2011a00cc51300ba0004265801b01560f9c1fd8086802f091c2be4001804600dc2698001012a0ba2000c0170a1e09f4148821f002e143c0008023003207e41548090808f07dc27140418146143201bc02300f50006000850f002f008c1084001800216c42894001800213140118515047e10841f0841f00ae0a22000c0230a2a006400e858f04de09a4289851100c608fc01b8439086e0f742188017006613a400085990286097414585f3025100de137851300461454031823f051100ae11482490a2e018c144843507da056403a81c88047025c01182cf006e143401582a708aa0dac0204037803a008c262801300ae025c26080490a260b8413e84e7006e14440f8805907fa0fac02383f680b3096c288404780b205640be8053008e140a01bc037012d0126167806e804f024c1e14023803a0064260858f06de009c27480230a260b7c0a4811d0a05008e00e80190b1e025c143802305860a9c2d94023850e007400c858f012e008c2198037859e15f2011c0270032008c04b81f5048e178420c805b06b9009e00e80190b1e0dbc04b84c10b32050c0a5814d0a06140416f82e30a26139c05180490a1a090415380f70a2d007e15b84d28033009c28680190a26007c26280c509ce02d403380df006b01fc2034019804e143400f84c5018a139c06380b50982006402f80df080e0f74019823b0069009e00f84c504de009a01ac5f50a29009e00f84c5018a139c05a851300ce037c205841f004e05d41474027803e131406284e7016a144c03380df0816107c144801f098a031427380c1016a144c03380df0812031c120823f0a2e145415380f7019601b200fc0b5006a007c286802709ce00dc28980ad04520bb40ba83bf03c900de01b84e30186009c273801f0a1a130405c851504da0b7a05cc0b50b62143c119842107be102409d4037804e139c0098057016a101405c4027816a02fc07180e909c600dc013407b8562145201bc057006e015c1f180aa806f0fcc1f6807b02b207140cf81cd0a15007e02b801f016a00dc1f4840901be0394273411b8842015c22e4105856e) (ReplayFast.packedGroup 6 0x129c00a831100fd005600a81c3010d00560098093071600e42548087094e0024196836d0119004e0498039095200cc00480c90359004619982f107ad003e0048014801b022c2524009810e0dcc1898371001204e4255800d005201841868023094e03ec0d885c30aba063c0028068801b01441b984ab001204e40e1831306e206040198029061a129c0d884bf00821412004c37306e200240e184ab094e12fc17c848f024e11fc24c84bb072a068a004c39905e20024006819303220c0c1b88011001e1262008c3130395003e24781b5026211e4097836900260552006c3cf082606da004c381021606dc20b8451056a05ca000c0430001001600c80008007000400180090086006417340038002000c04e85c48007000c004802d064209f4193857d003e0b52001c001001200b401780190132000c008800503d20034042808d010601ec27f82b709a100360ce814f07a9001600080030012010c016826d00aa00bc00c800504ca06f402480b305b1000e0008099001200b4021801900060124018820b00f1000e0008009005a010c00c833103d2000c007808500a6020c01b8554801300040508039007e0112000c04b0002002402b8025020600341268017004e006c02c81fb09ee013415983908037168401e4017800200a2004c0010052009c004801700b6007200bc2af0a49002600680270b7e150c01f8017071a0ac400484da801b00fc173400983ee0b5a000c063004e015c00480010b7e006c0068349007e0c2400b838d006a020404880490bba01dc0388083054900d60138009000216fc00d805706920c2400681fa80130a1c0044027807200fc00b400d801a03d402e8027007201f400b803b02a1009e006805d021e158401a8483009a04bc013805903960acc26f405d810202242da400d81ea003401c807d002e0efc1e0859f00d500ae0ff82f10951006e00d8072801300240154027804e147a02cc5f10ac20292027c03f05d500260278065001201742a1404f80ba01bc29f401b855e006c29d4003809e006c0338002809f14ac157852c808300fc03a804f0ba20baa00ec01d00b1000e020800280430084001409382ae000a048c01d0161023e0ea8002811300740844081803a103203ec0ff0005013e00e804e80f700740ca4075803a076a038c01d038101b6166800280c70c3c00140578776000a028c2d30005012e1688002808b0ecc0014043875e000a01fc3cb000500e61d18002806300740e7402f8682000a016c345000500a600e8186804b0d1c00140198762000a00bc3b70005004e00e81a080230c24229400f8006007400b4001800207dc001801905a6151c15884dc8003000c00c8613001e152400885610002004c08c85228027000c00e80190c260b4c00780110ac200041dc838f0a92061c2bb813d081a152c2c081d3062e12c429b40118006006400785490c2613e408f81150102148a007c011001e157c000400f8006006416985470c26043c0268111001e13740288227060100460018019068e06e42fc8103004a00fc00880ed01e203bc28e801d0272006427286110a4610340a381d3098e14dc02b8013025610442ca402580060064169854709ca00b401280290a7a131c03884cd00ae022200cc01d00f60004021801900a2012c0228541050a152c0b28611006200bc29183ed0b4a06141f18039098d0116001804301f601d4165821900c6019c036804508a5006603d8043003201f4112854100da0c2403140198006010c03a82cb08a606e400c407b808603bc086817702f214dc1e3854a8087157c000800300f6010c04785fb0a45023e08e84f880f713e403d811d0a4501ee00184f900ea0b2c090855f0a9200041a4832702d601ec03640758a8e0abc2a080750006023c2bd8547055e15041938001003614f407b855e811f151c0478547055e1502047c01b083214f2045c003058a0f2c173860d0b79021e00e849c810b007409940818bf6000200cc21f003101fe03084a8803b0074001407d80060e8c1a080fd04260ffa026c111021e01342db407b800616340868043054501e603c80670036154a03cc551055e153a03bc539055e006c29a84190a6501d62be85bc80e714fc033854280d70554077815080c7018c0354071898e139405d84cc80db14f4033854080d701942a44069884e0abc0894067845a1282032c231094100be01784a0806300c42504063846a1282030c3370941017e19e84a080bb08fc250405b8436128202cc495030212e2023c0470ae9015602383c480a708042504049888a011e1ce8002804706040118616808b14f418484f8808703f41df81708083060c2984017802e027a01fc011032e04b201ec085092500ee0778106806f0adc270402b8056128201ac11100a2161a019c10b095100ae2798419022d0076075801c804f047427b402387a60492005c1a903710016005808b000900861d1825e803f0e1c110400d8ac20032001c003095900761e585ca8033039c25040178682054a003c3730076033c30440038006007424e4003802e000c131820f09420be41b5839f003212940d982090afe001c0d781fd0332080a00ec00304c6007400b84d906e20eaa00ec01700321294160820f0941000e00c84a5057a005c1b5839f003a06cc001401d802e0dac1cf8003041212640c981990956)) (q (ReplayFast.packedGroup 3 0x2340058001000a006c27a80090042020a004c00b000a021c001808d00520c0c081801b09ea123c006820d00020cc41a484a90056077c14e80db014e13c2001c08b001600040018371001212a40088047035d0046045836f094a002c00280010042014c19883890956098c23940038022000c0058005009d004600a820b093200442544015801600040244013841612a401984990012064c0cd400b810e070c0058093002600e400c400b802a002c25380170686023a00bc087038612a401980090792066c240848506fe112c21185ef03ba018406d80f8802b005c00a805f00da006619984a8802f005c01c8092802f) (ReplayFast.packedGroup 1 0x1848f001600040178087001e12a2001c00b000200bc19880870952001c25580d700250006253800d000600a41818103010e))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok11061 : (runProg 5 (evenMask 217) (s11061,get4 s11061 0) p11061).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2720 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  intro h4 h20 h26 h28 h30 h47 h56 h64 h68 h76 h84 h90 h91 h102 h107 h120 h127
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u38 := (R u102 Z1924 102)
  have u111 := (R u47 Z2401 47)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u3 := (R (R (R (R Z4301 u26 26) u56 56) u90 90) u120 120)
  have u67 := (R (R (R (R Z4302 u26 26) u56 56) u90 90) u120 120)
  have u5 := (R (R (R (R Z4303 u26 26) u56 56) u90 90) u120 120)
  have u69 := (R (R (R (R Z4304 u26 26) u56 56) u90 90) u120 120)
  have u27 := (R (R (R (R (R Z5324 u26 26) u56 56) u90 90) u91 91) u120 120)
  have u43 := (R (R (R (R (R Z5387 u26 26) u56 56) u90 90) u107 107) u120 120)
  have u63 := (R (R (R (R (R Z5416 u26 26) u56 56) u90 90) u120 120) u127 127)
  have u48 := (R u63 (R u47 (R u43 Z2407 43) 47) 63)
  have u45 := (R u63 (R u47 (R u43 Z2413 43) 47) 63)
  have u39 := (R u63 (R u47 (R u43 Z2418 43) 47) 63)
  have u15 := (R u63 (R u47 (R u43 Z2420 43) 47) 63)
  have u59 := (R u63 (R u57 (R u43 Z3030 43) 57) 63)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u109 := (R (R (R (R (R Z5394 u26 26) u45 45) u56 56) u90 90) u120 120)
  have u112 := (R (R (R (R (R Z5400 u26 26) u48 48) u56 56) u90 90) u120 120)
  have u110 := (R u126 (R u112 (R u109 Z2377 109) 112) 126)
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have good : Claims4 f s11061 := ⟨⟨⟨⟨⟨(R u1 Z7 1),Z1726,Z3446,(R u1 Z7 1)⟩,⟨(R u65 Z424 65),(R u71 Z2016 71),Z3883,(R u65 Z424 65)⟩,⟨(R (R Z911 u84 84) u90 90),(R u121 Z2551 121),(R Z7568 u28 28),(R (R Z911 u84 84) u90 90)⟩,⟨(R u20 Z1193 20),(R u57 Z2947 57),(R u20 Z1193 20),(R u20 Z1193 20)⟩⟩,⟨⟨(R u1 Z44 1),(R Z1814 u67 67),Z3616,(R u1 Z44 1)⟩,⟨(R u76 Z591 76),Z2157,(R (R (R (R Z5360 u26 26) u56 56) u90 90) u120 120),(R u76 Z591 76)⟩,⟨(R u20 (R u4 Z986 4) 20),Z2645,(R Z7691 u28 28),(R u20 (R u4 Z986 4) 20)⟩,⟨Z1461,(R u126 (R u121 Z2997 121) 126),Z1461,Z1461⟩⟩,⟨⟨(R Z294 u69 69),(R u4 Z1837 4),Z3710,(R Z294 u69 69)⟩,⟨Z683,Z2256,(R Z6410 u28 28),Z683⟩,⟨Z1107,Z2694,(R Z7749 u28 28),Z1107⟩,⟨(R u63 Z1557 63),(R u126 Z3203 126),(R u63 Z1557 63),(R u63 Z1557 63)⟩⟩,⟨⟨(R u7 (R u4 Z340 4) 7),(R u102 Z1903 102),Z3833,(R u7 (R u4 Z340 4) 7)⟩,⟨(R (R (R Z783 u12 12) u15 15) u48 48),(R u112 Z2498 112),Z7268,(R (R (R Z783 u12 12) u15 15) u48 48)⟩,⟨(R u7 Z1143 7),(R u62 Z2777 62),Z7828,(R u7 Z1143 7)⟩,⟨Z1634,Z3359,Z1634,Z1634⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u102 Z1743 102),Z3472,(R u65 Z23 65)⟩,⟨(R Z462 u12 12),(R (R (R Z2052 u38 38) u39 39) u48 48),(R (R (R (R Z4949 u26 26) u56 56) u90 90) u120 120),(R Z462 u12 12)⟩,⟨(R (R Z916 u84 84) u90 90),Z2602,Z7584,(R (R Z916 u84 84) u90 90)⟩,⟨(R (R Z1231 u84 84) u120 120),(R u121 Z2953 121),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩⟩,⟨⟨(R u65 Z69 65),Z1818,Z3635,(R u65 Z69 65)⟩,⟨Z599,(R Z2183 u110 110),(R (R (R (R Z5409 u26 26) u56 56) u90 90) u120 120),Z599⟩,⟨Z1032,Z2660,(R Z7696 u28 28),Z1032⟩,⟨Z1484,(R (R (R Z3093 u28 28) u59 59) u64 64),Z1484,Z1484⟩⟩,⟨⟨(R u71 Z321 71),Z1847,Z3776,(R u71 Z321 71)⟩,⟨(R Z701 u110 110),(R u76 Z2283 76),(R Z6997 u28 28),(R Z701 u110 110)⟩,⟨Z1116,(R (R Z2715 u84 84) u120 120),(R Z7761 u28 28),Z1116⟩,⟨Z1581,(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64),Z1581,Z1581⟩⟩,⟨⟨(R u7 Z344 7),(R u102 Z1957 102),Z3859,(R u7 Z344 7)⟩,⟨(R u112 Z800 112),(R u112 (R (R Z2502 u110 110) u111 111) 112),(R Z7491 u28 28),(R u112 Z800 112)⟩,⟨(R u71 Z1158 71),(R u126 Z2807 126),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z1649,Z3376,Z1649,Z1649⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R u102 Z1755 102),Z3521,(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R Z491 u90 90),(R u112 (R u102 Z2067 102) 112),(R (R Z5274 u56 56) u120 120),(R Z491 u90 90)⟩,⟨(R (R (R Z968 u67 67) u84 84) u91 91),Z2612,(R Z7591 u28 28),(R (R (R Z968 u67 67) u84 84) u91 91)⟩,⟨Z1235,(R u121 Z2961 121),Z1235,Z1235⟩⟩,⟨⟨(R u20 (R u4 Z160 4) 20),(R u4 Z1825 4),Z3663,(R u20 (R u4 Z160 4) 20)⟩,⟨(R u109 Z635 109),(R u47 (R u43 Z2196 43) 47),Z5516,(R u109 Z635 109)⟩,⟨Z1058,Z2666,Z7716,Z1058⟩,⟨(R Z1498 u125 125),Z3117,(R Z1498 u125 125),(R Z1498 u125 125)⟩⟩,⟨⟨(R u71 Z332 71),Z1855,Z3789,(R u71 Z332 71)⟩,⟨(R u71 Z736 71),(R u112 (R u76 Z2287 76) 112),Z7211,(R u71 Z736 71)⟩,⟨Z1124,Z2723,Z7772,Z1124⟩,⟨(R (R Z1602 u91 91) u127 127),Z3328,(R (R Z1602 u91 91) u127 127),(R (R Z1602 u91 91) u127 127)⟩⟩,⟨⟨(R u71 Z368 71),(R u102 Z1966 102),Z3864,(R u71 Z368 71)⟩,⟨(R u65 Z843 65),(R u57 Z2509 57),Z7514,(R u65 Z843 65)⟩,⟨(R u71 Z1167 71),Z2825,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u1 Z1666 1),Z3385,(R u1 Z1666 1),(R u1 Z1666 1)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z1765,Z3579,(R u4 (R u1 Z39 1) 4)⟩,⟨(R u76 Z578 76),(R u121 Z2117 121),(R (R (R (R Z5337 u26 26) u56 56) u90 90) u120 120),(R u76 Z578 76)⟩,⟨(R u20 Z977 20),Z2623,(R Z7596 u28 28),(R u20 Z977 20)⟩,⟨(R u121 Z1280 121),(R u62 (R u57 Z2970 57) 62),(R u121 Z1280 121),(R u121 Z1280 121)⟩⟩,⟨⟨(R (R Z270 u5 5) u38 38),(R u4 Z1831 4),Z3691,(R (R Z270 u5 5) u38 38)⟩,⟨Z654,Z2242,(R (R Z5644 u56 56) u120 120),Z654⟩,⟨Z1076,Z2680,(R Z7737 u28 28),Z1076⟩,⟨(R u126 Z1541 126),Z3121,(R u126 Z1541 126),(R u126 Z1541 126)⟩⟩,⟨⟨(R u7 Z336 7),Z1871,Z3805,(R u7 Z336 7)⟩,⟨(R u71 Z748 71),(R (R (R (R u109 Z2345 109) u110 110) u111 111) u125 125),Z7244,(R u71 Z748 71)⟩,⟨Z1129,Z2761,Z7810,Z1129⟩,⟨Z1606,Z3351,Z1606,Z1606⟩⟩,⟨⟨(R u1 Z392 1),(R (R u102 Z1975 102) u110 110),Z3875,(R u1 Z392 1)⟩,⟨(R u65 Z856 65),(R u121 Z2538 121),(R Z7526 u28 28),(R u65 Z856 65)⟩,⟨(R u71 Z1174 71),Z2864,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u65 Z1700 65),Z3413,(R u65 Z1700 65),(R u65 Z1700 65)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),Z1727,Z3469,(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨Z440,(R u71 Z2019 71),Z3884,Z440⟩,⟨(R (R Z912 u84 84) u90 90),Z2560,(R Z7578 u28 28),(R (R Z912 u84 84) u90 90)⟩,⟨Z1222,(R (R (R u57 Z2948 57) u59 59) u61 61),Z1222,Z1222⟩⟩,⟨⟨(R u65 Z66 65),(R (R Z1815 u67 67) u107 107),Z3619,(R u65 Z66 65)⟩,⟨(R u76 Z595 76),Z2159,(R (R Z5376 u26 26) u90 90),(R u76 Z595 76)⟩,⟨(R u20 (R u4 Z989 4) 20),Z2646,(R Z7692 u28 28),(R u20 (R u4 Z989 4) 20)⟩,⟨(R (R Z1469 u30 30) u61 61),(R u121 Z3046 121),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩⟩,⟨⟨(R u7 Z305 7),(R u4 Z1838 4),Z3713,(R u7 Z305 7)⟩,⟨Z684,(R u112 Z2279 112),(R Z6562 u28 28),Z684⟩,⟨Z1108,Z2695,(R Z7750 u28 28),Z1108⟩,⟨(R u63 (R u27 Z1560 27) 63),(R u126 Z3208 126),(R u63 (R u27 Z1560 27) 63),(R u63 (R u27 Z1560 27) 63)⟩⟩,⟨⟨(R u7 (R u4 Z341 4) 7),(R u109 (R u102 Z1905 102) 109),Z3835,(R u7 (R u4 Z341 4) 7)⟩,⟨(R u112 Z788 112),(R u112 Z2499 112),(R Z7322 u28 28),(R u112 Z788 112)⟩,⟨(R u7 Z1145 7),(R u62 Z2790 62),Z7844,(R u7 Z1145 7)⟩,⟨Z1640,Z3372,Z1640,Z1640⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u102 Z1744 102),Z3475,(R u65 Z31 65)⟩,⟨(R u76 Z470 76),(R (R (R Z2053 u38 38) u39 39) u56 56),(R (R Z4976 u56 56) u120 120),(R u76 Z470 76)⟩,⟨(R u27 (R u20 Z926 20) 27),Z2607,(R Z7588 u28 28),(R u27 (R u20 Z926 20) 27)⟩,⟨(R Z1232 u120 120),(R u121 Z2955 121),(R Z1232 u120 120),(R Z1232 u120 120)⟩⟩,⟨⟨(R u65 Z70 65),Z1819,Z3642,(R u65 Z70 65)⟩,⟨(R (R Z620 u5 5) u15 15),(R Z2185 u110 110),(R (R (R (R Z5412 u26 26) u56 56) u90 90) u120 120),(R (R Z620 u5 5) u15 15)⟩,⟨(R Z1044 u5 5),Z2661,Z7705,(R Z1044 u5 5)⟩,⟨Z1487,(R (R (R Z3094 u28 28) u59 59) u64 64),Z1487,Z1487⟩⟩,⟨⟨(R u71 Z322 71),Z1849,Z3778,(R u71 Z322 71)⟩,⟨(R Z702 u110 110),(R u76 Z2284 76),(R Z7097 u28 28),(R Z702 u110 110)⟩,⟨Z1119,(R (R Z2718 u84 84) u120 120),(R Z7762 u28 28),Z1119⟩,⟨Z1582,(R u126 (R u112 Z3302 112) 126),Z1582,Z1582⟩⟩,⟨⟨(R u71 Z362 71),(R u102 Z1960 102),Z3860,(R u71 Z362 71)⟩,⟨(R u112 (R u76 Z803 76) 112),(R u112 (R (R Z2503 u110 110) u111 111) 112),Z7494,(R u112 (R u76 Z803 76) 112)⟩,⟨(R u71 Z1161 71),(R u126 (R u102 Z2815 102) 126),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z1652,Z3380,Z1652,Z1652⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R u102 Z1756 102),Z3574,(R u4 (R u1 Z36 1) 4)⟩,⟨(R (R (R Z545 u67 67) u91 91) u107 107),Z2083,(R (R Z5300 u56 56) u120 120),(R (R (R Z545 u67 67) u91 91) u107 107)⟩,⟨(R u20 (R u4 Z973 4) 20),Z2613,(R Z7592 u28 28),(R u20 (R u4 Z973 4) 20)⟩,⟨(R u57 (R u27 Z1248 27) 57),(R u121 Z2963 121),(R u57 (R u27 Z1248 27) 57),(R u57 (R u27 Z1248 27) 57)⟩⟩,⟨⟨(R (R u4 (R Z163 u3 3) 4) u12 12),(R u4 Z1827 4),Z3670,(R (R u4 (R Z163 u3 3) 4) u12 12)⟩,⟨(R Z646 u69 69),(R u43 Z2198 43),(R (R Z5548 u56 56) u120 120),(R Z646 u69 69)⟩,⟨(R Z1070 u69 69),(R u20 Z2670 20),(R Z7733 u28 28),(R Z1070 u69 69)⟩,⟨(R u126 Z1530 126),Z3118,(R u126 Z1530 126),(R u126 Z1530 126)⟩⟩,⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),Z1856,Z3792,(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,⟨(R u71 Z739 71),(R u76 Z2288 76),(R Z7217 u28 28),(R u71 Z739 71)⟩,⟨Z1125,Z2735,Z7778,Z1125⟩,⟨(R Z1603 u127 127),Z3333,(R Z1603 u127 127),(R Z1603 u127 127)⟩⟩,⟨⟨(R u71 Z369 71),(R u102 Z1969 102),Z3866,(R u71 Z369 71)⟩,⟨(R u65 Z845 65),(R u57 Z2512 57),Z7515,(R u65 Z845 65)⟩,⟨(R u71 Z1169 71),(R u63 Z2836 63),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u1 Z1672 1),Z3386,(R u1 Z1672 1),(R u1 Z1672 1)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u43 Z1773 43),Z3589,(R u1 Z40 1)⟩,⟨(R u76 Z579 76),(R u121 Z2119 121),(R (R Z5346 u26 26) u90 90),(R u76 Z579 76)⟩,⟨(R u20 (R u4 Z980 4) 20),(R Z2635 u59 59),(R Z7633 u28 28),(R u20 (R u4 Z980 4) 20)⟩,⟨(R (R (R u27 Z1363 27) u28 28) u59 59),(R u62 (R u57 Z2971 57) 62),(R (R (R u27 Z1363 27) u28 28) u59 59),(R (R (R u27 Z1363 27) u28 28) u59 59)⟩⟩,⟨⟨(R u102 Z288 102),(R u4 Z1833 4),Z3692,(R u102 Z288 102)⟩,⟨Z657,(R u43 Z2244 43),(R (R Z5705 u56 56) u120 120),Z657⟩,⟨Z1088,(R u20 Z2681 20),(R Z7741 u28 28),Z1088⟩,⟨(R u126 Z1542 126),Z3123,(R u126 Z1542 126),(R u126 Z1542 126)⟩⟩,⟨⟨(R u7 Z337 7),(R (R (R (R Z1893 u5 5) u38 38) u39 39) u45 45),Z3823,(R u7 Z337 7)⟩,⟨Z758,(R (R (R u109 Z2346 109) u110 110) u125 125),(R Z7250 u28 28),Z758⟩,⟨(R u7 Z1132 7),(R Z2766 u125 125),Z7813,(R u7 Z1132 7)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z3352,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩⟩,⟨⟨(R u1 Z398 1),(R (R u102 Z1976 102) u110 110),Z3876,(R u1 Z398 1)⟩,⟨Z864,(R u121 Z2541 121),(R Z7527 u28 28),Z864⟩,⟨(R u71 Z1175 71),(R Z2874 u120 120),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u65 Z1701 65),Z3415,(R u65 Z1701 65),(R u65 Z1701 65)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z1734 u38 38),Z3470,(R u65 Z21 65)⟩,⟨Z447,(R u71 Z2022 71),Z3886,Z447⟩,⟨(R Z913 u84 84),Z2581,Z7579,(R Z913 u84 84)⟩,⟨(R Z1229 u84 84),(R u121 Z2951 121),(R Z1229 u84 84),(R Z1229 u84 84)⟩⟩,⟨⟨(R u65 Z67 65),(R (R Z1816 u67 67) u107 107),Z3620,(R u65 Z67 65)⟩,⟨(R u76 (R Z596 u68 68) 76),Z2160,(R (R (R (R Z5379 u26 26) u56 56) u90 90) u120 120),(R u76 (R Z596 u68 68) 76)⟩,⟨(R (R u20 Z992 20) u28 28),Z2647,(R Z7693 u28 28),(R (R u20 Z992 20) u28 28)⟩,⟨(R (R Z1470 u30 30) u61 61),Z3071,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩⟩,⟨⟨(R (R (R u7 (R (R Z317 u3 3) u5 5) 7) u15 15) u39 39),Z1845,Z3756,(R (R (R u7 (R (R Z317 u3 3) u5 5) 7) u15 15) u39 39)⟩,⟨Z689,(R u112 Z2280 112),(R Z6961 u28 28),Z689⟩,⟨Z1109,Z2700,(R Z7753 u28 28),Z1109⟩,⟨(R u27 Z1564 27),(R u126 (R (R Z3210 u110 110) u125 125) 126),(R u27 Z1564 27),(R u27 Z1564 27)⟩⟩,⟨⟨(R u7 Z342 7),(R u102 Z1951 102),Z3854,(R u7 Z342 7)⟩,⟨(R u112 (R u76 Z797 76) 112),(R u112 Z2500 112),(R Z7357 u28 28),(R u112 (R u76 Z797 76) 112)⟩,⟨(R u7 Z1148 7),(R u126 Z2803 126),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z1641,Z3373,Z1641,Z1641⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u102 Z1749 102),Z3510,(R u65 Z32 65)⟩,⟨(R u76 Z479 76),(R (R (R (R Z2054 u38 38) u39 39) u48 48) u56 56),(R (R Z5195 u26 26) u90 90),(R u76 Z479 76)⟩,⟨(R (R (R Z964 u67 67) u84 84) u91 91),Z2608,(R Z7589 u28 28),(R (R (R Z964 u67 67) u84 84) u91 91)⟩,⟨(R (R Z1233 u84 84) u120 120),(R u121 Z2956 121),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩⟩,⟨⟨(R u65 Z71 65),(R u4 Z1822 4),Z3645,(R u65 Z71 65)⟩,⟨(R (R (R Z621 u5 5) u15 15) u45 45),(R Z2188 u110 110),(R (R (R (R Z5415 u26 26) u56 56) u90 90) u120 120),(R (R (R Z621 u5 5) u15 15) u45 45)⟩,⟨Z1054,Z2663,Z7708,Z1054⟩,⟨(R Z1495 u125 125),Z3114,(R Z1495 u125 125),(R Z1495 u125 125)⟩⟩,⟨⟨(R u71 Z330 71),Z1850,Z3783,(R u71 Z330 71)⟩,⟨(R Z704 u110 110),(R u112 Z2285 112),(R Z7132 u28 28),(R Z704 u110 110)⟩,⟨Z1121,Z2719,(R Z7764 u28 28),Z1121⟩,⟨(R Z1600 u91 91),(R u126 (R u112 Z3306 112) 126),(R Z1600 u91 91),(R Z1600 u91 91)⟩⟩,⟨⟨(R u71 Z363 71),(R u102 Z1962 102),Z3861,(R u71 Z363 71)⟩,⟨Z811,(R u112 (R (R Z2504 u110 110) u111 111) 112),Z7497,Z811⟩,⟨(R u71 Z1163 71),(R u126 Z2816 126),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z1659,Z3382,Z1659,Z1659⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R u102 Z1757 102),Z3575,(R u4 (R u1 Z37 1) 4)⟩,⟨(R u76 Z573 76),(R u57 (R u43 Z2086 43) 57),(R (R Z5304 u56 56) u120 120),(R u76 Z573 76)⟩,⟨(R u20 Z974 20),Z2619,(R Z7593 u28 28),(R u20 Z974 20)⟩,⟨(R u57 (R u27 Z1250 27) 57),(R (R u121 Z2964 121) u125 125),(R u57 (R u27 Z1250 27) 57),(R u57 (R u27 Z1250 27) 57)⟩⟩,⟨⟨Z247,(R u4 Z1828 4),Z3689,Z247⟩,⟨Z652,(R u47 (R u43 Z2200 43) 47),(R (R Z5614 u56 56) u120 120),Z652⟩,⟨(R Z1072 u69 69),(R u20 Z2675 20),(R Z7734 u28 28),(R Z1072 u69 69)⟩,⟨(R u126 Z1535 126),Z3119,(R u126 Z1535 126),(R u126 Z1535 126)⟩⟩,⟨⟨Z334,Z1858,Z3801,Z334⟩,⟨(R u71 Z742 71),(R (R (R (R u109 Z2342 109) u110 110) u111 111) u125 125),(R Z7238 u28 28),(R u71 Z742 71)⟩,⟨Z1126,(R Z2741 u61 61),Z7799,Z1126⟩,⟨(R (R Z1604 u91 91) u127 127),Z3337,(R (R Z1604 u91 91) u127 127),(R (R Z1604 u91 91) u127 127)⟩⟩,⟨⟨(R u71 Z370 71),(R (R u102 Z1971 102) u110 110),Z3868,(R u71 Z370 71)⟩,⟨(R u65 Z849 65),(R u57 Z2518 57),Z7518,(R u65 Z849 65)⟩,⟨(R u71 Z1171 71),(R u63 Z2840 63),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u65 Z1689 65),Z3388,(R u65 Z1689 65),(R u65 Z1689 65)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z1788 u3 3) u39 39),Z3591,(R u1 Z41 1)⟩,⟨(R u76 Z584 76),Z2147,(R (R (R (R Z5349 u26 26) u56 56) u90 90) u120 120),(R u76 Z584 76)⟩,⟨(R u20 (R u4 Z982 4) 20),(R Z2637 u59 59),(R Z7647 u28 28),(R u20 (R u4 Z982 4) 20)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),(R u126 (R u121 Z2992 121) 126),(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩⟩,⟨⟨(R u102 Z289 102),(R u4 Z1834 4),Z3696,(R u102 Z289 102)⟩,⟨Z663,(R u43 Z2245 43),(R (R Z5786 u56 56) u120 120),Z663⟩,⟨Z1103,(R u20 Z2682 20),(R Z7743 u28 28),Z1103⟩,⟨(R u126 Z1546 126),(R (R u62 (R (R Z3194 u30 30) u61 61) 62) u64 64),(R u126 Z1546 126),(R u126 Z1546 126)⟩⟩,⟨⟨(R u7 Z338 7),(R (R (R Z1894 u5 5) u38 38) u39 39),Z3824,(R u7 Z338 7)⟩,⟨(R (R Z779 u12 12) u15 15),(R u62 Z2367 62),(R Z7252 u28 28),(R (R Z779 u12 12) u15 15)⟩,⟨(R u7 Z1137 7),(R Z2767 u125 125),Z7823,(R u7 Z1137 7)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z3353,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩⟩,⟨⟨(R u65 Z421 65),(R u71 Z2010 71),Z3880,(R u65 Z421 65)⟩,⟨(R u20 Z877 20),(R u121 Z2542 121),(R Z7529 u28 28),(R u20 Z877 20)⟩,⟨(R u20 Z1183 20),(R (R Z2876 u120 120) u127 127),(R u20 Z1183 20),(R u20 Z1183 20)⟩,⟨Z1712,Z3441,Z1712,Z1712⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z1735 u38 38),Z3471,(R u65 Z22 65)⟩,⟨(R (R Z461 u12 12) u26 26),Z2030,(R (R Z4946 u26 26) u90 90),(R (R Z461 u12 12) u26 26)⟩,⟨(R (R Z914 u84 84) u90 90),Z2582,Z7581,(R (R Z914 u84 84) u90 90)⟩,⟨(R (R Z1230 u84 84) u120 120),(R u121 Z2952 121),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩⟩,⟨⟨(R u65 Z68 65),(R (R Z1817 u67 67) u107 107),Z3633,(R u65 Z68 65)⟩,⟨(R u76 (R Z598 u68 68) 76),Z2177,(R (R (R (R Z5405 u26 26) u56 56) u90 90) u120 120),(R u76 (R Z598 u68 68) 76)⟩,⟨Z1023,Z2649,(R Z7695 u28 28),Z1023⟩,⟨Z1475,(R (R Z3092 u59 59) u64 64),Z1475,Z1475⟩⟩,⟨⟨(R u71 Z320 71),Z1846,Z3775,(R u71 Z320 71)⟩,⟨Z695,(R u112 (R u76 Z2281 76) 112),(R Z6996 u28 28),Z695⟩,⟨Z1114,Z2706,(R Z7759 u28 28),Z1114⟩,⟨(R u63 (R u27 Z1566 27) 63),(R u63 (R u47 Z3231 47) 63),(R u63 (R u27 Z1566 27) 63),(R u63 (R u27 Z1566 27) 63)⟩⟩,⟨⟨(R u7 Z343 7),(R u102 Z1954 102),Z3858,(R u7 Z343 7)⟩,⟨(R u112 Z799 112),(R u112 (R (R Z2501 u110 110) u111 111) 112),(R Z7413 u28 28),(R u112 Z799 112)⟩,⟨(R u7 Z1149 7),(R u126 (R u102 Z2806 102) 126),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z1646,Z3375,Z1646,Z1646⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u102 Z1750 102),Z3515,(R u65 Z33 65)⟩,⟨(R u76 Z481 76),(R (R (R Z2055 u39 39) u48 48) u56 56),(R (R (R (R Z5205 u26 26) u56 56) u90 90) u120 120),(R u76 Z481 76)⟩,⟨(R (R (R Z967 u67 67) u84 84) u91 91),Z2611,(R Z7590 u28 28),(R (R (R Z967 u67 67) u84 84) u91 91)⟩,⟨(R (R Z1234 u84 84) u120 120),(R u121 Z2957 121),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩⟩,⟨⟨(R u20 (R u4 Z157 4) 20),Z1823,Z3661,(R u20 (R u4 Z157 4) 20)⟩,⟨(R (R (R Z625 u5 5) u15 15) u45 45),(R u47 (R u43 Z2194 43) 47),Z5511,(R (R (R Z625 u5 5) u15 15) u45 45)⟩,⟨Z1056,Z2665,Z7714,Z1056⟩,⟨(R Z1496 u125 125),Z3115,(R Z1496 u125 125),(R Z1496 u125 125)⟩⟩,⟨⟨(R u71 Z331 71),Z1852,Z3787,(R u71 Z331 71)⟩,⟨(R u71 Z733 71),(R u112 (R u76 Z2286 76) 112),(R Z7205 u28 28),(R u71 Z733 71)⟩,⟨Z1123,Z2720,Z7769,Z1123⟩,⟨(R (R Z1601 u91 91) u127 127),Z3319,(R (R Z1601 u91 91) u127 127),(R (R Z1601 u91 91) u127 127)⟩⟩,⟨⟨(R u71 Z364 71),(R u102 Z1963 102),Z3863,(R u71 Z364 71)⟩,⟨(R u65 Z840 65),(R u112 (R Z2506 u110 110) 112),(R Z7512 u28 28),(R u65 Z840 65)⟩,⟨(R u71 Z1165 71),(R u126 (R u102 Z2818 102) 126),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u1 Z1663 1),Z3384,(R u1 Z1663 1),(R u1 Z1663 1)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z1762,Z3577,(R u4 (R u1 Z38 1) 4)⟩,⟨(R u76 Z576 76),(R u121 (R u109 Z2115 109) 121),(R (R Z5330 u26 26) u90 90),(R u76 Z576 76)⟩,⟨(R u20 (R u4 Z976 4) 20),Z2620,(R Z7595 u28 28),(R u20 (R u4 Z976 4) 20)⟩,⟨(R u121 Z1279 121),(R u62 (R u57 Z2966 57) 62),(R u121 Z1279 121),(R u121 Z1279 121)⟩⟩,⟨⟨(R (R Z269 u5 5) u38 38),Z1829,Z3690,(R (R Z269 u5 5) u38 38)⟩,⟨Z653,(R u47 (R u43 Z2207 43) 47),(R (R Z5640 u56 56) u120 120),Z653⟩,⟨(R Z1075 u69 69),(R u20 Z2676 20),(R Z7736 u28 28),(R Z1075 u69 69)⟩,⟨(R u126 Z1536 126),Z3120,(R u126 Z1536 126),(R u126 Z1536 126)⟩⟩,⟨⟨(R u7 (R u4 Z335 4) 7),Z1861,Z3803,(R u7 (R u4 Z335 4) 7)⟩,⟨(R u71 Z745 71),(R (R (R (R u109 Z2344 109) u110 110) u111 111) u125 125),Z7241,(R u71 Z745 71)⟩,⟨Z1127,(R Z2744 u61 61),Z7808,Z1127⟩,⟨(R (R Z1605 u91 91) u127 127),Z3339,(R (R Z1605 u91 91) u127 127),(R (R Z1605 u91 91) u127 127)⟩⟩,⟨⟨(R u1 Z389 1),(R (R u102 Z1974 102) u110 110),Z3874,(R u1 Z389 1)⟩,⟨(R u65 Z854 65),(R u121 Z2535 121),(R Z7524 u28 28),(R u65 Z854 65)⟩,⟨(R u71 Z1172 71),(R (R Z2848 u39 39) u56 56),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u65 Z1698 65),Z3390,(R u65 Z1698 65),(R u65 Z1698 65)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z1813 u67 67) u107 107),Z3613,(R u1 Z42 1)⟩,⟨(R u76 Z588 76),Z2151,(R (R Z5353 u26 26) u90 90),(R u76 Z588 76)⟩,⟨(R u20 Z983 20),Z2642,(R Z7690 u28 28),(R u20 Z983 20)⟩,⟨Z1447,(R u126 (R u121 Z2996 121) 126),Z1447,Z1447⟩⟩,⟨⟨(R u102 Z293 102),(R u4 Z1836 4),Z3708,(R u102 Z293 102)⟩,⟨Z679,(R u43 Z2250 43),(R (R Z5869 u56 56) u120 120),Z679⟩,⟨Z1105,(R u20 Z2686 20),(R Z7744 u28 28),Z1105⟩,⟨(R u27 Z1554 27),(R u126 Z3201 126),(R u27 Z1554 27),(R u27 Z1554 27)⟩⟩,⟨⟨(R u7 (R u4 Z339 4) 7),(R u109 (R u102 Z1899 102) 109),Z3830,(R u7 (R u4 Z339 4) 7)⟩,⟨(R (R (R Z780 u12 12) u15 15) u48 48),(R u112 Z2497 112),(R Z7256 u28 28),(R (R (R Z780 u12 12) u15 15) u48 48)⟩,⟨(R u7 Z1139 7),(R Z2770 u125 125),Z7825,(R u7 Z1139 7)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z3355,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩⟩,⟨⟨(R u65 Z422 65),(R u71 Z2013 71),Z3881,(R u65 Z422 65)⟩,⟨Z909,(R u121 Z2544 121),Z7548,Z909⟩,⟨(R u20 Z1187 20),(R u57 Z2946 57),(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨Z1714,Z3443,Z1714,Z1714⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p11061 ok11061)
