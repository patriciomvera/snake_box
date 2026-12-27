import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1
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
private def s36670 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 900803497686532120) (lf 90117) (lf 90117)) (node (lf 125905692565667) (lf 1026930672914726964) (lf 125905692565667) (lf 125905692565667)) (node (lf 1053955576127045770) (lf 134703463465030) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 131407411994799) (lf 765702103586127908) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 110511187370117) (lf 14630469643) (lf 110511187370117) (lf 110511187370117)) (node (lf 130304007577765) (lf 1117002666804314176) (lf 130304007577765) (lf 130304007577765)) (node (lf 9003002017000365523092) (lf 1071957875511640072) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2105581) (lf 111063023288394) (lf 2105581) (lf 2105581))) (node (node (lf 1204243) (lf 136349643374616) (lf 1204243) (lf 1204243)) (node (lf 105015642841239) (lf 8265123246295321624660) (lf 105015642841239) (lf 105015642841239)) (node (lf 15101321423) (lf 693635713455046676) (lf 15101321423) (lf 15101321423)) (lf 3211559)) (node (node (lf 828750302635278484) (lf 1035951066443415592) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 125907571876035) (lf 1103473178103300116) (lf 125907571876035) (lf 125907571876035)) (node (lf 131407143526567) (lf 828753601236353050) (lf 131407143526567) (lf 131407143526567)) (lf 3490139))) (node (node (node (lf 1204359) (lf 116557561364520) (lf 1204359) (lf 1204359)) (node (lf 127005875298467) (lf 1026940568519524404) (lf 127005875298467) (lf 127005875298467)) (node (lf 14027448519) (lf 134706147213416) (lf 14027448519) (lf 14027448519)) (node (lf 974899) (lf 792724800862027814) (lf 974899) (lf 974899))) (node (node (lf 1155085) (lf 1026943869671735392) (lf 1155085) (lf 1155085)) (node (lf 4228243495) (lf 1117012562409111616) (lf 4228243495) (lf 4228243495)) (node (lf 66526963769429) (lf 5534689831825006821388) (lf 66526963769429) (lf 66526963769429)) (node (lf 17249018081) (lf 8191246189211708604484) (lf 17249018081) (lf 17249018081))) (node (node (lf 3556974613) (lf 94562295316520) (lf 3556974613) (lf 3556974613)) (node (lf 12819341483) (lf 8634103167064992415834) (lf 12819341483) (lf 12819341483)) (node (lf 141302345490593) (lf 765693307493105684) (lf 141302345490593) (lf 141302345490593)) (lf 3309873)) (node (node (lf 1302559) (lf 8486322023603420708908) (lf 1302559) (lf 1302559)) (node (lf 12027736546106405347334) (lf 134700241453078) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 66527500754985) (lf 891803996422455334) (lf 66527500754985) (lf 66527500754985)) (lf 3457383))) (node (node (node (lf 2483134469) (lf 1116987274916986924) (lf 2483134469) (lf 2483134469)) (node (lf 57727649128457) (lf 1116992771199598646) (lf 57727649128457) (lf 57727649128457)) (node (lf 15101206729) (lf 7231799291609604079624) (lf 15101206729) (lf 15101206729)) (node (lf 991349) (lf 792726999885283370) (lf 991349) (lf 991349))) (node (node (lf 1187975) (lf 1035911484024356888) (lf 1187975) (lf 1187975)) (node (lf 11215841098488869093392) (lf 8634031099575349706824) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 12765570287955624935450) (lf 8781316788803793485836) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 3326217) (lf 999907975236354118) (lf 3326217) (lf 3326217))) (node (node (lf 84022336846697872777953286) (lf 136347495333928) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 4362592287) (lf 1103472077786349576) (lf 4362592287) (lf 4362592287)) (node (lf 15369789603) (lf 936830093333495828) (lf 15369789603) (lf 15369789603)) (lf 3522881)) (node (node (lf 14966841503) (lf 119858310889516) (lf 14966841503) (lf 14966841503)) (node (lf 44535120453641) (lf 134705073881182) (lf 44535120453641) (lf 44535120453641)) (node (lf 131407546245323) (lf 122058140024926) (lf 131407546245323) (lf 131407546245323)) (lf 3482023))) (node (node (node (lf 73735) (lf 1116992772206690358) (lf 73735) (lf 73735)) (node (lf 8633859947400709554314) (lf 8265096208204882935862) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 14698569875) (lf 828752500516749320) (lf 14698569875) (lf 14698569875)) (node (lf 2023655) (lf 909823887658270768) (lf 2023655) (lf 2023655))) (node (node (lf 3288473613) (lf 1116976278525083672) (lf 3288473613) (lf 3288473613)) (node (lf 1387172460461703188) (lf 128657088397396) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 6241869909) (lf 792710506137124876) (lf 6241869909) (lf 6241869909)) (lf 3326231)) (node (node (lf 13745439023113) (lf 1035937872303685672) (lf 13745439023113) (lf 13745439023113)) (node (lf 13624713411) (lf 1103472078054785036) (lf 13624713411) (lf 13624713411)) (node (lf 125909316706469) (lf 765694405930991638) (lf 125909316706469) (lf 125909316706469)) (lf 3178833)) (node (node (lf 11476967587) (lf 9150611975841031946284) (lf 11476967587) (lf 11476967587)) (node (lf 114912455614601) (lf 134702523793446) (lf 114912455614601) (lf 114912455614601)) (node (lf 15906726061) (lf 108862389420102) (lf 15906726061) (lf 15906726061)) (lf 3416479)))) (node (node (node (node (lf 155659) (lf 954846693215076376) (lf 155659) (lf 155659)) (node (lf 1026915284114751620) (lf 14227767348) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1695823) (lf 1103489673596534846) (lf 1695823) (lf 1695823)) (node (lf 17248936113) (lf 101166076330020) (lf 17248936113) (lf 17248936113))) (node (node (lf 900799099506311300) (lf 15436177510) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 8707655931444491223180) (lf 15435874368) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14161600663) (lf 882780299661443080) (lf 14161600663) (lf 14161600663)) (node (lf 2007261) (lf 12348883032) (lf 2007261) (lf 2007261))) (node (node (lf 10134659219) (lf 8486457120597125791768) (lf 10134659219) (lf 10134659219)) (node (lf 9076653869361651925158) (lf 8412724220483030745172) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1008928926708908190) (lf 909815095591780372) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3326247)) (node (node (lf 1269787) (lf 1053967664244621352) (lf 1269787) (lf 1269787)) (node (lf 125907571875973) (lf 1103486372243030036) (lf 125907571875973) (lf 125907571875973)) (node (lf 131407143297191) (lf 891797395594592282) (lf 131407143297191) (lf 131407143297191)) (lf 3318163))) (node (node (node (lf 1335435) (lf 126453166161960) (lf 1335435) (lf 1335435)) (node (lf 1035927981061849222) (lf 1035951066443415604) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 14966972619) (lf 7305541231908302716936) (lf 14966972619) (lf 14966972619)) (node (lf 2023669) (lf 909828290939273254) (lf 2023669) (lf 2023669))) (node (node (lf 774698310208405636) (lf 1035953267949748324) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 11879702695) (lf 1035953265466703936) (lf 11879702695) (lf 11879702695)) (node (lf 66526426865689) (lf 6124985642184786214924) (lf 66526426865689) (lf 66526426865689)) (node (lf 3227907) (lf 936856481612562500) (lf 3227907) (lf 3227907))) (node (node (lf 5704687637) (lf 1008900880973791272) (lf 5704687637) (lf 5704687637)) (node (lf 12819259547) (lf 8486529217773582450784) (lf 12819259547) (lf 12819259547)) (node (lf 1013431976714698912) (lf 101165002588180) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3473717)) (node (node (lf 4228112407) (lf 981879282807078956) (lf 4228112407) (lf 4228112407)) (node (lf 127007486189767) (lf 1103496268250480666) (lf 127007486189767) (lf 127007486189767)) (node (lf 57731139051561) (lf 891806195445710890) (lf 57731139051561) (lf 57731139051561)) (lf 3309929))) (node (node (node (lf 4630814725) (lf 425995) (lf 4630814725) (lf 4630814725)) (node (lf 58827026571307) (lf 8265042165009354391606) (lf 58827026571307) (lf 58827026571307)) (node (lf 1008921229322158224) (lf 7305604282303086018568) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 2040053) (lf 101166479114282) (lf 2040053) (lf 2040053))) (node (node (lf 1302667) (lf 94568200896536) (lf 1302667) (lf 1302667)) (node (lf 97318457409680) (lf 8486511190180933402696) (lf 97318457409680) (lf 97318457409680)) (node (lf 121510733373595) (lf 891800696545394700) (lf 121510733373595) (lf 121510733373595)) (node (lf 3326221) (lf 936859779073704010) (lf 3326221) (lf 3326221))) (node (node (lf 10256632915856606773254) (lf 1008906378532012072) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 12819292319) (lf 134702523547656) (lf 12819292319) (lf 12819292319)) (node (lf 15772442819) (lf 999880488116797460) (lf 15772442819) (lf 15772442819)) (lf 3227973)) (node (node (lf 1008894837821472912) (lf 128654404042796) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 48933703852101) (lf 1103475378200330276) (lf 48933703852101) (lf 48933703852101)) (node (lf 129207851638955) (lf 936853186835775550) (lf 129207851638955) (lf 129207851638955)) (lf 3252619))) (node (node (node (lf 1122439) (lf 1138752) (lf 1122439) (lf 1122439)) (node (lf 24741897609229) (lf 8412697182392592056374) (lf 24741897609229) (lf 24741897609229)) (node (lf 51133264076821) (lf 828753600028393480) (lf 51133264076821) (lf 51133264076821)) (node (lf 13872496543863466164312) (lf 999903583229689918) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 5436219409) (lf 1053925882802470936) (lf 5436219409) (lf 5436219409)) (node (lf 11437260579116744491030) (lf 128657491050586) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 761941) (lf 101164465717260) (lf 761941) (lf 761941)) (lf 3277083)) (node (node (lf 1261056275853246472) (lf 15033172008) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 14161600707) (lf 1103489670241091596) (lf 14161600707) (lf 14161600707)) (node (lf 1099004218327990436) (lf 101165136936982) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3342675)) (node (node (lf 12013854883) (lf 1035927976698888244) (lf 12013854883) (lf 12013854883)) (node (lf 936859236700815496) (lf 134701315325990) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 1957999) (lf 114359947558992) (lf 1957999) (lf 1957999)) (lf 3539325)))) (node (node (node (node (lf 548883) (lf 1053925885017407512) (lf 548883) (lf 548883)) (node (lf 1368103) (lf 15435874356) (lf 1368103) (lf 1368103)) (node (lf 7449747535) (lf 134703328460868) (lf 7449747535) (lf 7449747535)) (node (lf 140753462198480) (lf 891802892078989348) (lf 140753462198480) (lf 140753462198480))) (node (node (lf 106507) (lf 16643981323) (lf 106507) (lf 106507)) (node (lf 1433647) (lf 1008922871206674496) (lf 1433647) (lf 1433647)) (node (lf 16577519767) (lf 891787499989942280) (lf 16577519767) (lf 16577519767)) (node (lf 1810621) (lf 7674728344649111994430) (lf 1810621) (lf 1810621))) (node (node (lf 10403111059) (lf 8412724187497681911832) (lf 10403111059) (lf 10403111059)) (node (lf 9076653868811560468630) (lf 8486529211176512684116) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1585320401457348696) (lf 87970863185940) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3195179)) (node (node (lf 14698111123) (lf 94562295382060) (lf 14698111123) (lf 14698111123)) (node (lf 1026930679425286276) (lf 134700107235348) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1071983720075411622) (lf 101166076919844) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3440993))) (node (node (node (lf 1597603) (lf 11543085063) (lf 1597603) (lf 1597603)) (node (lf 22542605918217) (lf 1117018059967332404) (lf 22542605918217) (lf 22542605918217)) (node (lf 16040845519) (lf 828743704423596040) (lf 16040845519) (lf 16040845519)) (node (lf 2023651) (lf 101166210678822) (lf 2023651) (lf 2023651))) (node (node (lf 253969) (lf 1117021359777448042) (lf 253969) (lf 253969)) (node (lf 12819226795) (lf 123158724870216) (lf 12819226795) (lf 12819226795)) (node (lf 66526426767385) (lf 7010429357724455305228) (lf 66526426767385) (lf 66526426767385)) (node (lf 3326211) (lf 1071964470836396100) (lf 3326211) (lf 3326211))) (node (node (lf 83572884127876) (lf 100059182432296) (lf 83572884127876) (lf 83572884127876)) (node (lf 104466222563482) (lf 9150621011627589025888) (lf 104466222563482) (lf 104466222563482)) (node (lf 1153045214430625952) (lf 882786896731209748) (lf 1153045214430625952) (lf 1153045214430625952)) (lf 3424567)) (node (node (lf 10805829783) (lf 109962706092076) (lf 10805829783) (lf 10805829783)) (node (lf 8486430125394151096454) (lf 134701584220202) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 13282196222757233557544) (lf 96767761383472) (lf 13282196222757233557544) (lf 13282196222757233557544)) (lf 3441003))) (node (node (node (lf 13221568645) (lf 125351036878859) (lf 13221568645) (lf 13221568645)) (node (lf 10994736874783047434250) (lf 9150485880549023481910) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 1745107) (lf 882793497022201864) (lf 1745107) (lf 1745107)) (node (lf 991351) (lf 909820589123387434) (lf 991351) (lf 991351))) (node (node (lf 1433735) (lf 9150359763266782461976) (lf 1433735) (lf 1433735)) (node (lf 3557187603) (lf 8634103157169387765832) (lf 3557187603) (lf 3557187603)) (node (lf 120410684874907) (lf 828752500785184780) (lf 120410684874907) (lf 120410684874907)) (node (lf 3260687) (lf 999910174930747466) (lf 3260687) (lf 3260687))) (node (node (lf 100615985504407) (lf 524328) (lf 100615985504407) (lf 100615985504407)) (node (lf 175926223028272) (lf 1103492968507588616) (lf 175926223028272) (lf 175926223028272)) (node (lf 59930430971973) (lf 101165808402454) (lf 59930430971973) (lf 59930430971973)) (lf 3211591)) (node (node (lf 123156108083344) (lf 8412670155297269645356) (lf 123156108083344) (lf 123156108083344)) (node (lf 48933166948361) (lf 1103490771363348516) (lf 48933166948361) (lf 48933166948361)) (node (lf 1062978719843958954) (lf 891820489096872004) (lf 1062978719843958954) (lf 1062978719843958954)) (lf 3449251))) (node (node (node (lf 1122313) (lf 13422911560) (lf 1122313) (lf 1122313)) (node (lf 59926403915789) (lf 9150593966940080570422) (lf 59926403915789) (lf 59926403915789)) (node (lf 102762974726248130400632852) (lf 828759097586614280) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 140754200477940) (lf 107764488273988) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 14026940557) (lf 8486403077401597247512) (lf 14026940557) (lf 14026940557)) (node (lf 11437512784544503480342) (lf 128657893703776) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 123160135155924) (lf 909804096448970764) (lf 123160135155924) (lf 123160135155924)) (lf 3440925)) (node (node (lf 88520954929289) (lf 16643981352) (lf 88520954929289) (lf 88520954929289)) (node (lf 8338874188302428700867) (lf 134699570364428) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 61029942616135) (lf 936831191771381782) (lf 61029942616135) (lf 61029942616135)) (lf 3490133)) (node (node (lf 1351717) (lf 116553870213172) (lf 1351717) (lf 1351717)) (node (lf 1663051) (lf 101166881873968) (lf 1663051) (lf 1663051)) (node (lf 7449927727) (lf 122056528953438) (lf 7449927727) (lf 7449927727)) (lf 3441023)))) (node (node (node (node (lf 1138821) (lf 100059182333963) (lf 1138821) (lf 1138821)) (node (lf 88859811084653856798556166) (lf 1008922871206674484) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 6375989319) (lf 1103512763877933126) (lf 6375989319) (lf 6375989319)) (node (lf 140753461969072) (lf 1071946878650351652) (lf 140753461969072) (lf 140753461969072))) (node (node (lf 1155211) (lf 1026937272601968724) (lf 1155211) (lf 1155211)) (node (lf 7449485359) (lf 1117009263874179136) (lf 7449485359) (lf 7449485359)) (node (lf 135254024700054) (lf 999873890375893000) (lf 135254024700054) (lf 135254024700054)) (node (lf 210014640652350) (lf 936853182003937342) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 14161240211) (lf 8634103130781108699160) (lf 14161240211) (lf 14161240211)) (node (lf 136351858475160) (lf 9150621005030519259220) (lf 136351858475160) (lf 136351858475160)) (node (lf 123710025212113) (lf 8781388850795878055956) (lf 123710025212113) (lf 123710025212113)) (lf 3522861)) (node (node (lf 156136825372692) (lf 1026915279751774252) (lf 156136825372692) (lf 156136825372692)) (node (lf 1630279) (lf 134700913049622) (lf 1630279) (lf 1630279)) (node (lf 66527500755045) (lf 999889287967916068) (lf 66527500755045) (lf 66527500755045)) (lf 3424613))) (node (node (node (lf 1409359877) (lf 1026915282369413164) (lf 1409359877) (lf 1409359877)) (node (lf 57727112241161) (lf 12214337590) (lf 57727112241161) (lf 57727112241161)) (node (lf 12396644407632502259728) (lf 8191020976244990836744) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 1859763) (lf 91266445148198) (lf 1859763) (lf 1859763))) (node (node (lf 647199) (lf 10200875032) (lf 647199) (lf 647199)) (node (lf 16040583343) (lf 136352864600136) (lf 16040583343) (lf 16040583343)) (node (lf 1794139) (lf 7674512144379207122956) (lf 1794139) (lf 1794139)) (node (lf 3211529) (lf 8191264204709729747014) (lf 3211529) (lf 3211529))) (node (node (lf 116558232961156) (lf 116553870114856) (lf 116558232961156) (lf 116558232961156)) (node (lf 1548461) (lf 1103458883646619656) (lf 1548461) (lf 1548461)) (node (lf 7181492323) (lf 891794097059708948) (lf 7181492323) (lf 7181492323)) (lf 3375425)) (node (node (lf 12819095707) (lf 8486403088396713525292) (lf 12819095707) (lf 12819095707)) (node (lf 57729259987013) (lf 134703329050692) (lf 57729259987013) (lf 57729259987013)) (node (lf 13355938164705535475786) (lf 108864000491590) (lf 13355938164705535475786) (lf 13355938164705535475786)) (lf 3162479))) (node (node (node (lf 11074183301) (lf 12214255623) (lf 11074183301) (lf 11074183301)) (node (lf 129204227498147) (lf 125356540198966) (lf 129204227498147) (lf 129204227498147)) (node (lf 1794259) (lf 999887087334047752) (lf 1794259) (lf 1794259)) (node (lf 974903) (lf 101166881636400) (lf 974903) (lf 974903))) (node (node (lf 1695919) (lf 981868287690702872) (lf 1695919) (lf 1695919)) (node (lf 12282388627) (lf 119860995244116) (lf 12282388627) (lf 12282388627)) (node (lf 990912328639266970) (lf 828755799320117260) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3211543) (lf 1071971067906293840) (lf 3211543) (lf 3211543))) (node (node (lf 12282159251) (lf 13422362664) (lf 12282159251) (lf 12282159251)) (node (lf 5033730115) (lf 134699302060040) (lf 5033730115) (lf 5033730115)) (node (lf 107598678076773038304280644) (lf 738672808166719510) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3342663)) (node (node (lf 2886000675) (lf 8412697176895033917484) (lf 2886000675) (lf 2886000675)) (node (lf 57729796874249) (lf 1103503965503078436) (lf 57729796874249) (lf 57729796874249)) (node (lf 7315742765) (lf 107762877792324) (lf 7315742765) (lf 7315742765)) (lf 3187075))) (node (node (node (lf 79791760605864921497911300) (lf 1053952273028038728) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 97318390292621) (lf 13422362688) (lf 97318390292621) (lf 97318390292621)) (node (lf 121510330671253) (lf 891813890416492552) (lf 121510330671253) (lf 121510330671253)) (node (lf 958557) (lf 999907981276201030) (lf 958557) (lf 958557))) (node (node (lf 11879587985) (lf 119856968712216) (lf 11879587985) (lf 11879587985)) (node (lf 105015777091735) (lf 136354743648356) (lf 105015777091735) (lf 105015777091735)) (node (lf 6510338079) (lf 720658413683654676) (lf 6510338079) (lf 6510338079)) (lf 3178789)) (node (node (lf 101715631349909) (lf 1053958868151468072) (lf 101715631349909) (lf 101715631349909)) (node (lf 11953940559313576148996) (lf 1103464382010146836) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 108203214782563847118798918) (lf 101165808435226) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3342681)) (node (node (lf 55528894308389) (lf 136347495432244) (lf 55528894308389) (lf 55528894308389)) (node (lf 99740291233317385788735498) (lf 134701986414640) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16040943791) (lf 747687705076613156) (lf 16040943791) (lf 16040943791)) (lf 109960223064075))))) (node (node (node (node (node (lf 155653) (lf 10201653272) (lf 155653) (lf 155653)) (node (lf 125905692565637) (lf 1035937872303685684) (lf 125905692565637) (lf 125905692565637)) (node (lf 1053962173398212746) (lf 134704134553680) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 1076488969238724782) (lf 828759099465662500) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 110511187435657) (lf 15301640203) (lf 110511187435657) (lf 110511187435657)) (node (lf 103915728511117) (lf 14227767360) (lf 103915728511117) (lf 103915728511117)) (node (lf 1098999269653250196) (lf 855758701897170952) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 2105565) (lf 114361558040656) (lf 2105565) (lf 2105565))) (node (node (lf 1543675923) (lf 8043735262827291246616) (lf 1543675923) (lf 1543675923)) (node (lf 100617327796375) (lf 8412697198885266473044) (lf 100617327796375) (lf 100617327796375)) (node (lf 15101321375) (lf 101165808386068) (lf 15101321375) (lf 15101321375)) (lf 3227943)) (node (node (lf 828746454143238280) (lf 1053965465221333032) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 125908377182403) (lf 1103475377126588436) (lf 125908377182403) (lf 125908377182403)) (node (lf 127008828350631) (lf 765696604954247194) (lf 127008828350631) (lf 127008828350631)) (lf 3162463))) (node (node (node (lf 1335431) (lf 123154362794024) (lf 1335431) (lf 1335431)) (node (lf 127005875364007) (lf 1053962166686400564) (lf 127005875364007) (lf 127005875364007)) (node (lf 14966989007) (lf 5460866824533992112136) (lf 14966989007) (lf 14966989007)) (node (lf 811059) (lf 855785095410728998) (lf 811059) (lf 811059))) (node (node (lf 1140957189) (lf 1035951068658057312) (lf 1140957189) (lf 1140957189)) (node (lf 7449468967) (lf 1035951066443415616) (lf 7449468967) (lf 7449468967)) (node (lf 53332287332377) (lf 5682263784414951669772) (lf 53332287332377) (lf 53332287332377)) (node (lf 2105569) (lf 891820485338775620) (lf 2105569) (lf 2105569))) (node (node (lf 5704458261) (lf 900814488306286632) (lf 5704458261) (lf 5704458261)) (node (lf 12819341467) (lf 9150612001129799385178) (lf 12819341467) (lf 12819341467)) (node (lf 123709890896033) (lf 828759098391920660) (lf 123709890896033) (lf 123709890896033)) (lf 3375413)) (node (node (lf 2080595991) (lf 9150404810258172526636) (lf 2080595991) (lf 2080595991)) (node (lf 12027736546106338197510) (lf 134700241584150) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 57731273269289) (lf 91270203244582) (lf 57731273269289) (lf 57731273269289)) (lf 3539303))) (node (node (node (lf 4630618117) (lf 109960223064116) (lf 4630618117) (lf 4630618117)) (node (lf 10920688686960707141640) (lf 109963377180726) (lf 10920688686960707141640) (lf 10920688686960707141640)) (node (lf 123709085524113) (lf 7674521149379438624776) (lf 123709085524113) (lf 123709085524113)) (node (lf 958565) (lf 891813892698193962) (lf 958565) (lf 958565))) (node (node (lf 1302673) (lf 1116976278524985368) (lf 1302673) (lf 1302673)) (node (lf 11215908654132681310224) (lf 9150539933640156676168) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 12765561280206010400794) (lf 675616915825278988) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 3178765) (lf 108858631192646) (lf 3178765) (lf 3178765))) (node (node (lf 10256524826167014998022) (lf 900819985864507432) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 4228309039) (lf 1103473177297993736) (lf 4228309039) (lf 4228309039)) (node (lf 15772475619) (lf 8781587009179482718228) (lf 15772475619) (lf 15772475619)) (lf 3547567)) (node (node (lf 123705863954585) (lf 123156845821996) (lf 123705863954585) (lf 123705863954585)) (node (lf 57730333745223) (lf 16442982504) (lf 57730333745223) (lf 57730333745223)) (node (lf 131407411962059) (lf 12349341800) (lf 131407411962059) (lf 131407411962059)) (lf 3359091))) (node (node (node (lf 188423) (lf 109960223064128) (lf 188423) (lf 188423)) (node (lf 1417261) (lf 8412670160794827784246) (lf 1417261) (lf 1417261)) (node (lf 1744981) (lf 738665112659066888) (lf 1744981) (lf 1744981)) (node (lf 16577781943) (lf 909823888732012592) (lf 16577781943) (lf 16577781943))) (node (node (lf 5435957261) (lf 100065759117336) (lf 5435957261) (lf 5435957261)) (node (lf 1387172460461588500) (lf 136353669906516) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 761947) (lf 792710507210866700) (lf 761947) (lf 761947)) (lf 3424537)) (node (node (lf 48929945346069) (lf 1053952271081603112) (lf 48929945346069) (lf 48929945346069)) (node (lf 14161584323) (lf 1103475376589717516) (lf 14161584323) (lf 14161584323)) (node (lf 130307497435301) (lf 792716003695263766) (lf 130307497435301) (lf 130307497435301)) (lf 3211601)) (node (node (lf 12013838499) (lf 900819985864507444) (lf 12013838499) (lf 12013838499)) (node (lf 114912455598217) (lf 1103489671985922086) (lf 114912455598217) (lf 114912455598217)) (node (lf 1941733) (lf 111061412544586) (lf 1941733) (lf 1941733)) (lf 3441021)))) (node (node (node (node (lf 286731) (lf 981868290710913048) (lf 286731) (lf 286731)) (node (lf 125355399856260) (lf 14630469684) (lf 125355399856260) (lf 125355399856260)) (node (lf 5436465227) (lf 134702925807678) (lf 5436465227) (lf 5436465227)) (node (lf 16040730801) (lf 101166076461092) (lf 16040730801) (lf 16040730801))) (node (node (lf 900803497552822404) (lf 15704342539) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 8707709976289488486540) (lf 15704342592) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 16577716423) (lf 882780300735184904) (lf 16577716423) (lf 16577716423)) (node (lf 2007229) (lf 130854232637528) (lf 2007229) (lf 2007229))) (node (node (lf 10403094675) (lf 8634031073187070640152) (lf 10403094675) (lf 10403094675)) (node (lf 9076653869361651925142) (lf 8486511196778003169364) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1843297) (lf 936836693356052500) (lf 1843297) (lf 1843297)) (lf 3408169)) (node (node (lf 10404368998033136959498) (lf 1117018059967332392) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 125908377182341) (lf 1103489670777962516) (lf 125908377182341) (lf 125908377182341)) (node (lf 135805189808295) (lf 936833391868379162) (lf 135805189808295) (lf 135805189808295)) (lf 3342687))) (node (node (node (lf 1597579) (lf 94561490010123) (lf 1597579) (lf 1597579)) (node (lf 1035927981531652230) (lf 1053965465221333044) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 16040714443) (lf 630578721601978376) (lf 16040714443) (lf 16040714443)) (node (lf 2007267) (lf 936849888703545382) (lf 2007267) (lf 2007267))) (node (node (lf 79174300680324) (lf 1053967664244621323) (lf 79174300680324) (lf 79174300680324)) (node (lf 12819243183) (lf 1117021358502264896) (lf 12819243183) (lf 12819243183)) (node (lf 66526963769417) (lf 6272559594774731063308) (lf 66526963769417) (lf 66526963769417)) (node (lf 3252619) (lf 8781587035567761784900) (lf 3252619) (lf 3252619))) (node (node (lf 83418980840614172431630340) (lf 1026915279751708712) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 12819194011) (lf 8634103170363527299168) (lf 12819194011) (lf 12819194011)) (node (lf 1153045214564941984) (lf 101165002719252) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3506485)) (node (node (lf 6375596055) (lf 1026915279751872556) (lf 6375596055) (lf 6375596055)) (node (lf 15503794375) (lf 134700509888538) (lf 15503794375) (lf 15503794375)) (node (lf 66527500509225) (lf 93469226500138) (lf 66527500509225) (lf 66527500509225)) (lf 3342697))) (node (node (node (lf 9463472261) (lf 116557561364532) (lf 9463472261) (lf 9463472261)) (node (lf 10994466657705893576714) (lf 8412616117599299239990) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 1728595) (lf 738678308946083848) (lf 1728595) (lf 1728595)) (node (lf 2007269) (lf 882798992432857130) (lf 2007269) (lf 2007269))) (node (node (lf 1433739) (lf 7822194189957278826520) (lf 1433739) (lf 1433739)) (node (lf 1466419) (lf 8634085142770878251080) (lf 1466419) (lf 1466419)) (node (lf 122610245066955) (lf 936836692819181580) (lf 122610245066955) (lf 122610245066955)) (node (lf 3162383) (lf 8191291228506517274698) (lf 3162383) (lf 3162383))) (node (node (lf 87421443301523) (lf 1026920777309929512) (lf 87421443301523) (lf 87421443301523)) (node (lf 105015575691422) (lf 1103486371437723656) (lf 105015575691422) (lf 105015575691422)) (node (lf 15772442787) (lf 1071938082557460500) (lf 15772442787) (lf 15772442787)) (lf 3260741)) (node (node (lf 123156108132504) (lf 136350985551916) (lf 123156108132504) (lf 123156108132504)) (node (lf 57729796874309) (lf 1103478676735262756) (lf 57729796874309) (lf 57729796874309)) (node (lf 1071986469458690250) (lf 104464342777918) (lf 1071986469458690250) (lf 1071986469458690250)) (lf 3375481))) (node (node (node (lf 1237127) (lf 123154362794048) (lf 1237127) (lf 1237127)) (node (lf 26941055082509) (lf 9150566945342316298294) (lf 26941055082509) (lf 26941055082509)) (node (lf 48933972254741) (lf 747672311913824264) (lf 48933972254741) (lf 48933972254741)) (node (lf 1693419988264583272) (lf 104465953521726) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 9731940489) (lf 109961363914776) (lf 9731940489) (lf 9731940489)) (node (lf 11437512784544503578662) (lf 136354072559706) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 15101305051) (lf 101164465848332) (lf 15101305051) (lf 15101305051)) (lf 3293467)) (node (node (lf 88520954929301) (lf 15301640232) (lf 88520954929301) (lf 88520954929301)) (node (lf 15235342531) (lf 1103490769752735756) (lf 15235342531) (lf 15235342531)) (node (lf 9003074083391570215076) (lf 891795195497594902) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3375445)) (node (node (lf 15235080355) (lf 1116992771199516724) (lf 15235080355) (lf 15235080355)) (node (lf 110514207752328) (lf 1103512761730449446) (lf 110514207752328) (lf 110514207752328)) (node (lf 7449960551) (lf 1071971071261786192) (lf 7449960551) (lf 7449960551)) (lf 3359103)))) (node (node (node (node (lf 548899) (lf 1116976279532273688) (lf 548899) (lf 548899)) (node (lf 56628540153895) (lf 15704342580) (lf 56628540153895) (lf 56628540153895)) (node (lf 5302214727) (lf 134703328591940) (lf 5302214727) (lf 5302214727)) (node (lf 140753462198448) (lf 891802893152731172) (lf 140753462198448) (lf 140753462198448))) (node (node (lf 221195) (lf 16644137080) (lf 221195) (lf 221195)) (node (lf 3288719403) (lf 1026937269984591936) (lf 3288719403) (lf 3288719403)) (node (lf 135254830104774) (lf 909801898499457032) (lf 135254830104774) (lf 135254830104774)) (node (lf 1153055660864929980) (lf 882809986475393086) (lf 1153055660864929980) (lf 1153055660864929980))) (node (node (lf 12013723795) (lf 8486511163792654336024) (lf 12013723795) (lf 12013723795)) (node (lf 136901614297241) (lf 8634103163766457532500) (lf 136901614297241) (lf 136901614297241)) (node (lf 1585320401457348688) (lf 1071944682177413140) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3244331)) (node (node (lf 981871590588432522) (lf 900814488306352172) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 8412670170696942895236) (lf 1103503964429336596) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1108012517094375590) (lf 855774099891798052) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3490145))) (node (node (node (lf 7158066364012550996100) (lf 11543085067) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 57727112241189) (lf 1117019159478976564) (lf 57727112241189) (lf 57727112241189)) (node (lf 1712209) (lf 7305577260705321746440) (lf 1712209) (lf 1712209)) (node (lf 2023635) (lf 1071957877524906022) (lf 2023635) (lf 2023635))) (node (node (lf 385041) (lf 774702701744554008) (lf 385041) (lf 385041)) (node (lf 16040452267) (lf 125357748158536) (lf 16040452267) (lf 16040452267)) (node (lf 12691792317210304249880) (lf 7231790286609372577804) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 3449251) (lf 1071964470836527172) (lf 3449251) (lf 3449251))) (node (node (lf 954846693886673028) (lf 4295393320) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 104466222497946) (lf 9150639026026098540640) (lf 104466222497946) (lf 104466222497946)) (node (lf 1859683) (lf 882786897804951572) (lf 1859683) (lf 1859683)) (lf 3244351)) (node (node (lf 12819112095) (lf 7822320301741961707564) (lf 12819112095) (lf 12819112095)) (node (lf 1646665) (lf 134701986873392) (lf 1646665) (lf 1646665)) (node (lf 1925227) (lf 96767761514544) (lf 1925227) (lf 1925227)) (lf 3457387))) (node (node (node (lf 10000375941) (lf 136348502523956) (lf 10000375941) (lf 10000375941)) (node (lf 11745468587) (lf 116560447045686) (lf 11745468587) (lf 11745468587)) (node (lf 14698586323) (lf 891800696276959240) (lf 14698586323) (lf 14698586323)) (node (lf 8121147495) (lf 909820590197129258) (lf 8121147495) (lf 8121147495))) (node (node (lf 1695879) (lf 900803493190074392) (lf 1695879) (lf 1695879)) (node (lf 3691405331) (lf 9150611991234194735176) (lf 3691405331) (lf 3691405331)) (node (lf 999920078253867210) (lf 738667310608580620) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3293455) (lf 999913472794493008) (lf 3293455) (lf 3293455))) (node (node (lf 10671562903) (lf 125351036977192) (lf 10671562903) (lf 10671562903)) (node (lf 21475369008) (lf 1103496267042521096) (lf 21475369008) (lf 21475369008)) (node (lf 59930430971941) (lf 891800697216483350) (lf 59930430971941) (lf 59930430971941)) (lf 3227975)) (node (node (lf 1335331) (lf 8486457131592242069548) (lf 1335331) (lf 1335331)) (node (lf 57729259970569) (lf 1103492970386636836) (lf 57729259970569) (lf 57729259970569)) (node (lf 1071985919098699946) (lf 936856485370658884) (lf 1071985919098699946) (lf 1071985919098699946)) (lf 3473785))) (node (node (node (lf 40134926082057) (lf 1008916277022687304) (lf 40134926082057) (lf 40134926082057)) (node (lf 11068532859376786292772) (lf 8634103147273783115830) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 102762974726246480931749908) (lf 792708308187611144) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 1153058410315284664) (lf 107764488405060) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 10805715081) (lf 8633977029991542095896) (lf 10805715081) (lf 10805715081)) (node (lf 101717107957927) (lf 136354475212896) (lf 101717107957927) (lf 101717107957927)) (node (lf 1826911) (lf 909804097522712588) (lf 1826911) (lf 1826911)) (lf 3473693)) (node (node (lf 101715631349911) (lf 1008922871206674472) (lf 101715631349911) (lf 101715631349911)) (node (lf 1613893) (lf 1103503963892465676) (lf 1613893) (lf 1613893)) (node (lf 61029942616103) (lf 82470352125974) (lf 61029942616103) (lf 61029942616103)) (lf 3539285)) (node (node (lf 55528894275619) (lf 119852807749684) (lf 55528894275619) (lf 55528894275619)) (node (lf 58829979639883) (lf 1103486374122078256) (lf 58829979639883) (lf 58829979639883)) (node (lf 13503516619794991923246) (lf 130852622024808) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 3473791)))) (node (node (node (node (lf 1204357) (lf 109960223064104) (lf 1204357) (lf 1204357)) (node (lf 88859811120682653817520134) (lf 1026937269984591924) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 7449731143) (lf 134704133767248) (lf 7449731143) (lf 7449731143)) (node (lf 140753327751344) (lf 1071946878650482724) (lf 140753327751344) (lf 140753327751344))) (node (node (lf 1269899) (lf 1117009264881107028) (lf 1269899) (lf 1269899)) (node (lf 3154468903) (lf 1008926169741606976) (lf 3154468903) (lf 3154468903)) (node (lf 135254830006422) (lf 74773770731528) (lf 135254830006422) (lf 135254830006422)) (node (lf 210014640521278) (lf 936853183077679166) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 7748434236364146507923) (lf 9150611964845915668504) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 136351858475160) (lf 9150639019429028773972) (lf 136351858475160) (lf 136351858475160)) (node (lf 123710025212065) (lf 828753600833699860) (lf 123710025212065) (lf 123710025212065)) (lf 3178801)) (node (node (lf 156136825372684) (lf 1116987273641361452) (lf 156136825372684) (lf 156136825372684)) (node (lf 12027628456416746422278) (lf 1103478675795738646) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 57731273498697) (lf 90170691747876) (lf 57731273498697) (lf 57731273498697)) (lf 3457381))) (node (node (node (lf 2483101701) (lf 1035922481624170540) (lf 2483101701) (lf 2483101701)) (node (lf 26940786647049) (lf 981884780365217846) (lf 26940786647049) (lf 26940786647049)) (node (lf 123709085573321) (lf 666607518621007880) (lf 123709085573321) (lf 123709085573321)) (node (lf 1728691) (lf 1071947978162110502) (lf 1728691) (lf 1728691))) (node (node (lf 647215) (lf 954846689523728408) (lf 647215) (lf 647215)) (node (lf 1450033) (lf 8265096218100487585864) (lf 1450033) (lf 1450033)) (node (lf 52232909840411) (lf 666609716570521612) (lf 52232909840411) (lf 52232909840411)) (node (lf 3227913) (lf 909835983359918150) (lf 3227913) (lf 3227913))) (node (node (lf 116558434312324) (lf 123151745187880) (lf 116558434312324) (lf 116558434312324)) (node (lf 1564735) (lf 1103463281693196296) (lf 1564735) (lf 1564735)) (node (lf 15504023779) (lf 8781541973183208931348) (lf 15504023779) (lf 15504023779)) (lf 3408193)) (node (node (lf 14966579355) (lf 8633977040986658373676) (lf 14966579355) (lf 14966579355)) (node (lf 40136939708425) (lf 134703731703882) (lf 40136939708425) (lf 40136939708425)) (node (lf 13355938164705535475754) (lf 111063023747146) (lf 13355938164705535475754) (lf 13355938164705535475754)) (lf 3285391))) (node (node (node (lf 13221666949) (lf 12214255627) (lf 13221666949) (lf 13221666949)) (node (lf 15772000427) (lf 126456051843126) (lf 15772000427) (lf 15772000427)) (node (lf 1728707) (lf 87970057879560) (lf 1728707) (lf 1728707)) (node (lf 16712130791) (lf 101166881767472) (lf 16712130791) (lf 16712130791))) (node (node (lf 7600842271574581133446) (lf 1008889885857579032) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 1466531) (lf 123159530176596) (lf 1466531) (lf 1466531)) (node (lf 999919527894007962) (lf 765688908372852748) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3227927) (lf 122052770775128) (lf 3227927) (lf 3227927))) (node (node (lf 12282224791) (lf 954873077803057192) (lf 12282224791) (lf 12282224791)) (node (lf 5570601027) (lf 1103512759717183496) (lf 5570601027) (lf 5570601027)) (node (lf 107598678076773038304280612) (lf 738672809240461334) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3162443)) (node (node (lf 3422871587) (lf 8634058105779951190060) (lf 3422871587) (lf 3422871587)) (node (lf 57730333745161) (lf 134701181108260) (lf 57730333745161) (lf 57730333745161)) (node (lf 7315693613) (lf 936857584882286662) (lf 7315693613) (lf 7315693613)) (lf 3219847))) (node (node (node (lf 79791760605869319544422404) (lf 1117002667811340360) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 95119232770189) (lf 954873077803057216) (lf 95119232770189) (lf 95119232770189)) (node (lf 1098999269653364932) (lf 936849886690279432) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 893021) (lf 108864000032838) (lf 893021) (lf 893021))) (node (node (lf 14027071633) (lf 123155503644696) (lf 14027071633) (lf 14027071633)) (node (lf 101717107859607) (lf 128658296356966) (lf 101717107859607) (lf 101717107859607)) (node (lf 12913153249393756454942) (lf 828744804740546580) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3195173)) (node (node (lf 101715094446217) (lf 1117009263874179112) (lf 101715094446217) (lf 101715094446217)) (node (lf 97926681115941660810297348) (lf 1103466581033435156) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 108203214782563847118798886) (lf 891800697484918810) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3359067)) (node (node (lf 55528894341157) (lf 13422362676) (lf 55528894341157) (lf 55528894341157)) (node (lf 129207314800843) (lf 104465953628222) (lf 129207314800843) (lf 129207314800843)) (node (lf 16040911055) (lf 8781397866791225835556) (lf 16040911055) (lf 16040911055)) (lf 83571943735320))))) (node (node (node (node (node (lf 286725) (lf 10201686040) (lf 286725) (lf 286725)) (node (lf 94569074278532) (lf 1053952271081603124) (lf 94569074278532) (lf 94569074278532)) (node (lf 1053962173196812426) (lf 16443179096) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16040960177) (lf 792723700276658212) (lf 16040960177) (lf 16040960177))) (node (node (lf 684626317392527492) (lf 15301959780) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 6936768500368374268044) (lf 15033172032) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 14967005383) (lf 7305793433487435923464) (lf 14967005383) (lf 14967005383)) (node (lf 2105533) (lf 114361558171728) (lf 2105533) (lf 2105533))) (node (node (lf 1812111379) (lf 8265096191712208519192) (lf 1812111379) (lf 1812111379)) (node (lf 105015642742935) (lf 8634058127770183745620) (lf 105015642742935) (lf 105015642742935)) (node (lf 14967070927) (lf 855771900063236116) (lf 14967070927) (lf 14967070927)) (lf 3260711)) (node (node (lf 828750302635278472) (lf 1117015860944044072) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 125908377215173) (lf 1103478675661520916) (lf 125908377215173) (lf 125908377215173)) (node (lf 135805726941383) (lf 999900282681540634) (lf 135805726941383) (lf 135805726941383)) (lf 3244383))) (node (node (node (lf 1597575) (lf 123154631229480) (lf 1597575) (lf 1597575)) (node (lf 819750800901554310) (lf 1117012562409111604) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 16040730831) (lf 720652915320127496) (lf 16040730831) (lf 16040730831)) (node (lf 679987) (lf 882806693175001126) (lf 679987) (lf 679987))) (node (node (lf 9887652990688889487364) (lf 1053965465221333003) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 7449600047) (lf 1053965465221333056) (lf 7449600047) (lf 7449600047)) (node (lf 66526426865737) (lf 720657313635139596) (lf 66526426865737) (lf 66526426865737)) (node (lf 3187075) (lf 909834883848290372) (lf 3187075) (lf 3187075))) (node (node (lf 46732801155093) (lf 11543085096) (lf 46732801155093) (lf 46732801155093)) (node (lf 12684976283) (lf 9150621008329054142554) (lf 12684976283) (lf 12684976283)) (node (lf 141302345375905) (lf 792714904183635988) (lf 141302345375905) (lf 141302345375905)) (lf 3391797)) (node (node (lf 4228112411) (lf 900814488306450476) (lf 4228112411) (lf 4228112411)) (node (lf 13490512067) (lf 134702523695130) (lf 13490512067) (lf 13490512067)) (node (lf 66527500738633) (lf 91270203375654) (lf 66527500738633) (lf 66527500738633)) (lf 3178857))) (node (node (node (lf 2483200005) (lf 425991) (lf 2483200005) (lf 2483200005)) (node (lf 10920940892388331929608) (lf 7822320307239519846454) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 14027399313) (lf 675614716802023432) (lf 14027399313) (lf 14027399313)) (node (lf 958549) (lf 101166478983210) (lf 958549) (lf 958549))) (node (node (lf 1433745) (lf 774702702281457688) (lf 1433745) (lf 1433745)) (node (lf 11879702701) (lf 9150566955237920948296) (lf 11879702701) (lf 11879702701)) (node (lf 122610379350219) (lf 675616916899020812) (lf 122610379350219) (lf 122610379350219)) (node (lf 3195149) (lf 999907975907491910) (lf 3195149) (lf 3195149))) (node (node (lf 10256632912558071889926) (lf 12214255656) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 11732417495893667069982) (lf 1103475376321282056) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 15504007363) (lf 999880487445659668) (lf 15504007363) (lf 15504007363)) (lf 3178821)) (node (node (lf 123705863905425) (lf 125355869110316) (lf 123705863905425) (lf 123705863905425)) (node (lf 48933166964745) (lf 134706147623022) (lf 48933166964745) (lf 48933166964745)) (node (lf 131407411962027) (lf 130854233047150) (lf 131407411962027) (lf 131407411962027)) (lf 3391859))) (node (node (node (lf 319495) (lf 1105984) (lf 319495) (lf 319495)) (node (lf 26941055131685) (lf 8486457137089800208438) (lf 26941055131685) (lf 26941055131685)) (node (lf 48933972369429) (lf 8781388844198808289288) (lf 48933972369429) (lf 48933972369429)) (node (lf 2023607) (lf 891817192172601406) (lf 2023607) (lf 2023607))) (node (node (lf 3288473609) (lf 900803493190172696) (lf 3288473609) (lf 3288473609)) (node (lf 1499191) (lf 123159932829786) (lf 1499191) (lf 1499191)) (node (lf 6510321749) (lf 891813890684928012) (lf 6510321749) (lf 6510321749)) (lf 3195163)) (node (node (lf 48929945346057) (lf 1117002666804314152) (lf 48929945346057) (lf 48929945346057)) (node (lf 15235326147) (lf 134702523580428) (lf 15235326147) (lf 15235326147)) (node (lf 1099008066820260036) (lf 101165136805910) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3244369)) (node (node (lf 15235063971) (lf 12214255668) (lf 15235063971) (lf 15235063971)) (node (lf 114362699792580) (lf 1103490771497566246) (lf 114362699792580) (lf 114362699792580)) (node (lf 1941677) (lf 114359947427920) (lf 1941677) (lf 1941677)) (lf 3473789)))) (node (node (node (node (lf 548875) (lf 1008889888475185176) (lf 548875) (lf 548875)) (node (lf 1026915284114751620) (lf 15033172020) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 5436465223) (lf 1103490773510832196) (lf 5436465223) (lf 5436465223)) (node (lf 15906513073) (lf 855774095059959844) (lf 15906513073) (lf 15906513073))) (node (node (lf 900803498022609030) (lf 15704612970) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 8707709974640019669132) (lf 16643981376) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14966907031) (lf 7674737322161552801800) (lf 14966907031) (lf 14966907031)) (node (lf 1941725) (lf 122058139566174) (lf 1941725) (lf 1941725))) (node (node (lf 12013707411) (lf 9150539907251877609496) (lf 12013707411) (lf 12013707411)) (node (lf 9076626847213796245654) (lf 8634085149367948017748) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 53332690018385) (lf 87970863054868) (lf 53332690018385) (lf 53332690018385)) (lf 3522857)) (node (node (lf 10671579283) (lf 1117019159478976552) (lf 10671579283) (lf 10671579283)) (node (lf 1026937276696404162) (lf 1103490770289606676) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 1108016365720846534) (lf 747687708834709540) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3375457))) (node (node (node (lf 1335443) (lf 900814492534374444) (lf 1335443) (lf 1335443)) (node (lf 8486322024707295297670) (lf 1117015860944044084) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14966972615) (lf 720657313366704136) (lf 14966972615) (lf 14966972615)) (node (lf 2007251) (lf 101166210547750) (lf 2007251) (lf 2007251))) (node (node (lf 94567664820362) (lf 1117018061242564708) (lf 94567664820362) (lf 94567664820362)) (node (lf 16040468655) (lf 116561655005256) (lf 16040468655) (lf 16040468655)) (node (lf 53332287234073) (lf 6493920523659648335884) (lf 53332287234073) (lf 53332287234073)) (node (lf 3260675) (lf 999906875724726340) (lf 3260675) (lf 3260675))) (node (node (lf 117108257235091) (lf 1035922479140667432) (lf 117108257235091) (lf 117108257235091)) (node (lf 12013887643) (lf 9150612004428334268512) (lf 12013887643) (lf 12013887643)) (node (lf 9445746397716005126304) (lf 7231979442191768993812) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 3522869)) (node (node (lf 6375858207) (lf 1035922479140831276) (lf 6375858207) (lf 6375858207)) (node (lf 15503777987) (lf 134701181567012) (lf 15503777987) (lf 15503777987)) (node (lf 13282128667113555558440) (lf 101166882226224) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3359083))) (node (node (node (lf 10000343173) (lf 123154362794036) (lf 10000343173) (lf 10000343173)) (node (lf 90068884478223274941366282) (lf 8486403093894271664182) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 6107603027) (lf 747685508200841224) (lf 6107603027) (lf 6107603027)) (node (lf 2007253) (lf 891806190613872682) (lf 2007253) (lf 2007253))) (node (node (lf 1695883) (lf 8264916047727113371672) (lf 1695883) (lf 1695883)) (node (lf 3691421747) (lf 9150593976835685220424) (lf 3691421747) (lf 3691421747)) (node (lf 122610245066907) (lf 87970326183948) (lf 122610245066907) (lf 122610245066907)) (node (lf 3211535) (lf 936859780147445834) (lf 3211535) (lf 3211535))) (node (node (lf 100615582834835) (lf 1116992771199516712) (lf 100615582834835) (lf 100615582834835)) (node (lf 175926223028272) (lf 1103489669972656136) (lf 175926223028272) (lf 175926223028272)) (node (lf 8634112179769926238370) (lf 828747003898052630) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3342661)) (node (node (lf 123156108132496) (lf 8043735273822407524396) (lf 123156108132496) (lf 123156108132496)) (node (lf 44535120437257) (lf 134702523777060) (lf 44535120437257) (lf 44535120437257)) (node (lf 1071986469458690218) (lf 999903581619077182) (lf 1071986469458690218) (lf 1071986469458690218)) (lf 3408249))) (node (node (node (lf 1368199) (lf 125353386082368) (lf 1368199) (lf 1368199)) (node (lf 59926672416805) (lf 8412724203990356328502) (lf 59926672416805) (lf 59926672416805)) (node (lf 51132995510293) (lf 8781397851398063046664) (lf 51132995510293) (lf 51132995510293)) (node (lf 1693419988264583256) (lf 891820490707484740) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 10805715085) (lf 7822320290746845429784) (lf 10805715085) (lf 10805715085)) (node (lf 11437512784544503578646) (lf 125359358771296) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 14832853205) (lf 891789697939456012) (lf 14832853205) (lf 14832853205)) (lf 3375389)) (node (node (lf 84122774184073) (lf 15435874344) (lf 84122774184073) (lf 84122774184073)) (node (lf 14161633475) (lf 1103492968776024076) (lf 14161633475) (lf 14161633475)) (node (lf 1099008066820014244) (lf 891795196571336726) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 3391829)) (node (node (lf 12013887651) (lf 109955995140148) (lf 12013887651) (lf 12013887651)) (node (lf 114362699792520) (lf 134701583630378) (lf 114362699792520) (lf 114362699792520)) (node (lf 7449960527) (lf 10738270296) (lf 7449960527) (lf 7449960527)) (lf 3383707)))) (node (node (node (node (lf 77978150488493595035746308) (lf 94567328481320) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 56628540203047) (lf 16643981364) (lf 56628540203047) (lf 56628540203047)) (node (lf 6375989323) (lf 134703462678598) (lf 6375989323) (lf 6375989323)) (node (lf 130857723101360) (lf 909817290588504100) (lf 130857723101360) (lf 130857723101360))) (node (node (lf 352267) (lf 1008922873824018516) (lf 352267) (lf 352267)) (node (lf 3288719399) (lf 1035944469373550656) (lf 3288719399) (lf 3288719399)) (node (lf 122059885166742) (lf 936823495189987336) (lf 122059885166742) (lf 122059885166742)) (node (lf 7449862207) (lf 891817186803892286) (lf 7449862207) (lf 7449862207))) (node (node (lf 14161207443) (lf 9150593950447406153752) (lf 14161207443) (lf 14161207443)) (node (lf 12416630936) (lf 9150611997831264501844) (lf 12416630936) (lf 12416630936)) (node (lf 1585320401457315920) (lf 828752501322055700) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3309867)) (node (node (lf 1812111373) (lf 11543150636) (lf 1812111373) (lf 1812111373)) (node (lf 1026937276495052932) (lf 134700107366420) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1108016365720617126) (lf 891802896910827556) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3514795))) (node (node (node (lf 1089541) (lf 11543863340) (lf 1089541) (lf 1089541)) (node (lf 26940786663433) (lf 1117021358502264884) (lf 26940786663433) (lf 26940786663433)) (node (lf 12396644407632502259728) (lf 7674512142180183867400) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 2023603) (lf 891803991590617126) (lf 2023603) (lf 2023603))) (node (node (lf 647185) (lf 83566373699608) (lf 647185) (lf 647185)) (node (lf 12819226791) (lf 126457259802696) (lf 12819226791) (lf 12819226791)) (node (lf 12691900403601361141784) (lf 7305577262904345001996) (lf 12691900403601361141784) (lf 12691900403601361141784)) (node (lf 3383707) (lf 7674755370644922777670) (lf 3383707) (lf 3383707))) (node (node (lf 116558434312338) (lf 109955995041832) (lf 116558434312338) (lf 116558434312338)) (node (lf 103366039781530) (lf 9150621013826612281444) (lf 103366039781530) (lf 103366039781530)) (node (lf 6913040483) (lf 8781532965983954173972) (lf 6913040483) (lf 6913040483)) (lf 3309887)) (node (node (lf 14966595743) (lf 8265042159511796252716) (lf 14966595743) (lf 14966595743)) (node (lf 44535120453701) (lf 16443179168) (lf 44535120453701) (lf 44535120453701)) (node (lf 61030211084363) (lf 104465953980478) (lf 61030211084363) (lf 61030211084363)) (lf 3506539))) (node (node (node (lf 11074117765) (lf 136348770959412) (lf 11074117765) (lf 11074117765)) (node (lf 129204361732267) (lf 119858981978166) (lf 129204361732267) (lf 129204361732267)) (node (lf 14295916739) (lf 936836692550746120) (lf 14295916739) (lf 14295916739)) (node (lf 8121147447) (lf 855785096081817648) (lf 8121147447) (lf 8121147447))) (node (node (lf 1433759) (lf 10200973336) (lf 1433759) (lf 1433759)) (node (lf 1499315) (lf 9150620998433449492552) (lf 1499315) (lf 1499315)) (node (lf 999920078253867162) (lf 738667311682322444) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3195157) (lf 114356189331536) (lf 3195157) (lf 3195157))) (node (node (lf 12282175639) (lf 126450682822696) (lf 12282175639) (lf 12282175639)) (node (lf 1597507) (lf 134699301928968) (lf 1597507) (lf 1597507)) (node (lf 57731139018789) (lf 87970997272598) (lf 57731139018789) (lf 57731139018789)) (lf 3260743)) (node (node (lf 2617548835) (lf 8634031084182186917932) (lf 2617548835) (lf 2617548835)) (node (lf 57730333810761) (lf 1103496268921569316) (lf 57730333810761) (lf 57730333810761)) (node (lf 1941613) (lf 107762877661252) (lf 1941613) (lf 1941613)) (lf 3506553))) (node (node (node (lf 79790579942186610048679940) (lf 1026930675263766600) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 11068532857727317475340) (lf 9150611981338590085174) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 102762974726248130400518164) (lf 855785093397463048) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 136905708437688) (lf 936857586492899398) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 11879456905) (lf 9150485864056349065240) (lf 11879456905) (lf 11879456905)) (node (lf 101717107957911) (lf 126459138850916) (lf 101717107957911) (lf 101717107957911)) (node (lf 6510338139) (lf 936825695286984716) (lf 6510338139) (lf 6510338139)) (lf 3490077)) (node (node (lf 101715094462601) (lf 1026937269984591912) (lf 101715094462601) (lf 101715094462601)) (node (lf 55531042054213) (lf 134699570495500) (lf 55531042054213) (lf 55531042054213)) (node (lf 57731273252903) (lf 1071939182068957206) (lf 57731273252903) (lf 57731273252903)) (lf 3178841)) (node (node (lf 29140078370853) (lf 125351036977204) (lf 29140078370853) (lf 29140078370853)) (node (lf 12175256455500754599946) (lf 1103489672657010736) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16040943847) (lf 6494001601647080685604) (lf 16040943847) (lf 16040943847)) (lf 3539327)))) (node (node (node (node (lf 1335429) (lf 1138728) (lf 1335429) (lf 1335429)) (node (lf 88859811120685952419553286) (lf 1035944469373550644) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 7449862223) (lf 134704133898320) (lf 7449862223) (lf 7449862223)) (node (lf 974947) (lf 828755801064947750) (lf 974947) (lf 974947))) (node (node (lf 1400971) (lf 1117009265149542484) (lf 1400971) (lf 1400971)) (node (lf 4228243499) (lf 1026940568519524416) (lf 4228243499) (lf 4228243499)) (node (lf 1108007568218308758) (lf 1071931485487562760) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 210014103650366) (lf 7674737355146901635140) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 1220629) (lf 9150620972045170425880) (lf 1220629) (lf 1220629)) (node (lf 136351858475160) (lf 8634085152666482901082) (lf 136351858475160) (lf 136351858475160)) (node (lf 141302345490641) (lf 8781397857995132813332) (lf 141302345490641) (lf 141302345490641)) (lf 3211569)) (node (node (lf 1279072873453092876) (lf 100067101294636) (lf 1279072873453092876) (lf 1279072873453092876)) (node (lf 98531217785703672605851654) (lf 134702523662358) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 57731273498665) (lf 1071946882005975076) (lf 57731273498665) (lf 57731273498665)) (lf 3539301))) (node (node (node (lf 4630585349) (lf 1053936877918584839) (lf 4630585349) (lf 4630585349)) (node (lf 57727649128485) (lf 1026920777310011446) (lf 57727649128485) (lf 57727649128485)) (node (lf 14027448521) (lf 720658412878348296) (lf 14027448521) (lf 14027448521)) (node (lf 1108019663920054450) (lf 828759099868315690) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 81605370723245044590002182) (lf 1008889885857480728) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 35737416605737) (lf 8412670170690432434248) (lf 35737416605737) (lf 35737416605737)) (node (lf 12765570287955625001034) (lf 8191020978444014092300) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 3260681) (lf 936857580050448454) (lf 3260681) (lf 3260681))) (node (node (lf 1237015) (lf 125351036878888) (lf 1237015) (lf 1237015)) (node (lf 4362592311) (lf 1103464381204840456) (lf 4362592311) (lf 4362592311)) (node (lf 15772459235) (lf 909808495569223700) (lf 15772459235) (lf 15772459235)) (lf 3440961)) (node (node (lf 12819095703) (lf 9150485875051465343020) (lf 12819095703) (lf 12819095703)) (node (lf 48933703852103) (lf 134704134357072) (lf 48933703852103) (lf 48933703852103)) (node (lf 13355929156955920744490) (lf 114361558630480) (lf 13355929156955920744490) (lf 13355929156955920744490)) (lf 3309935))) (node (node (node (lf 13221798021) (lf 12214951990) (lf 13221798021) (lf 13221798021)) (node (lf 15772016811) (lf 128655075131446) (lf 15772016811) (lf 15772016811)) (node (lf 1728659) (lf 6125057697579801018376) (lf 1728659) (lf 1728659)) (node (lf 2040055) (lf 891809489148756016) (lf 2040055) (lf 2040055))) (node (node (lf 1187857) (lf 1026904284635496472) (lf 1187857) (lf 1187857)) (node (lf 1466515) (lf 125358553464916) (lf 1466515) (lf 1466515)) (node (lf 1810525) (lf 765688909446594572) (lf 1810525) (lf 1810525)) (lf 3277079)) (node (node (lf 6715326495144419672198) (lf 1008916274136809512) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 5033746499) (lf 1103463281961631756) (lf 5033746499) (lf 5033746499)) (node (lf 107598678058756990325784612) (lf 828753600967917590) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (lf 3195211)) (node (node (lf 6644097059) (lf 8486511174787770613804) (lf 6644097059) (lf 6644097059)) (node (lf 114912455614661) (lf 1103512761596231716) (lf 114912455614661) (lf 114912455614661)) (node (lf 1941739) (lf 108862389289030) (lf 1941739) (lf 1941739)) (lf 3375485))) (node (node (node (lf 79791760605869320014209030) (lf 14228185172) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 103915728511141) (lf 1008916274136809536) (lf 103915728511141) (lf 103915728511141)) (node (lf 1098999269653364884) (lf 101164197281800) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 208914994790492) (lf 1071965575314260038) (lf 208914994790492) (lf 208914994790492))) (node (node (lf 14027202705) (lf 125354526933016) (lf 14027202705) (lf 14027202705)) (node (lf 135802102669479) (lf 136354877866086) (lf 135802102669479) (lf 135802102669479)) (node (lf 15101321435) (lf 675621314945531924) (lf 15101321435) (lf 15101321435)) (lf 3227941)) (node (node (lf 101715631349897) (lf 1117012562409111592) (lf 101715631349897) (lf 101715631349897)) (node (lf 11953940565910847266820) (lf 134700913033236) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 108203214755541699262988326) (lf 936836693758705690) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3391835)) (node (node (lf 55528894275589) (lf 954873077803057204) (lf 55528894275589) (lf 55528894275589)) (node (lf 129207314768067) (lf 134702926594110) (lf 129207314768067) (lf 129207314768067)) (node (lf 16040911023) (lf 828755800930730020) (lf 16040911023) (lf 16040911023)) (lf 83572212269080))))) (node (node (node (node (node (lf 548869) (lf 954846692946640920) (lf 548869) (lf 548869)) (node (lf 125355869642914) (lf 1117002666804314164) (lf 125355869642914) (lf 125355869642914)) (node (lf 8634058124478159274122) (lf 16443179112) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 17248936145) (lf 792723701350400036) (lf 17248936145) (lf 17248936145))) (node (node (lf 7379382255801213173892) (lf 15435874315) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 8707709976289488486564) (lf 15301640256) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 14967005335) (lf 7674728314962298044424) (lf 14967005335) (lf 14967005335)) (node (lf 2007277) (lf 122058139484248) (lf 2007277) (lf 2007277))) (node (node (lf 1812127763) (lf 8412670144302153367576) (lf 1812127763) (lf 1812127763)) (node (lf 7010591510958326464662) (lf 9150566961834990714964) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14967070879) (lf 891800697082265620) (lf 14967070879) (lf 14967070879)) (lf 3309863)) (node (node (lf 828750302635262088) (lf 1035953265466703912) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 117111478853765) (lf 134702523645972) (lf 117111478853765) (lf 117111478853765)) (node (lf 135805726941351) (lf 101165405372442) (lf 135805726941351) (lf 135805726941351)) (lf 3277151))) (node (node (node (lf 1204363) (lf 126452897726504) (lf 1204363) (lf 1204363)) (node (lf 1035923583015338118) (lf 1026943867054456884) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 13893198023) (lf 828739306377019400) (lf 13893198023) (lf 13893198023)) (node (lf 13651122103079349665842) (lf 891813892429758502) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 95117487743109) (lf 1117015861950873696) (lf 95117487743109) (lf 95117487743109)) (node (lf 11879702699) (lf 1117015860944044096) (lf 11879702699) (lf 11879702699)) (node (lf 48933972287513) (lf 6051198665889813790732) (lf 48933972287513) (lf 48933972287513)) (node (lf 3195139) (lf 936856480538820676) (lf 3195139) (lf 3195139))) (node (node (lf 3556941829) (lf 954857684640038952) (lf 3556941829) (lf 3556941829)) (node (lf 12819259563) (lf 9150639022727563657306) (lf 12819259563) (lf 12819259563)) (node (lf 1153045214564942032) (lf 792714905257377812) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3424565)) (node (node (lf 6375596059) (lf 11543248940) (lf 6375596059) (lf 6375596059)) (node (lf 13893181639) (lf 1103489671180615706) (lf 13893181639) (lf 13893181639)) (node (lf 66527500738601) (lf 101166479573034) (lf 66527500738601) (lf 66527500738601)) (lf 3228009))) (node (node (node (lf 4630683653) (lf 1105972) (lf 4630683653) (lf 4630683653)) (node (lf 1400875) (lf 8043681236124437119030) (lf 1400875) (lf 1400875)) (node (lf 15101206673) (lf 720660611901636616) (lf 15101206673) (lf 15101206673)) (node (lf 958517) (lf 999900283755282474) (lf 958517) (lf 958517))) (node (node (lf 1695889) (lf 7379472332187444281368) (lf 1695889) (lf 1695889)) (node (lf 11879686289) (lf 8412724213885960978504) (lf 11879686289) (lf 11879686289)) (node (lf 121510733439179) (lf 101165808320524) (lf 121510733439179) (lf 121510733439179)) (node (lf 3244301) (lf 1071965570348154950) (lf 3244301) (lf 3244301))) (node (node (lf 10256632915856673923078) (lf 954863182198259752) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 12819292335) (lf 1103478674856214536) (lf 12819292335) (lf 12819292335)) (node (lf 15504007331) (lf 81370840498196) (lf 15504007331) (lf 15504007331)) (lf 3195205)) (node (node (lf 88521290481808) (lf 126455380754476) (lf 88521290481808) (lf 88521290481808)) (node (lf 57729259986953) (lf 1103473179177041956) (lf 57729259986953) (lf 57729259986953)) (node (lf 131407411765419) (lf 891817190561988670) (lf 131407411765419) (lf 131407411765419)) (lf 3424627))) (node (node (node (lf 581639) (lf 524299) (lf 581639) (lf 581639)) (node (lf 26941055131661) (lf 9150539923744552026166) (lf 26941055131661) (lf 26941055131661)) (node (lf 51133264076869) (lf 6494001586253917896712) (lf 51133264076869) (lf 51133264076869)) (node (lf 2039929) (lf 104465953390654) (lf 2039929) (lf 2039929))) (node (node (lf 5435957257) (lf 954846689523925016) (lf 5435957257) (lf 5435957257)) (node (lf 34638307581975) (lf 125358956118106) (lf 34638307581975) (lf 34638307581975)) (node (lf 794717) (lf 936849886958714892) (lf 794717) (lf 794717)) (lf 3244315)) (node (node (lf 48929945329673) (lf 14227767336) (lf 48929945329673) (lf 48929945329673)) (node (lf 13624729795) (lf 1103486371706159116) (lf 13624729795) (lf 13624729795)) (node (lf 1099008066820260004) (lf 999900282413105174) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3342673)) (node (node (lf 11476983971) (lf 1026920777309929524) (lf 11476983971) (lf 11476983971)) (node (lf 936859236700815496) (lf 134701315194918) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 15906676909) (lf 999913477223727184) (lf 15906676909) (lf 15906676909)) (lf 3506557)))) (node (node (node (node (lf 286739) (lf 1008889888743620632) (lf 286739) (lf 286739)) (node (lf 125355869642884) (lf 15301640244) (lf 125355869642884) (lf 125355869642884)) (node (lf 6376005711) (lf 1103496271069052996) (lf 6376005711) (lf 6376005711)) (node (lf 17248690353) (lf 882795693897973796) (lf 17248690353) (lf 17248690353))) (node (node (lf 1138699) (lf 16644104312) (lf 1138699) (lf 1138699)) (node (lf 8707709976289488437388) (lf 981901273039798336) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 16577716375) (lf 891787498916200456) (lf 16577716375) (lf 16577716375)) (node (lf 1941693) (lf 130854232637544) (lf 1941693) (lf 1941693))) (node (node (lf 14161191059) (lf 9150566928849641881624) (lf 14161191059) (lf 14161191059)) (node (lf 9076653869361651826838) (lf 9150593983432754987092) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 12986944728738600517712) (lf 999887088139354132) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3162411)) (node (node (lf 14698143899) (lf 819749693805723692) (lf 14698143899) (lf 14698143899)) (node (lf 954873085387358340) (lf 1103496267847827476) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 1108016365720846502) (lf 792723705108496420) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3408225))) (node (node (node (lf 1597587) (lf 900814492802809900) (lf 1597587) (lf 1597587)) (node (lf 26940786663461) (lf 1035953265466703924) (lf 26940786663461) (lf 26940786663461)) (node (lf 16040714439) (lf 6124985639985762959368) (lf 16040714439) (lf 16040714439)) (node (lf 2007219) (lf 999900283486847014) (lf 2007219) (lf 2007219))) (node (node (lf 94567463469188) (lf 1053968765702455398) (lf 94567463469188) (lf 94567463469188)) (node (lf 11745452199) (lf 119860189937736) (lf 11745452199) (lf 11745452199)) (node (lf 66526963769369) (lf 828743704692031500) (lf 66526963769369) (lf 66526963769369)) (node (lf 3318163) (lf 107759119564868) (lf 3318163) (lf 3318163))) (node (node (lf 117108257235077) (lf 1116987273641295912) (lf 117108257235077) (lf 117108257235077)) (node (lf 104466222563498) (lf 8634112177562782056544) (lf 104466222563498) (lf 104466222563498)) (node (lf 1153045214564843680) (lf 855765300040679444) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 3359031)) (node (node (lf 10805829787) (lf 1116987273641459756) (lf 10805829787) (lf 10805829787)) (node (lf 15503843527) (lf 134701315784742) (lf 15503843527) (lf 15503843527)) (node (lf 13282196222757367775272) (lf 891809493980594224) (lf 13282196222757367775272) (lf 13282196222757367775272)) (lf 3391851))) (node (node (node (lf 11074084997) (lf 123151745187851) (lf 11074084997) (lf 11074084997)) (node (lf 10994736874783114616842) (lf 8633977046484216512566) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 12470404363979179180050) (lf 101165808287752) (lf 12470404363979179180050) (lf 12470404363979179180050)) (node (lf 2023543) (lf 891806191687614506) (lf 2023543) (lf 2023543))) (node (node (lf 1302663) (lf 8412490000317058220056) (lf 1302663) (lf 1302663)) (node (lf 3557187619) (lf 8486529204579442917448) (lf 3557187619) (lf 3557187619)) (node (lf 122610245001371) (lf 87970326315020) (lf 122610245001371) (lf 122610245001371)) (node (lf 3244303) (lf 111057654448202) (lf 3244303) (lf 3244303))) (node (node (lf 10268893331) (lf 109955995140136) (lf 10268893331) (lf 10268893331)) (node (lf 21475369022) (lf 1103490769484300296) (lf 21475369022) (lf 21475369022)) (node (lf 1876069) (lf 693636812966674454) (lf 1876069) (lf 1876069)) (lf 3162439)) (node (node (lf 1008894837821472912) (lf 8265096202707324796972) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 57730333745221) (lf 1103489671851704356) (lf 57730333745221) (lf 57730333745221)) (node (lf 1071986469458493610) (lf 104464342908990) (lf 1071986469458493610) (lf 1071986469458493610)) (lf 3424633))) (node (node (node (lf 1630343) (lf 136348502523968) (lf 1630343) (lf 1630343)) (node (lf 59926672416781) (lf 8486511180285328752694) (lf 59926672416781) (lf 59926672416781)) (node (lf 102762974726248130400632900) (lf 828755799051681800) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1693419988130267224) (lf 936856486981271620) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 11879456909) (lf 8265042148516679974936) (lf 11879456909) (lf 11879456909)) (node (lf 11437512780695877238806) (lf 126458870415456) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 15101305045) (lf 891789699013197836) (lf 15101305045) (lf 15101305045)) (lf 3391773)) (node (node (lf 101715094462613) (lf 15704342568) (lf 101715094462613) (lf 101715094462613)) (node (lf 15235375299) (lf 1103496267310956556) (lf 15235375299) (lf 15235375299)) (node (lf 1892455) (lf 909809594007109654) (lf 1892455) (lf 1892455)) (lf 3424597)) (node (node (lf 15235113123) (lf 524340) (lf 15235113123) (lf 15235113123)) (node (lf 114362699776136) (lf 134701583761450) (lf 114362699776136) (lf 114362699776136)) (node (lf 7449927759) (lf 130852622024792) (lf 7449927759) (lf 7449927759)) (lf 3408255)))) (node (node (node (node (lf 1106053) (lf 9060122664) (lf 1106053) (lf 1106053)) (node (lf 88858040197222780681601030) (lf 981901273039798324) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 7449731147) (lf 134703462809670) (lf 7449731147) (lf 7449731147)) (node (lf 1153052362329948336) (lf 999889283538681892) (lf 1153052362329948336) (lf 1153052362329948336))) (node (node (lf 614411) (lf 1026937272333533268) (lf 614411) (lf 614411)) (node (lf 4228259887) (lf 1053958868151468096) (lf 4228259887) (lf 4228259887)) (node (lf 135254830104726) (lf 936823496263729160) (lf 135254830104726) (lf 135254830104726)) (node (lf 210014640652382) (lf 909831585313407038) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 12013756563) (lf 8486529178191163850776) (lf 12013756563) (lf 12013756563)) (node (lf 16644513974) (lf 8634112170965712289876) (lf 16644513974) (lf 16644513974)) (node (lf 1585320401323098192) (lf 738671708655091732) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 3391789)) (node (node (lf 156132396138508) (lf 954857684640104492) (lf 156132396138508) (lf 156132396138508)) (node (lf 1026937276696404100) (lf 1103512760522489876) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 9076870067985174806694) (lf 90170691616804) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3391845))) (node (node (node (lf 872488965) (lf 954857688331354156) (lf 872488965) (lf 872488965)) (node (lf 57727649128487) (lf 900819985864589366) (lf 57727649128487) (lf 57727649128487)) (node (lf 1513254010252492816) (lf 666607517547266056) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 1859795) (lf 891803992664358950) (lf 1859795) (lf 1859795))) (node (node (lf 385055) (lf 900803493189976088) (lf 385055) (lf 385055)) (node (lf 16040452263) (lf 128656283091016) (lf 16040452263) (lf 16040452263)) (node (lf 12691900407449987383320) (lf 7453151215494289850380) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 3178761) (lf 909835982286176326) (lf 3178761) (lf 3178761))) (node (node (lf 954846693886673028) (lf 426024) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 104465551409306) (lf 9150639028225121796196) (lf 104465551409306) (lf 104465551409306)) (node (lf 7181475939) (lf 891794095985967124) (lf 7181475939) (lf 7181475939)) (lf 3350935)) (node (node (lf 10671579287) (lf 8412616112101741101100) (lf 10671579287) (lf 10671579287)) (node (lf 48933166964805) (lf 134702926397502) (lf 48933166964805) (lf 48933166964805)) (node (lf 61030076604459) (lf 107764488863812) (lf 61030076604459) (lf 61030076604459)) (lf 3539307))) (node (node (node (lf 13221601413) (lf 900819990092513334) (lf 13221601413) (lf 13221601413)) (node (lf 11611234467) (lf 123157516910646) (lf 11611234467) (lf 11611234467)) (node (lf 14295916691) (lf 87970057748488) (lf 14295916691) (lf 14295916691)) (node (lf 974951) (lf 891813893100847152) (lf 974951) (lf 974951))) (node (node (lf 1695903) (lf 954846689523826712) (lf 1695903) (lf 1695903)) (node (lf 12282388643) (lf 9150639012831959007304) (lf 12282388643) (lf 12282388643)) (node (lf 999920078253801626) (lf 828753600296828940) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3162391) (lf 1071971067906162768) (lf 3162391) (lf 3162391))) (node (node (lf 10671546515) (lf 136347495432232) (lf 10671546515) (lf 10671546515)) (node (lf 4765294659) (lf 1103503963624030216) (lf 4765294659) (lf 4765294659)) (node (lf 59930162274341) (lf 87970997403670) (lf 59930162274341) (lf 59930162274341)) (lf 3293511)) (node (node (lf 2885984291) (lf 9150539918246993887276) (lf 2885984291) (lf 2885984291)) (node (lf 48933703852041) (lf 134701180977188) (lf 48933703852041) (lf 48933703852041)) (node (lf 7315742821) (lf 999906880153960516) (lf 7315742821) (lf 7315742821)) (lf 3539321))) (node (node (node (lf 79791760533807327459983364) (lf 1035937874518523976) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 97318390292645) (lf 9150639002936354357302) (lf 97318390292645) (lf 97318390292645)) (node (lf 117112149942421) (lf 882806691161735176) (lf 117112149942421) (lf 117112149942421)) (node (lf 958573) (lf 108863999901766) (lf 958573) (lf 958573))) (node (node (lf 14026940553) (lf 116558433779736) (lf 14026940553) (lf 14026940553)) (node (lf 105015777091751) (lf 128658162139236) (lf 105015777091751) (lf 105015777091751)) (node (lf 6510338127) (lf 76972793987084) (lf 6510338127) (lf 6510338127)) (lf 3522845)) (node (node (lf 88520954912905) (lf 1035944469373550632) (lf 88520954912905) (lf 88520954912905)) (node (lf 11953868501719538221060) (lf 1103512759985618956) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 61029808136231) (lf 999881587628425238) (lf 61029808136231) (lf 61029808136231)) (lf 3277145)) (node (node (lf 55528357437477) (lf 126450682822708) (lf 55528357437477) (lf 55528357437477)) (node (lf 12175328513094792527882) (lf 134701986283568) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16040943823) (lf 828753601907441700) (lf 16040943823) (lf 16040943823)) (lf 83571943604235)))) (node (node (node (node (lf 1597573) (lf 116557292929064) (lf 1597573) (lf 1597573)) (node (lf 88859811120685952352403462) (lf 1117009263874179124) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 14027448523) (lf 16442523736) (lf 14027448523) (lf 14027448523)) (node (lf 974931) (lf 828759099599880230) (lf 974931) (lf 974931))) (node (node (lf 1663115) (lf 1026943869403299936) (lf 1663115) (lf 1663115)) (node (lf 7449468971) (lf 1053962166686400576) (lf 7449468971) (lf 7449468971)) (node (lf 53332287332425) (lf 1071931485487693832) (lf 53332287332425) (lf 53332287332425)) (node (lf 2105593) (lf 891820484265033796) (lf 2105593) (lf 2105593))) (node (node (lf 3556941843) (lf 819749693805658152) (lf 3556941843) (lf 3556941843)) (node (lf 16644513944) (lf 9150593986731289870426) (lf 16644513944) (lf 16644513944)) (node (lf 123710025113761) (lf 765693306419363860) (lf 123710025113761) (lf 123710025113761)) (lf 3244337)) (node (node (lf 156136825323532) (lf 8412535047308448284716) (lf 156136825323532) (lf 156136825323532)) (node (lf 12027736542807803314182) (lf 1103489670912180246) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 66527500755017) (lf 101166211137574) (lf 66527500755017) (lf 66527500755017)) (lf 3359079))) (node (node (node (lf 1409392645) (lf 1053936880133685292) (lf 1409392645) (lf 1409392645)) (node (lf 57727112224777) (lf 1035927976698970166) (lf 57727112224777) (lf 57727112224777)) (node (lf 15101206735) (lf 828744803935240200) (lf 15101206735) (lf 15101206735)) (node (lf 2007157) (lf 792726998811541546) (lf 2007157) (lf 2007157))) (node (node (lf 1187979) (lf 1026904284635398168) (lf 1187979) (lf 1187979)) (node (lf 35737416572945) (lf 8486457146985404858440) (lf 35737416572945) (lf 35737416572945)) (node (lf 12765570287955625000986) (lf 666609717644263436) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 3293449) (lf 936857581124190278) (lf 3293449) (lf 3293449))) (node (node (lf 30238650343447) (lf 126450682724392) (lf 30238650343447) (lf 30238650343447)) (node (lf 4362592303) (lf 134700912934920) (lf 4362592303) (lf 4362592303)) (node (lf 15369789635) (lf 936830092259754004) (lf 15369789635) (lf 15369789635)) (lf 3506497)) (node (node (lf 14966579351) (lf 116559775957036) (lf 14966579351) (lf 14966579351)) (node (lf 57729796874311) (lf 16442982488) (lf 57729796874311) (lf 57729796874311)) (node (lf 13355938164155175485482) (lf 12349341784) (lf 13355938164155175485482) (lf 13355938164155175485482)) (lf 3342703))) (node (node (node (lf 1105927) (lf 1008906381149601846) (lf 1105927) (lf 1105927)) (node (lf 15771984035) (lf 136351656640566) (lf 15771984035) (lf 15771984035)) (node (lf 14698569923) (lf 6493992579054663139336) (lf 14698569923) (lf 14698569923)) (node (lf 16712130743) (lf 891809490222497840) (lf 16712130743) (lf 16712130743))) (node (node (lf 1140957193) (lf 1035911484024455192) (lf 1140957193) (lf 1140957193)) (node (lf 1387172460461703204) (lf 126458065109076) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 6510321755) (lf 828759097855049740) (lf 6510321755) (lf 6510321755)) (lf 3293463)) (node (node (lf 1253401) (lf 1026930672914726952) (lf 1253401) (lf 1253401)) (node (lf 13356277955) (lf 134700912967692) (lf 13356277955) (lf 13356277955)) (node (lf 107598678076771388835266596) (lf 828755799991205910) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3244363)) (node (node (lf 11208532131) (lf 9150593961442522431532) (lf 11208532131) (lf 11208532131)) (node (lf 110514274869385) (lf 1103478676869480486) (lf 110514274869385) (lf 110514274869385)) (node (lf 15906726117) (lf 999907979665588294) (lf 15906726117) (lf 15906726117)) (lf 3391869))) (node (node (node (lf 84122371432581) (lf 14227767307) (lf 84122371432581) (lf 84122371432581)) (node (lf 97318390243469) (lf 1026930672914726976) (lf 97318390243469) (lf 97318390243469)) (node (lf 1098995421161226388) (lf 101164197412872) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 2105589) (lf 111063023157322) (lf 2105589) (lf 2105589))) (node (node (lf 7674638256168252833928) (lf 126454038577176) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 135802102669463) (lf 136355146301546) (lf 135802102669463) (lf 135802102669463)) (node (lf 123710025195727) (lf 720660612706942996) (lf 123710025195727) (lf 123710025195727)) (lf 3162407)) (node (node (lf 720660063086346376) (lf 1026943867054456872) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 117111478853827) (lf 1103472078591655956) (lf 117111478853827) (lf 117111478853827)) (node (lf 131407143526599) (lf 87971265839130) (lf 131407143526599) (lf 131407143526599)) (lf 3440987)) (node (node (lf 88255274378863047984037892) (lf 1008916274136809524) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 981897982089117834) (lf 134703329247300) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 131407411994831) (lf 765702102512386084) (lf 131407411994831) (lf 131407411994831)) (lf 900803497418096664))))))
set_option maxRecDepth 524288 in
private def p36670 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x27415380daa09b03e40e3504b80c202f436587d90d6e01e4002820ea0930b1c06d475381f20722367c0bd0d961b3c3ec87c90d6e1d4c03b80070735101e04f84068ec31d8421c504780da0aa406d5045879a10d2821c0c701b20b22820c7ef0d2d100e04f8429080540fe1738706a07b0b9c7e8503b883e100a81cc037014940de0b981c6a04703942099022a067102c030835d206540d6030903387820e72818c0e5083215d4811502ba05602f2817c7d90ec210da816c06107820e82815c6cf0d7601e2814c0c301aa0b22813c5b707f1409635d8764a04709041e386ab80c21aaa810c6cb0179083e10782188f8b1f843e28626a03f0184118803b00e93f6635d871e9f5f018401e83d300ed1c1e0308fd90f121c1c10b800f000a3eba7ecc0610d7e1b7c7ec4fcf9f9e087280ec26305911c563c48714a0370ab430147498f921d2280cc1e105151d6639b87588dff1bfc05e501780aa09ec80ac1e104091b3636680bca0270ab43085011a0020d4a807c1df1f9140360bc831ea0171aec3635009820e05027ccc06d1f31092e04a824a9ff319047fc5007857a0d4a364c7670e6e1b22802c1b50399400e077827f05913ece04c80ef04fe3eca800c7cf0e793ffe15482249ffb19ac7fdc67d0f9a1f843ef4f9985523e627fcc6510cd51df63f0877c9fef1b6c3894ff585763fce2f486128f9f1f443e746d38da602f27f8c4410a611db63f0876c9f3b03b47ce47eb8fda1fac7c34fef81e605c40424fed884a036a7f5c4310a111abe07586ae9f73077c1024711817a3ee4388470f8fb21c3a7f4c0eb01091c0e3e487028d771f2435d4fe380ca08d47f1414380c6050a7e8c0631fa13f9e04f84028e3b191c16f8f850cd51b1638e86c49fcb1c4438ec71d05813cd60268f349fc700e403a4fdd8fb61b127d0cfa105813f563ed87109f9f3f543814fcd80ca3f7237fc6cb0fb21b0a357c0991f991a9637f87070d4a1abc35b87571f9d3f8636780bc8d5702f436586cf0d4a1aac35b87531f9f3f3c03c4fdf8f921d4a7eec1d904313f6e1ae83a29fb301d400181408e3b1f6c38e4fd7813e107c06d4fd39fa602f236dc7c90db53f563e486ce9fa71b4479881409fa302f436786ab0db60522390c6af0e413f3e003839c9f3b02647ce46d78fb21b5a7e6c04b01513ede0318fb69f9701d47cfc0bd1f3e1ada7e4c2b500da0bdc11246e98f761ba27e3c3dd07213eae7d586fe9f8b068c0a04fc3856a0c327e0c7d90dfd3efe03480848dcb1f6c372474f8fb21d3a7dec0bd0d9e1aac3a9839a9f7702f43728fb98fb61b327dbc1071f6b02f436786ab0db6050a7d9c05501513ec6084815c8dbb1b743dd87049f5f050403a8fad8dae3eae3ec86b68dab1f6c36a4fa987c2124a7d3c6af0e0d3e963f787af8fc21eba107c707017a1abc3694207840e00741074fa383b2085a7d0c0bd0e363e7e3ec86ca9f3b014c0544f9b80da0ad47ccc1df0449022e034808a9f2f01b415a81df044d3e5677386689f27007c7c8c03104093c060288f008d6b195c34c87eb0d6a1f763ee867c9dd719447754f8f83d207ac31e4f8d89ce14427c5c15506193e26329859f0cd13e1e328869a9f0b1f34392c7e10e491ace3e786b30e7a0d327c1c2bb06993e0607d81cc9eef19f42898f770fbd19c6324869f0ce13dfe79280328413078402a82089efb196434d4f7b8e721cbe3f6872e9ef31db47bbc7e10f1d1c9e393834f0d661cf27bac7eb0fda1c8a7b9c2e11e4f19f479387268cdb190433647c78f8e189a7b8c6f10edf1f443b74f6f80b208223bdc7ed0ef53db607c82c89ed7192433842ed8d661cc41764f6986620ccc16d82609ecf1bc47b2c7d10e4d3d8e016802f0a993d860f782b304c13d7e15782609ebb196419e82ea9eb7006c017838e9eb3078c0f083349eaf0cc419a8f55813a078415882609ea71234242811a9ea301a407a80849e9f04340984f0986ce3c227a6c09f084e0d9c2034f4b82d63d2608481309e8f259c57185a715b93d167a28c95077e323a7a2cf39192e0f0c6464f43826200b41054f4186720cd279fc0c3018e142279ec65d0ce93cee06380d703913ce61ea83bd19213cde037866107613cd603480f302ee021a799c7551e631eec36e4f2f813a0cd2796c1b50a113cae06680d300653ca633e87991e4f1f443f14f2583c6079431e44958cc21254037842707613c8e32e86709e4303cc0d88f1f82e2071a78ec6110c360ab478dc43101b53c663188637092d3c5e07981b102e2072278ac0f300d205f404247838fb21e0a789c16b021204ca788c0c103a3033c0e641cb83a2030c0e54f0f81aa0732786c06901ea0222785c4350e9e1f643b04f09813e109c1ff449b893618cc24a45258a4a148c349451d8a3a14643494f07836a071a782c497092a19847814ef7813e0d8477b4f03884201bc1ee835f07613c0603480f707c6022277fc1b50a3e3bf621185089df701a421083e107613be603480f707c6021a77bc41f07fd3bd633e834d0fbe1f8439d4ef3890e0602778c6410cd6156c777c7cd0f2f1f843cb4eed8b123b7221dc43b0886036a775c66b1dd31a64773c7cb1dcb1fb43f54ee38232064a770c6370c66164c2c682b704493b7e32085ab095619ba22bc6410caa19b222ac45508ae00ca76ec1e7055e08b2334c6410cd1) (ReplayFast.packedGroup 6 0x1c4604a829d0e213eae7d58218a0130b9c80486dd042d449602980aaa247014c85f5121a12e0e3a88fc42107614476228847aa23719c418f4ff79fee09427edcfdb04a144661558f6ca22f075480f8fab042d445617c834aa22701ac0de80daa2230aac164510f8a3e073a886c3d7221701dc360876708713f3e02c8fcea06f06c481b5109837e0572883c0f521a5441600b80aaa1d3177487451038a7a1592869c04d21a5440615682c8a0eb01ac83a460d8c1e183434950ff81b2112287ec0f90892183429250fb8a3e073287cc34b05aa0cd287bc2ab0382417a87ac1c11e3543ce1ab839aa1e317dc06d50ef80ba0e3a847c1bd00d6423a876c2e5043943ae14a85730be53c6e15c8f1aa1d314f42e850e78bba1742872c6b70dae42b2871c2df0e4a1cec1a646ad82863cc435650e18842112286fc0f1015543761af838ea1b70b941a550d980620e4286bc68f0d0a186a86ac2190e121d641cf50d382f63efa868c7130346041c18750cf80460812866c05501553f961338fe4a19740e403e50c99e4a0832863cfab1f45431635d8078a18710bc1af83b0a183015485fc0ed0155415607283d720a942f63248318a177189c39150b9809e3efa7edcfdb0e2542de0af81c6a16b0d5c1ce40a984c602a2859c5e1050d42c60de90af82120572856c1a3020e050a855c4410c3542a615c8289885e036a142c2890d1e0a127f2c2931fc9429e794855ea14b03c405450a386be0e4a850c5e10515427e07d81c8a13b0a4c0eb8fe59fca093284dc67d21331d041a7509786ca0d8c31e507980ea41867d68fc4a0ab104421b504585720d2a81cc6b70dae050a81ac0f3206305dc813c04d1f7d408e07d8448a0431c1479881489fb71c0c7d14fcf821205bc0984f438cca0c4279ec66506110c3e36d8148860f0c1c31a830e9e73041c0a446ff81221bfa107c065041d3cbe0328fce9e47025c81147ed852a40c2352c0670d49125624a84968fd3039c82247e7812e409a3f2c09720a91f8e20a8fda8fc3192479e47db81363cba3ecc0591e851f4603790608f93103481a47c7812240e23e1c05904091f061eb8f3880f3018403c407580c201d203dc06100f501de030807680fb018403e455d8c8615722afc6430abd085e0328216814b0244052424d812a09320c5c09303150e7e033839e873b019c1ce43f7812e0fda1cdc06707350e8e03383a28743019c1d0421b80ca086a10fc065043d08660328218843b019410e414980c605220a2c0630289051e03181468283018c0a043f5812e0fd2170c64705c10b8e32382e288eb191423a44738c8a11ca238c64508e10b7e32382de84a3025412843f9812e0fe2335c6410cd519be320866e88df1914237424f812a093a2acc6430ab1156e321855a8f7f1924791408580d602123dec17320f11ee63e887c68e631f4439846e38fa21b8a3ccc7d10f311ece3f087c28e2f1f8438b46ef8fc21bba354c7c90d511e9e3e487a68dfb1f2437e47958fb240823adc7d90f711d0e3ec875a8e831d0c3a0472d8e861cb238cc7430e311c363a1870c8def1d0c37b47938f2a1e4a3c0c7950f011dc63ca87708deb1e5437a47ad8f821eca3d0c7c10f411e6e3e0879a8c4f1fb4313479f8fda1eb239bc7ed0f3d113e39b844e8f771cdc3df47ab8e6e1eaa3c5c7370f151de639b87788ecf1cdc3b3474d8e6e1d323c4c7890f791ea63c487a88eef1eec3bb46a78fb61a9a3a3c7db0e8d1bee3ed86fa8cfb1fa433e47df8fce19f23e1c7df0cf91da63f2867c8d631f8c33e46278f86189a227c769089d005635880148d5b1ab400a46a98d520052353c6a7002942560d2829d06893e8e0328fa29f8b041c0318fc4a12703ac0258fbe9fff01b47ff4fef80d23fba7b0c09d1ec13d7e04e8f5e9e9f01647a743ff813e0ffa057c099015d159e32585669ddb01b4776422580da0892200c09f0801101604f8404845b01b4116422980da08a2113c06d044d08ae036822a84c30274130447d8c9a11f21d8c06f07610576035815c810f01a4043408d80d20232055c099015502a604c80a8815b026405645658c9615922b6c64b0ad915a632585688ad7192c2b544838c9a120a23fc64d08fd11ee326847a89031934240408980d2022233ac6490ce919ce32486729dc7026c77141938136064a848c65b0ce13c360278f0c9dbb01b476e508f85723fb2846c06b036205cc0ae4fb1836201ac0b58fb0a11715240194fe381ca3f8a844c1b1038d421e03581b102e2057282dc06b036205c482d4fe9809601ac7f44f9d84c63e72804c1a500ca0b9c80450858a12116426c47358f121cd2831c09920c5420e0278f50810b01340425081805e0e5283fc09b0376417a83ec3e1093141ee0fc8ef0a0f301b40d882fb02b941de15482c8a0eb06c406d507380620e52838c1df04151e1e0a984988da30eac24c40bd817a1b443dd878709f51c4638882509df3014477c506f8566180a836c069009e0222835c1b120d306d424b50678da202f27f4c1751fd141960278f14a0c7012c055506181fa108406d505f81fa417621180da8dff1bfc052505b82ba006c7f7408582da021282cc0951fa140be3a786b68d9702f481786caa0af1d0c3a08352a077027c81d505586ba409a7e7cfcf01793e8e14d8fa2a0a703f482750518ea21d763ed875ca09f)) (q (ReplayFast.packedGroup 6 0x159296bc3790e8e1ae2736c3c1079a39b280fc6b70e9e0e6a10ad01f0d6e08543ca50e3859a438a89cc35722714b56037806b093142ee85d82dea5a7493416f4fd99fb20b02965c0d3019e01bc03592cb0a114b4632e8670a59f01bc03592cd88a21262965c45909314b2668181611aa14086810821ea58f008400b8136a58b033c06081cea5870d34960c7410fe931ce1178c72a57f3d943c84c5f846e317a95ec27705914aee16a8310a57308d41188e02a56f01bc03692b58a76164a91dc68b24754ace7df92b1803a0892957c6bd0eaa0f041cd800700ed17262e385c90b194ab633283688d4b1a9410c52ab84c24aa616a92a786720cc2952c357076e0e6a951c1d525430a8c10c529f886a43168628764a53b012c0758086a5373cac1d85299885e0ec294bc5430ba54a561b083fea5273e3c11252918976062a79cc1a31e714a3e22d836f0c794a3600e8130a517133c78446198536087a30ac6150d021862944c1a902914a1e0758088a48f491c2f95285a2e619ba941c42b0b864a061b78400a4ff1da43d685b8a4fb49f40908129120d49f646e8123143549ee03682270052036a2acc7cd0f2e156293cc45124ef199431e52758a6e1562939c665092d491630f8621248949c60d991e4a4df14ec2b251b78ace159402e91b6a4db1994249526b89be13d425e526987020e24019508180364202933c33d069d02be02b80aea4cb387471485b71c65498e29d92618756164a7d5cfab00f1497e32084ab09ce45827c4c4ab1f1149760948854a4b709ac66c52598052089292bd1e90a2149562f48698a4a717d430952518132006404e802904160a32927c099013a0a2c14285e7246549363cd8728a4970b3409082e0a4930b3417046d18cc21b42923c7890da549062d085a71151223604f809d0bb2176c446484b889a11c2404c09f013613b492047fd90961ff409488089097048c090884aa48b11c417092438e5a1dca920c45309b148fe00c923d8052081291dd13f051948e63b4879b0ab145162099144a46f14ec31e5235851a48ce00c92318052082a8b6d16d0b75223644690e911090bb617687f0a45b1cb4916522f806e01dc80587c6a45b1f5c335522b855e079c113522987a608fc2aa895ea44f0aa482852258c8e1c943d9827105c51ad62ec85eb0d6907b60f681ef0c79488e31e81ef0669488604a82930da541460ef822687f3104c1ae83a320a20fe290fc41706ba15dc1d1521d8aee0e8290dc097082a1e5290cc2411c61485e15081ad1fc148560b28146a42737542868dd6a423195c34c520f81f248360d980daa41703e4904c1b501b5481e73883cd1d05481607990b8a407013c04347eb8fd61f2a777ceef0cd548061d28032a3e701ac8f951ff8a6e157a8fed1e501b6026c19a51f9863a19740d991f8a26f44dc1cd51fb9976059465051f9839e1a848fa51f78cba47d618a8672a3e701bc24d514181f603b465c42f1a2820e82174c2e90c420bc28f8c5b7211547be25d83f4a3db016409b51eb8b1208b2812d025086d47a63c987dea3cf039c2058fb4a3cb027415880daa3c70ad411251e187a2477e23584b2a3bb1cec1a74fb580c63ed28edc26703b2092a8ecc05d0065475e0eb8269049547562a286630c79474e20d85710739474606c80c7044e007404451bf884e46fa8e7cf650e79473616a832ea39702ac14551c99dca1a5a8e3c5350ab547162778692827713bc23d41358276006c09a51c385620d2a8e0c5dd0d2546fe1b383b0a37b1e643d851bb8bc6186a1cbc5e30d250e361c6801f072d46e634f8692a36f0d841c751b59ed618c42b351b3859a1cb416f51b189ea137c28851af89da114c23e51658bae45928d6c6230ab146ae32087b2a353114c24051a7856e180a8d2c1552347199424e51a18cca0c2a8cfc385233b114423f519b81f2149c0da8f1c9fe31a8c7f845bd8ed21eb42de43638c6e159c2b2805d06c60e3a8ccc4ef232f114423e51958cca0554185519384b63d028c8d18108e1463e29e85caa31b0cec198518b8dea1f7a8c4c37308f5461e3328155092d461616582e0a3071a3c3428610898313d426051818ee21f54336517f889a1dbe3bf876f08e145f6328866ca2f7150429f8032a2f3114c269517788b21352824c2c5209145d619c8692a2ab13848aa5173a0020d3a8b8c129033945be1c2847aa2db1eb43b4516b84b617328b4c25b065d459e0f08260a2cb025c04a9156a2c71f3c3d851619ff619b28add15b0de1457e27380930122066a8aec77f22b71f3c33651598846111c06d51578a6e16f28aac44d0985454e03287571fbe3e9c7f0800b0431454604b84170f29453e04c80ed01b5453600d8204a297015c055514980b2082a8a3c0fb21f545161ae83c722870e748a0d02f00f141760da80fb20b91f8e03187e31e66052289fc64b041544f601e80e504820f4c03c513b8a86172a89cc03d07760e7489bd02f00ed421e0889086a26b00840c9452f8a0a116426944cd899a3b8a294c52f0d0614a2899c16f02b944c60d482e7028144be22c84eb09fa134a84ec0e300860292845c26521393f6e07c90369d970a6c0ec82e71fb5181630286929d73152c8454eb59d72103c20c8eb49d733b2c2068eb8a25b15fc2c2863ca257153431e512981aa071a1b4c36b06d218f2893c7590735) (q (ReplayFast.packedGroup 6 0x31141de83b71886310440991f300d601a428f8c3c8dfb1b1c37e81fe98671384226846e98531a5c773866c909b1b1495f4817823a4662405c6b30cdd1fde8f485168ef7133c0c9476b8c5a18a424e44bd840a15aa0edc81f0252205a0e8c0a9109a30cc0b481d102c202a41dd8039078a040c08e806d00d601a402f8c2902fe1fdc7c28d6d233213f4403880b0c8a1134270846f0ed61dec25e84bf08260d740d181430db21b8435387590746195c0ed8da2985330a46194d6d81520f1c1e28eda986702a40e883c707824b12612c4e70a2d2036035806f0936034c067880c90270ecc06980cf00de01ac012801709360e3c406d1af0a110746054884d02d207444068c290766034c0608448901b058c08e806f00d601a40bf849b101a13f461991351849203640692d10956204a612c069184907460348c57015221340608c2903a12256081814290a706ac0a140a9815222540b4806f10a635b472e83db1cbd35b66ca80a902d222546b6816101ca04741d980cf00de01b402f85151d4638d41ed8e371d760a547f186b7228e36a47624e3582c20394067806f00da017c71a8eb7052a3f8c35b91471b523b02751c025002e371e77b8dafa35e0e3a6d4c1ab243535b6037806b1ad60f6c6b64d95912a01bc69b4c298a3e47ca429cd9510a630a26d0cda1079a0f4c75f4da19d3a0f647514d95876601bc9728d36985301bc08e83b301a6030401280170a2a34dc22490fd071e0e44291847d0c6e159c13e8c289aa706a49794853876601bc42990ce99930f4c60640a9912a05a403780a91b5e30cc0378cc901be01ac6a9806d1b420474977803901a203046bd901d1b8e06a4150903f04623654164826304ee476c6d4501d81a20304037832b1b5240748edc06d00de36840ec829b01be092c38986bb00ea08e46f040a982d201bc0358d53020601b46d0811d112a4bbc7f182950d6e1c3c36b91311b8e02a46648d7b0656476c6d440a982d22254037811d25de01b46d08fe30d7e1c8414a823501ca030400b80a8a19f30341e98c16989301bc00b8023227e2f42614c017219d22560b4806f00d2323c034806f0766009400b889508c611ac1c78c84912b01a4037811d112a31246198c28989301a40379135032a312244ac06f00d646bc24d84fd25a22254255889aa5cf01bc03686610b254b8e1728146a59f198424e52bf84d6029295dc4fb0f161b8288bc72d05c53f3631a849c82d305a47c2c4f323e53a863358f8505c1379e0728235052a1e547da86b7000601d26efc3c3079e3212426c06f00d207747a2884d077a325a69bcd371d3e0f6c7514d3787a20f4c7614c3587760f1c1e28eae83bb0f140ee484d80de01a47a28c9a83bb0f041e38ed482d30ecc0ee8169186a34dc1e083bb078a377c4268ead0a323a9a6efcc351a6e0f141e081dd02d21a8c6ef8de71d053a1e0ec820e9bbf07740b48c351a6e0f146ef83c71bd9377e28f8ddf1d0d34de61a806f0a2a07740b48c351a6e01bc28f8ea11bb93b7e14d8fcc9d4330d41ed816903ba34dc28f806f1bc139e611891169a6f1a8c1d9806f1d8239e41e88ea1109a377c2954c3582d207741d9806f00d230d469b92bb191e32341e48edf19094aee69b806907664aec64a83b51dbe322295dcd3700d20ecc1de83b7190e3b7e3518edea20b1fac7fc4edf909a379e2988ddf82f24b8a69bc06f00d231e463e83bd18f530d60b491f30a3e01bc0348c351a6e0f0c6294d378a3e01a462d4c3999220edc6454c358a3e01a462b4c3381824412617c4510275227e916924890a7009400b864d0c960e4a426c025002e11e41c7484b89c2212a2cacde70782377a0b4c84d02d24b4445392eb1146167c2ca484da5e207723fdc85f0f23199495d46e38c420b822cac16925a2229c967884d0cca3fe442f87cd0e4a492228ac51507ae0f6476145159d7a0f6c75f41dd83ba01a403785951865077697b92d100d201b46178c3902d2077428a88a7187615d42d288a30c4f4bb444f451580d601a428a817e83bb0774313880d0962229a313c0690a2a30b20eec069186d076e0ee81db0c4d145628f8c37077a30d20b4c0690a1634dc28a8c370a1605a228ac50b25a2034c067806f00d612ac24f889b093614240b491ae8a2714dc2eb855a82d334dc97392d102d212ac24f889b259e214c33284e710c2144c95f924882d301a428a87910f9e1b8c0b487fb18fa05e462b47fb8ff63b7c40952fb8a76159a97cc6370c621262639cc7318d54bce150903ea5d7198496752c58766034c06083c508923b5269bcd3725e601bc97c92eb07b64b146ee52eba5a201bc97584ab095a204c0bc8de0a5f30f141e38d3725e637b4962c179258934de69b92f7878e0f146a352f58e4a0b8a69bc06f0b2b34e41ed8d368b2316543188590a5e701bc97983db078a39ea979ce77078e3a22737c3bb1cdd4bc60108017027102a605482c09af735ec0ca8cc8872f192c1cb52ef80de01ac6a981611a0d4bb633092b6a5d3194434b52e7a5d20f641eb92e725d701bc76152e9a5a24ba4255888ea5d34b9c034806f191d4b9e1e083bf077a01a464d52e5804a005c2f18390a5c7008400b81309f6f068c7db5135819e44d2970c7cd25bf1c9416f4c47985a30966128195188d4b762ee8400a5b739b463c5143802600148a152d98bc6) (ReplayFast.packedGroup 6 0x19aa9ddc61b0c26107c83753b7848e0fc49db8add26522b829dbc4592756094c12393a507e24edc99493bb0926126c93686350c52197462292a7099245d435193bca64f4c9c23953bd95fe128457853bba6d64ee699493b315fd4ede22c93ab04a64e949db8493093649b431a86290cba311495384c922ea1a8c57c84a115d94ede9b593b595f24ece0949378a763191c8b05379a48a4de29d7c62d275b18a424953ab87e2091c9d4d3a114254e9e16a91d4a74b0d9c2138400a747135431d92a6a7434ca450753238bd6484284cc3e500a20fb23fad0990fe943e60c990f89f9b4c8c0dc81bd1f9a0cd2991c32f066618d4991539f9e820cbc0dc8192a73b14dc2eb939b9e52156a970c2cd25c149fe29b85d724fd213e8af884ea5df14ec8aac6610c792c9e977849a8f1f16ac2cf89868f1b4d94336469b81ae0d2a30fcaab164e2ccc8aa84f50a221e3c3c6877d1dca49ac30f869aa733027c23d83610066042c23e5397821604c29cac6410c8628c29c9c0a910f5218e0548862a7230cf49a6538f815221e29c6c0f701114e2e017801f026d4e060129380a71340443365387892618dc69151578bae455a9c2c31f17994e0e32c833d0d314e060698406a6ff1984249537d86de0d842b241ef83de07842b35333854e4cca921c42b0c21457632884a122ba490a9a4d3490fe14db622e8032a69f055424d4acb89421294565515586760cf49558a768f7318dc31884928f6b0cfc37f47818cae17ac2df87810f5a0cec9a74781889a14e432b85bf0f621ed43dc878105964db48aa537b836e04440c953798cda11c63e687250eda11c28adc4a122b606629bbd185254d4dd63939248a6e73c8424d53718f9a19aa3b7d243089a12843b746e38f661ac43e68f650dc619aa9b7c18903314db60c492a6a2ff127c8bf9242a6d719742494d4b86920c2a32dc65b0b1935266a58d2f0d2a35229b4cfbf07cd4d9e3418610a6cb4bd43e65243889a49aa88ac03305ba316622e863c94571974339849b092618ec7719115254d288e92184728f83044424d41dd83ba1f02502d1a3069516565118a2b140a13d42ca8c58a34711740ac91a2a6c705649b0c45d02354d7e27a9104a6bb0174105535ba492473c1a9507b8b4e41ea9acc353200219aa903d20718f946e632491b8a6af007c10553558d4614b29a9d049051d1fae3f5866c8b7f14e42f585bea32319448c8535189424d329a7c7f30d314d368b98456a697080c2b553498f9e3fe29a3cf6505c14d165c98b890d2a2e5a9a1c6410c8a287a9a0c1af01b54cfe02e828ea67b07c4171533b8f661f347fc53398c8e4c7435885bd16123d94311812905c13a8e2ba8ea2a28719442f58539228616fa421c0a910854cde24f84a115a53d9e7b382e2a66b11d4921d24305c53dc609481991ee211d2999c2b30c254cc60948d0ca65f042c09c532d83c2082a995cbbf0a1a2f02994c643263b175c98e447188e24c9e31282e0a63b14dc2de52138ca245827fdcffb0cdd374e6e9850d242611ac6874dd3a63a374a992c1af03994c8e0db849ca6430c5c602531f893e1284503531d88d6342a98dc4a10946238294fc0e7253d1c460d287109c6b10ac71a41d18b32074291dc68724754abe07392aea42f019490b47e383561f8a804c2a120114bb631c92eca57f03e40e64da18866368278dc0991e3531062f08c40a567010495f4d3785524aca61acc351a6d4a460d39290a4f3193493c521d88364872907c2ab241d130626f84c0a1571a8c8555319853a092a3f3c4170fcd1f9620987e49dd719047754e37881638da6d1c1bb1b451dee0dd877a901b466440651ff8bae47fa8f5c2b723d54c5e19e8f7ca62b07048225147836a451a3e3c0df0f8d463e2ef918ea50f012c94344cd83761332989c05321bd3d862e28f60a60b02ac02b9304a6233f9c200845306c21202987c01d003e4c36130930b81b21002984c5770d494c1e26a863b06694c1600f805323521012981c0c5018e09840188400a60310c415980daa5ff18d419752fd8f9e19aa97bc1df04494bce16a8308a5e313f429352efa4da3ec28e3c59d03ee176c8e35137805a006c10546cf8d9e00040069136a5db0cc419b83391ec1458e0ef8228a287458c336421ba286086a975c6390b254b9629e85df0acd4b1607286a4a54318ec186521b86ae0e7a8f4c0f101591a968a186a4a3b710c40e085088c33076430c513580b204e2899ce811d1e16dc72450fd89de11f2867c0fd01f214a26d0c3c11b413d16331853b0b1907760ee8f449eaf0cd413b8f568f83077464b87c1193514565008129157907760ee8514a0c71994246830ca03b0dd44ac4f1b80d203ac78d4fe38dba051a7cac0eb20c504ce026810902da04ca7afc45309a93b6e31e90971d83151c0194ea38ca23e5434b4e3786b20fd271ac5c7080136a60f38f5e9b4710a426785089b2b17941644d73803e04c26b6c10905ea44ca691c6610b1931160de834a9887077c1164c4184b60a1a3d3c2a9044d1e966918c31210634522a9c40d0aea154c0ea85ad0f4a1e9c7e08765043202cc21b48138792010c071840d06ae4a943a88fdf0e8e1d941bb84a3086915661ab840d213a1b1c7ef839a83a3194c29a85590cd505a62bb92a0815301ac0b480a903a2204c1e283c71ae5204e0358069023a)))) (q (q (ReplayFast.packedGroup 6 0x4c0e0f892fa9a333474351930284e7092413985531a31495e06393ac9a33346492b81290c8a26643b487ad0cfa1cb41f88983261e4c3657c909115e9495e32289990cfa1bdc094930d0d06495a986c64513321da43d693a507e227144e5927f130617a44e3865b0c220dbc9e04d198c8a266433e872d0252492468c869109920cd416a899d261e296268cc9991a324c34983c6510c8a19f43968129260e4ec417184a503f6149c2208ab2a61f07ec171530d8c8a19f439686a3260f04a49dd82e303f62bb268cc64513321ecc3e687df0ee219f43968129138a3fe417182e10aaa3462981d3bb1385495e3429255a6de4c1a4ccc5d7274109261398553049212f42008999018e4eb450a4999897a1004215841f0d6a19149d287df0f661f349b38d1d0d0a266225ec031003e12f268ec0d9018e4eaa4ccc64b260e1a4c0c484d10d46283425084571a3a27924c1c5390bd616e235ac5d91329092613993a50aa60fc412489830d2213241998335067618d431c82d51ee2191438c8a311332279c35a86590f6628bc3f792550cb5260e1248553274a0fc4507864524fe17a44c151578d3e18424c1ca1513061a7c8dc85910fef460c30982a9098f03f4164424984e64e942a983f104921a442648333066a0cec31a86391ee21c6432289990ca21ecc35a87ef145e131c34c424984e6154c12447b78882184238cc645130649fc263c5e90b1909267b88a0f07e24e9426380950c8a027c4ca8249130649fc2f485ed0e3218442c88613083e03f4200904706da063c26a47198c8a19f437b88450d0a1a8c9838a0d0312128492b87f709f2066c7fd80e30b4a1b2a263c645263a283a139c55307e2091c986930f098e4c0c9de867b26ea2b844df8a0915ba2b8c29b915703f61ec43db87990e32156c13985a505764cf29dec4e9098f131c2a9930d261e2b8412383f126522b728d9d1b30cf94ea657b85db13914e862ec89c4898f154c98193a1151a154c9d09303261a4c3c12383f12752131c57f5303a6061a7c9d6840100624cce9998260a75b1a7c06c93ab85924f12263c3f1048e191498e812927561a242638af9263a27146a485d914b216f416a865f0a6618f29d5c3f1048e191498e9177064a46e457c53a187e2154c123930d261e4e8433393ab02524de49d684eb26724ef29d6c247274a0fc48bb84d1064a4eb424986290d261a8c57853ada6721a8c9d68692a6732cbc99c530d805a00bc98653a1a7764e84509530fa61e4f2c01884bd86de0d8425e53cb880207bc79553a1a7424eee25093b2a6ef13a49bac4e715b5154e19c855309ba46e41f8937709d22b845718a83067213748dc867b09ce2b6c9e3862f0c960cbc56e833b0a6e4dd435187cd0fae1ebc3a085b9069a17a415d8617050e0a2c22390cca6ef154c1f88247067213748dc84e915c24ddc57153b78882149a9bbc33909ba46e42738adb278e192c56e91570f621f3c9bacf471ff14cf68558aaca5ff450c1a552fd867a426a955c41f0a4d456e2eb8a869ee3175c50745538672154c8a193a51ee20ce47e6d26d1f9a124c1a592fea287031406c82c508020a2c00f80aa9f130a1c1458055015603c430d4f718c7613447a049f78bd627da6a4c33d26e9350e2f5938286a31bdc3a083391e820cbc0c4833b03360d4405082bb0515347637a81990246469446a4d198c4a11ca597c5d715d92c5e2eb8af8952f198c24e83050b2128161b7887d080200740f280c701560a324c1ca0f142217ac93f487d86de15322a9d3b70c964f1c12b89830aa62cbc8ba8d1d099221f458d8a970ca22c5c9dd82bb06a625e439e85a125f921f612b8d1d1306094c12393a510fa00bc16e8401254e035c5024b2f84ae4edc4c185530c964f1c123868327864e8c570887d95c60fc456d8adf10fa16fc69d87b1155a1f3c7c449838d3e34749dd82770ace0dbc9418401083e18422a9c55315fe4edc2a98a130c964f1c68c9175099204a412b8d1d27760aec4c18aa509424de24c1c1291a862cbc4c186510b4219ac3e687d70e4a1d049bb833b0699350e09484a1248a450a68cd3b70aa634645094d3b813e49a42b2856d06de080c0194d198d06192c9e388478252456c5784553a76e192c9e388470aa645d42648d189a3b4e8c97d802f04ee4f142004d1984ae094c1f893cb057609dc97d82471a322a3457e85bf20ae1eda68ccd1915de2a2432891429a3304a412386530bd616fc3d887ad1eca1fcc924869906764aac51c914314ad154e12b868327864e8c32593c7048e4e941f893cd267a09dc30786092456159c2b686370a660dbc1b984d5080206241958f2b00b619142de855315de12847b84553825217ac6a48d431a3a346469d85a10b3e154a9e6cafd025216fc3db86f7279a06629d1c53b0ace159410183611e56100299ec129267a2bbc8adc65122b54cf609483390ca617ac2df87b10f6e1eb47b286f70fe61a6419d93a3031245c4050933d051d456e8ad93cd831245da9e5d3c527934df42004847942a19449db864b278e283442389ef0576450a9e3c6a309d645d28a1c4a12711211e9db864b04ae091c8a1917509d64f14200802f108d4f1620f842b0c2d450e12b82470d061a8c9e18847813e0fc44238a15141a12848a18a110a76159493491b6a78711840c884d4a783107c20053bf8b32) (ReplayFast.packedGroup 6 0x4bfc19786350c720b6c2cb926713d14dd697e89e6a67b139c506533984924e94229926ca61b0a3492bc4ed08a6017402c8480a3671f7c37a87f183321dfe08e847c898313d43bf87f1098246367c38189231945fe2f184bc89e3191c8d9424989e2092457051578bb20af477a44df8bc6455a124c2491fce036426f80d7080a0db41b7930d06963d34018933904c2495c347832f0c6a45fa99cc42b083e1a7c2f28610a63b175c56e530d8c920b5432f863ca60f17643d951cd83f64c1a580c4e309ce2c02359c6b30cd5137e12484df0bc64df420244df89be092481d86a31fce0364063842b0c22365430a50e38bd20aec30b4fa585aa0cda777c33d21c52a563309386951f175c777927489bf092427891cd1e9a0fc47f3840501b2035c20f842b00620db41b78add0bae137c5478a9109ea3e9454a930d0cc2165a26fcadd0bae137c98e8b07161e13d47d28d2316314c7656c93390bae191c3ee86b10f3e1f3c308918327a617940fd93cc89bf175c323867f263a2c1c58784f509be3e943ee8b191dca4e9c98b8a66a63b1a1433f8031263a4e9c1a58ad90b2e18d4197824726524ce626f8adaa63b2b7c2eb86530b3219ac3e687af13054c36331858ca39b13c45044fa593063e943c0492183f607e4490517f86da124a794c4e115cd34ee7949274966713845054acb8f121d5a278c24909e21a3c2f28aca8b2f08942cb4acb9fce036406b8405005e00c413085b88edf1cb43b74a2b867647323c0c5eb0cae1a5a3b7c62105bd187e27084e515c91656092937889e309242788595097a10122cac78109e2284c09484e9274113c63c084e904924e047a683f106723f9c20280d9018e035c20f8031005e007c1b78361032604e42dc861f1a7615ac8368277278a1a8c0e684f10b2a2b2c9d9461f84920ce42748405005e3f9c06c80d7083e16e43c0801f0272064c1b08031018e3d341f8876f09e21a8c5158afe89e313c40e691b90c3e374c599476f87e209243c084e91fce107c2158a1302520ce4202802f01b2035c2dc824706c23d3498686670ede4ee41f28aca8edf2c843b78b2a8f0309247f3840501b200c4017878104c2035c06380d90b7234de34293aa8f030924202836106de00bc0188fe701ae03643c084e927023d341f883390b72091c69b917f278a09dc2b58a2b263945fe09484e907e21a8c34f93391a762ae4575917f15e54ce6274931da6522be269bcfe7083e10ac202802f01ae036419c85b906c20dbc69b930d8d46184269bc3f10aca199c274824726524ed425093388f03092469b8780a1f318d431c858c9a6f0fc47f3840501b2035c20f842b005e34dc1239057a30616e269bc4e9265116e60c985b88f0309241f88f4d1fce036406b841f08561014017878109d210141b0836f06da3d341f885650c8a1f743cf898326fe28ba68cca0f13064c3c5084781832619147b886b514164c3c19c8a110f02091c2dcd0f9066509262dc824915c11e762f486148493346412485b90bc62b7469b8a830a6e259c0fd86470baa0af482b879d0cfa156c9ba85a9276e2ab2983c1f512e934de2f289be9a3316e450449c981ea34da2dcc2490b72178c2f285d509d2191457b8a13025234644e452558f521d5a38cc7df0dea067a2dcc5b90e3209242f1868d0d02175492a81fb26794956274864507e21da43d68983260e4c3238cc719049216e4347868d0baa04a4274864507e24c743ef82470dea495238cc2490bc617944e245b984921c642dc53d5803a3ffa38cc4e90c8a175497e89ee8b7316e44f2824927ae198c9d285e307e213a438c928327a94f5e2f18a0e8b7316e412485e51329471e2c885471ffd16e650883f104924f5c2f185d50a7216e43d88799141e471c49b53b78d1a1a049db53d78bd628429eac663274a17942c6859106de088c20080c7083e0b2430a47378e6e1f2a514c4a114514f4e323867d0e821cb416f8623059616f42dc82470bd20cbc30a8f8386763e0a9e8c5d90ca2497a926d24d05c54f3e32893b0a027404c30d501ba036186a9dfc2d50cc60c3291bc665246d4eb607c912905914b86970845688db19b43e687970e4a47fc23682e2a67b04a417184e90c8a3c9a940c6610756124a68ec4590925154e32993be8493154c12484e926ea1a8c68e82490aa613a450489bf15c24e9499e928115c54cf656e81fb0a6e19ec33386511e8e3bc268ec4bd1a3a1002940d2570802196e1b6936a849309245708249274a154c1f8865b097a100420f842b261e455c9408647137e17643b487ad13062b7a940c6b5143a4d0c99e465b8492154c9e78a090c8e0fc44cc87690f5a260c3d987ef275a49fc2f493a515be2b8c32d925725014eb69d28b1516222a4c324925708020db41b793a70cb64eb453153cf94124f3c333864115ba07ec7a3939ca79f266432087b30f9a27449e6c6510cd6169c49353cb857618529dec2a901ea0b229d6c5e92705211e16682de8493154c1248a13275a12f4200841f0856455c57f8d1d0d061a8c42353ad8aa609245098129274319144e493a915ee34660fd8273a22e19f2124d3a50aa6092413984bd0802107c2159157261e19141f88d1926df272c57e85d9267b1da43d689829a33107c215930f0c8a34642ec87690f5a0fc44c18d1d0d464eec577530fa5f6164430a8f451f31)) (q (ReplayFast.packedGroup 6 0x1ffa982d2df065d3fee3208ffaa5ff0cc4199809d25bd373604d809d066537266e6850d1b914b7e16d82dd0065479e04b91e69ee7191c7b952d3854e09827b0c32f1ec218f2961c36108014a6e32582db0a8218f293fcaff0bb2272a926d2c30d3147fe0fa82dea317150429d929aa2df0adc2c9515b9e4a08127e6c1f5108d3dc63d98ef18e760d4a76dc03305b63b6a6e2c26b05c52c7e7fc8ef10f9a188c96f46f38c424b4a124c2490de528f69b2866e8a230cec3594249849213b42888453147a1352288c2490a22114c58f4511833a144450948318bca45d2288c2490a220ce49d284ed08a64f0c8d7847b00b60d8420080d91e56095c7e645118492067422984ed09aa06249e1851127522bc48d7811d09ce2a5c323918a8a2313b404f85e30f6a0d841c2838b08024e3c01980c7260a144419c88308a231ed41c28aff15e22a2c28884ab156d144627385109a6f178c2b64d19883e4f2254bc4e7033120f62ed8a968a2319449e7866d0f9a1f5c377874103360d4c137883d0a21196e6e286951b8106760ce8d191e9a196c2024d198492114c0ce8b1fa74a4daa577c2a90c252a5e0fd84f0947f198c2a3863c8e33191c38c4a2b83f607e449749d989ce138c58f4983866a0cc415882608d37036434d48658c8221924a7c68d0c2124a63209160908b16944a747dd8bb227620cec19d0de709247f384050de617941b0836d0856107c9b3847a8de710140188fe701b2098401780d7018e16e43478d368ddb18e4197459785aa49e2299c5a7128912f602d8390833b092422984ed09aa06249e18533033a165c50a84bd151a1f7419c83f1108a1bcc37687ad1dca2bf42f585bf270648441238a2b14bd12f632393a50bc60fc425e8401083e10ac987936e833b14cc0ce824908a613b426a93c3147a4e942f183f1130612f4200841f08564c3c494498387e21f74494c67b09da114c2738aef13061ec43e78a3f1ff121969d886b10c424d1a3dac45309da11ea3cfc5e324dd0676124845309da4f0c26a853303121e7c3da819c90630804418419d8c82178c27684530d623d940ce84bd080211ec8d7838b023a3cac171854103e2159a0cec6410fbe1bd43588f650bc613b4229833908f646bc1c58361023a1004171819d1e5607c4050883184ae0a323dac24908a613b426a85e30bb21ed443289a7067211ec1c58361273210041008257018e3dc23dac5d90492114c27684d5147a06243da883113862a5c8b789b08f6b092427693c308a60fc419c87dd0ca21ed457789290cd628fe2cf847b070a2ac2494c5eb0f9a1f2c3d78ee50b7e4e0c90882471456295a3dac65108a613b426a8189108a1bc47b287cf0cda12ac23d91af07160e1408e81312492461c521479f8492114c27693c309aa28f49d286410a6606243da879e8fbb178c494479fa74a178c2a783f10fbe1f7437a879f108a12f4200841f08563462494d2fb04024e8a422c5e303320474240931107160d8479587f18a8208042b347b58bb227bc50687b5095611ec1c289fa8f6b1944422939113ca1fc433686510f9a1f2c3ea86ef1dca1e4c0cd819925d21a6428b803f0f691fc62f485eb1e8a2842299c2491252114c27684d50a66165e51e887c8a6709244948a150a6613b422984d50312175c2cb4533849214cc4948a1513c2176432387f0925309242998a3f22b6114c27684d5147a24a28d9d24d23fd24a683d84e7138607ec8d78929023a49328adc24908a613b48ad84d4a30b07dc49d515b947a4cf28a1c6f503312a5e25585118ca219b43e687d50fae1bbc3c987410332066c2888517069e049c3dac40f09f2038c3da4a3f8a66266432087f1049124a64cc84ed08a611ec1b9927523fe169c0fd89288fe31f7c37a845309da13540c487f0947b28f42008031004a007c9cc4a3d8d464aaa4f4c4e714591dfe16a8347065d14ce2f2824909da19349e3845309aa06244f485330efe21f62738af28eff13b42298b170b2f191c8d9453393d2092432685e5278e14cc3bf85bd049213b43bf915b10fa114c26a818f07e20ce42f2915b0c8e4e94358927f26523d942f485eb048e450c97f832f0c6a18e416d859710da28fa43ec647152e28f23bfc5e5049219349e3887d09ce1dfc52b507b89ce2bb243ec6470bca0924276833908a613540c783f110fa175c99486b1048e3d9497f91af065e04748c24a978d620b347b282e113ef04748d7487d94b21dfe27684530efe3522436c77f249114ce32685e5278e21f429985bd89ce2a12299c5e510fa13b49e1853305aa191c9d2833908a60fc493f93290bd2091c1978a9713ed14ce8ad82d50c8e13b4326833908a6027c1f8886d0fba1e7c4c18aa90cc64e9c31e84010a66151c06385bd00664c14123930c90fb179432693c70ca221f433d84e715da14dc83d89689ee34c141464a058cc63b6a43ec4ed08a613540c493c305aa13b4326833908a6027c43e8663274e18f4200854701a6031c019930524ae0a3c15d83530e761bbc3f8487d85aa0ce443e89f7940a49e243ec2d504ae21f493c49e9849219342f293c7267a13b49ca845309aa063c99c89e913ea4e9419c85e507e249fc99485e913ee091c8a192ff065e18d431c82db0b2d27a632685e5278e4cf47b8818f26ea4e9419c85e507e21ecc93f93290e7617a42f582472286) (q (ReplayFast.packedGroup 6 0x198c5488639062145a619c9168a91b45ac12d86eca2d717848b5548b8bc652261c2926ea90f16246f352af881a4aba75ac4f31d693a4e2ee8e928b77175c2dd52758bae49d278dc1c11e35310619c8c40a5670384959543f89d650fa3f8c5e70fe14e563239394842b019410a4fd380c63f4aa42c04507860d5c2aa846b06f548961e6803d00ed3ede0498fb69de3013c7bf4dc59b8a09be13792251de137163d986b10e763d946e28352a9070134043548180b60e3aa3fc0fb1fd945ce8b9866aa0370ab49054d65a036184263ecd2918fa05846b2547d80a2022aa15cc35191250ac64d547b82b24be2a3cc15928ef1264a178496a8eb0564186541da82a5072a39c155230e51c631d91a0a8df0ebca36c5fb1a4551ae2fe8614a8d30adc30954678c6618d408d48738a7e0e0c2b2480f8ada159c29f838e9003203c25584af1001203e40784b110e538662c3863c9c2f11342394a918cc6164a530ca61152138367068e171c31502e3318455281551962ba8960a8c715045805461829e046aa2fc2d5154d51769dc8508a76f19949db545b8366470aa2cc5f92896185aa1fc4fd22ed4b267058ceb04d2392292dcb3314113ab69648c4e9d2717d42e64c598cc2316272cc33b145938f67568e929bfb38f492d8dfc99d3391472c826719d138fea0886149c0b027ca1f4dff83820cc2670c6850c25334e6698e3f19c209a47024cd399a609941358cda99a7334c1338dfea8af13d44e74e178d2a385a272c4e50a2d51560bd831e9d6302fc06582c89d5b3ab434a8eb0a8a70c249b3831ea02340448be5451a82a49de22c9276a89f421426b544da2fe1002a25c2a7055a17329dcc0c327715126a089416a83314f42b39419288f01742b252538bc6494a98fd31f09421294564cac90b422572a22d41122014f2631c81e32791510e0db811102b94536016914ca8833d6c2b2543f86c200ca6aacd551a1937ae34a850d1bd535566aa943d82c2315a75ac4151d6950ee1b683fea84b10bc24d4a6194c212aca1247278e4e0b7aa1cc1bf02fd4d0e3239342a86f4b2c8f9543582aa2a9c8d09433856a089aa18c2b90c0550be21683b0a85b0c4418b542b8772323aa14d11f25321852a13c635256e4b7aa12ca451492128452854178c36505c30954238cc6502ea0a863ca573502c63092b91bed50860e0849a9c13396470482651c89507e1df83d918f150763328c58a83726d425089b2a83314f42e890150acd505616b9414937b015c852449f937a277c24f89d6a82303140638602a8175044a055417884a1122a0ac2d90065504e2118448a78f180c30a4ee98152206a6f3c2b7044d30a661488ed095e2aea614c4a9094223ba587c6511dd12b363288c28954b01946f34915959a24549e38b0e95472a942f58aa2a82308ec1178c68a81f417424d540d98fe396c11a8e30a62349a4908c66508ba0b6431e4f8b89e64d227a1c155230e126c22d83b09663476c28481bf1e852c960a8817e8d3b1a749088b2509ea2cc2553c6651f152a469888a6694fb29f45408a99093e2a9a53eca91094a128453e540b9c3e4ae463846cf80ce1b3aa04caa109ea2a9aa03c10d021e18f28d1c431085e468aa02c2d90611500e9fd8e1f047231c2a00c45b06e14ffe41185a111451c460ec8710a7fb140c0ad849ca7f708dc1208c68a6934d24974490b802e0094034806f072a0faa463c90b094a12a4463490b936612c446548f39216129425488f292172b04258890a8abf19542af53f98cc2163a9fbc4992212124a9fac3ed21323efa9f9c1fb163d4fc606280c306954fbe18f830ca3fb10fc22391fca7db11041f653eb88824f7a9f4c2ab06954f9e19e834c83a30dcc0e847f5867a1fd49c153e58eba1d8a9edc375157146362578906a31316944f646f38de6156a85dc6610c7a3b062a28ec0917b12a445e44bf8f9a1f2c3be8ee5231a12fa3f5c6510fd5157e0fd85db0c8642ec22581fb059a0b7c394879b2312157a3ccc1fb0d621e647b282e305be047431193db09014f8e02e90c8a7c30cec84d53df87560f929eec0e9086d46ce2d3894688db16642d3898088cf11b42338469236527562ed85d713a946160fd9184a1770b3485d53db86e6157a7bad3171eea211a2ddc5370b75488e91189828ce70c4c33948b583ee22d2144c06f05114f660fa896aa75316a44d9499993324ea29ebc64327394f4e24b8499085a14229e7c053026d4f3615b9292a793159402e82049dd33ba433653c7895a2b0a9dcc0d70891484e3209212a76f116c31e53b5a4d2159233ac3130ce93e4602e8f91071d470e19a91c3066141063d99040a76310a420053ab8a764dd29d3c2b704494e8e1d583eca7430b347b9538783c24b4a2cac4a90b294e0629d8568a6eb0eac691536f8bc64bea580c5e30acd187e30f8b00a607178c981536b95c217644df46b58d6a284a9b3c1551e854d1e00e8031071d48de3259236a2c319f439682df0c42458299ccaf10bb2270a98fd31f0b3e16844ad4acd959a2452994c4a1094a12a4477531f957e16ac4bb4acd8946129c566531194e2127c528530f859a1954175530d9f623c12548d30d152128b615e834c943328645038a2d093e287a50cca19263e12ac4fe4a1993fe129450c530d895629ea530ca61094a292248ac91511ea127c48647ff8152) (ReplayFast.packedGroup 6 0x244c2cc8910a31b192c32687fd248216648c68b08a4832c2c2578908922712842548912a33718a43168153092e06d40bf42ed859a0cf4176489d8c92193492e889ca2df18bc34587da923b18a431692d48ffb1a2433f86870ff9207e71086108ffb1104855919b1fe1110e40f8443123a129440f864b146604a449e87fd0b3224fa519c12912692476221881f0c9204a44a0489b888a186a221c81f088616742d385a922de226c48e87fd8c5218ac1d5858d0c5a124c2188499037e164c33f86870bfa547c3fe491d8c9224740928a329137207c2ce85a70b5245bc3249259248219fc34386110c564b9c9d185fb0106226a92cc81f0b3a169c2d4916f0c961924326843d088a242c44d9241825228ca44dc62b0c5218b41d584990b1a164c0aa8153113545be3248b198252281a454c5fd28fd22862fe8612913717f492c4443903e192c3248443094a226a221c81f0c961924221889b825228c244bc0f101d60fb2221c81f0c96193425085a10952225c44d851500de207c25485a10c9619fc324864d0d0e0eaca6289172482228422185031e39226e344864b0cfe1924326889b0756531445085269137192c3268514912f192c32685150c5a18a42498499037e18ac44b84450846226c8b788a18c96192432684412989226e035864b0c5618a43fe80db0b2622a23fec06b0c9a036c92c81550ff9225e0df806b0d12192c33f868707da42647f78531122222840418f1c903f192c31586290cfe192432686870c5a207c44d8899162a225c2d085ab16222af4a8e9520913718ac314867f0c921934343862d0b3a169c2d48b1911362274a918ac2903f192c31586290cfe192432686870c5a207c4ba882112f616942cc895b12ee548e1d595218932163424981bf086217f406d951f888a186c07a83ecaa3b192c3268abd07562c42221c6890cfe110c0e285309e23011c788551b875e126aa8cc4e91ee50db61b684cb080d545e12b8f40a2df45bc2c650d9803a4362a80d501232d54560fc86f2aa27179c7c9541d8bce159a80dd41d00653886218901a9bff06ec6ff4d7788b250ea639cd7718e6318a6bbcd77046a08c47034d779bf208ec7104c6b8346069c6bb422f847a08bc635514983be45229f9c6510bb64fcaa88c4512a1f19940aa8498aa1b13d4974550b89d6064aa84c0552149541e2289186aa0b19445475503a33213bca80c05b08f53a4e2a18e929af335e466354ff8216043c26a54fd8bea44eaa7dc09d056651fa10ec2a104394c2620d9308a5af00f41ac92d729f3037c03c4e5ba9ee382c72d822f1c6153dea7b823d0466387aa7bce03046e37da960d2c124cd53d629380fb0a55191632284e90f6553ce00f80889af306546bc54f1931625040fd892e931f07d40fb8a30915b22b44f381f5133d22b60fc81f7131d2156027915a8dfb22b442081fb10a90106020826b0dfa4aca92cd25901b5537601d94dca9df090403e54ed807601daa75c22b044e0bf47c754e9805a04c2a73c02b0721539629e85df2896417aa71c4292529538625c8192a9bf0d941c854dd847601d2a6cd4d90d79536e11c85750d4953663bb84b2a9af0d74209839ca9ab00dc03b52c3883e4b0aa69c01b29a552de2b094b6a9a700bc1c84ecb996232846548ecb19555346027820b040a533e2f385649dfb06c40e74dcb837e3bf26e4cdc91b9553360f382af0449532e97b804f018a3efa7a4c04d1e9153260268136a98f03cc0e754c596522c442508b34a98703f41f08088a54715cc95187090f5616b2a60c00d0026083aa5fc36f09b213542b4836127612b2e56585f2911f177c44742ef80c60194177457d8b3215f2955c4ff2556134a58fc15503091bce58f861d0de552f609484e926f152ee0728fd900f152d6a5a8924a973102c21b54b780ba0832a5ad2d1139616842d385ab138e27144d88fb98756198429d879f26de0e247dc85928d431a843df54b38a8a0eb42c9436f8c6e135426c836f276152c621483fea95b18ec31a8496919b52b446684a1119552be4eb89df09462342a56c4af0952273aa55c0fb0c294f169e285f70b9552a61fe84d2a94f117424c54a58b120faaa51c05d1c094b1603592ff022200ca7bec5770ae639ea32cc29525890bb632c82ed1ef952862ea8b170b962bfaa4fd05d0842124a815c061205552767c78228a937027404c8285102952660d588948dab1064952412b8db21b540955497813a0abc06d549588260d741cd549182221dea7c2c1b102e607227afc1ab02913c461ab83b708d60dda733c0f1083e02ac00f83fe911f14f42e6486f89da3d7a430c0e500f1203635e807686f31d241bc48078a8645aa3f5c7eb0621189e32e8f110c4e218444784af0942008400b866510de04c4406880690df01ac0348317030921867c2886f25a20344067866510c20d2c19e83171ccd21be32e886e9f0b3e14a4854938c6a18cc26a869106615246313864f0cda523e3ea87931f194ffe1f885ca8fd70cec3f54ea382524922453c5771d45228e1c292d8911f1974447486b827205fa42fc4e908e9208e31c863106191fee27684d28c4f208c31392d1114d189e31388a30ca64ffc036806b0cd61f2c77291f309e6441419d886b262e1fea313c85f0b4e189a42fc06f00da16442f48eeb0676523c42f833d10d5523e037806d00d6))))) (q (q (q (ReplayFast.packedGroup 6 0x1b647ee87c6aae3057c0d084432ae6051cab88b7507a62ce2ab9cb3d07a62e8aab8c4432ad60ecc16382630db23f743e38b53167e070c870444387660b1c044804d00a255bcab88b8b08863042ab8c2c5076655ac1638089009a55bc1e78c1b011200643e8906b177d55be5ca844f183d55aeab583cb0792307aab6c05725a955ae1d9864b0c9a0e3460983d5182155a60af81c72acf0c7c5da556580220e6a705cc611c1638c41188c7e98c3559411c823318c155966fb823f18d1558e55f81291405513e7a081b9065d50360e18528a807148c8114df5838614aa6c6d403281931ce9e4820698cb08cc11c8c649897363411c8c4a989b08fc1198c4c98cf1424a2780da98bb31cc6338df518b9520e07b9482aac311ac1db88ecaabf24cc490895298cf31cc11e823f0466319aaa9c5dd289617e430946738cbe19caaa6c3c1076a322aa9dc0f529ef014404454e381ea0232442d1b7071920a626294e2903b13a456f48158052006405f80cb2a9a199c44291cd0bc6207440a82630592554c41482272a76081418b94f6aaa720544428263003200a4aa94815902a032c0648d7b0696545240ac0190052081440a481daa9a168440e555d88a24552aadc6411de9556619c828caaaf032405f81ccaaab027c04e809b06660cdc348863b09b154660949518902b553440a85a70b4220e49b7883a910b553444285a710393dc63208f70aaa708149b75551863e0c2a960d2c1262d553e1c2911caa9b4b44449544f819a032404f809b289d552e14e8fd2aa9308942c755478bba180a94bc09f013a4a5aaa2c0370b6253e43d586c0aa87139c84d55418d063daa6fac239048208fc6fa55398132006404e8029050a54e4105553f9fbe5252a9ec2d50fb554ee066809d01363e9416a943119c20cd26bdc09d01360b547a04d079af6341aa9cc099013a179ca9a553781920d2aa9ac33905154bae31a92ea98bf329c2aa8cb298bb317c62e553381c610daa98c09f013a439aa8fc6390fb5545604e809b06720ccaa4bc5a703f24d969b28ff8a8b30ce413c82ab066a06e406d542d8cf64ebe2d39514a73b0ce49a9825726094d4e019819125fd4d2e29e802f04b60b748b590e91e8210ac0c883fea39b027404f90e8a20b179c1c5934aa05f096c19c8c411eeb0a3407780aa823f0b4408f82e0983b139c3d9494f929e149a549c6890cfe14c251ac497085a12624eac1b30c5618a49738a3501b60ebc4ea93ae946b18ac31482b50572163a4ead0f50b1911960ef9486889f110c6038465205e113c83592be91330e9c24c444fa05e113c0be88992a62057c221864916b22e8c5fc80390206039403b86b70dae47340a248a98c5218bc324920f208e50b244cd53108ca40bc22784430c5618a433f86490c9a1a1c31683b3015228648358499092e10b444c817d16b20f5c1e88c1d182603eca8f8f031152184c46bd0470b1d22760818144913304743458687030603cc943890d01122f3400c805117fe11ac9a988d6904312341f3463f881a0e82232d02f089e110c2328173180d1196314862d092e13cc24c842d08ca40bc227891d038a070c221864b0c5e1a2c324864d146a208431f8899162a2a4c06d8f75220a298c19d832f055e0c4231fc443089e40bc0e181c5123a1194314862d092e126421684f3146a208428f863f0de613cc315862f0d1619fc3268687269217a43ed80db28b2185c82489d48c7f110c227902f0386071448e84650c5218b424b8499085a13cc51a88210c92193427e851f0c5619fc31f8687113a2c1c06d84e3273a516458d48218c9619243268821162a07e44bd482191ae192c317868b0c9a20840fc8899292d2086317868b0c9a2084a4bc0db220a0cec129832e946b04a423244bf8caa48b44234465888619242328469862e301a232d531205e113c48e81c50386110c314862d092e147c27e86290c5a125c279862f0d1619243268a3513e227e44f9846508d212fa51ac6490c5218b424b8499085a192c315867f0c9a1a1ca99889d143e28c406d846b292e0d3c39d879724ea516451a54978c5218bc3459496aa6718a4316849709e61264216862f0d164414a4bc33b0622525c1975531a05e113c0b98443180d54be0aa817eaa5b188c16f51cd85ca0c5a46bd1cd0c96193446b8926a39b192c32691cca9b3536403b531b87be1262817c44317852436325804f04160784103868b0d0e4a1c786828a91c31d3c3ba48db8c5218b424c48d783f22742227c4431786113c079906b038d113e221844f02ce2d62227c44f0c921934469c90d02522382227c4430c5e1a2c324864d205e235c98d88db08d6119423484a511a6113c27984fd11b212fe25f8ff8a05f04a432688f695972b2c1d0444f8d1218a433f862d092654a4293435ba05e525200ac35b089e0052a95c12915753c2e7859494912f0fac44b914aaa530f74609552783522252a92c5352471548e0739224a2e70cf48b94b198c92193458c8ac29a77175c69d51738caa45caa4fd06b123a18a4316949f01b52cb658a9337165951fe252947eaa432b1c99b8abcaa3f02fc0668448aa3b19fc343861120262474314862d1e3a036c2178492a8ff12ac58452e980a2428a96ac64b0c9a428a92ec0d70cfe1a1c2118f1ca4b317a4974506b8c5218b4835518d8c9646343fe84a90942) (ReplayFast.packedGroup 6 0x236c0b38c049633192418f8b648ec709fc1318b6101be110c14f815f245d0a7e324938484ff09fc14f8b190ec60ecc1e6956d179d1d8e58c806f053e2fac13f82791792025404c890b00c2052c32682c50bca2ec45bf803916b6007402b8bcf0ec610bc710948717b6453c5ec8bc72ae60684207829b1f3d1d8e5e4862b0b9a2f749d2841117a60d643b14b5b858e02aa58cc29f086609fc038814b0c9a0b1c5e883c117b6452c1f48bbb1313192c3268b190a2a169c4c44763a97216dc3b1875d07ed0a7e5f5827f04f22f24162826317aa182c5ad844317ba0a7c5d18279013218bc3458baa97d709fc13c8bc9013218bc34582c7058a098c05980e717aa110c8a58ba31757513c3e84ba3979e182c5ee8bdb0c5618a45e8858d06ae474c5d18751044e3f540e9824a92170b1448580df175a400c5af490b92162eac5d68bb917cb09dc91d864b0c9a01741ca4bc580b604e25d5c27f1759242e48582c504c62eaa5ddcb7f1763014c09c4bab807a19245d68bbd20060f345af909d0d8e1aec03b815f2acd242e030862b058a17943058b5b175a2ee48018277007a48ec5d885cd0c162f1414f8b5f0886242c9e08bbb0b6e2ada485c60b178a192c3268263087a4f044858a351776068420b86fe93ab192c32489d515aa25842d38ace97472f6c5ee8bc70ae608e44b64b5b8886182c325862b0c521934162838d07ba16345ad822726ba2f6c5ee8bd1178e0a8c11c930896b7192c326801d20e52d4e1518239209528d6325868b058e1794824904f013248d20a5c64b0c9244dc51a8b53063e05e45d6864b0c9a42040a5803b0c922d4c18b82e5146a0c7c0af81790216042400d82c717562e8c5ad823f18252eae06f80ab16bd2e8e3248b53062e0b9418f815f146a05e4084814b02021a24325864d17560f44a7686b70dae2f947f88145174608fc2aa8975131612844bf4be58c9648a45e14bab8c922d4c18b82e5063e057c51a810b0212052c5d5844317424184a764ba792b612844ae4b5b974e41e45cf4b53946a052c163864b226e2f3401d8b530042009c8248bb508122d6c0af81cd180a2e36285843f0df6300a5adc64d02692d4e51a864d16a6057c09a4b5381ae052c0108027058a00b451a81090c9644dc5e6810b174a2d4c9078bb496a72e74314862f06162ff41128be1046207548044a358c922d4c18f8a3518092d5e0fc8a0696a7057c51a814b00e2192c89b810117ae00ec5a282e5029a060c5d080b702823cc435e844300f608fc60f40b785ca02dc05881a91cf2302c17b8be6968b19249904a35829601c401080270c5218b422788db2336053c51a904891b7192418f8b868df7039c8864393889e2e1a0a5c2c700360e4c04495750042009c31586290cfe0b142f28b450c221bec2fd80db24c219fc308814b0c5218b42c484988df70b14163801b2aea0e4c01686290c5e089c37d8469029a0c34883956e8df70b1401682270cfe1794163801b2aea0e4c5a286110c9644dc01080270df6236c5e3857517a210bc06d906b1759236e162802d044e1bec2f282c7003655d41c98b4511b62d5c314862f16a60c348838b5b0aea2f9c2278b8096b730542278b8c96af192418b8c010aea2f8246dc02d044e19fc308815f0042009c314862d085e036c0a98497038255c40dd90d3173a2f845fe8ba503aa08cc80446fb858a00b4113867f0bca0b1c00d957507262d1430880890c9644dc01080270c5218b446d842f07be036c3fe8153092e55c48698bcd17fe155437d48db858e006caba839311b62d4e00d81751fde2ed25a2c01b0112008401386290c5a0f8421e80db029612624eac9d50ae615d460c49d597d615c45f246fb8c9619243268987298a08cc5f34393858e0b1437d8b5308862cfc3058b5b16b255ec32591371682006caba802f0042009c324864d20ba2d5c5a28393169a1554569895f0d2a16845a589d5159d2d160a68021004e18a4317843d241e0c2c0bc956a8df719343259081167e10cc163801b2aea55ec0a68b3d00c60b9432591371682057c0808021004e00b433f85e504c62d340248b590c2215547108b570356050436c8fdd0df6427459c8279168a02540eb86a703fe0d5c1198b4f290e2d0aabec17916aa113c59d557b8c920c5c5a455798296046aabacfbf166d55ce324807700f2057c11f9384aae30084013862f0cfe18b478e81bf0376046aab5c021004e18bc3168a33036206bc08d4c0d8d9210da519c7fd03992626519895a88872624221956b182630341e18c10aad70eccaa4c64b0c9a0e32607d22b244e0a32221c989076618ac3148649058a303c3058443062e2ffc96a8f03003a5522607c9892ad60ecc325864d071a303a221c2c52ae220543e8844313120eccab98b4d166e4b5402d919aaae70b14ab888150fa255c41ed81a105ca26240ad9575174255cc0a35577863e4682ab8c9890766192c326838d182526264c483d116a30f4c60f498993122d642218c17076e307a4c4c6490772262418b8c0108862d224c4c3cf0772305417288152ad60b142f2844316a6182c3e88989166e0544ab84b378c920c7c5a4498996b6192c315864904f209fc5a285cd168215549d28b510b6e26242d58b3688d31924234523b8062007c91d55758c92057c18f8c04aae70ecc13183db2ae62dc4ab68c10aae7)) (q (ReplayFast.packedGroup 6 0x41ce3aa87571e623e9c0a1800f043141ae1198cbea0c301a407a80daa0a7025414e8fe0a09705cc657503f852a0a6c65690531955403684b91d8a00732bc17d8ca098930e7437cc575197d15a66bc8cad01d208ec01d80790d6e1d3c2b48ca917a631222b4cd79195a03a411d803b00f21afc39086b70e9e15a42b786f9189333042159495196d1be6656823b01d20a6491582c104ca32aa2b4d033196e10ac6248cc083ff03cc8a08c231af208ec01d8f9e809300a40ef8ca70da6079c00e8089197e07ac1ef856918be3fbc8238cb3009232ac0e9900304c607fc37c870f194a06cc98c8cb0a007077c0f3801d0da6022465f81eb07be15a462f90771fdf32ac6538cad050a099411e892a9fb706cc8264fab847e3a1c6114f9f81ce01e2743c0f3073210cc74383e5011a3d060be8cae9d0f014478a8cae9cf303a421c4d79877a32ea67cc2fb195d31261e0841b074116b62b88cb318be0ee48e992550b5930a69ea8088983301ec11c823f1952305697b8ca6981f0bdc6574c0387be53da5f5c0951d0d2f961958ca297bb41946574bd9846e32fa5eacb8d197d05a62bb841b1fbe1c0c1ce801302d12f4e07482a3046a0f049844bd1a1ea2f3e40a8cbe9753133c7a646d381e63292190d05d1949083e14a8065041e1b4c7d081d303b21e241318cab0be60c8419585b3064e260a5a9c57317522d4a5e4d14119492f1e213806f0ae608dc14a91e519563b7c38487bb0be616cc9d24bbb9942123465e4bab89f210e25d4c00100163eaa5d2c0970816412a5cbcca123f640fa5c9cb77195d2e3e11d8ca6971b15c41df840d07423f7c3b293dc971332ec1e18cbe970f32bc5c1c1751703308c5bdc3c519752dde652908d02e6044465181a519624fc48fc4b73891a2dc634a8cbc96df05d46574b6d8aee0d5c20d83a296d728b48e791fe922b245464483c11d4d24561da83bb1929241648a8c29265212c425589048d3b1a64328869c8e6f12a42578b088afb154c39b857c96d346144bf4b6783ee263c0fa8a21144e457450d4b65890a122c7c74b639b7e313c0b28d508afb14d42be4b6182ca059c67c4b5fa1a24c625adc62d092d2a6622c84968297052c2c482b7045610bc54c8d7713112cde19c944e9633103c37d4a998296141c7844a35816e40a24fcca99025227e2466c8cd295d28ce248863c93ab50548d0499782a6060a4c4c15b24e5232e46581210246265a465c8cb0252231248ecd791a05052e2c482b7085e551c0a5439381ce4314a5c414b856e1624217948703d6174430140b7816e052c59b8b3f2afa02dc5a4814b829619241c9831f02fa2df4485c44f177d0e4e60283930297052c32682c721a653240bb8bb491b70c5c5c3844f168922be1c98c0491530ea4a36427f8c9641c20edcb3702aa55ea0b0c01f076102de05b864902c20c7c0ed80710296193413f88a9176205fa454c16f16f909fe05b864902c20c5c18f8071023a54ba05bc64902c20c7c0ed82790132052c31782c702e602dc0e1827f1e81110e04a954a84ff1a2433f862d03264aac48e88a8816f0584324831f02e605e418b82e503b609e413f8263016e2e445c18b7903ae4afc0d081b3242a2e2436c8fd5263102de0b08649063e05cc18b82e502be076c13c827f04c6113c5f68ba103ae040c05b81410db23f5495f81b32632302a0b0c1db013209fc0a5864d058e0b145da8bb1115e236c8448b9d0396242c0b0844108850586285816100761a2433f8c03180a149c37d920b081a01bc600490b8a16058401d8409087e300c37d8c04915f057c5da81db013209fc01d82c7058a22bc83a81b1180a10245c681cc915f19340a581db176201c40c14763803a02aa221c64b0c9a301c1c6922917fd076e0ed8b6508862d742278b70888719248068b5e83b7076c0738443146a0b1c324815f063e1934ab4813511b605845da81b11739076e324864d03b6057c18f813516b5076e22185e50d1609fc0f8828d013a192432682c703b60c7c457813511b5076e221827f0296193413181db0272016c5d1864b0c9219345b78b6916ea08fc2aa922912ea262c49e844109d24eec4bf41db88861794345827f03e20a34030862f058e0b140ed8b8f16ba182c04880df29aa2e5c35b8b7d228e2e4c20e876316f6069c3ca82a505462e245c081b300da47f40e64763a28e0cac9a241db88861794345827f03e20a3404e8071029619241638763115e0c5c4858b250c16110c2f2868b04fe07c4146809d0c5618a432682c7058a1f442c68c0f131210f482781db047e08c45f449898c5618a42c6864d13aa558c6108c170aee2fa2485c09d058e0b14a4f48af8c9a2d94603823f032a076c4c48bb5174a06bc5194763813a2dbc0ca8bbd17520cac0d78193264a300c34486290c5e19fc324862d062e3f6c18892ab208d09fe22188af01ce09fc3b1864b2466242c1628b611632057c5b18b69244a1b043b384370812103c2068b731892482a5b1c27f17ca1d8a457c443115d28d6131922e915f09fc3b182772476242c31585e516c22dbc30585cd115e4f045b648af8c162ddc13b85e50c5617345ba8b630c9648cc31482c50b6e2d9c3e88b6b0b1a15c491388af13aa10f451a4b6796ee06cc0da8b670d2a2dca5b0c14b0ec62d841318ba381be48ba5b0c6490c9a057c18f91ed16b7) (q (ReplayFast.packedGroup 6 0x558e941848f0c79552e5c095470222328c0d28c491952019404982a50042009c0f490670812036caa58cbd2ac610342468cb4aac72e040888ca3034a024c1528c4919520194aa39067004e00840f484091792036aaa5c40f1791551e010802703d2037482d80db084a32e25c0c021004e07a46608b8101ba416c06d8cb908462dc25c0ccc10222328c0d28c491952019404982a51ea63f847ef814f16e632d45b6921d19660ecca3e8b809ea7044c088841d083632f47a98cb4aa5f4a9c1304c4999f231225c9c5830b1618f2355cb5d1c32330420d856f012632fc1e38b930d5553ce0168226a8cb00b48f585c3242131260168224854b3124148802d044a3124a328cc1054a48d2a57c1491e665252a4fc2d902220c1481f546d8fc63282a32c02705220084624802f003600b45ae92df08ba089c70cc5811c3140fe9538da9066d312665482a119620a546568027189200849078ca4989332a41518cc1085632dc2178cb506ba10c465e8021207e32e414d8cab054232c405d81010656328c94886e71fbe35e4624503f854633040f48425207d513e21585c308012dde0d68b7705f232c258cc50d16312eae2b982a3047208643848767175550862db8caaa81f104420d8417197232d465b809f0fa1218611a8860a7ab057c0e7538585724d160f4834a9fdb0ab47f653298f7a32ba7f1c2e71fc60872990cfa70c3149861ec8cbea4ab08e465f505b81ce491a804c3b521e507a69238cbf03d232a411c8ca5036206bc0d98ca1194632c4173905b24aa402436f8f31000a3e9c35e92610ade0872958c23905462d4a955c68d0c354a8e072924685870a64161526180ea01ec07383d3078e32e46598f03196949560d881af19423f14651524797ba308a91dc60b197107a65ee81e8a46b303c65841e99846416c0f450eb87b632fa0f4cca5036632c40da8cbd03d243ac86a41e9994a06cc0d781e903ce0cda5b7cb6f1f7d43ae65d90eb197a06d465250eba90e32d406a8225083243ac0ad8ca0a45f06f4a105225994e08fc65f50eb834203541138225290e15bc1728cb5197e051c1e190a98dc21d641d0505b994a06c48fd502d801a32ac1d1856f24553fbea66809519552f1e17282248f7701bc40a80db23ca0a4415a82ab195632a465681d92152086438487bb21d616dc5e38cb697570a8c11c8409085a10842138cbd197232dc1ec80e717562e927d5c0e720553a1e8ae8cac8f930b940388067081a039c3e486b70d761d3c7e08e871f56328410d8ca905ee48ac6588c5f1955086e1e382390aea086a7d5c0710f921adc3a78e8708660f1c1cc82fb19520fb411c94648f930f04073815f29de01f4a768cad0472329c65481df1f320bec3e48ca09d0f1034611856f20591f2607382a9077e2054036815f081a0b9417b82fd05e6089c658856f035244e46598e87194e53b435b874f0dae1f2400881409d0f06a45ae900d00ba08140808277088632aa62fc1a920a52f760248ca496bf03e483a49c988160d641fb45ad881a1d947ef92a480932f740248cb516be32fc40a80691d0e32e47808cb306ae32bc8328f15003a006c3de89c918be379c2d68cc098bf088ca0749c9995e3c5400e8cbf009232d47438cb91e02419462f817d16be53344e4822927023fba5eeccaf17ba012465a8b5f197e20540349065194e08f47d58cad19720aa4a07404996be32fc0248caf02fa4194653823d195a272417e911a97bb2d7c67c905a809332bc65f8b5f00d203cc0248cbd036a205421680db056e411c0be808d07c21852024c04917b9435634a8cc09e830f84a798efa80932d7c2178049290d2f766608b5f244a1a546584b5f995232fc0798b5f198243546568f41210602347df8ca7076601441198bdca1ab3d0486a8cb5197e08dc079808d240a0ecc1ef8ca717bb317c9514b5f995232fc0798b5f195a435465a8bdd1e82023490283df18be34dc7f750d59e8232fc11b8cbb1d0e32e47808cb306ae0f0c2ba8295240a329c0ea90d496bf32a491782e500d232fc40a82ad01e63db4305826319723a1c65a842f17ba483c8309075195632c40d78ca103b22d7a917c069197e2054156905b19423db4305826319723a1c65a842f17ba483c8308cab196206bc0ec82e716bf2d7c6515225995e0ad417b92b11e2941ae1d983d307620d7c6594bdd885e03cc034809d24e20acc65880db20ea0a840d78ca119460b9c79c86df1f4e2f740ea906b042d42a640a85750ae632d48548cc097bb2f7465351d999821044074856f05220eac5b98ca100c606a490a8ca9055e32ac91087890be616dc34a8cb7197a476478452158352018c17390211fc23f44381800f043d4086004800b204147661d68247239e33042b780950522031424684fd099e32846518063034647646569413276232e42d980e9248d47fe8a38ca4a3b30a4415482ab195232c40ec82e7043e1b7479c51cf9982106c20b8cb5196e3a4c9d2519b99420c1465846d3a3361b4c611519b8b1232d465f80dd00760f1c11f80790d7e45743908cad230b0a4c13282c0a2bb03e4652510d96ba10342078cb516ca32f2883c15d1941421e1498265049515a60d581a71942328c65290870ad2308a869c74f181e3bb476e8cb50ade43465bd83a0a18b32bc8078ca6a0f315cc65f50778022004c0a186dd0431) (ReplayFast.packedGroup 6 0x404010802703d2186465e81ab02860c3c79880dd01ca1af406d8cad00f60aa411c8ca88c330db465c821f000a04546508021004e07a430c8cad0dbb43dc07e8cb1208e0b9c6544619805e087c1d8836d19720f846118cbf022a3284010802703d24a8c120830f03523294658914121ea1eec660436d805e087c1d88115194200840138bdd184647ec1b680b903523294658920f0c3232b21c9c03d07264a2c65b46199846416c1d98cbf204a53ba1b6c02f043e04545ee8c2323f6416c1d883b319420a940808143061e479c7988cb70d7a0db403e85c5a4aa32a2187c02f043e0ec41d9811519420a94080830f02863ed4798800110190c3e08a91fa84970cac655421f800a0b9408a8ca1054a040401680d9018e10242168427084208b465e8cb7197232a40d5809720b60b9c6588caf1f6a057c8fc8ca4800b045465082a502020014204842d084e108465e8cb7197206ac04b905b1fa1001600d8619000a32e410f938d1845087e10f8cad2546045465d91fb061e3cc435e8cbf07b653ba10fc005197200bc30c83b10042009c0f4824b01fa3fb482791ce800b00bc30c83b10ade0454152905b19762f7461186dd061e47ec1eb8cad0dbe3cc42e28fa70d7a32a403b8005043d1b7665d8115061e3cc48fd83d70d7a1cca30cc1150766186479886bd17ba308c36e8ca90b8a32b48fd87328e6b1c046594733a54653bc65f46eb87ba47ec65f8faf19650db608a802d16ba10442078cc1197a47aca3282d917520db408d45c5805a07a412582a90b891b765ee8c230c323cc435e86df1f4e0ecc15286e70dba32b405a824a8dbb0ecc15292550dba01e2373c23510c21b7600282168c3332940248c23061f0454650810123f60512125c1151942018c1528101005e092c15682a905560a9c6608ca9196232ac0d48095061e3f8482d8cb90dba32fc2b986191f4e0f8436f8c2323f644c236ec3b10ade4a241a2c6dd0c31092e010802703d2092a0b4c02703d205a465683451952093c2f6d15d208d1716a078cc10b12089a1a2c24f022a328417381d902d232b40d4809500c60a940808021004e07a418787131fc209442f68cc1055a092e8ae80da82d3045465081a9012a018c1528101049632dc0b48ca905ce0c3c7f0840b082a329465c9147197905a60b4824f885a10bc86a8cbc82d32d740b48ca3022e04645c9824b196e0254017802d07621bac1d98417049e330417291ea849705a46518119022e0254017802d16ba109c1258ca917260ec437583b30dce093e08a8ca103520a9408092890db21b7c7988fd50e6a1af41a28ca50092308c2e28251049e001415e80788b8b16cc2f691a71981092e08a8ca103520a9408081d905ce0c3c389873304960d1415e8fa30e0a3cc49444169822a32840d4833b048e04040b4818b097217146548b6f196e3d342d98bd91d952dbe0808115194206a40b4818b054a025425c85c519520b9c0ec8fd11e720fcc7fb46ab885a109c65e84bb196d171604a82a5022a32840d4806303121aac8338f3124421e2401685c519821bac2b78f09196e16dc2f946eb822a32840d486e9854a04040168fd10dcf0b9411445c5856e16242e246ab822a00b435591eb05b24d82355ccc1082e3c2465b4169822a32840d48247012a018c152802f0dce1ba435d86db20ce05a465486ab056e33042088cb90dd63c0c77d8cb31467308c380d13d197d1bae15b91ce8d57102408a8ca10042009c01681e901b617142c48cc108222f222e2c22d05ca3ce20b4c6eb0e6a1c54373870303b20b9c98c8217057a425208ac2a5020200bc5ae81110226045465180930b8a31240b48cc1055a0adc6568ca9254601943558cb5091a32f45198cb7252210547dd46ab8b8a05a466082b719521aac1598cab03b20a9400d80c5055a32b438086f904311c0611a8b6f18451aae2e2816919820adc65480650222328c1598cab03b20ab465692a31892036404982a5020200bc38087031faa1b947f082510316104c2d986aa82d317140b48cad02220aac1538113066d1aae25c8407196d05a608a8113005a2d740b48ca90d5632d45c9815904511aae0b48ca925463d4c611954b195e04446518113022a0a9401682fb0d5608a2aa5c241197d3d4e2e280c500362dba0b4cbd9254605a465e841d248e31247a9944f997e4ac61ed8cba9ea74ac465f41699ea64a8c9238c4900ca04446518093054a3f842468cb516f605a2624c5c501b203140888ca3054a008401380b1034e069465e8ca5196243d4024920f056a33046118cad195208d42468cb516f64c225c0cd792612308a2e2c1e90b8a32c40ac834a8e23455465f45c58222328c0808b812a961ba42e28431085655a465e45c5aa961ba45c095470222328c19d8c49195204540898027005a2d74388856f225a32d465f9155289e1714655544f834a0a94080802f03b22fac76f818b08261c0425c8cb71faa101c2d98250a2ab07a411b8239195a418461145c5aa5e17148aa4711805e2e04ab195470222328c6248ca902260454a27860300ca2d742d9848f0c7a171438855639702551c0888ca3189232a40178113022a513caa586e9020232f4ab19569a52232daab1cca3080201942d985c70e231c44655544f96ba558c65e8419082a32d465b8a33a89e28caab1cb5d091a32d4ab18413196d)))) (q (q (ReplayFast.packedGroup 6 0xbdc1168edd03a6421c65543f98076037403c8ca5047603e465643a3846a0a54951800503d21aec381807d0dce057c8fd82e502b90e769518438868b32840d48b96868314f42b540b3994a412c40a92a3195a416c65c81e900e20c843e88cb5078e03740358fed198215c482f8ca516be00140ae8f3b0cca124c21d86370b1a23c2058d1fb194220549518cad20b632e40f4807106421f4465a83c7016a02c40598341197a417c211806d195245542ba907720e60e721a0d1fb194220549518cad20b632e40f4807106421f4465a83c7016a02c41a0830f074201b42ba8ca886830f1c3aa87591e621b040a3885305ca000c60c432198464a8c65682ad05520a9c6608ca9195615cc11c8edf0e121d641908cb5078e4872190cc23254632b41568cc1055632c45b98ca123f64a8c65682a919520aac6588239055a33042b980b11fc50c3e0f480dd20b632e440a92a3195a3fb466087d101b632d420f820f06ba32da152c0611dba310c6558ca7012a0a7401d8fca843f1d3ca4a420f878e474a08ac1e900da1afc39086b700c2205406d9047056e0ad46568cc119624a8c120915106820b0a024c0fd1fd9003698a8cb0800b001465a821f1946003420c8413081a32f465b8cb9099e3bfc652400d8042009c0f4800d197a04541078cc10862036c5e48ca5000a32d41908ca91af2009c010820f1982003465e8e21195a0a940248c230df21962152c20f19820c84654800d197a00840138ca50092388461182351959083e652820f022a003465e8021043e328c1878cad20fe32e41908ca9054a001465a8577004e01249058d79184610a4821921d046232dc3ab8ca70f1209dca1085f2841f04540068cbd0042087c651830f195a41fc65c8005196a0c84654820f054a32940248b80861f001465a83211952003465e81150042009c652804920ba308c5e98cb8822b0c846548005196a045465082a5068a0c3c1d18cc10aee485465882ab056232b46558bd917aa3b7c65c87090eb2487c5b68cb71dee32ca187c0d9064232a40068cbd000a32d408a8ca1020202c482d92a3197232b418782ad054e05246608cab0dbe15dc99043a3864232a408a8ca1054a040415c82b3196232ac0d482e720b10d161908ca9001a32f410f8ca3022a32841528101099e32dc04b83450746330415c8cb1035240f21d1c345043e328c0068cbd099e32dc25c83211952001465a811519420a942bb921507f232c42db82b119550d1606c800d197a045465081010162416c9518cb9195a0c3c15682a70292330465586d90eba0e8a190cca50092308c1a2856f022a32840318321055232b495182a5055e32ac04a82b5196206a47f08fdf000a434465a43a3843e328c0028cb50972133c3f28cb6868b0c841548cad2546045465082b5196206a41578cab012a1ba2190c321000a32d408a8ca1020200b45ee8c23078253cc2b783a10eaa3cc411282e5251248d2190c00d197a008401383211971083e010802703d2037482d80db084632e2006c02d068a32a400682b5178e0d14654800d056a045465081ab043e328c1528101041e3f4404a824a841f00b4107400d868a32a40168407001a4a8c65682a9041f083c2b78226801b32c42e28005196a040408a8ca1080e3d7c37087590db60d1465481ab043e328c08b8063054a00b47e89053001a32ac1d182af0ade468411645c5800a32d408081151942101c7af86e10eb21b6c1a28ca90356018c15285c51fa2414c81645c5843e328c08c8b5d254632b415494eb0ade083a203c34519520b9408a800509e6087c6518119005a4b3c1144345822a32841a282e70c3232c21a2c5c5195a001465a8407198215dc1a28115194206ac1528101041e40847e846198b8a32b40028cb5080e33042bb834503d2436a1a2c1151942040415382ab195632c417383451ebd101e20386188dd7057c36ed04d1949101e10f8ca3005e025404b8cab080e32da30cc5c5195a0ab4aa38115194206ac15281011fa20b941739385196117162e2924686db15dc5ec836c8b8b4a8c08a8ca10356001465a82a5046a161637c836c880f10ac2e38191080d0db68a994c10745087e08a818928ce0014a53420f800a32d408a8ca10202008401381e901ba416c06d8cb90846107c65e87e3196d05a62108cb8800b2f74611821f0ade001408a8ca1054a0084013816919520b9c658820f016206ac0d1813f197a3294651842d0656483c6558cad03b208d410c8fc10d6e1862107c16919522f746119255005e009c010801b022a328400282e719620a9410f856f06da2f7461185c503d2083c65692df0fa232e482d8beb19560cac9b0420f843e083c2bf8585005e006c0108027005a2d7488a420f854a4a8c1b6821f0ade2f74611823517d632ac08a8ca1000a0b9c6588cc1041e024c5f245c585560ac46568cab254608d45f54169800a0b940168fff299a08946568cab056a4a8c0b48cb086db491c08a85c523f60db22e2c409000a0b94013802d03d217140628cbf048208e465690471951171611285c486db0db405a8619a89e01f21b6c0b9022a32840809038861f04546508021004e07a436e421f822a3284080802f043e0ec41b68cb907c2308c8fd830f017202d40a18fad0dd50c3e017821f07620db465c83e118460f74659803d022a47ec65f83b31942) (ReplayFast.packedGroup 6 0x103c20e84151972330465b8cbf179e0d9c7eb83db056632ac7d18fc10d6e218489e8035196650545028f02843b32bc0b98ca4804b087405c8024827f0b9400281e902be04fc883421d97ba308c05892a3022a32a414a82350df20c3c65f4025804a01ac10f8413043a32da10fc0b1022a32a414a8bdd184608d49518584843b087c65c8bdd184607a47eb8b7b01620454654829517ba308c11a92a32612330465f82b30aea32ac76f87091f821d6435b839f000e2182012c39901620454654829517ba308c11a92a3194200942b7822d198232fc40a83c7061e106465e821d196243d497c92e6843b08d4173821d0e0a3f0479886b72512000c430422d816204546548295254608b2012c0b1022a32a414a92a3004a3304116c41b06d9009610f8cb901620454654829517ba308c11a92a303d232fc2ba83c7110e3c8c3f68cb7197a32940128cab1dbe3f0435b91fb00f90096a7d85c7004a4ec210fc0b1022a32a414a8bdd184608d495183c1081a1be43524115843e0adc05893cb043e02c45ee8c23022a552c14882b719820abc65582b5196208b41d980d925462f74611800505120a8c35b807d195e32943de91fa854702549518bdd184601840f4870f0e861e540d681a5194a32f4651851f0a1209446d184b900261f9c65b4289856e330420e91ff197908b65ee8c2325460ecc04a8061000a16cc2db8cb7258632cc01e80790d6e32bc65287bd194206a43ca841b274a32d208ac21f055e32ac15b8cc101624a8c5ee8c23197e090408a8ca7211646142d985b70e3e32dc35d92c3227a32ca08ac0b1043e0adc6608cbf17ba308c12082af00da00140ef8115294632cc1e9822d194a451c124422d9d2646fc4b08571196904560ef80b117ba308c120821f055e32ac15b8cc105220364065806d000a32dc2db8115227a32cc02e803306be0d9465a85d3078e258a10fc06d03d2087c65c8fd7196e0a241168cb48513087c65c806d03d21084144422d843e32e403681e9045a32f42118289979e036a116c21f197201b465f80b117ba308c0f4881501b61094660857105323c8c10dc21b195d087e03680b105762f7461181e9197e205412083d901b6087c30c8cb5171a33042b48431085608b465e8cb705ca17b480194af292a000c3ac86c10165087e65f80b108660aec10f8cb50b12185210fc56f08122f7461183d901624a8c0f48b8d198210ac65b90331fbe1d643b286c11cf253bc28593d5194902c665680b1197d086e5bb81ab1941083e15392bc82d353347cc828c81670f047cf40b197ba308c40a80b10ade1e240598ca9080e489c3f18ca7007605a465a8571078e330403c842b0d6e087c65b416997ba308c2e28168816702c440a81e90ae615d46608cb5055a0a22058cbdd184602cc0368ca90472209c05980b1041e07a436e420f8cc601bc03692eb00d60c342c88cb517ba308c3e4923a816302cc05880d1268902c65ee8c2300da32a411c806b016232c41508344816720545ee8c23000a07a45ae821b016608e411f8ca9194e32bc8238f9903be0bf417d900f08120bcc058900d1966083c65a86eb2271083e6588cc1085a2dc2059c21b198220545ee8c2303d20a8c1078ca90b2202cc82780db19560c841558edf19623f0435b858717ba4ac4611420f8546086c660881517ba308c00281e9208e0ebc65a90f9078e196465c841f084632dc65e835d041e1d6436087331f32329c01d82f100f602c40af815c8e672f74611835d041e1d6436083c7102a07a433187330dd601ea32ccbdd18460f1c40a800516ba416c1788ca71f32077c331900d1966196401e87590d823e7a151c81517ba308c0f482a31952101c1549227194e1f8c1788cb50fa2171465c47e397ba308c00280b1265232923abcf8f044d0bc65ee8c23078e00ec20482f08547086c660881517ba308c0f482a30166413c06d8cab06420aac76f8cb11f821adc3ab8cb508360c3a3abcbdd184641ac5ee8c230b0f01f45b991fa81670a8c40a8bdd184607a406c840901660c3c65a87d1085a109c65c8cbd196e0f645d28bab034e06b40ec8ca3049632c2187c3c70d4902ce5ee8c23000a07a4058830f01661d5c0af8fa721da057210dc81517ba308c0f48049055a32e406d905b081210bc2158431196a32dc65e9033012e1d5c7ef8fa70b0e1e248a2803b194e489c10d8ca88f132f746118239047e32a49138ca68b0f07a440a804919722f74611842b196e10bc65a90330eb21b043ab8fa71fbe025c2188cbd08120f6482d82ad043632a42c387330dd601da399cbdd184600145ae8003007a00ec6598ca71f32077c80682e5060651b210dcbdd184607a490b821b21b632c2374c0511f7d058604491d102c11b7e07b8f408cb310341da90b48ad30aec660842b196e10c465e8d7906ba025c033905b0812077c0f38ca719560a4c7de85ed0ad1186665692a3085e109c6608cb7044e077c0f38ca7195608f48f845ed835606b48cd45c5828e32f4207905b244e329c01d8cbf07b208fc03c86c10ece10e42868cba828f07a421681470552457493d414799760f5c5ae8cad091a2d9465091fb0e661adc36b8229044e0b9415a8147035232c2203c1e90bd90a9600282a519421ef465242a58d6e1c3c2038cb10dae06a497180dd018a0a94116910d1791101e0629051194e)) (q (ReplayFast.packedGroup 6 0x2f74611800b0282068c0d58ca3197a32948a0807d0d6e3f040028cb517a6330498a82e51f46092a002c025000e32846529141035632f40d18ca30012030405f8bdd184600145ae8485043a087c1c98cb2843f01741af803309163c9210ec025194a45045ee9261184501f60128ca5228203745ee8c2324c201f20a0c115195a001c6508bdd154a308a005c09501262f946554009804a031c06280bf0e2100060128e8700022f746118009047608d40a08ca703be32a2004c02501ba2f746118061000e328465881a900123f8438186db001632a417381e7001e4a22005c00117ba308c005803b194e086e0ef802501630314112400b8002001c6508cb103522f746118061004a037400487950d6e0314652914125ee08746534009800232c40038ca1004a03140608005012a025c0058cab196e002465381e1294632cc0a080b10d6e3f040f392f71951079e1738216828300940628bdd184608d41128ca8816300945ee8c23055e2f22004c001000e32846588bdd184608ec0048ca905ce2062004cfef000332c401280b11952086c0a08cb31792001404a8cab03ce025c65b80250182528c653800900020b940038ca1022a32b410e86b70dae4a2210ecbdd184608ec01280dd24c201e20a0c0251d0e086c0048007194206a40128bc905760b940038ca1004a2f746118433079a03fc10e86d70282057c10f86c10ece39e428581ca843f2f74519421d97ba308c35b87008437001c65081a9004a03745ee8c2300c21e5435b821d022a086c39a8cac843b2f24012421b800e32840d48bdd1846009406e80c1017e00145ae8115195a32bc17982fd03b2329c01d823b24c240aa0ecc1df201904568ae80248163001c1088790800f00948ae8cbb17ba308c8758007196a123465e8cbb17ba308c65680b11952009406e83a30eca045465c840f0a1a10e208ac02501f63292003ccad016232a414a8bdd184608d400386b70e9e3f045c486f90432004c1cf400797ba308c65680b1195208d401280dd000a07a4003815d02be2e1c03e400797ba308c65680b1195208d401280dd018202fc0028b5d05ca19940038cbd090e32ec1e283f900f201f4653803d05123c948068cb2800f0a545ee8c23046a009420c8ca5228235e405986e7000e449c38440b1800a07a40588cf902b902c601280c516ba05540588cb50912124494940b182aa057c656802501ba03145ee8c2301621adca6e8c14816305540af8cad004a03740628bdd184600143a78caf0f7a2e0c97b80ff292a329c65b823b29ba0a942b783a12436106c6598cc125861b4c2e38caa804b009465a81d9016210b410d8cbc8163093c65881d9043a009465a806f17ba308c0588115195208d40f4822d1942068c0d58ca3197a026c87a821f198108b61168cb9043a009465a8115195202c45ee8c23091a32ec65e83d70a1a0e8c3b2839c849f076401282a3196907661168cb9043a009465a806f01620454654829517ba308c11a92a3000a07a40ec8cab049e32cc01e83cd055e40ac35b809700163f0465b8217084e0b948f28cb105ce32bc650908d1949093e0ec8cab013a08b465c821d004a32d403780b1022a32a414a8bdd18464a8c03081e906be093c7f08097196e109c8f280db19620acc66091d9022a32a483c8886849f0764655809d045a32e40128cb500de02c40f482c3049e0ec48f280db19620acc8ec424f8e062f74611806101624a8c10e811519520a540128cb5084e32dc04b86cd0dca08d406c81d9195607a41278cb106960b9419582171946003c355818a849f00941278cb483b308b465c821d004a32d4058811519520a545ee8c23046a4a8c030809503b22fac9108fe10ade1c5435d82af19660d7c16191bf253232dc66085b704a10b0e5ee8c230162045465483b307450abe01e83cd1f3d08b610e8025196a01bc058811519520a545ee8c23046a4a8c03081e9084208b465f881501b60acc6558095055e3f845f586bb0ade44f47818cb2855f08b40128cb500de10840f48cbf102a036c15c82ae845b32fc1168cb7012e33040128cb508420874058811519520a545ee8c23046a4a8c03081e90ae61eec65882af22a23cbc19e871b05850abe65882a3835206b45dd422d998208740128cb501620454654829517ba308c11a92a3045a32c415191bf076632fc1a28b53091a06b465e42a38ade04540128cb5016233041168cb1043a32a414a8bdd184608d495192151942123465d8cbd035a32fc1ed8b52851300140f4815f02ba0bd4657422d804a32d4210821d17ba308c0588115195208d40f4821f8f7632fa10ec025196a01bc058811519520a545ee8c23046a4a8c0f48409043a0d148fd8cb123ca32ac10f8cb9045a0a246608f03196600f403a86b7197e3f042b98ede843f087c65e80b1022a32a414a92a317ba308c11a821d068a32c40128cb500de10442058cc1196e027c87a428983d2009465a806f045a1024058811519520a549518bdd184608d410e8345196247948e7422d843e32f4058811519520a549518bdd184608d410e83451962009465a806f17a1087e058811519520a549518bdd184608d410e83451962009465a806f03d2103c20e84151972330465b82b91fad08760128cb500de2f7461180b1022a32a411a800503d22d7410e815d05ca12242468cbb197a) (q (ReplayFast.packedGroup 6 0x3276345936f0a760e0ca038b52993345ec101856c991f1fc49da4c8d8cce0c5a642c06f07da218a46cc0cb282a2362641c1390305275604984bb082a02f2481cf5b178923663328fc313a9092e12589030252236220bc4171fa131f620586fe91a71144782813a8247234c0918121143d15f6329857c98cb1a143478c6498db18e416c93b498cf4b4418f4b0d9612175c5864c65a092184a1a6ca83297a27ba150c6991fea0d3214ec2a1053a3872626c31f0e35312e8a5828498933c0c97c4c43862e363261fcc670c4e4b2a614c12d025e00ca611cdcd1ed11f8e27687e2801303ec00441e78542079a1dfc3bf2a993066326955c845f08ec1174c1581ca53ba607c1b5221d2fae20893dc97cb17749e24bdd89d245c20cdc4e703352f6611a921897ab103480442898cc20a22104c27b04112f4e07a8c2897a305b47a44bcf83ca52da5e4c0df29a92f1e01b94f897771984a594bab82c652625d4c4ed22f12e962ef9102972f1774a7e4b8f88a2540a5c6c0f122952e260348ef08ab30ed42ac4b878d3e47d2598c43116612e0e32391609703058ca1e4b7b8cca4ff25bbc53f231528fe16b8a3e96e713a49dd419d8b6606723c7c5a50f1d2dc695d889496df035c0e64b6d81da452a5b2c6410c8e28925aec3dd21c11fee22887fb03252d4e02c8f7e954b04c409a805b0f6928ce0bd9482942f015c1b08390940b33341358d9692f306e48f249158566171c8b349138c664a820ffc1ff122a0f141de83b7190d07fe0ff891307a20f2464649139d3a0f5c64241ff83fe3a7a484d2db1ce9237e1af8fc690bf12bc42f489b92f2169c589486189da09248bc485fa91e19ba413c5e31135207e9688316901b04bc1c3847e900f48ac19747ed86fe11ea3f3c3ab0cc2114424947e58c824cea3f1c7b5258645e2004c42500111c7e8cc84510e3e04ea3e4c42f0f7b0fb40b8849a85fb193417e47bba4b218520ffc1ff1d791e6e92b90c88f2b04a442f47918cc212623c4cf3d02b905861f0842101ee01a415494c302c230a400c8661241e4174a3884968ed30ce41474757903e186a39ac453101219348cc84fd287e44bca81810b23e60d8496184950a523ec459382d5140a46fa399d14d22691c7e293930d0a551c7624c810927ed19d632f86748e370c2c18682b50ead1c560dc834a8e2311448cb847b00b60e44017836506be124c24c81bf02de05746b6927885d73dec17547078caa1c163208ffc8683177c1a04437881a10da2adc6470ed219f43cd872d0ab51c0e2ed81fb0f2e1c942add52d0ab51c06012858e8df3081c10585e520311bae3df83168dcf0f2c2f646dd9dd64e4a302c6090c091b4e31c82d905ae49a496c46cd849e15347b1928c8d571664329871c8d4b49cc93681592401174e2e9896a8cb302841338dfc8c33031489445ed8aaa2aca2e9d01d12cd17162e281230252237a2e2c909024228722c3c0ed015916163a886b9073602d403b45699e120f9c203c41f07fd0fe620a91ee87470ce412d934b273d0e7e8379431065d0e7608581af03250e4e35191c086db072c6df434588564a52190c04f01150c3e2f0825b2ab10bf635191c485e30bc471d8e1b0462327a178cc6518da08fc6fd42c38586313462542c39b36316c1188da4855f1774a7e8e931e1217220a8c15105aa352a152c5f5100d0a8e2fc90f0851315141d6858c849f00bc6b9424b8246048450b422d9226490210fc09f08524822002c00519c633541328cdc843b06bca63421b98fa086c67d8167187d086e0b28163186108666f385cc842f3b5c74c86951da5085664c8c9d0d2a320a0ffc915079a323a0f4c5dd231e537c2e541d580da07620a3c5e70ad5050697294be827f3c9c7e641158bbe097c934910280fb3c04841861a80f3178412d85d0804b18e43188308801b189ca1b400b881e06b43ca400985724832003c10b032500160028e4104d2381a002c26b04ce3802001d0a5003e4f02000cca50002009407c8cad052e32c41498cab0532330414a8ca901762f74611800321a61ada001c02501f232b40018cb500020a5c6588295195207fc862400380020a5c658829319560a6466082951952303c7764001800e009406e8bdd184600040048003194a45042078411000a32f46608ca9068a0032001c115195a2f74611823519520454656800117ba308c0018b8e801300948ae800105ca002465480b9000e328401280dd17ba308c656823523f61c1a004c025179200160028cb517ba308c2078411197a33042c48146800b00942068bc88007077c01280c517ba308c11380032a9632b2001c025018a07a407e940f1972330420685891969000600080051952000c6078bdd18463e6c9124003800a32a4000800302be32bc17b83148007000c03e86b70e1e001c65081a3194600040028ca9022a32b41958cab218a075c843400380020014654800b000e328401280dd17ba308c0308fcb000600ec7e98ca705ca086a002cbdd1846001465381d5004a0374000800900f21adc7e08217027e1c3c08a8cad210e32ac10c80071942002c19582150346328a09fc005194e075400480790d6e3f0410b8001004a03745ee8c2300c204fc005879480f300146538bdd184600ec004802501ba01e46529261228100160038bdd184647ec08a8cad001200040038ca1004a) (ReplayFast.packedGroup 6 0x17746d44495892a331463694cd05e62e4a662c58b0d0a2e4c7b582f3062d31b62c4849504fe00747e4807f003605d42c58b9305e62f4c24b82f3044a0354199819309fa504c30a4c5f879e174c2358abd0b4e2b0a24ac27f003a3f24345862f065e4a1c345862f0d0e09fc00e8fc9003605d42c48c5f1b520cc489d877b0929317e3458687016202dc147427f8b12022407b80f50c29043e058805107be0d7c08780890116031c0bd81450761043e1ef835f021e2f4c13f942885330994668427f84fe0f7c0878bd300a202c4034835f071e162c2c492d508a205140968f8f0066381404e8099102a4a5c1428005226620fa13fc3df28f905161c791970d1a4bec1c8410f80a20f7c044835f07be014496a8069017e031ca0a83b10442160c08c40b180d2013c0ef827f021e022405880bf018a41440a2858305320d7c80d414580d2013c0ef827f021e02c404480bf018a41440a2858104160a6462f866318d70b548904c5f8706502a0a2c04f021e0224062905103be051405844cb899610a4a1d4b7186720cba44ec66509324be431d81188d93102c21a86c901491e9e2f290aa8eb313bc24145c988aa120208cd3b72035043e08781df0232172414c81df009e01a48b18227029a082c065917b29a1172608781df0b920f8431fd2f929a1172608781df07ca521c30a8299244d1516614847e86f711ac023837a88c318f4221c4610885117e368845b26d9110e22f80328533013c105853b29a1076624d84590a1104660278fbf018a414408781df02321604a6841198232532c0278fbf018a05148284119809e3efc0629051021e077c2c194d0821f04640278fbf018a41440ef8443009e04647df80c520a2043c03481df102a532c14c866304fe48440ec44438a76082a14cc2d91dbd046678081df02321e9c6f386148233013c0ef8069021e205408c83df028a3b2c934858104fe48420a2c1df1e8a082a08cc3df028a077c0348118828b043c40a83df03be013c0348299044a458c15b814520e10a66105814d24d104667708790821f013c0ef820b0532043c08c8443013602642a28cfd1a9e06546624545809e02fc7df82b702aa4bda221c299056e4bdc0ef804f04fe01a49348de70b02484214cc04f04fe077c03484430532089c065820b0ac24c42221c1df22c60f7c027820b028b15846914119821e0f7c78083b303be0464a668f99044a532c7cd9163056e057c0a28de120ca39ea0a2c56f00c60514206863f07423f7c2218d211a4e15146974443aa4e373c8328e6a828b350474d8ed92a4e106c8544119821e0f7c78083b3009e09fc0ef806905ca04646a08ed51d7e058c44e820b0dc20e042b18759292a3b3404f8e0518da172470d8f45111e4c2c113411985ca0f7c1d981df009e01a408c87a72456089ca198de70196031406c8fbf02be082c1c0888f24d2100408081451d8e397c7278e95082203a40d48442828b051420680630dc21b6c3ac94951ca6398c74b854581d2317a08cc3b30ade151408c863f8dc21d6431f411985321604172810f009e09fc0ef80691e722dc4902815f0416227408c8d0096e334446f6810302c605122a2c2990b02088c2b782e5021e0f7c1d9804f04fe077c0348de11d8634e4079906502c6082c1c0856318d604646c48b7103463f1437087670eb23aec205854496e3027c21583ff18da38ea2a2c1031d86058c0348ebb16e23b142188ccf036a453c2a280e319dd333e78d953319dd2dc60b18b7082330e0404d92690232508a635c38102c6198c09e809d1c6a31b493494231d760c2c08c840b21ea36246358ec516e312ec2868b708a8b18fc7278e951d76102c22142998cc6043c1ef804f1e8a3acc2c6868d0c6e151423e8394821f40d4087817b1b85043e1ef90351bc23c046f4840d009e09fc0ef80692106532c7df90931b660b9405f80c501ba333c82880911dbe040416c81090216043c6ab8d7f1c32068c6f982991fa13b7e934820a9d673acc7654ed3809e082a765c04f20e13ace7a283df24dd3a9608791349d3f01e4215916a9d3b01541054e99888e185a743c5e10a9609642e64e7982ca432a725c33904b64282720c193066d38ee0368033044e089423092369c3710ac6f3929508c238623fbc6850fed172604f94cd2456198ca0a85c9080a527c0c884610235381e78c93f89c030274980492b81ca09047ec913c924724ac4938375124533e629a81f919f1115e22b8ee7270516de7598e4b0b6e3a9264fcc9f1e3137ee25284a1136902c605880889a4b01441ca4d1f8002347c1338d249b4b13a45714d79a5be470a6b9cf33215925264a4894d0942251a64cc5e719321fc49344d6d84b6223a6a5c6350c72163a69dcaf90bb6272a67dc5db296933e62ce855c85d70bac1a74ce382e6072a66ec6431a753356228847b2a223354a8346e38c821b8a66ac35f285d330618f8d02997f11448cb951118520d7c23d4cbd81e641b265dd4150066152c93c4cb98032539a65bc6530b4219aa63ec0e318f932d6050819a99670c5c0c04cb188560ffa3b4cb8d0ed132be78187b8995b450c3954cab8a062622654c2230bfa4fe2653c34f20023fe264ccc990ac9329609a8b8f0261328e5b08c2c990700bc00f81388043005c0108069190521164228ca18b4e16ac53f4845908a254a64fd42f25f1)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x33461b9811d23392b3e2d08ace8abf14dc2af4ccf88a22f4a552d4ff1549332e2718aae997f139c5244cbb89ce2ac2650c0c51e1d327606380d7038d3266792935c8b6f524424c400d801a16da15ac00d0569172600685c8992300347004217801a085a44ec00d113911860068460888700342214119801a04622a2c00d0a89117e006845e880f00342034c8f801a32fa646c00d19752d4e0068b5298cb00346324c29801a30a2642c00d193931b60068c9891b3003446c4c67801a35e2631c00d191d0026006800892f300344bc4757801a1d5a08ac00d02291b4e00686d2843f003410f4c5f801a3b025e9c00d21751a9600686a4854700341514b69801a3f5a5b3c00d20192d5e00694a2809300340244b35801a5162584c00d27392b4e0069422958700349a94a05801a45ea4ddc00d22292636006925c92cb0034a724961801a4c123fec00d0ff9249e006918c92470034710487b801a381243cc00d28a121de00691fc90eb0034a0a4863801a4b7a42bc00d25fd210e0068eda907300349cc4837801a49a2417c00d24e120b6006904e903700349054803801a483a3fcc00d20911f4e006914e8f6f00348ac46ed801a4172373c00d21e91b7600690f68d4f003478e40db801a036a21dc00d087500ce006803288ab003422a4627801a3b822bdc5db136115de2eb8ab68a23176c2eb89ba8727169c2cc896085a3096c3768078845f0d8c26940d395864f6c56940d1801a110ca548032819f02a431e40c183220dba054c00d1d7101be4fd8129155901b635187b680d703f4823406982423a8202fc4eb0725008627691a8801b00840068c66804710341cd401789720ffa006c01700de01a49f6800c802f0084060831301524e4c40d8843002e02a40fc887503ea20b42f381f10dce01b40358069045e507497d86390c6221dc18885a10ca6144200bc0210182210c18993930152206c17280170046189c43b85a1196e194c3e687d30f2e1c943d082df0c460b2c16782d100be033c10280d30af203442bd40d38bd217ac6b6887881a302a443b806d0aee1b7419d9366819f034c068806f00da01a47098df925ca15dc30182f080bf02a440d85a110861fe4037806d00d601a402f8017004621d41058cf91c26318c6fc8d5b007a0d5c06786a70db23d7a313c0a900de01b43318a91256e150c43a938f0b4e50b49eb40c18152189c06092d110f51ffe1b987b48fef43945e44627804201bc03483170ce20fb4220862681833234010c0c1100601a40358021030a01bc03580690936451c1f640cf8aee15d49a440c180d601a45b180cf018242da010c7f700d601bc010866525990086417806b00421fdc03795108fef02a442b86e700d601a43fb87ff043604746a48842905f01ac03487ff258e086a3fbc0a910ae01ac0348183023a1f849c986550dce01b40348843059a3a849ad93fb1dd11c3635184410c2d1c2e27785268dcf0034431806908823212340c4ef1fe1162e196863c8a2b14542c58b350b522b522c5c5a30b3a2b4a28ac9651316166c4c644958c7218d431d8593279a43e21dfcda1077e3242203c64b25364452121c6110c26090c26342b58c9a501c23b8b528487031406c84492025043e2a081df0acd01fe03f840701ee043c0b0c04d0111043e03f840701ee0ebc2c58589021e02c424a817102c20ad401480190132032c12142b580fe12541d784070a2a03dc03482b50b6f088c9069472856b01fc20380f70112007424a81710a2a52b42c5849708ba2a64a66822501aa0ad47204515880e03dc0da90fa892b01fc20380f7075e16240448019092a12340a990470a2a184c346852b21c114563518448892b01fc0c044078b16162430a8bd300d203d41d782a9011200640a880da84ff332c0ca8d0a848b1a1c33f861084874e0403481711e6a4674121809d013e205494b8285000a20fc41c882f106e0dd42db42438066036c22e9068842f026c9a0407f80fe424418b407f892a18ec13f801d1f92162403f8217065d01fe2c4807f042f1a3c19c87f680ff0c4c111849504fe00747e4807f250e05f40bd85830b1202c40879381042201c410b868d0a2a0a3c15d919d08b21214121824512ea256c4bd85a50ba63762122c313048a24d449e89410b4a12946f642458252344c68786951a09090e34686830c2213749c09395080e090c122870b0e1a1f5c7fc868084871b9c38582430c1e2be42d48b568dcf4e543078681a9421eca307c5ab0b4e2aca28ac5890d061a341648612842f0c4c111863b1f924a1c0be817b0b1202c40879381090631b434082171b520b24198913b099a0fc426885150d46183c3738b671b1e0af453e8ca113f2345a373c6e71b26366434a8d9c8dcf1b9c5028db08dcf2da450c81fb266e25d2307cdf11be61a546e745158d460c4c0be85151bda37c4373945713991456189817d0c1e1454373cdfb093d183e49393a913a114566cb8dd5124608f46d842178d024a1c08784830c76160c2c480b127020a3c351860f198a172ca9784cd161237b46cb86e71baa155428a83cb042d1b9e69f86e71a612c2650c8ccf19de317c6cd8d111bb2174c23581f91611317e6688c5f2a560f5475586951d2133466688d2d0d2a34d2677cdd71be233461e78ab0999f374c6e48deb1e8e37c2662c4271aed31b631686931062) (ReplayFast.packedGroup 6 0x1ecc7bb8f710fde10cc15d87ba8e0300343804a1b8bca1fe430d489b913616642d3846d095e230244dc89b095e196a4afc66d0faa1e4c4af85170cb5257e28b846c9153128445494c4922f16642d3846d094225da489caa90b42254a454c5a112e9196e32d897e913722fc2d0891690cb2bd42d0896a8f1f41ec380c5990b4e25b232dc5a11651174e11685a10b321cdc45f43938f1e0e4c3c78acf12bd160e0c08185009a4e3222fc5fb075e1632183c63709a5088e351870a801b088c0068667060d0ea61c383a907dd10ee326845515a50ea6026847e860f20541d58d3108a20c7c3c8928102b60ea42fd85fd01b60c0c9d180f30d020c1a1d4c45125020eac3c88d310e02348c6eb84410b050c0e21e844501b5088e006822104450bde18481750621088633188150756055421d934f0da24be422e845905ee2a447f58221036a117c0408b25178a0faa111c00d0cc6088c21e85fb075235e42c1858c8447226c00683ab044618ec1818790844700341d5889b0cb6174c33188a91226163411186630cce0c7c18591db08b21e42111c223102a056c24380db10ca03d49d14913913622a42c1800c9153003444d82230cb6198c3338815088a036c0ad81c12aa1226e32d8663001a199c40a83ab0b222a4497585fd1b12036c22293ef075620540ac909918bd160e2c1858107da42647a886148ffb1a3c67047eb868e0d2406d465b801a0eac32d87b91151196e00683ab0cc61fac32d863b0606127232dc7eb044200343fe85810446196a432ce1910731a1c33f861a8cb70eac40a9281093618b40ad81190cb6036a3fec00d07562a523f5c00d07561ee4548465b888a42622e9c5d30019187e49985a713e9174e220881507560fb41f287fd2132349484080311776116c44e830317a51626a8088388aff1a8c34685190c211546a7b817e84870484681407f850e3a74145406b887e036a006c00d00d617a41218acd09e6199ca83831f12260db2035c00d0cce0a246cd806b1b92541a035c24322fa1f5c3a0800d0512366c3338dc90cce0c7c42281cb0cb60d3a006c00d09e6090c03585e9159901ae16a800d0cc60bdc2bf815500d601fa17bc637090a1632035c791075e160c035863c855f199c10ac31f06d901fe00682430cc6174a006c2d5001a17d42f482af048601fc2c4926d089611648be87cb1dca1f343b686410c3e1ecc10a846f27661544513950d1441085644d8b0d0bae5434581407f801a17a412186630cce01fc3f5831080ff05546cc831f180a364a035c245102a1a1c33f8613146a01aa006c865051220542bf81552a36126c03f821505ee2c7c0068803295508562bf81550512219424d807f04860abca8d8845071a08540bf90230c2a0aec8084215a29208522bfc2430afd21961218e0702aa15fa157c2af0bd2090c2bf81551436126c2c48864943713cc566486582aa17a4a5693670fd70cec587460f8c6e160c24e42159c7a08549148e0c855f090c331857f02aa2a641578a1b1666183c0aa8289102a374c8c3849b2a36381c225822300fe036c0e18b25023a4642157c663055e183e28085031b9e088c2e9c5911a961faa157c66302aa2a6415782890d4620546e9849b2a36381c111807f01b6070c6fa817f09ba04749bc8865263a226a2bfc38d0cce0c7c738860f0ba515de2bb8ab28487199c40a8da9174e193422882431b9237ac5dd83072a2215fc6f68feb166206d416b88750a8a30a40288b249bdb19348d7812f10f10c1e32684511bd60c7c1834deb8b1216043c8815b060649dc7f5430788a20c1c8ed84ed235e4efca808de982b204c26e4c815051237a40aa9511075e3724111822100fe323c614817f103636726e4c15508a2198c40a8dc927f207042a38c8f09da4f4a6f4c28908a2205418f87011bae1e441d785831bd21a3434184ed28ba18426f4c64d2a022b4a6ebc2210512114440a815900665404346868309da372c30847018b22352c83142439b522e9c228864d0cc6199ca838989092e124c18f81590e02090c2bf85968e03198c18185830c79090e1d78451102a4fe462f870101b6540434686831b3a0b1c1214701818a1c048708614974f199c6d995210b4e2e9a6d4c8151b5213bc8cc8b8f185e0e4486c8c8f049d37564cc87b2860f198c1848307091a4baa489c5fd0bf620546e980db02b632ac24d85891225374e35190cf088e4aaca7a4dcf8d4620543db80db0c22071434685309b93352c9b34da99b5236ce2d585a5094a25d26d4cab30b4e25626d0cf6d0a61367634686830c25366e5c78391185d1fae279848d0fd5366631b84891521364e896926c9b1f2d4c2404d898a06141c5984d7fa31227d26bcc5fb07521642513c9ff0b4a289a50dc9fd0b4a286a3cdc4530f35356e0ac889c8877055440a86d1075618dc9a78a910a06140411180db0876020c9d1458f8c6e163a6abc37f18511c0633182ab055a1c026a7c22115211e6e326879a9a6b0e1c88e4a7faa8629fa698c3ab2a2128be5888b73145d34be19c948c9a5b4e0c87193e69a4f139c4ff4d2188b62f4a68bc4e91559344e1b98c2e8e3f13bc38f4abb89d2139c55d4a9989fa2a62688c4ef0a55342e1fe85ca9a0b53349fc460182523a822ffc5ff0c02036a680c2d5037e06ec81f831099fb4dec1884cf98dda1d5a677c4e70e09)) (q (ReplayFast.packedGroup 6 0x14046b2414d801a178c110802500da1a8c22090132156205436982c919c6504417b92e4804b0884351800d0bc6199c40a814d09de21cc3b488750fde1fc422a88f308be186c308831f116e0bf491b8de70bc620543fc827d004a159a479cc2921f922de27784310a4d1fbe11086a3001a178c22f90130c3605342778da08ed3006c1c58769161d117e110800d029a117c3f7889d92b2203e2d08ab48ed321cc32588150aca18dc3188d8e8a3b280c098445f887e111c40a853b1952036c144c4511955083e3d985d92969053600682210d46178c14487f106c6117c28e861b0c220b1c4078203041e05347ad90c310f643a43b4414d851200342f182210d46147440782030c22199c22f87f1113a20542b2814d23462812407c2210d4600342f1851d0c220a2422f83630ada4b9486187699aca10c4936451d84420a24333800d08be178c35187f1113a0d8c40a8447087e14743098769040643340a690c3101e2dec151480fa0de54d20a6c5e3102a15945d28631140a50c4a028b25029a0c7a3b4c7690ad91476110843f051200342f183630c9620543fc880f04fa14744c4480f844210fc40a82890ff2003422f85e306c615b47818b7a804b00940de830a88bf00342f183630d4614ec4c0880f08be46ea407c00d0f3e0d7c7a285fb102a2dec3fc47ef8b56167c4b64697888e10fc8894289801a178c14480310fdd0a2600685e304422a9c1b186a30512184494c89810a7a3594280926c851300341108abf0bc61a5c9a382890fdf007c102880e8513199c0068221157e2a9c4c0853d16521a5c2b086390bc61a8c9a3889d06e6056c2238815087e036c0aa88b711822c2c62e89590b3e12c42e282888d2f056c2238815087e036c328800d154e055435185e30cce19042b28ba50c7214fc2a0911f113a2c2c30985e916521ee42798acd0d2e23cc46393070fdd2ca668b84e90b3e2b7a585c2ab15df0c7c79e4abf801a2a9c3328abe954f4dbc7c9853b1301117e29d8ca90cca117c2f18815088e0d8c4c080db075a2dea54acc490c2922f6325853d24210a2632082890f9a45f210cd22b043122ee40a8837140a159242ac5f725290bde332864b102a14f45d2921118c618f41c49419202a35dc21585cc85131db43d9847526d508861108289001a178c33382f710aa228c31b863111762a548cf48bb902a1b4c3258c4c913b089c6f38aee90ab088417b822d055d1abe2f188150ada518c41b422d845a16843578b0b095e22ea357c4a111790bde144800d0bc60bdc2dcc38516510bde144800d113a08840068289102a1b4c2f1864b0cca055463282f707120e042b088790b7231b43f88d4b08ba1a949b381c127a50bde0068289044231942f188150da62a9c0aa86650c9615945d286370a7e150478c840110aa31b419c82030d5e0bdc9b3810b2862070484287f91b392156332873310aa34c2632c155102a1b4c2f1856d0ace4b946248f191aca25e43428c650b71227621e80d701b220542f1864b0cca05541d3889921324d3c44e845d08b210c40f790569a9741449158de7244e03143fe8b6e98cb0a3c1468dff058e20b24bcd14b01de38fa357d4eb0d5e031405546af902a53ac9158de7244e0354632828a85ef461c0a68815023634c40dd80831f2a02c417b87f912f20a2a2dccd4b07020e2440a86d30c9619940aa80c1229a1ccc2b0901503aa21e49b387eb068e111404185b902fd03061c485e3102a159c9728637140a31246b286af0d0603049e94d4b902a178c32585651a6e18dc318853f229a1ccc5c48d3182aa461c1f7914702fd2c2e58585a112e51abe06a9029278d11be8c0846e8443088400682890bc649bc9b788150da6199c3574ce38bc649bc1c4936f0cc60814087926284430a24006948b044133861ef80b125692b2699c84a126d52afe2f18363159e126496c835f1301280e33294789303178c96c90ef0acd0a261448667001a178c4c0887314060c7c2289187285e543a501c289140622dc0e58dbf095e12c45644a95821204c402c8b0e940700342f1898110e60a2440a8b29071621d455349818cce2a5418f8a9505124c7c0069377130233845678ce302de34c42d08abf2662280a698c935297a256a692d3b10491338600685e306c64b642b3805d071e0d7ca874ba7a7723e024c0c5ab0b3e260449f93bb12ed2dbe866828a952b0a2498f836d02aa003414485e306164b642b38f5b226a2a52599c87524f12c962f1863916492ca643988150aca18dc2a08544861718e41854b0f902a15b42b3838b140923c631c8b0e91830c84a3e856c916f22dc2d085ab11e122de45b859f11812c962a083111bce489c309430b8c620c2a587d3c90acd2a560c18cbd03010c2e1868a9506152c362a08c28959f14fc64f4aa7a86a043c5534aa9855253aa4c0c5ab0b3e260254ac10f2865289e0638b6e851300343cf936f00ba14ec2f1859705111abe29d86630c96205491b921103aa36649f745b983664afc86b85b88513198c325838f06c62eec14483ad1bd6124a057c0af0d5e0fba50dc0b107d524467b19210920f46bc6ab87b481d312bc33687d70e821f543c980e8900f244425089068e030b5438046cb89d61a4a27cc815143503a62738f8d0a2e4e241a784f909ee03a419f86ca8e03201c9b3400d801a1c0443247bb8c82) (q (ReplayFast.packedGroup 6 0x205410788a908af1a8c03686a7085e14a49b983ec841f0304237807f001a05a4328880701821794237820f00da17a422b846c82d310f406c85e50bf635e430a9183044a1d8c0b447878ff209dc59b446d926a228203fc0c106721794237800d102a01fc636801b0f0e11b44898916831b0b7422e8157031a046a48bc00d0cce0c6c2f28339102a31b400d8787045a0db2489c46f0182205403f8c6d029e0ce400685e500361e1c33382dd122607348e1810b1965244e16e814f08ba03540c68dff0c06245c78c86151eae2c023c3c7f108ce53347ff91ca80ff03042f2846f0f0e244c0068339075601fc313c627092b18bc24a46278cc237fc59b82570c4e12740de944306611e1e06083390bca11bc0068667062e1e1c489c651041e11b622086a31ac9083e403800d115219b43e58ee50e5e11b42d08599041e252a236c46d115228bc2d3893f297a25da3c3c3ab00fe1e1c0a9845d0c4e126c00e81b502723bca03fc5e5102a1fe406d85fd00fd21961d587870c76219203fcd230b22151ca66807e90cb054c6ff849a907b3ca456e481d89d22b72111c83725b104fe9d292c307d50306237813f0182088c357c6a3088246ec2f1944500d9088e09f80c108de1104357822309e6201c96089b68d5f04fc3208807136e0cf41a7873b0e7a1ce46ea87311dca083c40e40c1818204fc23787c30d5d201e48985990b4e2552357c999149619044db92fd1226166435747c391460e148cf85410f8634da357c6af0b4e2192357c93f130e20f4496465b902a241c228919d0a8a0e941f283eb207605b497c9400841f0cf49c185eb0ae64c3c50940c1841e04fc237822d11524ddc06081f11592199c006865b0b42252451f864112e6128449d465b83e2003432d40c19a6e2c0435786370c62053c44c80c0841f04fc328820e8cb7196c51f8a291439196e53784a114c9083e9bb865b0b42083c4b747378e6e201a48bcf191e0a4b62454c9170cce22a4236465b841e2bea236c46d0cb529fe33083ab08a21c748cb458f8b224e9426986330b1d163630591c70b191e1e33083ab0f0d293e2738a56949741ec2d38a4789ce25a251fc8470e5a19049708ac90cf925ce97e89f0827f11bc7dc813e8c3f13a4529455f89d2259a233c66124c504fe09f8467124a169c4e2446788ce169c2af8a0f1f9a1c9439d9007150d157e0068a5888cf187c4b5896f126e195426e81fb0abe119c4b3461f801a251209fc999296a19044db8973027e187c15e833d2ab525ce23789b7147e24f41668f732a3204844ba8973117d28fe4db883d126d26de00689450b4e29624d2d099092a4f7c84b839492e70034326881508a20eac40686d1092a053c5e940afa3d202ba49ac00d128a169ca5e89e6914300348d98a62913b13f438f446f914211bc44e48a18b3e16ac237896c841f1904336820f0f991eee0a78ace88df24d43dd846f102a179c51f484581da0a2a3ddc00d08de228449a87bb0bca0ce417e857710891eee2f2833905fa292c5278cbf1492175c51b87bb09e613d44308a46926b11bc4b9893492bb26c42ec8ab6926b2284559800d08de228449a8a4312ba332c43084f3258229e24aec64125fa269441e8d7e908b1904422833d136e169caa1895c936f29fc56349358a2226dc2ec8ad0914311bc4508abb12692af6281871e957719342778aa78d4620c249ac8a10bca11bc40a8935147f14ec3f88873220a509c51f4a73867217944b0828b058a0d2a522c64d199d278ea0f8c7b078e39d24c4cc29232d24d62d285ab1312211449a897e933f138c52a48a1914211bc4b9c79f0716178c439853b102a1984228840692b70634abc4929a29a064a450c46f114224a435189990b4a00343208a87067a1c7c27e909b128f138c5734929801a169452c48a18b4a00344508655133241ec494893989562bb249ac33d09564d32450c99f14e64f44536446f926a00349b781f1154e11bc49c88a114f629144fe895b157e0b344a38eee914300342d584ab114225ca49cc00d127245f42d587cd0e4a2afa237c935154e4dbc0f8800d08de129425088a1001a199c5308a7d143225741668eef108e251e11b89338e461cbc7ae446f801a24d4553936f03e21e7c1b988a1001a24cc2d58abb0ca245f423787cd0c4a1c9416f89ed2722278a499c00d126522863f8936f0f3e01742f186a311422af2499c4e90ca245f423787cd0c4a1c9416f8933272224c249cc93925c2251a51fd36f0f3e017429d864b0cc228fa553caa712692afe522884713f92af65dd838e91433e644508224947f425c4dd4a1b86721794500cb6f050d26063518612926b260449a800d147e36cc55e8a1b140128fe52584a514c524d600685a50b4e24d44a1895b143715dc1669518930326044229391131300344a585ab1495260600685a50b4e24d44a1895b12c60b342eb9518917703bc8924221a456088245bca1b25690536228864b102a14ec51f921102991fbe22e8a02829b0534012c3830049053629d93810aca544c0a647698886134a17bc03105ed117e2f38c628877056441b42f7805e007c7c985e71175088611382a9050d053632588150aca1a346c740258a760e2c21d400d801a08840128815029a31b417b800d0bc60884012844124de198c9b78ce127450bde22086a30bc6117445e815924e6) (ReplayFast.packedGroup 6 0x21bc8d88a548ca719bc3e686ef147a4acc0cf4601802a293c16dc01505b616f603f87e485b7175c52c428d8cd61f3c49f41f3a50e0a3a00ac1f3002a2a2a034c09d01320a3200ac06905b6195403f86a30b7a19ac3e58ee5002a180432984e907521cbc98184be8ca7195403f866b0f9a1c9438386531d461ad2300c65500fe19ac3e58ee50e3e13cc98b40158caa01fc33587cd0c82375451780148b7b01fc300807f05b6466408e86550b791cbe6a18ade80d31cbc2f3865500d201fc33587d70e821f2c77282db0f8b1a8c9c18ff527cd1cbe32a807f0cd61f34392872f002a1f1438385d71d46283a3e2d31d0e0d005603f881d002a0ea23d7c5e524a11cbe2f2831905b501a6034807f0c0319544f78601150501a616d9199023a01fc03485e7063116f644f89ee86330ce417e42db80fe1cbc16d831915924ddc38343198caa01fc33587cd0e4a114418c84ab26721ebc383431988a2195403f866b0f9a1c9432087af1baa1c1c18c895d097e07c433642db83e61cbc3e2872f008a0b6c54284ab150e21a453c8c6d025a467a16dc5bd0caa01fc16d47c59506128454247af89ba21b499e472f8cce0c5c4c3465380fe4dac382431980fe1ad438341d186721f6c0e88c2885df0ce40e840698caa19ac3e687250c8201a492485d7151e1ecc1b984e30f6a27ca16dc5d70e09074616d8257066a2cdc0034045808a297402281d111d207ce32a807f13e10746022865500fe25943354045808a238c022898d0952294c4c684af096201140e88a5709de553c52141d1931a12bc258804500fe074461783730ca22a3c52c41d194da29240e885d709ba337438283730ca6120c53741d194da29242eb8a7f223a0744537411f8bb22322034d24913e9011603f80690632205c46a86550cd61f343928ea311ed005632a866b0f9a1c9492484bf008a1f2c39782cd05de1ebc32085d70a6e459454781f30c8a1c1c3e2811f09c60052300c2cd0c01205e46a865500fe0b3440b8ea08633199c18c81cb00fe370a514c5d711f901a64c6807f145245cc03449f18cd61f5c3a0926680d312a432a806913e128a6514898d0962195403f84ef0cd61f343928a3f2332553c08e924913f528fe32a807f0cd61f34517c7250f2e30bc8cc8373023a49d49248a0e94532634257865500fe19ac3e6872524962832034c2cd00d128763268aa6939f095c40349658f9a1c944b249b783f2211a4d2c53b183126463e687971a2649d24c6c667063a261e03f8e8888db08d4236492189ce3fea0fbc9212abe07dc4c84979985e0dcc93a8a5892ef17644ce4973aa5e0cda4b7c5d9183925969258a1292c314ec567495f86923402307c6310c1d14563518e9887270e4c28a428985122af2483c809120d0b4619c82d092b7140ca06489b818e226a4aac0fb181d253e3238dc4927f190c358493b80c23f2a1a8c4e706a124d604c8b34925b0f1ca6d4115813a045232cc2bb0cb1249e351894e922f555456149138bc240ba473c815124d23966e692c48f1f177ca0c449f8f1e127a450d5151611226e066898c90cb47344b248079b9a25823f6c4e314151e3ea0d8dfb0956273a3b1c76309521294472476391ce12c453d465b8bca0bf2313c07f1ff5172602d83948b7318f484b8477290116363228a6289070eac33084510e3a4672237c467274e4eaa22bc4e315b10ea62748a08841f13b4aa7416996262dcc59540c1830e04240c2407f8182115c03f85e508de05a41c285b90cda083c84183ee841f186c341954e82d305a406084570cce003418b807f0bca11bc40a833905fa120c16282c708a20ea405585c9041e082c13b803105b62cdc539420f8156114419c8815051a095c107858d0cb60d2c0e6837f08f24b140c045c991360db2241c1690182179403f833908ae11bc30d86830b920a3c4bc911c88af120c237843d00fe030440a86270f0e115c16d8c6d04160e1c02c919c8c4f030419c846f088a05a421e807f0bca280483782571b3a553c241846f00fe34d4105448388de10f4060881509061fe40b4846f088201fc336878f0c4d19b61c28d368c4f05a4328846f088a1104219807f01821794107889b12bd083e2288339102a2034055828d04ae196c6ab820e8907030419c816908de10f4222807f01821794500828f20de2e348928d9d090511b614a94ba845b06e4822420f88aa11fc1bf886312b600ca0b4c0c1001a083c163833908de20540b4846c841f0304107807f0bca11bca44822d0b9344dc2f2861b0d060ce400688151a6a172437c803104ae43349f88960845b03042f28339041e186c341807f08de0a1c12b800d102a34d422a858d14fd083e060846f001a08b419c84450bca20545008253041e0c0a2e4c4550b1a04c4019837f0b91163623e87ed185111b610787f888af0b743c3422d8cc20eac2c6420f87562194313407f80fe031c06280c108de111416386150c0620e4006820f001a19841d589a4841f1fc4112846680ff003403f80d701821794237843d102a05a41078c6d08da115c333800d0036035c2378a27045a0ce41d3845d029e12646598635265e470a236c46d0576194433687d70e820d4c1a6446d88de030440a820f18da006c01787f1001a01fc06c80d7087a0d2c86b8615086210bc962849a841f003406085e508de01fc0b480d7087a)))) (q (q (ReplayFast.packedGroup 6 0x464a61cc0791d3e0ffa2afd3af0abe1f92584c32710ed2b26584870494ff29fc0949496913f150c44f48cb8caa48b2438d42d0751215607b94169017176c62689b71329200661c896a8f2b0fec12444d78136027c26b47698c2a2594a084763888213ac978461f8c3e21c2364d36f015d1a5e43d87688cdf19940ac845d27a5189e0ac871a8877038c36442158bd24ffa057c43b042a02bc3368c89193620045018d36887702bc336843b19110856057866d1912199c21d8c9b042914762288544887713bc66a851c869b14f42ef85d110aa223a157c2bd26b102ce1b98d36815f02cc05792e528c60abc2f38c890cce0d3418f89051a6e35ec21d830a869b0ce433285e702aa189c64b8b011a6e0e2462486370c723c6453d88990382027463140b3a8c602bc19c85e704420abc6448665186a199c059831f25e60b546bd833b061a05646368ca70ec50abe33782af015e0ce42f394630cde0884333831f069a192c19c85e70d961a8c6448665186a0b546bd8c5f061a0cec1a3869710160aec30b86af8bd23baa337cc89015e30d433787d70e82189c19d834f0699189e19c8700816732240aa92e5015e179c67086a31602110403692f9085e3592057c0af26ee4b9461a8ac926ee333c7fd40afa5ca339ca3186af186a199c0598bd3015e4b4c18f88ca816702cc62c8ce281671e54059862699cf13f4124912e8f2b19ec66746af9a6e0dcc357937725ca30d456487948d5f338497286ae99c719440598704959319445648704999f4dac23886b48f2b19bc3e6876d199e4dac3ca86b499c32c0464a8c88999f4ddc7fd4ccb8d06134a65fc139030d232e09a92c9119634aa501c4510706280c655c38b07060b6a64dc4512a0e54440aa942f12c20e0c2584c9792c22c0228ed199171e1144127851c86170c2c2b34c9582aa2582334c64b10f11096212906e88e304a492284710cd124862508920991703d414748c9919204844ca4c89a5ca002a643c91300ae0c3a63dc1bb01b531de33089ba98cb070c0e282a2913b1a8c44e4c63873e1fe430a4c5f99fa4a9a365c6a30d9531664ae84a526d530ce2528c32989b176c4ce4c398bb6249261ad2e500fd128e4c288c3094625ea0f5c1eb140a032c1134005813a205404c800486df1a0c1b74c1da06a0fb2002c00518ba526a607c029005615325e9c5e32155161e8499083051514c62c391e90a61173e8df92990b9d2eee771937b092d2dee7ca90bf02fd2dbe830817e966f2cdc0c94b359e4a44aa158c5e5018a0b141588a009667138c5754b2d81fa1122595d1470ead088e502822296532e9403f433584b60cd2446c0bf010d034e44680d2964b190c8534b17a1b2425c2a64b0f8b9a173c2a483fe88af244c029830e816713a422b403b807602ca585c2a30b9902a640b809d0152342c0194b098c3a29b257dc5f50a864dd24e1c5db13851456a08851495bf2c5c57f4ad18bb6269a55fc6432a490cd619a8abf000d2b3e06a8261157d2b1ea2191c3037a0cc2561c32f06962afe19781b906692af64cb81cc9533111c30d4a73989e29cc6db43718c6618c41b84a85aa4251fc5964a7f95ba176c4df457b8af62aca53dcf75050d223653d8a7f162920d6446883494ff0dd457c4a7b86ea2b8a26dc4d509b61a349e09243080129ce1dd8db894df138c2738ae494db190c9cd46018c02313a532c1932385298ea2190b1066129760d58d84949f0dfc1d283ea94970fec2974a4986d2126251fc489061928f686181dc945f30bc1af8d9a93e30eb424a49e3a74a3a4c8df499fa826126a4c6c4191259261e29f929892f303f45ae497786be3cda484c1dd21ba1e9e48487a707b60f3c1ea8c868d8750ac61a8ddf0d8525962ee861a92b7316469080328257040c0958894927f150c60c49098f4e24241e883c9192d242664583d71d51231e46389d7094e2342258c47b0d1a15aa256c4b1095a26123d3c7a712120f2c1e68c9a921332541e98ed491d34ee43e8489f8bea3414749485990b231a2436c05d072121a671681651ab921767d5902b01be339a2b8c5710ae615d473e45719c4e15c471948599c4e0f0471548178b9a173c04f80a88f4f3abc75383d919111cd6292909e8c0318046de472f84ee4e1a383c039006e0002361cc351871194e4f186528c3f242430f8e6f18f5194e63f8e85078239ea30fce6d076a31da300c3cd1b6d163673e8e330aea3a3a28bd43306190c66332815515310b6e5028b32857f138c4e04127a3aa317c56940158f6a04741b991ad1d41002e005801514b9011627387e480170afc00a861f002a01fc00589770fc9002e00a82bf14a6002c4f28a43094a52f2005c00b008a049c2f186a3002a11043d3806d2026256c163885d18da1a9c06d814f28490afe00a8127001613bc03f8c2f2a9e1cd44cf87e50baa0c644bb412785b619ec005801500fe049c7fc87cd0f2e25e42c6412780fe005400582db0c3e30bc1b995048017005452780150016294c52b8b7313c9002e03f80150c02002c4bb8ffb024e047415f41278dc62792005c045002a18040058127057f295c255919f1485049e0968a5710ba12ac6368a428017098c03f80150cde1f343ea87d71472295c42d885913ca1bbc3c987411f1a0d3c1a9851709e6103c4a281ad052e0afc00586c30ca6049c37f819b0312) (ReplayFast.packedGroup 6 0x25c20fbc1f72abe27d40fa89aa93cb126424d84591e7d25964b293c69387270c57649c7a532447c30846c38f4e447c3614995932a0ee41e98c52938b464c31c8078937f11441c1838b080d09ce32382728e3b0eac330871c936f121c2478f248917122c2428f24886f10dc9f28e36842b1f343e5877d1dca085214ac0e5052a24b221bc40b0fd10ed61da8436934f1b5c3a784192aca214a4cecd5516c2328c5c08c3c932b37441e38c5092db17944b64983a8b64a9a4b6d093191602324a8cacf0326260a47ac0c521fd09fe623827f0782341a3b4c6a30ed1090e47a8243140d2516030806718f1248671384191c5d244e40a809f013a44cc45848d187120e04468883684ff09fc6be48d9a45650cc19746278c9618dc29f866510ea189c01948d182b21b1446c8226919318dc8828454908b211450048c59e4a1652453c8a7236122d6a8883a51851229e7bc884a8d8b199436245c5826a351c7618e39114e1712459c2d926c522761c2813a909b178c451919f10e62c3240ec4530c9a495c8ad421983be086208cc5650ace017408c457d83be15f2400c0d3071a383a3ffc5dd054618423f6c12916351f16094897a8de704a44eb46738ce61a14a9e450f8a1e22cc0fc88c48dc7048446846c585b251d230ed28f080917fe0ac8c8c8bab0e4423f45a785aa45a22ccc549193d16560f68a7a8a1f07ec45a406b81fa01aa0fbc54f03ed0a061408014877f0efc287457d9bce489c30b455fa26e44d22aec0d501ae180a2a9c63b023114ce07c821689ff150c2ff937487533c94019433f867e29746a6433f8346069c6b3430796a60bf60189356857f0dcc2ae42a584b62b0a10ad50d042a49aa108c5e91f1503be2a780ee83fb0dd461940ef802a084407782bf0b321694521800b05fa0c1c27381fd054a33ea183cafb15610bf600a81f1108e1c9439d926715110afe00a81f1097e00540f886f30baa4fcc0058a571472267415f86ab0aa60b2c3eb82a184b60d42077c211002a0a840f88533108e1c8c3928ee50e76081c299807f0bba16942cc82a50d462a240778ab48543084400a81f1097e002c2ee801503e21bcc62682a1057f0a9452d42a1802a07c42a987cd0e4a0ce417182fd0c3908460058a530b32169464d41fd83e2002c5c1864109e219f439682df05962bec333893f14c100563648015141e0a8400686c9002a2a1c1088aed20f619443f293590baa0b540fe89c5057a25aa150c6c9002a2a1c1088aed14b22dcc56e8d492582047427a91af15cd084600a86c9054220744a382110d9200541508947113a2072150c6c9002a283c3648015150e1b2415f8a59001a3fe416a87d70e821f2c77287cd0eda1c943f285d505420b8c9ec89c50672254457b82fd0b2a2b7499388cb06e615dc9f5870115ea0cec99142bf85424e842ea92490e461c94772873b0f890a8608e812923322b72146c5d50f961f5c77287410541084618c84fd145103be2208d2c81c3072c660401581de169c00a80e104224ebc523828c8423038400a85a7001a4cf43f240e18b4e0b5400a800d0d9217542eb80e113322bc454581fd867219447fc8ca726b21f3419d82bb0dde4a9c14781891969038607781fd0bb619ec2d382d5001a312456880e1194e0cec49f951126ce271c1cc82110af907f62eb82bf1911005607784ef0c9a169c00686c9002a07f43f2830727e62aec00687e5285a2492183c00d0ca21fb450987ff151d07f65538998802b169c006865101de07f46248307002a00344ca8ff90fae1d048038936860f27bc9f989a683fb03bc2d3800d0cf6176c6248c8915a23fe43eb87410f9a1c943778ca706a60cfc183919881c33fe43eb87410f9a1c9437788c9292e0b8c0cf8ca706a607f407080a5067e1b12183c11d292e0b8c0cf81fd01c22132077c5a7001a03bc9bb830709fe0ea42eb8cdd1ff64ebc371846b12cd13fe5048a13141a175c49043a995c22dcc578430781de4ddc40040ef81de169c00683070cf6157c1d443079ff21f343b687250fca175c509855715c103be2d3800d10020ea49f989bf05aa0c3c489919322d23104077801b0372064ca858e9f09fe0fec18348018b4e003436487e51ff2176c3eb874105aa25144a8880114fe26524a8d1691f0631022abc12905c6155c9934945950627bc094949712a10a36006828c90e3150c569480b801a1f92146c28d19a21b8a2d3c945101650b44b685a7001621c44f286550cd61f5c3a0833d145a31244ca480b928a25b42d38ff90fca1f5c405874124ce251400589e5292e312430e496d928a28e432a85a713de48b44db4945801625142cc85a512da2bec4ac4945928a1954005866b0f9a1c9449b93f31d46249462489669937284457d89fa9487002c52d8afb1485294e4f7917313c918760948a52851b1904146861d24710afe6248a12802b3fe43e68797057e00548d74c898bb62652642c1290dc526fe27489be857f3fe43f287cd057e1c0c3f64c598a9e2b7a3f7c02f0fdd1d8e3518762954b32143cf4a1b8186286a4eac64d172524d60d389d484df19ec137414d8cc205323ddc53b0f75034626b80d081df03bc49a4a2989da2a948d7491988a22c9a465c4a508e1202e40588cb1899165648c931d0b2a28a248cc9190b2a2c4a624c25b1226321c22b801b003e008461c8639166e)) (q (ReplayFast.packedGroup 6 0x1a8c293843b002a43043468233197a13ac385850b120601741a2838f000200ac1af90131ba6173c304807f1a72350461d8669081a1bec2548aac8c1317dc83a849a8b9f351469f8c371a8e3ad4383807f253e17d440744758a521a8c119843b002a32f4385847500ba242223ac2330a5210ec00a8cbd0f4d01be351870b046601ba21dc6a10875113651e87a6887710ec0f882330d46149c27584dd0e1611d42a780d3142a2bac2268ae289f304a45334475942a1a8c385843b03e208cc29384eb09ba13e431986a30e162b8c1198ab90d46149c275847515d60dcc3cf843b0a5217a44498afd0b9e1dcc3d1884b094e0edc1e7890118ca2bfc29c86570af111d621d82330d46149c27584dd0e1618245838ac50252173c3b9847508e6129c225890f230e29ac6a48aa08c131a8c385843b0a4e1824319c12915c5182626e85cf0ee6385c57145cf83e2445a27cc0d316462c54226c44d0252288a21dc43b0d422be43508a150d461c2c119843b0d422ae44b885a903f2200221dc6a30466149c346936f1a6e159c86187b884671a8c29385290466071434684f90a521a8c29385cf16da08cca06843b0d221a34034828f0f921fe22e7c52904665034351852708761a4434683e5038a10bc2e780690ff2036c15988448b9f071427cd101215508ce35185270d1a42ac351870b087613e41f28135002a0aec86783ef00e23efc00e94870f7e048c18f87a51a5608cc68d44f98d46149c34690ab0d4614a438581350876005486793f507be1efc091904d03620c7c10d8d151a5630c411f88c288771a8c29384eb0d2214a431990cf0cbe01741a2843b21060fb41af82ad085e085c7ed885688775034294865f0c66433c351870b0a16057c7d982ad1eda1ef413183b3085e0f7c10b80db09f2009c89a843b000233cc67a8cf71856102c2e7443b8cd210ec6a081951b1510ee21d8ecf1da2324c30486fa8cd300dc01f8c3a8cbf18cc86786a31f660ab429483e507de10bc841804f1e2a05dc10b940d1eda13e46958d87032a33aa319c6a30a4e1a348554609881e105476645cf80721bea2c7c4cf2961162600e94e8878316241e08c55077a315a1e0c3c1078a37922c4cddb18a60f5c6ee45578de6266a268d4f109a2263c515899a89b701fc77544d19316263c4f044c5805627c44ad44058cfa1dbc382436f852a477218acc8706810a563b687250c8a0976274855684a30cec2d341dd801a4fca012c6630c960094635419d803222320a0c5e301e24df40a0840507fe2e9497280d9018e10ac1a692bd0c29050607881410c2a178c9be92830ace4b6471a90d700ba201a0a0c5e326fa097404f864b0282368c26884c9052a06743cf853b00ba2b4c7cc81dd0bea4fe20eec4010856163a0e9c203040200ca0cec2950bc64df40ce8203114106760ee8295244e3ecc0a084c909a209746d185e326fa027c32593c3031e44d4124819d18e61e5429e8ba52896036c830863d236e017443d8f6d01ba045440b81d30c121314128817f062a197c18f42518302313c75683b306de1adc38786d71172162414e82511a0639147238bab1abd131629e809f0c9613121b7c70700ed077614a81f102821324268825d1b4606242f1937d01e2027c92b93c3140a00cc96c88a304920784a9d85cf08fa04740ee89fb197632b41714295a5ca050412e8da3049105062f1836f0ace0dbc14a86850d2205048bb436f8bc64df431b853d27620dbc26d458998ea388c11c8e6a89970f7c24d44c5898a21e43758186898b21e40ae42958bc64df496c805d10ad050626784cb098a050407885e30c220e5c13e8915052914ce4318336852b09f42f18156851313ac267853326a909762f180f10d461844941842b25b24a541b08e3504ba1d8c8db425d8bc61a8c308842b202646ec04f825d01f21d5c10b886e84bb1a8c8dd85e30ace192c365827d09d64d54267815798e60cda078c5e31a3214f45d280f108821a8c22388852aa60a245b440f18bc634645d280f107ba107c94a825d1a3a03c422285e31a3214f45d283dd25ca107c94a825d013e055c0f08b0b292606dc24d415787ba18cc20f9295013e2d5c3e084d50d06554c1818157093503c62f18d19174a4b9402e8361083e4a5429e809f11ea03c433492f681e3178c68c92e5083e2e9494a853d01e2192c02e809f06c221e2078c5e31a322e941b0841f0c9614f49729295110a114c12e886f0e463cdc22480fd01ee03c406e90230b6619742c481d303c20c5c6c682951b86370414e81ad10ca31c472b898d1c3d21964a28865083224b40488a2d1f4124b666b892d184d28b61338da690cb390c7f28ce4852b39a463a8e651caa388c7358419052916262f18d190a7a2e9420f9295110a114c12e886f09da1622391c63d1e4a045c5ab425d8a7a027c516825d0d46554c3db425d883e2e9494a85e30a7a097444291af14720d8404f92e5056a193c9688a2d10ca133c02e84f3023a07c442b87fd0bd21c8c50a8a0d09562b3251ccba506c2178c29e825d110a027c97282b50c9e0474516841f252a133c0f884f3147217a44fd872385c647243914a39974a0d84972886500ba1ff442b425d945a14f404f85e3088a0c0c12e8b0a945b107c5d28507252926ae56a85eb15ad0fa64d592d90a7e14f49e083e893572e949d242338466) (q (ReplayFast.packedGroup 6 0x531a021c02300864384a0989191b3d010e0db837d1c520ecc712835908c6004c9898cd700860ddc3a2874d0e9e1b04a4a8bc91c4e0f84634437d8046107c22481b70f6a3c241f58355a06a367a0dbc02308ee2d741aa83b31c620df477b92c3083e0ed4283886f036e3c121dac5b3102a389c01180db05460a44719857108362b2a1bec35507c631a40118b5d1c4e38b402d8e290026059c86f8cd686f3238425a435580462d747138e2d00b6004c9dc88f516d238a486f8cd702ce02246344307a15a3602180c1771b3d08761e18e3082cf0f1401dc35d0826407c5e440138046057c6cf801318d221a40d881c9002631a44348e2d02ce346c0af81091949004e0098e2b1b3e087428f8e2f1c5a057c77c8e2500760f847188e270daa1d443a39035240a346ca428df6843b367c10e90351a3509861598e1c843b38b46cf81631e2e3572009cd9f02be008c0e3801302be424c6cf81b104c1004e009821d04c321a46344013802638940af80230dd108766cf81b102be008c0e3408d80b63d2a020d233060d004e0af802300260ecc1e6808d18d1004e66b8d9f02be004c02080c9209901066cf832901c601041318c0d213901060af93ad1b3d004e0098c691c3e335c02086c70ebe1d943e392b317d6098c1338df71c6638740f089150566098471485b31391010670f872318d1004e66b804306020064027804d1bee346c7188555043a387c72d92b300821b1c0098378843b010c6cf8329043a1d241be846b1c5900ee0af803a843b038c6cf815f0eca10d40ca850b043a3602180c15f06010ca6208840f1c66248c717430180463efa01dc08d0047367c06380c3018a1f4c07c8cd71c3e008c68d803b06020a4e0ca8d80807700ec36380c3018a031c3e98cd701e61f1c634403b8046346c06180c5018e1f4c66b80f318d21bec35d8bc902ce38b2011c0f301f20ca40118e2f073a36040d38d8d0076030c06280c70fa6335c04880f318d200dc07c8e1f0bfe38ac0118e2f081e1bec42e82970526388c1938e1c8653008c01d863b0652360426a868d0d221c1466b81951b3e346c07980f91c3e0d5402c92b91bee0a3c135892486ab00ec1948d810e0a335c0ca8d1b021a008c437813886531c1c3d1803b065a38741948e23053a008c71781ad04ce1dbc2ff8e2b004638bc20780dd00c200dc37f4301807618e431a863b17c2099c18040238bfe38ac0118e25076a1d8c63495230d6e1d3c36b874317aa389c2468d5d06aa42b47118d812a4e346c6cf8487873a12e42678e371c510ed63b180231c4a31a424383b51c4d121e2468868804717fc7158023017602e42068e27091a38b46ae848706be00ec05f805110c5121e01d86390c6a18ec37d80dd018e030c06280bf17c231a46cf87d31036335c70f8d8d006e39e4a5d810704ce3604180c58b1c39008e716802300761d8c634848710d2059c6cf83011f62346a243c02318d20d566cf803b0df6031c06180c50fa6335c5e486b70dae0d546ae90ad065236021aac03b06024fc2011c03b0df617fc71580c7018a02fc711870519ae367c079881b18d2387c14b8487034a06a46c08d5d091a389c3198bc90d6e1d3c011949506aa163c714463382be0b54a21448798d200dc70f80910df603745ec902a80771c1c3b18c691c5a1c2c2ff8e2b007638942438869102618ca243c03b1c4a02fc063870b018a367c40d8e1f0ec631a471686fb0bfe38ac5e48ba30d6e1b04131826b04ce1d0c3b38df71c3a41548b38e330b66171c4e48e28807702fc063870b018a367c40d8e1f0ec631a471686fb0bfe38ac01d8bc917461b04131826b04ce1d9c6fb8e1d20aa459c71985c70f4a102c714403b817e031c38580c51b3e206c3b18c691c5a17fc7158be110d2059c68d8109091e1234243909716a600ec71343b58bfe38ac06e83b50eca3f7c5ea403b9c3e37dc01d900b25651c8e35d87228f4b1bec2ff8e2b01ba4094391470b8e1617fc71587959c5e1434716403b98d24ae401d8df68e1738bc2ff8e2b081e1c2c3b286bb0f2a1e8e70f80f91b3d1e5637d870519ae1c8c3b7cc690ec703cc6cf472397b22f1a385c6fb0bfe38ac06e84348e0f335c382c0ed1b3d1bee2ff8e2b1c5a1bae1ea8e308cd30f4c718465f87b638c2319c48d1c4d18265d192b304c6099c6fb89151c3917fe07d8d9e821f043c9d345cf972a1a4a23ac4750fad12a60f88c3488eb1d04803411b993a186410b9075023510ee129828a87e711442ff9272868b192c31e4233a4fa03bc091414ba456052a037c34508ea01bc29486a30a4e10ec00a90c10d1a08cc65e84eb0e16142c8098dd307e612a4304863301b610bc2e78ea5164d18ce0138815226a351a304c6670e16503409a831f1a5112a6215928307fe4b6417e43f39ba61a8c293868d202613ac29483f3013e3c2421586091fcd0fce6e986a30a4e1a34809843b0a5212a41f988150c1201fa254c6a30a4e1a341a284750876005411984a90c661e7c4c385648c671a8c29384dd0aee16f2254cba50bea0bf494c43f38d46149c3468dd320260d1421d80150a520fcc5d292330c110fce29486a30e16149c275823308761a3400a8cbd218211d403783450c361a4428583f3226a0e740868f5687e700046998d3d1a8230ec3348d39155e2adc1f988130df50d1623a806f0a52) (ReplayFast.packedGroup 6 0x3894716803b0a16004c35e8777185e04cc63483d1096e004405d8d5d007630bc0849135002902ee0088e25002602ec0858d81017a0d54634803d21ca02d205ec0111c4a38b41e78e30817700447128e2d004602ec1d983d102c102ee6cf80bb1b0238b401d850b0026008c85686e11e621de435e84b308c602348188c68811b004c04640bb80c6004471280f11c5e06ac6cf839d0f6a04d40bb8c69017638ac2078196817700441ce87b5026a05dc63484b90176389c0118421042e04e4148803b0a16004c029805919ae37dc0488bc901be1adc05e870f083a475c1308e3281e3004401d81bb0ef613340038e29027612e409a8d9f0022389401d850b0a3e05dc715843718d102ee01d80bb002230ba05dc023224a335c05d8e2b073200ec0d78d5d01e2040449041af817638ac71680111c4a0edc01d8013026631a45e486b70e9e1b5471781018a3e367a078ce2d002238941db803b0a16004c87987551e621ddc85684b71b0200540859134817738b40088e25076e00ec285840d01c616b421a40118076142c009802300b602ec8a5847909d6335c0808e2701e206bc7148ef7105238ac294892101c60e74789833f1aba00443b040f18202389c71683bd078a03c47154101817611e40808bc4835f008c0db80232296335c716801302cd02ee0d78e2b0176389c7168f0118d20f140d78e2b1e0231a45c68cd700b6004c5e486b70d7a1b5c3bb81c908c604e4084810b060e35720e4ce2d0076142c00984b2836f072463441af8176389c0d781b708660d541f6948083930c0481341b79c5a0ef42068361271638a40db8765083600ec28580e7086906de71683bd2a7d06be7138e2d077a103401d850b004606bc1b08e292296335c0718f0a835f11dc2318e271c5a0ef4219803b0a16004c25987750e9e525471481a709fa52c20d3cb270a5102ee05d81af18d102ee0d38e2b02022f1423b8f030cc2016c01d88df0d460e5c05d8aa4834f069c66b80131c5a0f5c5e486c10ece1ae47ee80df0076142c21a8411081638cc714809f0c12387c1948d9e835f016c01183df0111040601181010799069e0119124820304246ae810b1b02004c08083b307be1fdc6344101821235740858d8103460404716801302863cc435e8d9f1e6a31a432f8bc8832f00ec2858013035d03c67808c6880873c24249403b8046449401d835518d100ee66b803b021636040cb83b300262f2435b86d702120df201dc071008600ec89a8e0a807700ec7128197008644d471883b319ae37dc2aa80152a8902d6634801300f62f240db403b816a065c1d980430026016c1f183dd18d2389c078803b1c5103c671892c306c2107c1ca80f1245e0ed201dcb8d0076335a05ac043034e389402d8d9f1e2602d405dc8151c6102d66ae80b5032e30746cf40b5832e38ac0d38e251b3e07241d98013017602d4208840d08160ca47198e271c52387c1ef8e311b1a31a460a86b90d7e3f74390860905823e7466b41c9839238bc0da81a71c4a38ac0cb801300460f7c2168e3118d2205407380db052217fa008c74f0dae0e6c0088142839338ac2078e2d0a1a13cc0d38e2500b6065c0218d9f1e26357424381c9099631a20e4c3b30391121e0d580130dae1e0c85684fb1b0212e41ce41c981ce103c2868760834f069c6cf41afaa461b043b387e8834f38ac2438e2f081e38b4286801300461bac6ae81a7035636041ce81af0972072427d81770f0a31a435d9522834f121c7178e2d1c561bac6ae840f0a1a0dcc0cb83b30086004c0d390ad0c661b847988e270ef21e2c35e84b709f6548c25c84bb18d238a40bb8f4d1c624f7c5d285d28dd7008c0b58efc890f367c81a8023032e0dcc6cf86eb1aba38ac0098c692a461adc36b8743090e0c1a375c085104118ce6b98bd4879b449466b41b799ae36347d98e0a832f38b402187e1023a29f40cb8a6114320b344999248832f010c3f08e2d28be24120b0c16118d102365e48bb119ad010e08e801308c6010c7158e2d036e0f346ae86eb0df631a4073808d13fe12cc3ba87770dae1af48568bc929da3d9c0cb408d811a389c319835f08f211dc0218e2b0df631a40738e2d036e0f346ae86eb0026008c5f0850d1b3e38bc21681b5285e3cdc37f8d81215a3cc435e8bc929da335c6fb8099091626240e446ff80b6026c08588428c671bec63480431c560f346ae80131c4a1ed4a9186b70dae18ca37dc1b70dfd1bae01183c907ae3894634805b01110f3671680431c561bac71680431c56023471381b700261234717850d11de05ac6cf408d9c5a010c7158023011a0f342868d9f1c5e06d40b581c8811b02340218e2b036e357437d8c690dff3cd46cf46fb80264abc79886339b3e42b41ce8d80811b010c715840d073206dc0098023101202346ae849b0a0e141406d82911b3e3cd463480e70bff3edc9928d80811b1ed40468d9e879b38b40218e2b077a06dc231801311de12cc0b68777255e31a21bed0ad1ab906de1d98e2d008638ac2318013004638c440a81b7224a335c1be83a518520f343bb86bd1792106e1808c68879b004c5f084b3096a143400a848b1c5d0df618083ec836f010c0db8e2d1c56118c01193f50046452c66b83b300260f7c6348bc90d7a1ddc259850d1b3e3c1c71741b79c5a38ac00983ef11f614346cf8e2f036a))))) (q (q (q (ReplayFast.packedGroup 6 0x235a008c013008e31a401183b30022346c01c80ad009238941ee8e2b01ce01dc3608767009652e4714404980460ecc0088d1b008e31a401c80490d7202d2024c0111a3638b4235804718d2012c7148359004600e41d981ae8047011c63480231c4a19a400980110046467468d8e251c5a11ac47680470306053c4cb804b1c520124717841506b231a401c83770e8a1d0c1fa83f90972064c6c04049804638940238c69015a004468d8013091a12140c18e2d08fe11ac1e888ec8047011c63480231c62018471580491aba452c66b80670022346c081804718d2367c009802317921adc36b8143035601d47174049815a3c0c2108e31102a004468d804718d200e46cf804b1c52025c00980230362123403390751c5e0a4420a808d1c4606b405d80491c3e3634072893a8177388c71786951c65023605684211c6220540238d9f0096008c847882f10064fe49328d8d0a86258a030ce310022346c0238c69007202b40258e290026102c07383d900ee1b043b380611aba12343ca843880c3004c0238c691c620f640088d1b0072039c03b86b70dae1aec2198815015a0d7c6cf8023112a42b40d58d811c5e10b4a178061042d011e056808d1c5a02ec715804b1c52004468d80131c4a011c1ac83c908d60ddc3a2874b0e861ddc4e485b31c6201fc25a40bb9e0202b41f08d9f0096004468d80bb1aba05c478b929d225e335c9bd82928177004468d8e2d1c4a11ac0258e2906b2011c6cf8e31079e0ddc3a286d71756451c71740ad815a389c6cf804b1c52004468d8013017a38ac05d8f1718d2216401c80e7020102ee6cf80ad0362008c2858f1f017a38ac0258e291c4e104c6348859017502f60568e271b3e012c71480111a36004c05e850b0a3e148c7168e2f020a045c0b88c6902ce0f1466b9495171a1d54712877723bd045e0258e290022346ca219197225e360425d824a820b367c01180ad0362071c0aa80ac817b367c056804b1c52389c1ae80111a36004c78b8c69007238b40b383c519ae16145c687471e22389205dc0111a36004c01c80e7221502b66ae804b1c52389c0569495043a38b205cc431286102b60088d1b0206012c714835d0826004c01187510eaa1d7479883f710a642b4a938e2f1b02388c04d86e70656499203ac51f2825019e1ed8e2c80c303547158c6901ce018401180671c4606a4a358329105a414c70e40678572200c30a404b80ce335c03a804b022d01d60568e2f00ce335c71683f118d201d405d80e51c56387c0998fb31c4e0f140088d1b00262e3400a8e2508d60de436a40ad80ce335c01180ad0022346c05e8e25008e02e46c081050126019c66b8e2d0026008c131811b003e012c02a93b118d237dc2d9806107a2367c10f829104aa38740eb824d0e261aec354952300ee0d5c71581331c4d046e0338cd7022f008c05540bd80ce02f466b40b980ce335c01180b91c5e1dec00d80aa8173019c66b83f1017238ac7ca80bb98d2039c03a40b980ce335c1f8802317c2107c05c8e2f1f2a02ac8f48c6900ea007c07284011c3e367c2f082830a4a4c9205cc4cf1ccd019e6cf83f100ce05dc71781b50046027c00880b91b02133c77181932922045c0c1811a817300440ca8d1a80cf008c5f0806701720f840b040b980ce109c0088d1b1c5606546c08f211aba02e49458e2e8173038c20780ba811b008c60140679c5a004471380671c4a023471583bd032d019e7138e2d017206846ae83b700ce38c20d0ce2d0022346c009802302e2021c0288e25233a558205cce271c5a004468d80130766065c0468e251c6211ac0338d5d02e202e471786d50eaa1ddc0ca84b51b020034a2140b98a3e3c5a033ce2706ae004468d846b00ce00fc04880130046040c0d08e2f036a06dc952921b017215c444a812b0d5a324436c86e1059e38743a3877903ae0dec35584b4836f11ac01f8751035f1d1c1bb41a197563ccc36a41979c4e38b40088d1b002638ac07181951b023c846ae81a1035e38bc2868196835f133c2148f2c8343004c28581971c5e133c3bd802f2961065e20689a70ec105de63480df00e905861b384271e6e46fc9d28f09089233142a189e30b1650fa099ce2d1b3e004468d802317c24e9478491af02660f741f08e251c622e94634846b01ca387c7d98df718c215544ba41339e120d9c213844928061a8c96e86cb067214c203ace2d1c52004468d8c690072004c03a8b191c5501d62798e2d0022346c63480390026008c20f807508920ecc03b86b70d7a1d3c36b875b0eee2eac6ae813325862d7471389211c620ed41d081a1037a15c43678e230b8e0a72099c41f004611241d98e2d0022346c71283e908d61b5471393a51e1246bc6cf8e310b66027c009802320ea0a442fc8e33083a17cc2b788a9096901d62858e2d0022346c6348039002604cc03a86bd0eee05848f08e2482c3107c00883611dee4b0c8d7844125ba221429e838c8267107c634801102c23bdc8d7813282c3142c71680111a3600e40098e2507a211aca6c413386c2110496e8885071a1584705410186b601da078c3611b5e3c2205ec023229502ee04880111a36004c011810303563ed414882171b3d02361b0805107c6371a01dd1bb1e1a2c02008c011007602f461780bb1aba04240088e251c5a04cc63483d1011902f605d8d5d0022) (ReplayFast.packedGroup 6 0x1a44351852708820684035810f0c261cbc13e81579252055a087c6a100be1a443518527088206bc6e9806b0c16002c2f1906d021e36344b841b780d61a8c34885270882374c90181af087e1a8402f85e30c9620c430c81c70222085c0d883371f4a3d3c005821b120106be350831f00d6178c02f86910d46149c22081a1038605cc19c94ad1e32234c08894411c8106863f181a080d71a8c2f191b500d5065e88f8f03035d01ae2f186a300d618440cb806b00dd065e035936f00be178c351819702ee1d5a0cbc06b0d46065a0d7c36b0ad506a64d59040834b14fc2b541a19a3208ba035c05f00d61b249b78a15087e110428f852303422aac0d28f4314ed06966a4811d232e1fb20d0c51f15fa2a342f58f430fea297a035c06b26de178c28f8567195e34da035c6a300d6065e2f1861080d701ac9b7805f0aba41320bbc0cb019a180a035c6a30bc6184c9b7805f0bc614542ae81c680bf14f40cb853d0bc6017ca2591cd02ee13aca1f818f149601ac1444177a39a1a8c0bb80c701ae10fc3ff41778bc6069202fc5e30a7a1a8c5f281a102ee017c0d2d37d07fd017e29e91cd0bc6192c02f943f031e0c9458541778d46494c29e8be502ed068e27584fd0a5905de0628176834314f40cbc0790f1d05de223896482e3410c5f241678a3601ba0b0c1f1002904ce3329452823721e49f841178c964bba088c1e12665012e0258010820f22b4498891f03f6252a082d3f122210196287806482031a4c317832e81cf13a423840df889e2f5a05ec0110177012c57e40b581ae031c06c80cd1b2a1a9a056c53d00f20804101934b07fa00ca046c213002101f631b85610901010e6bb804280cf0da42494065919e23740fa88be806b019c2338049008e4b4432583b305ca1b140088065016a01f400682f715fa15d405d80bd128202b466c8c2719ca3e8c0468fc100661adc01a805900f6467c000812512f502f603e806700224b44233800d15fa15d42b98065008e01243258d8d047231e4640808d11a2182c1f740bb80ce1b14024806508ce01f417b81d30cca07844688ba51eaa4bca056c067008e01f4006801105ca153c1d980ad18de3e8c38487ab0b6102b603e800d0a9e0eccaa2408d8cca078c51f8f2480fb02d4033801105ca011c1d98c7f00fa02b4675808d1c9102d602380670092019436286650c960154502845f1f26081443a8f25061a12241f689bd07d502b603e804718fe019c233804900ca153c1d981e1202e23446758e7325ae0fa4740407d80fa056c0aa8067008e363403286c50da61e247ed8dc280fb019c03286650da60c32032c06700220b94023809b013a023c04c809f102a33ac63f8e491d02361c06f829b00ca01f46b48e8f0346041c20b408da18e2f1a032c155008e019c23388890022027440a8e49053631fc04c8ceb01be026c6c3809f1d02473403292d100fa012c4899133091a20447448e8d095e24d203ed1cd019a032c03384670c05019e02480470766077c033856f075611bc172894500fa026c04e8099013e20546758c7f1c923a0473d8d8701be535c20987551fbe3cc479c8d69060a39ac0d2905280fb192c033853b0092077c2379211106e1e7a033c04922c6414406581df11a24b6402481df244e18e46f387fd11b101260238d3716024dbc2f183890092019c03e8e0b061605640f5407d80ce0124580854126de34dc023807d18ba379c17d8a9480fb012496886c926de2bf4580863725ca011c3258aa900fa032c06688b10c0617ac178407da6de2c0431b864b1552019c0238d37071201243188639140a0564188807d10060b0a03ecb010c6e019c31881591131019e0238049160215049b78229103e382a024c6c925a225c2023c0470d924b443258d3716024dbc33683df071218dc31892f900922814a3d814f0212527418d8fbf01ea048c72d8bd3094634a2024c0471a6e2c041ef92f90bc61b24968809d004e026440a9559009221040ba92c8808f02c42338067008e032c06691cd0c0501de0058892808f011c0278a0525b20f8c11181e10062019c05884670c9601f407a90d700ee504443c834c80fb011c0278a0525b20f7c1f1822303c600c422f80670162192c7df910117a6435c03b887916624d3a03bc1e103c63d64116832e80cf011c0278067140a117c11192d9006207841f18615230603d4888880680cf013c05f8fbf247a0ce403383df00ed019e2f1806d00ce18447808077aa3e4b62033c0cd0196032404f809b0d06421424d934f188a3732030c027005a356a025cf7d0b19011e325804b07be15842b183e30162119c02792d1008e424c7df9083240a01f406180c70ed21a0c908831d27e20504030849b0212044448e40618a120644842404780960f7c1c283e308ba00bc01380b108ce4b440a780832a1e126ca53804700c2519c9a5873280c306ec2c782a3231d011e2b1800b15fa0c5c05880471efa1634218860320de3594156868514024532025c0b100961b145d2846725a2002c57e804712e2084c52f404b974a11740178027005a02c4233804f25a2012c1d383e100c219940ac88750d4a0c440e080b9063e020c06d82ab0c2901869688061029e0c6a030d06525a20c74a2a8cb2809700b402783e501ee3efc0a7863e809315b42b383890dd202fc502403982de47b2009c0c5055a)) (q (ReplayFast.packedGroup 6 0xbe400a8adf14de426c1618a8080230b5493c8117192a0044186831e822f004416a92790a8211441868665233e0e1409d820f022e3f3c9e980c9116a0bca08bd19f00220b5493c85410bce0c3419c8069116a0c7a008c03505aa49e429f854108a2045c2f3830d0cca0ce4326871b286a05640e384ef033a074c11081eb002106762f38019017e03340ce806916ee11242b0861e838f193433282d508a2045c38d815924f2179c19c81c7090201f40348caa838f193433282d508a2045c38d815924f21504a1a813100b2071a186c2d50cca11443268355066e05543398313061a3e3c647433786aa465c2289501066e0ca6194813086ab1994aa0433f8a9a2cd400e8594866f199419f42c38c0229cc47a88e884633dcc50a40cf8b9a32c42e8408b8ff20a3a013c2d5004d021e94e8c8b010d01061bf919c804f009c8d7804126f6464a020c02708a2467493c853d0cca0ce432682c305b20e1c3d780ce804f199493c854b0a92009c29e893f0bc20ce4228864d008208840348c29019e0134a808b8f0d063dac008c01503960c7c0088d91189e08c44b84027a4f214f40ac802f004e00b4228866501160b642a286d10ce20682045c665066e022c19fd5412239022e00d802d004e00bc19b851d011630bc0e591370c9a068418f83551b6e29cc6e185ed1b210cde017801b08a20ca42ea42d982b2117419488b30cca125c0dd82d9233246bc33742d9a1020cfc02441a182b20b640168665034255da194c33706520564332802d08ba1b4416c83570ce206821abc66502b20b6488d91a0866f0cdca69435588ba0b645c986c4866f192c0ac82d90cca25842dc4329805e009c0168c291eb60ca419b833f8c9615849084337805a006c1058329804e00b40178c2900924202192d23f00910bce29d854104060c7c31342838396048c68140618cca192c1d5828308ce14ec9d58061058200d441b82f305f6032493b8feb09350c2e0f181e1166e3d62183c4cd2a024e5c23e4305805a006c7b189ba8603137423d937682cf059c30b42ff965e2bc217bcbf11de9080633e8b250e5a54b208fc6551eca1f3c42384a90cd5011602285d705ee1c942d9807f023e005447e880503e2080446a8ff916e612fc16f87cb11ee238c1658ee5119248dc47f85eb0f025434279886111f101162d9807f00890bde32885b300fe4dc2178c5d70b790b3e5b192b91171065e4ca8196815b4734056406180360182161c5430b3101be037892680eb03ec03a42c18a8e353a152c4e11c2d0a761c28a028537116c524429389ae1a5a144c3b3118d0a0e45b938084db139c135826d0e3109f629d864b0bce1fc40ab8c7712b60b5426242618c82101212ac0091565093634194491b39092e55992d1146e250c52883170ca2002c972889f149a458c2d0801126b2370c11a8cbd18fd08be19c81d7056245a2111d1370325087e13b8613084a186a10ec53d00f24d2c5ab4213a6ee232c56d41eb864225b20ebc3390549072619c82c50875071e02d8d36815b02b418a41b7835e0a543e641af801a3fe20d1cc170776304a0d0c31f0a2d065e6f08dd90776316a088c3030c29043e29b8b24817714f4451405f870a2ca2009c45306c5002632585e300261b2c004805f0d46068c8978339087e5132044c7eb0015004e3508009002614a404486a30012004c68840898012004c05d810f032e06844808135024602240888123026a3432088c11116c24dec68784bb19fd02260878197024604d40448009185906862f1805f1a32065c087801300121a8c6888135024634220cbc10f00be01fc18f80091b8504464878b07094e2b12087c5e30222055c00980bb0d46007c0874157a88e159a088c0bb0bc61a8c00980090a5613bc044864b02221594350838f120605fc0c3831705fe0bd484b411181761a8c00985e30a7e043e29d89c70f71022605d80130012178c32586a30112159c69b86390c6201446889120811302ec2f186a31e1a013c30d8447011102ee00984410bc60682011c2d518bd004e28080230176043c02f85e30d46004c6b2410f804602ec220805f002614042f186a3021e25849bd81110c2650c497641118bc6043c220896126f6017c01180bb0d4615049998639088e444419b410f888e008c05d850300be004c28085e30d46159c087861322220442087c5e30ace50c408840138a02140c2f186a30a76198408787b70bfa004c309410f8cc21e7c29d936f0a06178c35186a70c3603d49d18f91233221cc15a40bb8a02140c2f186a30ff22a6428085030ff20ce42f1864b0d46036c50091750566146430b4023804613cc40a86a12692224a011c0230bd2178c35186130bd2178c32586a31d620ce42bf8692804717a435185e30c2217a408781af0d4210fc22386dd038e20b482387f900460c5c16a8132804706dc2f1815700464dbc0cb80ba838f1464325860d067240a20dbc5e300d906be0d785030a021fe20d7c6a300be40a436485e30c221b74088410f8bd2178c4c0406b89f227aa004c06b0bc6192c35180090a3e146c3ab861b0c22181413e8eb08013178c0d081af021e06dc2f4800906761a8440a8eeb112506de2f181a1035e043c0358dd30d46184c13e9110835f178c325852483431a8c0378610821f043c0db81af28e504460888156821f06dc0e185e300be) (q (ReplayFast.packedGroup 6 0x30bc23d87b506021a340038f3f02c6124c462804300660eb41b5819700f2002a0cbc3b106d20dac165807915be08c20c6c011224a4fc40618339063a05bc0c68c2f0f6a001c79f94ad06610636008831d272a05bc892931322463e540208339097a285c23c836506be1c4431a864f0cb6126c27984510f22031c0208011067201e41cf800b294221f41e081a8819f02640208011067211448cc91af233a033ca6990d900ae030c9f88f3f0066064c1af849302c718d4198415b950229446a48a06827f2afc57c41178672114400f95010a3a1a3499f40cfa296467205ed019051d010619c865b0081023689784fd25864e940d34041817a0104008808d070e0dfc1c283390f5e033c83d811700162b7c518891b14ea04849d0411790c608ba067c0bd019e045c4ec808d070a0ce43d7804100220c741c3837f039636fc09f84791a06072c19c8863063a2b1c6a88163120104fe02080cf011a0e1419c9395070e0dfc8cb8131021a042c19a8857151a31649f04117811a0ce40208011070e13b48d78a2902620c1c283810d2385033e00880ee817b0104008865d170d023605e919d011a01043ec80cf07de447434188272171033e020808d233a1f6402c81310212004488e868323ee0c7461781cb0176033c5b180f7217102f68ce87b50082023413b908300b244743418011185e072c8fb831d049e04c42b4810916c6033c87480bc819f002c480408da23a1a0c020801123ee00440208483223a1a348ce808d1176556476e801500ed023619c911d0d1a467434180110082120c143828f1dba3e548929123018642bc16791f7063901de18b8afd12e2023452f4041822e0e940678041233a447434187b500221efc03b82ef0a39045e020919d022e05b41f5411788a201048ce87b5019e045c24c863506e2074208bd03b1e12100c7f383e70936031c04240cf88a201043da919d101a022c05d820b08ad022e018808a80830104067809b013e2712067d2d106fe010406784ed011611e4228880d002200cc0a78cb306fe11444068041019e13b40458033029e13bc513929504b6178419c90e7161e21144918f18811717842a5808a819f01042f0837f070a1144406801106721ebc4c482591d0e29ec2fc81e303ad02f62f0820b03ca022e12c80ce808301041bf8451101a0ce44e7804106fe0ce4228808b1b9a23ca045c37f070a0ce404587af1311022e05e837f070a114400883390c9a1a3423c8069022e053c3688305011619745138cb28117053c19c806908a220340c68b7b011502f6020837f070a11444068339265a201a033c03310c6545a020c37f0082019c05e838506721ebc917837f002230a412b93f127d2312a05ec451101a0ce48cb868d00d229ec195832704ae51840194067808248bc1bf838508a2203432680670cc21b443f38f25029e241c795850923320bbc10540878fb60c2c0194067870a019c8d78451101a0ce410591370615019e04387e1008200447cb80670106021424d80b9001602f2033c041010e0fb409f80670936451c0c24067870a1144406820b246604b4020922f06fe004419c864d136e019a043c041010e48bc1bf838508a220340088339233246bc0ad849b26f648c4633415b8d361422043c38508a20104406833902f63f3c1f69231112e126c36e86f880cf1fec63340418022010403380cb0695019e02083a707560e14228880d11be0ce41bf886318c501061ef93a506fe06cc0e081bd175252b40e8817e80230104326802705aa0044033808702b619942288c9882b7467402c92790d9a11446f486d0828b2be42cd8ab8810f19342288665004e0b540088041010e0bf459a408788a20b5432691d50082004443680110082019c3ec919c80cf010400882d500ce021ca8883ad0cca11443268f25246644dc5b3851c810f541ca88842d0c9a4ab41d84067aa220554020801105aa009c33284510c9a1b441d28b348083004416a80270cca0ce4228864d00ce05540ad81450da201044068087116a17942ca415b80ce055416a866506721144326919d08f604bc346806914f60a6c0f68c28828b019ca839511085a055400882d50672114486c94d319720d7c6478c29006650bc34689d500ae01449b3828f100605fa043cc0f0c79019e043804108a2019c23d95010651019e043804100220b54013866508a2193427784ed08f249e417781450a9a007c1b5829b00ce372c79f9368828b114436883ab0fce372c5e883e68083004416a80270cca0ce4228864d232e01048ce92790d1a0e1c16c8069148a0cfa08bc339232e4674346838700d200ca043c117233a021c16a811723320c34228864d23aa072c00a814500a20c7c6df82431b860f6c627408786720b5408b919900220c34013866508a219342f281c7033a49e419f815b003e0dac9dc8735010e065a0e3c01105aa009c332864d162e49e20cec0151571056e08b801105aa009c332833908a2193493c8b170902056c3468369067d056e16a9279022e0044013866506721144326848103fe1a34043801f067d045e2f2811700220b54013866508a2193493c815b033a3e3c2a68b930931067616a9279022e0c3418f882282b70b5408b86650c9a0a6a08bc1170277016c1944117985e056c19c806900220c3401387b5000e37a4029804d272a0a3c95487530676) (ReplayFast.packedGroup 6 0x4c94085803e80af0ce4143828f2852094c02b849d033b311447240778bce01dc06290cd039101de0ce953904fa179c0d3821f0d3e01da0d3d53904fa080c19c87f10012179c3258ac3032e18ec31a863905ba21cca678c6d21ba093424e8195188a4dec199419d84060ce43f8864b058a09dc561863b0c6a18e4a67819706be124a0cbcac30c7218d44dd9537100d06569e182928327185c1248cca831b0ce46508a27042e07344c18349066105862f3853d2696096c874845f236d0576006826081ef07ec07b415ba222505a03bc00b00ed0526786953b0ad900ee2f1856700123c3442a803a828b12ac56d413f84061b22074cf2527c63dbc23f4021804203a208bc0212055044e0108fb481ef176c2ad40f1939a014c58140e3840e0052050cb1d16e62c1202ed295174901560949364807337f432c82691c05000e207841d00063b5c001841d00aa3a2c01c8dee80ab000c20e8d748007105420c826301ee045c0018d631ade35ac02a8d6104ce099466195091ab1000e08b80f7082a106400182631cee39fc02a8ce92a123822001c11701ee105420480031cc20174728809d0566028407d8de2814341d46f1405d84c6099c1328cf12a123852001c0031b6200e607d90368007106420a800300724e942e1826300aa3c24050826500ba038c66680fb2111038e0b98ccc80bb098c852950900362f5c02e8d9681432fb466d90a5003636ac02ec11324ee423201cc419082a000c1b38055013e10240508cd3274a170c2e08f0900720f7402e88851e6e0ad407840398142334c13387b501c6347c084803881c72fb40ca8d8301c605cc6d5405586ce38d2001c2631d6e39740018ced04d6099c70889151c99000e13190a5000601542e38e1104ca393208bc4150832103c6b88ebd09123b242488e831bca306c08992830c79044e17a81132119040e2b785f500fe16ba07bc60b081e35c4305840f082a3b2404f82ad08122d7c6f240e3a8860bd493b40dd8cc24ad2052c123001a08ca04bc0bd1da502563e289408127108c63d409186e60a92047c31f026a0a0a01bc1350ac20164098864d280e0e1433087ef0635008606e80210f9a06bc01b881910ce0cf401091dd10cd00de01087cd0205008601b80210e2e1bbc06e8091012a20ac427800910a2176c0b08274806f008407186ef109e037433380368043038c3be87250e2e024c04b8091012a023c05280f703e20b8c16f811d0c4a00844198275022e2202052c08f01ba038c00a872503e22f3c423859710b5023e047872501c60374052831503e20b7c16580ad0745038e071887e822f19ec26140e381261bbc04880e281ef005406e408f9116023c06e807f02c203da047c0dd0016023c0d787cd0dde22ac004915f1149023e06e800b011e1ec43e781ae811f045c443888301ba002c331807f012e024404a864b0a764dbc65482d5011e18747298cf304f6459a047c5e30a76055c3cf936f0c960374005866300fe023c04b809505aa425c2308d2503c2394a08bc097012a16fa081c0dd0ca206bc06e866b196e01fc44f888681fb45fc69240f78a2646f48b240e397ba212206ec8910d3e1efc44840cf838230fa052c667000d022e2a7820680a70584077800d27e6176c99e8ac8806f0024003cabb0022033c0038fb10116010401b849b228e3cd40e5817900a5022e02080cf000e3cd408e8011185e2e9c0e581790f6a022c0778ab31272481a003c011062e001a045caf3011613d4a048a6b1a922892045ca5f25822a32021c08b0415001e06780410022001c6de8043014a36e41de8dbe814b36f401b8db70796370a01bc35f0979001e00380cf0082004419c8263006e36e451790e101fa4fc407b85e51b5a0a3c6da8c4f052e016446f8db71256370a01bc007198e033c02080110672098c1cc8abb014a00dc06e8c4e814b0e649dc88f5069636d405280dda90605b407b899e814b0e643268c4f014a11e45398042814b18346d68dc3052e0f1c12094ba807f35446e081ab1a06040c66380911b76105401f90e101ba03f49f880f71b5a36d475682971f6900fe6dd8d511b8206ac681810300c6331c01f891d1b7a038c63e8291014a1b1c36d814906861c546da40cf80820044228919d08fa46bc26e80cf022e126c09f8162822f01048ce94d3235e11440088007019e06340c9847d09ba0ce408b813f02b6124a09fc69b06e60d7c1d78f090722017400a8afd05a22b7c0a2813e822f004418b919d235e0104a6984510022001c8cc80cf031a05740c990d919720ce40cb8ca116be045c2ea835f092618d44c1419780824674a6991af032624720c6c0d702c6054ca2181b1063a24720b1c49b12ee125a067d1af233a4664003804100223cfc06781bf036a06ec48e85510639033e0209199235e11448ce94d300220ce40c980cf27a6056e31a91c2819f46bc8cc8509085a00447f58f3f039a01048ce94d30326504c228847d105213cc34680072212033c1c8805d00a2005413f8ab8819f0d942e5800b123a05d413f8a5125822a02003cf9500820044067811d2246449498980c3031a001c85781630c022acc077815a82c712f45b1835f0ca623aa003c0cf031a4c4c7ca80410022001c25e835f00a7194c021cab301de2ae2003c011019e04b489293f1018e030c029811d0132010419c84510c9a)))) (q (q (ReplayFast.packedGroup 6 0x5e401e810317ee307c0728241052e52ec001811682070404220844502d6040c7c28bc2820705dc03286870cfe04043098441088a0ecc0b581031f0a2eca081c03d035a04f40728241052e44f408b86bf0f52040c0c3844f023d061e32586490c9a174c27b8af282f30f747c28bb882d72ed4080817702f230140b58119078a0f6c02d8c0082d706c407d8441039e05ac45741798c522d6a0bbc6290c5a076c24b417380ca2d1c34586490c9a1a1c2278b3b02124f3c8f68b39051e2d0413588cd0512110408c411f823e05e40b78b98823f2df40b98b788203019441c4085879e0f4c5aa405b8d121a2c33f8687023202dc042805b089e173a07ac065047208dc5a340858c9619341ee90a280e301c404281a2816f0f6c1e88c1281332d446084085810a33245a7408587720f1c5a6406580ca02dc51a8649062e192c1038bcd03ee041c9f4833d17f9019651a86290c5e192403282ab0552514a032c0b720863db47589061167e02dc2638f6d010a18b403281550da204643258207057619245d68bbd09a207dc1eb9010810b1924ab340658c9618ac05b8065013a026440a953124662f6c5f78b7504d205dc41f883b0bd63082032c11f01ea1a24345867f0d0e28d4032808520c220b41558100810b036444d81870ed5019608f80f5010a28d408f80f500ca18a431786490c5a547436f84930dba514c46d414989a22dfa08fc065023e05220c3c7d1085e09120a4c649016e192c103829f063e13440a480f91769052631586290c5e1a1c164911128960c24005411f823e1a24345867f0d0e061c0a4819d034e0aac1538100834f18a4317868b0c5a0c0c0a98dff092d067608f864b0c920e4c23441498c5654c40058148830f047c05b867f0d0e404c32586490c9a081c23483171eda2f3454984d111522d120a4c0b70c96192440a92330dfa2f6a09bc05b2145047e05b862f00ca4d9c15584c70c96055433f864d0d0e18b4a8781491906271c2e483ee80cb02dc9de9227055202dc325864d0456089c00e802d023e0bec7b68187026e26740328bac830f1934154811f1eda0bec435411f8c5e19344578137163e44648ca4119a5a22ae408c811f030e0954320854f01de06bc3e685770f65061e55c8119023e01fc33d8187156603bc0d787cd033a284c0d3864513f9069e4c881ae833b2ae40c3819d1565061e004811f99762ae408c811f0c82061c0d787cd12ba1eca0c3cab90232002a08fc11f1566046400d411f82322ae432080ef035e1f343e7811f0d6214442eb8a13052a0044560411f834e2ae208cc11915662ae40778ab90232047c32081af0f9e061c35881a90ca215ec2d3833b14f21a8c14641a9956615ec55c81af0f9a06a4506829500222b6a0d4cab9035e1f5c2ee82d504b60d4453c418795722acc0c381a79a4e0676a168958830f26c426e8a1d1a2d047e0d787cd001a2acc38189fa82332ae408f81af0fae1d0408c8959200e29e208ccab9023e003408c899313da0944653411980122ae408f853d023226d45b985971365046655c811f035e1f3439285df0a7a473432587f1160207c416f82cb0231047e55c854f04961b240f8811f13da12fc4ac889f101d047e2a7824b13f6047c39e926682d31fc400d8159862a08745d24149a052410c7b68eb116dd05160b48a128217084c5064105835e1f349bb91aa81bb12940a240399bfa00e414c8cde81af12940734083818232fa03bc083063501a69279233050201a202bc0570cf219dc172801b12820c5c4cd82bd17f6041417b405780362504509805722ae266a02bc00913d100fe0048985129a25046a492c1023a025427a91af12f900ae2d085ab1371006e3f885e70c960ce4015803f003618ec31a863905aa0b74a67815718da26fc86e93f68037006c19c8dff007e192c00487f10056179c13e88d900ae108c4aa85090ff20e7c22c8d9d1a3213648dc8191063e31b44608d8d117225642568dbe80af1fc419c864b003600ac13e8dff00ae10c426f801b086210b43f883390c960024015827d11b200fc279831f00962bf403f800b002200d448285c480af0ce4631403f8036015c01f864b0fe20ce401580770c7214ec46c407786721fc42f3856704fa48ac113877f22c500ae04e80190056032ca9e819680af0024aab9147036a002402b8f3f0399015e0da80090a0a1fe40e6861504fa504201fc01b0672179c968803f008e4a1c0a4805700ee54e41458317085a123413e906f0b06185203bc0dd00364b4419c85e7008e4a1c0a48057051e002c18b906d15fa5044025403f807e4b4400d83390fe2179c02b83171c1636340c2818704060b140ce88731905015e3f885e70c96015a01fd2d1003613cc3f885e70c9600fc18b80579af60b54332895f26ce046413e80b9068e055431b89611132012418187870c2900fea2f81850016253409e894105da255a00dc7f10bce192c00d8d7b05aa046431b853f007e074c0ac9272807f1fc432585e700360b546bd81190a7614fc31b80110d921ee40248009138e1a7c8c3808e80370ce43f8801b23c608a46e6827c8037092419c87f10bce098c03b936f009250742b680690c6e18e4318853f00ae0b1c1628ac304f200fc00d87b9138e0ec434180d70a5e299201fc53f0c6218e431b8009140a067424e89c707621a7c06b83172386) (q (ReplayFast.packedGroup 6 0x2a6c5508b731506018c0328a9d00e2014c028406593e62dcc541853d01761b2408c81f109564b842cb8a3a80c727cc5b98a8300162a7c0d787cd12de014600889a8801f2b945758a0b00a2018c038800f035e1f5c3a08b73069e0944078400f801e01c2031c0510a7a282c03180bb0d9204640f884ab25c2165c52a406394162dcc56c405180c62ba42a7800b035e1f345b2896f00a1018e273800b035e1f345058b650f6601b4031806480db002c03b85d700d901de0058b7300222c0a038c00501de29a2036c011014101964ed81dd1641018e33d82f10fb9016e2f290ab00da00542fd878680a316cc4e0801b15cd00f61a4822280432b9c2ed89c0801f00043338015000e114433280e8800b0b940778a8700070b94005800305ca03bc57a82e5113d000e19e82e50016000c00782bb0bba1a8c0028ff31dd5003e1728003067a002c32a86b3000b17742b78667072601b42f4859f02320cf432a924d0576177485540038caa03bc8b9833d0b42167c00a81f127224b04933873b0e7a1ce437787250e623b9442386990ae617c42f782eb05d20b4c03181ab12fe008425084f50226050c36c86e50316066c54b80a30255000601e80030d0e1a2c00280010c96081c027913f0c5a019405e8fe90c52125c00180050d0e1a2c000864b040e013c89f81e10b0e05ec03280bd1fd203ac9199065016218a431786e7062201c2000c001089e307c000800f000a000c03286490c9a01445fb8bd7047a25ec4a08125120205f45df4051889e00063268001026a1a1c032868b00a20a3c007864b0c920522028c0012126000a000c001001e001400180650d12192c314868b0cfe1924343862d02ea05ec5bf8b850b9e08f44c5855526362e2a000c00300ca1a2c343805103e60002028c90d0005000600192870006001402d817b02ea003c028800101be003c325864909a100060328b7f170a09ac00040518232000c32586290c92193431689e113ae155c1ba8b8b00a2428c24c405b801e001400180650c961a2c324864d0d0e0c8494e828f0246016c0a4400f800a000c007817d0c920c7a007c90b001d01c6001800502ea1924659400f800a000c344868b0cfe1a1c007811900e205ec5c884a50b9e192c326807f0b4a167c2fa8b1080e3000c1908014801f003c00286890d1619fc343805b172201ec03885cf037e000c324881500fe0034473807709fd01c603d800500b62e4431680710da2239a03dc00500b6000c324817500e200346594071800a016c344868b0cfe1a1c2e7400f800618a4316800f1f52040202dc0030c9a05ec09a400f801e1934001864b0c5218b408c80dd00b601c460880512146124a038c64d01ba306c99583cb0215016e326811901ba001400186290c5a28cc02d8175092d016e32586490c9a307c0528b90801f1a2433f852a800b0014007800300ca18a433f86870c5a22bc0b6907d0c35003e00180650c52193431688af2992042424c83e1107100166038119000a30041e18c04800b04640028bff079e3012002c0030c9619349744003800a016c00180650d1219fc343861b0c26226c8558445016d001631780050d160cc2002c003001e0014314862d0b6d003e007809b00b6000c032867f0d0e186c30984450566024a007c003000a18ac314800f0b2618bc34586870ba200f405c832e807b019433f86870c25003e02d8101088211140018423000a019434486290cfe1a1c3168499037e51a461f400580ca0014001842d00b61a24314862f0cfe192432686870c36184c5ac90ab088a01c405b8b55167a2d2c0078b43062203d41738948801f00145ac881500b6019433f86870c36184c00794a5056e052c181400f80b601941ee8838800b000c216805b00ca1a2433f868700e20404222844107ba184c04280b7000a30245fa8b9f2a52039404c8165102a354c5f182b719f22ee2002c0650d0e19fc309800517f2003c11f8239179611945ef400f80e2040402d808500ca00145cd81650d12000c216844508821a1c33f8613016e2fcc01e83b300f61adc36b8fc1019e2f7c898800f03cd033e0328bf9102a1a1c33f861300060adc67c8bb2800b1a24001842d00b60404222844100ca1a1c33f8613016e026400240b78572033a04cc241020500160388101010a001403286870cfe016c30982b707ba52942228003085a49ec001862f0d1637fa002c6870cfe000c0028be9102a2cac5d740058c5e18a4188803d00b60ecc032864b08da098c05b8099005200641068004816f057c0b290bd17390266072862f0c520c44343867f000602646a98b2b17310266324831717f9021603286870cfe184c02d844500062fdc5d08c1f01ca205412086e718162efc3768955056e057c6a98be680e31234001405b80b601c4042405b81320464042810107b6016a042c0990202021459e8173089e2cec0b78b48810b046409e80b7169a02145ac40b78132192c314864d0c5a113c24c8137167502665aa864b0c9a02641c68c1081332d4408c40718232192c326838d00e1000e0bb80030232045c05b8098822f000caa44103846a08ec5f4846517b5000e314862d092618a4316849700ca1a1c33f81010c261104222816b0206000c7c28bc0820745bc8474003820205ac222844100063e145db4003820205dc0b584450882019409e83b3035a) (ReplayFast.packedGroup 6 0x1160108998804700f44e884751505008601e802100462c4c008800a8047008401e802308c60512011c021008a008c08c4045807a01fc0388a1301ae00445894021804201fc7fc87cd0e4a00f419c81030cb6137400a81f10016283c0ae82e302524c72011c00b0cca0b546bd8103002a179419c81130d46110402d857d0202008c19d834909b6542c2f48f570e190086010803d00fe41ec17f87e4804301fc7fc87cb1dca1f3c328833900160b54010800f2a1a13042da8cee8043008400582d509ce01fc00a8045009e0cec5b8872f05aa2dc41298257255206440c78d7b06723fe43ea8793007a199c00886650e024d9c22c80df02aa03ac08880b10c1e03cc08c8a8509e60efa027c00b0042011400a82d51af601fc7fc87cb1dca3e1c279866508b2037c09291a50492021c1d784d30f0e3672022c01500fe3fe43ea8793007a011442f84af09e6309422c8433009e0cec9428a86809f0b542f28b710e5e064a010c00b05aa0ce403f8ff90faa1e4c3e58ee5007a17a4775950d0676003c00880df009e1cdc01084331849013e16a87010b024d9a010c2d500fe17a4775833b16e2003c00a82090e5e094c12b92a90322063c6bd83390cce072c01080db0bf62364577402181fe50440278443020d000e06e8003004202b400d402181ba000c00d853d1d3e017403c40038ca2037400186c903e2008408c8077095606bc3ea89370f262dcc3c6896713ee022a010c0dd004203bc107896681df000c5b989368043037436480ef00fe2ca4010834c81df000c00784f501de20d406e8ff910be1f5445c8793109a259c2508f8c81df037400184e70ca21f94909925f1652128408c838512cd037601e896a811746c400740038116000c0d787cd0e4a00340048a0d01ba084c56d811902520b8c0f8804881bb000c16a808b134a022c0048003141a06bc3e68725002a07c4171811d104a0a748ce408b807a25fc49e8003035e1f34392801503e2081c1718129157625d2001c003001225a2001c03d12a6000c4a5403d81de03e4077808b01ba00340d787cd0f2e00540f88513007a2b82045c1af0f9a00540f8800d0f2e144c06e81b7142600f604585e50a9e0ce416a85a72326044c01e40dd801a06bc3e6876d0e4a04ac09b80dd13dd04de00a81f1001a06bc3e687970256144c04585e50fae1db439280dd05aa28341508a12825700340d787cd0f2e00540f88513011617945418adb035e1f3439287d714122b8416f82cb054103e6008808a81cf21bc007408b8116005206ec25d09d23212049c55f00290226007880b107a496c270942d12cd014e02980890a36148400a80bd040d022603880530632070c3328bbb02aa52b4a83934f038a06bc3eb87410f9a1db400680e3001e0ce40349193254e022419d83a7069e046454181fd094a039c4fa405380a604ac03881550cca00340498151144e0374744409381c601c416a80530cca05540be812b031a03ec4f283ab02320e343d3405380e206bc3eb87410f963b940aa8665001a199c0718339144e014c16a80930e0203b407c833b1c960d3c085854d01be003c9af8aa30d39014e0718071003a00b401882d7002a079406f8052825701c40aa86650022541c22881b527a61e6c00a40dd81ba046436883ab03b1049e18b853b029a437454841238246253c38c41258152082a091c67b04de067c37886f51eca1cfc171826d06a500060008196823f00044db411b8002122a08bc00110e1044e00086ca8217000414d41078002049a081c001154d0406000891081eb000430240f380022e4a078c00103a903ae0008b6681d300045c440e580024eda06fc00124ed033e0009222817b000441840b98002210a05bc0011f1d02be00090968153000479240a580021492051c0010c79028613993a1020d026600086370aa5024e19c8d7b0fd61c02043c01d003e1532042c001029e12441d4407780ee01ee44f800a80ef01c43338077015e002c2f1853d174a055c80a834d0f1e05042f18009062e4fc4009815a80ef05a4038c0ef00c901b6351871e80cb001452c40358a7a177c0ab92e51f261e3c8a6813900024b941fd8ba50a7a177c0ab838f043247340a080350236444201ac53d2aa62e948e685df104e186c88983e300c9004e8e68013174a4b942ef853d006a17340f088370702473429e85df02ae1a143418ba5032a06444318dff117a470a01ac06d00261a14341853d0bbe055c5d292e5006a08b498a8f59032901b65d2801307021a1429e85df02ae4b940a090e903c2245a032cd8d0436060c45c401380ca1fc43c7814100021a0c2ef801300da135403281ef111e00c429e8157239a06e415c8879069501b603292e50fe21e3c34284cf1eb1019600085df0026019408c92d10d0a1a0c29e8157174a4734019887b01a202a41c190e909b2181c0dd800905460cac03c832d1ec2123c22680f302720604482836c80cb4b94056914c80c7191c97e4055859a0cf4393402187124052007c00f25a22baa007c00f001a282c010801503e2015456c405184e2067a007c00f001201c2010c00f004203bc0d7800d0f9a00540f88a0b0e4a1e5c97a82df023a188c15f87588043003c028800f0012003c277802080a70ce40434021800201c40078015128e07c40ae8aa7004101460048a20801f4b445b2800f13e6))) (q (ReplayFast.packedGroup 6 0x4664070402d80221994228802d021a00bc29d8344805f00b400581a0805b04c4005c66508a200b4008815512c2002a016c01108a222748cf954f012600b4a839511025a10b41d280db01920b6a016c45100222274030919f034204c2008c0770d061efc04b8077012613bc26e86910cca0044228802f003a00b401882d7016e323403695072a224d9c21681c101b501b604393950fbe1bd404c8189019d00be03b8011010e4e5404984dd0d2201b40c487df0dea0b5404c9507005e37fca70402f812e00bc28e82d929a502660688055033101b603b801109de1a44043939505aa01b4198409780ee1a44a9e4077a32e01dc88e8675027501de0389395012e004403b4097800a000c22885db0f3100ce019825f102e1744215801680bb0bf400b405780ba014c0fa801280ab0484038402b814a02e2012c017172e01a429b800501162c9200ac37301ca0054012838706fe0f7401a84411e022e3401540398c860802015c039000a000c40a802b0582115408b8069012e043a01cc00303f201c2015c005102a0c5c02a80330416382c1128fff299a328474982850072030404b802b015a026202ac495102a00b45224025802a000c010c0dd00690056072802526de07c4010814d002a227c19e805500ad009600480e5291623d49b7838b1e0200940748979024e3632074c5910c1603a2012c38b01ca20540ef802525ed03a629d8a911885039696880bb01ca037c01a40e5a5a202ec1c280030b3a00d2023c07101ee01da01fd2d1007d003629e808d01ce03942f1853d02ae1594023838516024b4404680e702d200243c7873302820c5c04793f10019039e332800a81cb05a42f1853d0aca055c580878f040a23c480a9347111e05042fc8ac3262a0c8c07340e387aa0462039c0730231037e2d1811881bb16a408c40db89721422007c18f001d035e1fe800e816b132400740a58322003a049c4ed001d023622c800e811310f405a401b803603f203fc4e7033d01969d0807880bf01c402f800502460192036c33b01490016044807f09ba024c404845323322e3c61784fd011a00141f9806c817b113408c403f807e008204cc02b274200f2045c09900e101be03780d300de001c3f8815880df0cec037808b239a0582045c00300f601c41b7806480df01bc19d801b012e4d0c9bb808a814b01fc045d09b00c901be037808b0bca0ce435182b11f122c2430d408b80de002400181030692286c123825b00d236742f485bb0f5a1fcc032938300f101be19c865b00de02941a481bd03820c5c29480090882022c1c685831ce20344a718233026a328a052c2c706720ac4037834b1af60b5406d8877014902d62fd8610814b1a8c05a852880df06cc05e92bf0672179408180a50a3601ba05ec339017a06cc2f281cd01f603b41458e4b048e01a400d80030a6e175c9ca80d70f3a45b206bc0d326ed02f635185e5067202f4052816681a7006c003400380062be202bc00300ad023e001808e807f000c01f406b800601aa04ac0030129034600189008177000c57e40b180061342056c0030dc5028e00186f28133000c515409780062b7a049c0031665022e00180d28113000c6d24087800634ea041c00313f10206001927e80ff000c43e407d8006224a03dc00315c501e60018a5e80ef000c4e5407180062852034c00315fd01960018a8c80bf000c579405d8006287a02dc0031481014e00189d6809f000c4ef4045800626ba021c00314e100f600189a2806b000c4b8402b8006266a013c003125d008e00189408043000c4ab401580062532009c00312f5003655e808280170b540514005806200bc06840038006004c03b4003800a000c006800a80270014001800b239a02ec0b04005807a0194001833900d20014005803d035e009c33287cd0e4a008400a809303e244dc17e82e324fa004c04080e908b2010a010c0210016000c01383390bc200541c682fd008a4a1c7868096800b00f40028a0e80270554029817e800b002c0018005001b4b945d287f1027e473400688bd004e02646368b5721ba49b410881e8800b000c0b4803d000a279a001c0e30d92002c2ee853d0006055c02d40038026008400185a11421004e071800b0046004c29e8597000607d40d787cd0e4a0b7c31082e3001a04a41578a828027199c18b800b0a7a008403b801525b202ec8a68115069a004c01a40238042000c004804f001a1684015805f0045013e00a800b1f26013c02e90ef17490176005853d25b20e2402dc78f202a0504447833b0d5d013e0f8800b1ff21f3439282df059614f405d927900ed008e4d089ad13ba274c19e9350804301ec16a800b0a86037c60c86630146112c011804f0042003c0d7800b0a86177404482151385013e005854301be039461c40238016150c06f80e51872002c2a180df0cc6028c0058543172e1a8c0b8943a8043002c2ef854326de3a4c0ab90150bea35b2005c04f0046008400d800b0d6a2dcc99c400b80160b54010801b009e06bc3e687250d921ad49b581f105c6047493c914d0c62150403e881d0d222542027c00b0046008400d86c9247e4534082880b14de32ac3da40458d860462011c0090043008c010807f13321f92011c02308a200f426e84e3001e41ec8cb808d185d008e03f80450006008401184e90fc9008e03f80231ff1) (q (ReplayFast.packedGroup 5 0x23423987730dee007424f801a803b0014028401b914e013a00cc1f11a6d005632380010fbe3dcc13987710c4a07c402b80b308e50046323800501620b8c7b280870d61002e0388001000f04a403d4001a5a20004001801900424b440008003000a011c9688007000300448ce838b0bc621cc008919900324b4400591970d06024c00a801b0ac200ec00e866128de000406d81b52871000600c80112332178c43991970d06024c00d845101521a4400584970926021404e80cb0001007600891970d0600648cc85e310e60e2c049800b25a2005400d85610076271c00e817f093601d40da92bf0c35007600c80112332178c439838b232e1a0c049800b25a2005400d8561029e054c00e8023239a00ca011c6831aca23d459686031b39007604994e10bc621cc348838b1eb23caa00dc5e326de2c044e385410f7625843dc8f2b02a6036a00ac31d0029004600c92d10016114400e801b0022002423d8037002b072c6e18dbf002a038c01140118036007488e8383025a0064968800b062e004406680d9018e074c97b82c929ee363401f401180164b4418b80090036007488e838300b2006422880111f6205b4012844900560214614811f005100ae40a8dc280530064968800b08a24dfc05d9163017a012a012c00b02a6006c00e911d070604b402c80bf27e230a40a0811f03c21fec299401180164b4418b80090036007488e8383003211440b18011004a30a406293f103c607840ef8141134a43a408d80bb0c06012a012d4f7200a061200dc01b0032325a011c31d039636f200dd2e50016008c00e801b0a82009200dc01d0016008c88e838302a604bc08484510052026c203848f00361fea014d2d1003a002c011911d070604bc0028109023a00940148067010201940384025a23a0e0c968807d1311008e0849443216242bc06a858902620e2c1a089730c7215ac0a3868f18450076228868d0d2211e400e80230962069431c85410016298c3ed851c8047007408484790d221a3402c85650c721f6c502401d8032258423c868d0ac9006602087c308a2006436887e7037e00748cc91970d1a1a0c049808901b5007600c87e708a21b440df8afb0756198400592d100060104043871d1f622f4440686812746293c1f5843d25860dcc23c8025210a00440154019a5a202ec0058041010e000c0588005003200e466880a0803302c40018535010e008c2ce8a6c8023026c04f801080174b44005401181924212005c0110016007400c801f07162e3c28e80d1005a01340e5802f063e00d40398c4e805f0044005802d00b219b2016c00b00220e2c8ce400b8016034402a800b005a) (ReplayFast.packedGroup 4 0x12d1001200040c481690006002c03485d70c86001433e86f700e2034c002800703310006000800502d2000c00580690bae01bc954807106720cc416586430cfa1cb4170800500d6018c041400b80de05a419c825b05a234bc19985f7001a002c02e800e801734bc2fb951505461fe40058e4a801b17dc12d833921660c3c16380f5016a02ac00f80168017096c5b882dd06720ccc16880c3014e538406b8862801300340048003001601c4002808700f2022c278400d80020014038800b001a01ac021805b024600f2006c07100020b3400680a301060cf45b58094801b01c492487250e76017c9338044801701c40058011000a0004004808f002a006417187290e561e8437a87710f26006c00e801326de02ec00680690bb214e4013804f093e139432b85eb01be01fc99a85590af100361a080910019007600280531506048c56d401380e2002c00880010012023c0028155002a006c4b08071247e4534005801905c61c9439d872b0ee200442f182d50cca001400080e70aca112c1b980f108e604cc00980531cb22a0a00dc1550bc60b54332832500920204085914d0a7a00340ab8032803301c4005801103e20124038800b002207c49b7800100ae001433282d50012023c0aa801500320dcc05794770896)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36670 : (runProg 6 (evenMask 217) (s36670,get4 s36670 0) p36670).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1.H3 := by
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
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
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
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
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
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
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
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
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4209 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4237 := (m.poolC true [21, 52] [2] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4269 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4325 := (m.poolC true [26, 37] [2] 0 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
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
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 39] [57] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6533 := (m.poolC false [27, 30] [57] 0 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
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
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h14 h16 h28 h30 h38 h63 h64 h78 h84 h90 h93 h96 h102 h107 h108 h116 h120 h127
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u29 := (R u93 Z1447 93)
  have u43 := (R u107 Z2189 107)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s36670 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4004,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z897,(R Z5357 u90 90),Z897,Z897⟩,⟨(R Z1920 u102 102),(R Z6542 u28 28),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2864,(R Z7510 u116 116),Z2864,Z2864⟩⟩,⟨⟨Z182,(R (R Z4523 u38 38) u102 102),Z182,Z182⟩,⟨Z1115,(R Z5596 u96 96),Z1115,Z1115⟩,⟨Z2187,(R Z6847 u28 28),Z2187,Z2187⟩,⟨(R u126 Z3201 126),(R (R Z7757 u28 28) u116 116),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z387,(R (R Z4857 u38 38) u102 102),Z387,Z387⟩,⟨Z1379,Z5761,Z1379,Z1379⟩,⟨(R u107 Z2432 107),(R Z7066 u116 116),(R u107 Z2432 107),(R u107 Z2432 107)⟩,Z3500⟩,⟨⟨(R Z595 u108 108),(R Z5173 u84 84),(R Z595 u108 108),(R Z595 u108 108)⟩,⟨Z1741,Z6118,Z1741,Z1741⟩,⟨Z2652,(R Z7322 u28 28),Z2652,Z2652⟩,Z3739⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4152 u84 84),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z958,(R Z5391 u90 90),Z958,Z958⟩,⟨(R u71 Z2010 71),(R Z6710 u116 116),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u57 Z2941 57),(R Z7586 u116 116),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z247,Z4652,Z247,Z247⟩,⟨(R u7 Z1146 7),(R Z5630 u96 96),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2254,Z6884,Z2254,Z2254⟩,⟨(R u126 Z3302 126),Z7800,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u14 Z452 14),(R (R Z5060 u84 84) u96 96),(R u14 Z452 14),(R u14 Z452 14)⟩,⟨(R u93 Z1475 93),Z5824,(R u93 Z1475 93),(R u93 Z1475 93)⟩,⟨Z2490,(R Z7116 u116 116),Z2490,Z2490⟩,Z3550⟩,⟨⟨Z705,Z5217,Z705,Z705⟩,⟨(R Z1790 u43 43),(R Z6218 u108 108),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨Z2675,(R Z7416 u16 16),Z2675,Z2675⟩,Z3789⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4248,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z989,(R Z5441 u96 96),Z989,Z989⟩,⟨(R u120 Z2073 120),Z6756,(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z7641 u116 116),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4763 u84 84),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z1205 u56 56),Z5668,(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R Z2319 u61 61),Z6900,(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨Z3359,(R Z7827 u108 108),Z3359,Z3359⟩⟩,⟨⟨Z514,(R (R Z5086 u84 84) u90 90),Z514,Z514⟩,⟨(R u63 Z1563 63),Z5974,(R u63 Z1563 63),(R u63 Z1563 63)⟩,⟨(R u121 Z2542 121),(R Z7165 u116 116),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3619⟩,⟨⟨(R u71 Z751 71),(R (R Z5260 u38 38) u102 102),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1825,(R Z6338 u16 16),Z1825,Z1825⟩,⟨Z2748,(R (R Z7450 u16 16) u28 28),Z2748,Z2748⟩,Z3830⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4362,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1072,Z5466,Z1072,Z1072⟩,⟨(R u121 Z2128 121),(R Z6796 u28 28),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 (R u107 Z3058 107) 121),(R Z7719 u108 108),(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4797 u90 90),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R Z1311 u28 28) u30 30),(R (R Z5713 u38 38) u102 102),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R u62 Z2354 62),(R Z6988 u108 108),(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3430⟩,⟨⟨Z548,(R Z5133 u84 84),Z548,Z548⟩,⟨(R u65 Z1692 65),Z6046,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2596,(R Z7234 u108 108),Z2596,Z2596⟩,Z3689⟩,⟨⟨(R u65 Z843 65),Z5301,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1851,(R Z6410 u28 28),Z1851,Z1851⟩,⟨(R u126 Z2807 126),(R (R Z7472 u16 16) u116 116),(R u126 Z2807 126),(R u126 Z2807 126)⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4012,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z913 u84 84),(R (R (R Z5363 u38 38) u90 90) u102 102),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1977,Z6570,Z1977,Z1977⟩,⟨(R u120 Z2913 120),(R (R Z7527 u28 28) u108 108),(R u120 Z2913 120),(R u120 Z2913 120)⟩⟩,⟨⟨(R Z190 u84 84),(R (R Z4536 u38 38) u102 102),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1125,(R (R (R Z5603 u38 38) u96 96) u102 102),Z1125,Z1125⟩,⟨(R u107 Z2230 107),(R Z6859 u108 108),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u126 Z3205 126),(R (R (R Z7764 u28 28) u108 108) u116 116),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u65 Z415 65),Z4863,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1389,Z5768,Z1389,Z1389⟩,⟨(R Z2451 u127 127),(R Z7076 u16 16),(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z3506⟩,⟨⟨Z599,(R Z5179 u84 84),Z599,Z599⟩,⟨Z1754,Z6134,Z1754,Z1754⟩,⟨Z2658,(R Z7381 u116 116),Z2658,Z2658⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4172 u84 84),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z967 u84 84),(R Z5398 u90 90),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u71 Z2018 71),Z6724,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2949 121),(R Z7591 u28 28),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R Z294 u78 78),Z4676,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u71 Z1161 71),(R Z5638 u96 96),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2258,Z6888,Z2258,Z2258⟩,⟨Z3321,(R Z7810 u116 116),Z3321,Z3321⟩⟩,⟨⟨(R u14 Z459 14),(R Z5066 u84 84),(R u14 Z459 14),(R u14 Z459 14)⟩,⟨(R u93 Z1485 93),Z5838,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R Z2502 u108 108),(R (R Z7133 u28 28) u108 108),(R Z2502 u108 108),(R Z2502 u108 108)⟩,Z3568⟩,⟨⟨(R u7 Z722 7),(R Z5239 u96 96),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1797,Z6274,Z1797,Z1797⟩,⟨Z2682,(R Z7427 u16 16),Z2682,Z2682⟩,Z3799⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R Z4271 u38 38) u90 90) u102 102),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1027,Z5447,Z1027,Z1027⟩,⟨(R Z2078 u102 102),Z6772,(R Z2078 u102 102),(R Z2078 u102 102)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R (R Z7650 u28 28) u116 116),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4773 u38 38) u102 102),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R Z1229 u84 84) u96 96),Z5688,(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,⟨Z2330,(R Z6939 u16 16),Z2330,Z2330⟩,⟨Z3380,(R Z7833 u108 108),Z3380,Z3380⟩⟩,⟨⟨(R Z519 u43 43),(R Z5095 u84 84),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R u93 Z1591 93),(R Z5990 u28 28),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u121 Z2550 121),(R Z7170 u116 116),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3635⟩,⟨⟨(R Z806 u78 78),(R (R Z5264 u38 38) u102 102),(R Z806 u78 78),(R Z806 u78 78)⟩,⟨Z1829,Z6354,Z1829,Z1829⟩,⟨Z2764,(R Z7456 u16 16),Z2764,Z2764⟩,Z3854⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R (R Z4428 u38 38) u96 96) u102 102),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1082,Z5482,Z1082,Z1082⟩,⟨Z2149,(R Z6808 u28 28),Z2149,Z2149⟩,⟨(R Z3092 u64 64),(R Z7738 u28 28),(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4834 u96 96),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1362 u28 28),(R (R Z5728 u38 38) u102 102),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R u62 (R u14 Z2367 14) 62),(R (R Z6997 u28 28) u108 108),(R u62 (R u14 Z2367 14) 62),(R u62 (R u14 Z2367 14) 62)⟩,Z3446⟩,⟨⟨(R (R Z572 u16 16) u28 28),(R (R (R Z5141 u38 38) u84 84) u102 102),(R (R Z572 u16 16) u28 28),(R (R Z572 u16 16) u28 28)⟩,⟨(R u65 Z1700 65),Z6070,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2610 u116 116),(R (R Z7255 u28 28) u116 116),(R Z2610 u116 116),(R Z2610 u116 116)⟩,Z3706⟩,⟨⟨(R u65 Z851 65),(R Z5322 u90 90),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1867 u116 116),(R Z6442 u116 116),(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨Z2825,(R (R Z7481 u16 16) u116 116),Z2825,Z2825⟩,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4036,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z917,(R (R (R Z5368 u38 38) u90 90) u102 102),Z917,Z917⟩,⟨(R u7 Z1987 7),(R Z6614 u108 108),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u120 (R Z2925 u116 116) 120),(R Z7548 u108 108),(R u120 (R Z2925 u116 116) 120),(R u120 (R Z2925 u116 116) 120)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4547 u38 38) u102 102),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1129,(R Z5610 u96 96),Z1129,Z1129⟩,⟨(R u107 Z2235 107),(R Z6867 u116 116),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u126 Z3209 126),Z7771,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u65 Z424 65),Z4883,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1393,Z5774,Z1393,Z1393⟩,⟨(R (R Z2477 u16 16) u64 64),(R (R Z7080 u16 16) u116 116),(R (R Z2477 u16 16) u64 64),(R (R Z2477 u16 16) u64 64)⟩,Z3519⟩,⟨⟨(R u93 Z644 93),(R (R Z5195 u90 90) u96 96),(R u93 Z644 93),(R u93 Z644 93)⟩,⟨(R Z1761 u102 102),(R Z6154 u108 108),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R Z2662 u116 116),(R (R Z7401 u16 16) u28 28),(R Z2662 u116 116),(R Z2662 u116 116)⟩,Z3760⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4209 u38 38) u102 102),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z973,(R Z5406 u90 90),Z973,Z973⟩,⟨(R u71 Z2023 71),(R Z6738 u28 28),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2955 121),(R (R Z7595 u28 28) u116 116),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z304 7),Z4716,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u71 Z1169 71),(R (R Z5656 u38 38) u102 102),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2262,Z6892,Z2262,Z2262⟩,⟨Z3327,(R Z7814 u108 108),Z3327,Z3327⟩⟩,⟨⟨(R (R Z487 u78 78) u90 90),(R (R Z5073 u84 84) u90 90),(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨(R (R u93 Z1496 93) u125 125),Z5845,(R (R u93 Z1496 93) u125 125),(R (R u93 Z1496 93) u125 125)⟩,⟨(R Z2506 u108 108),(R Z7148 u108 108),(R Z2506 u108 108),(R Z2506 u108 108)⟩,Z3575⟩,⟨⟨(R u71 Z736 71),(R (R Z5247 u38 38) u102 102),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1814,(R Z6302 u16 16),Z1814,Z1814⟩,⟨(R Z2692 u56 56),(R (R Z7440 u16 16) u108 108),(R Z2692 u56 56),(R Z2692 u56 56)⟩,Z3805⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4291 u90 90),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1049 u29 29),Z5452,(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨(R u121 (R u107 Z2112 107) 121),(R Z6785 u16 16),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u63 (R u57 Z3019 57) 63),(R Z7674 u108 108),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R u71 Z328 71),Z4782,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u57 Z1245 57),Z5694,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2339,(R Z6949 u28 28),Z2339,Z2339⟩,⟨Z3386,(R Z7840 u116 116),Z3386,Z3386⟩⟩,⟨⟨Z525,(R (R (R (R Z5116 u38 38) u84 84) u96 96) u102 102),Z525,Z525⟩,⟨(R (R (R Z1630 u16 16) u30 30) u64 64),Z6006,(R (R (R Z1630 u16 16) u30 30) u64 64),(R (R (R Z1630 u16 16) u30 30) u64 64)⟩,⟨Z2572,(R (R Z7192 u16 16) u28 28),Z2572,Z2572⟩,Z3644⟩,⟨⟨(R (R Z810 u78 78) u96 96),Z5271,(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,⟨Z1833,Z6374,Z1833,Z1833⟩,⟨(R Z2770 u125 125),(R Z7461 u16 16),(R Z2770 u125 125),(R Z2770 u125 125)⟩,Z3861⟩⟩,⟨⟨⟨Z141,(R (R Z4472 u38 38) u102 102),Z141,Z141⟩,⟨Z1095,Z5492,Z1095,Z1095⟩,⟨Z2159,(R Z6829 u28 28),Z2159,Z2159⟩,⟨(R (R Z3118 u108 108) u116 116),(R (R Z7744 u28 28) u108 108),(R (R Z3118 u108 108) u116 116),(R (R Z3118 u108 108) u116 116)⟩⟩,⟨⟨(R u71 Z364 71),Z4844,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R Z1366 u28 28),(R (R Z5734 u38 38) u102 102),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R (R Z2396 u78 78) u102 102),(R Z7023 u108 108),(R (R Z2396 u78 78) u102 102),(R (R Z2396 u78 78) u102 102)⟩,Z3454⟩,⟨⟨Z577,(R (R (R Z5146 u38 38) u84 84) u102 102),Z577,Z577⟩,⟨Z1706,(R Z6086 u108 108),Z1706,Z1706⟩,⟨Z2619,(R Z7283 u108 108),Z2619,Z2619⟩,Z3713⟩,⟨⟨Z864,(R (R Z5342 u90 90) u96 96),Z864,Z864⟩,⟨Z1871,(R Z6493 u28 28),Z1871,Z1871⟩,⟨(R u63 Z2843 63),(R (R Z7486 u16 16) u116 116),(R u63 Z2843 63),(R u63 Z2843 63)⟩,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4131 u84 84),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z940,(R Z5375 u90 90),Z940,Z940⟩,⟨(R u7 Z1995 7),Z6650,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u120 (R Z2929 u116 116) 120),(R Z7563 u108 108),(R u120 (R Z2929 u116 116) 120),(R u120 (R Z2929 u116 116) 120)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4568,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1139 7),(R Z5615 u96 96),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R u107 Z2239 107) u108 108),(R Z6878 u108 108),(R (R u107 Z2239 107) u108 108),(R (R u107 Z2239 107) u108 108)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R Z7787 u108 108),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u65 Z431 65),Z4890,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1443 u90 90) u96 96),Z5781,(R (R Z1443 u90 90) u96 96),(R (R Z1443 u90 90) u96 96)⟩,⟨Z2482,Z7094,Z2482,Z2482⟩,Z3534⟩,⟨⟨(R (R (R u14 Z675 14) u16 16) u30 30),(R Z5202 u90 90),(R (R (R u14 Z675 14) u16 16) u30 30),(R (R (R u14 Z675 14) u16 16) u30 30)⟩,⟨Z1765,(R Z6174 u16 16),Z1765,Z1765⟩,⟨Z2668,(R Z7408 u16 16),Z2668,Z2668⟩,Z3778⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4232,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z980,(R (R (R Z5432 u38 38) u96 96) u102 102),Z980,Z980⟩,⟨(R Z2055 u56 56),Z6745,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u121 Z2962 121),(R (R Z7628 u108 108) u116 116),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z315 7),(R (R (R Z4757 u38 38) u84 84) u102 102),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u71 Z1175 71),(R (R Z5661 u38 38) u102 102),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2295,Z6896,Z2295,Z2295⟩,⟨Z3352,Z7820,Z3352,Z3352⟩⟩,⟨⟨(R (R Z491 u78 78) u90 90),(R (R Z5078 u84 84) u90 90),(R (R Z491 u78 78) u90 90),(R (R Z491 u78 78) u90 90)⟩,⟨(R u126 (R u93 Z1535 93) 126),Z5954,(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨(R u57 Z2518 57),(R Z7156 u116 116),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3614⟩,⟨⟨(R u71 Z745 71),Z5253,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1821,(R Z6318 u16 16),Z1821,Z1821⟩,⟨(R Z2740 u61 61),(R (R Z7446 u16 16) u28 28),(R Z2740 u61 61),(R Z2740 u61 61)⟩,Z3818⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4325 u38 38) u102 102),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1056,(R (R Z5458 u38 38) u102 102),Z1056,Z1056⟩,⟨(R u121 (R u107 Z2121 107) 121),(R Z6790 u16 16),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u63 (R u57 Z3031 57) 63),(R (R Z7693 u28 28) u108 108),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4791 u90 90),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u121 Z1277 121),(R (R Z5709 u38 38) u102 102),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2346 u125 125),(R Z6972 u28 28),(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3424,(R Z7848 u116 116),Z3424,Z3424⟩⟩,⟨⟨(R u107 Z535 107),(R (R (R Z5127 u38 38) u84 84) u102 102),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨(R u1 Z1666 1),(R Z6022 u116 116),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2581,(R Z7211 u108 108),Z2581,Z2581⟩,Z3651⟩,⟨⟨(R u1 Z823 1),Z5286,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1837,Z6390,Z1837,Z1837⟩,⟨(R u62 Z2781 62),(R (R Z7466 u16 16) u116 116),(R u62 Z2781 62),(R u62 Z2781 62)⟩,Z3866⟩⟩,⟨⟨⟨Z164,Z4498,Z164,Z164⟩,⟨Z1105,(R (R (R Z5587 u38 38) u96 96) u102 102),Z1105,Z1105⟩,⟨Z2180,(R Z6841 u28 28),Z2180,Z2180⟩,⟨(R u62 Z3189 62),(R Z7751 u28 28),(R u62 Z3189 62),(R u62 Z3189 62)⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4851 u38 38) u102 102),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1373,(R (R Z5741 u38 38) u102 102),Z1373,Z1373⟩,⟨(R u63 Z2411 63),(R Z7038 u16 16),(R u63 Z2411 63),(R u63 Z2411 63)⟩,Z3488⟩,⟨⟨Z584,(R Z5153 u84 84),Z584,Z584⟩,⟨(R Z1735 u38 38),Z6102,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2634,(R (R Z7297 u16 16) u28 28),Z2634,Z2634⟩,Z3732⟩,⟨⟨Z879,(R (R Z5350 u90 90) u96 96),Z879,Z879⟩,⟨Z1897,(R Z6526 u116 116),Z1897,Z1897⟩,⟨(R u120 Z2855 120),(R Z7499 u116 116),(R u120 Z2855 120),(R u120 Z2855 120)⟩,Z3927⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4006 u38 38) u102 102),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z909,(R Z5358 u90 90),Z909,Z909⟩,⟨(R Z1921 u102 102),(R Z6550 u28 28),(R Z1921 u102 102),(R Z1921 u102 102)⟩,⟨(R Z2877 u127 127),(R Z7512 u28 28),(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨Z185,(R (R Z4531 u38 38) u102 102),Z185,Z185⟩,⟨Z1116,(R (R (R Z5598 u38 38) u96 96) u102 102),Z1116,Z1116⟩,⟨(R Z2188 u108 108),(R Z6852 u108 108),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u126 Z3202 126),(R (R Z7759 u28 28) u108 108),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u1 Z389 1),Z4860,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1381,Z5762,Z1381,Z1381⟩,⟨(R u107 Z2434 107),(R (R Z7072 u16 16) u28 28),(R u107 Z2434 107),(R u107 Z2434 107)⟩,Z3501⟩,⟨⟨(R Z596 u108 108),(R Z5174 u84 84),(R Z596 u108 108),(R Z596 u108 108)⟩,⟨Z1746,Z6122,Z1746,Z1746⟩,⟨Z2655,(R Z7339 u108 108),Z2655,Z2655⟩,Z3750⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4162 u84 84),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z961,(R Z5393 u90 90),Z961,Z961⟩,⟨(R u71 Z2012 71),Z6713,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u57 Z2946 57),(R Z7588 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u14 Z258 14),Z4654,(R u14 Z258 14),(R u14 Z258 14)⟩,⟨(R u7 Z1148 7),(R Z5633 u96 96),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2255,Z6885,Z2255,Z2255⟩,⟨(R u126 (R u120 Z3304 120) 126),(R Z7801 u116 116),(R u126 (R u120 Z3304 120) 126),(R u126 (R u120 Z3304 120) 126)⟩⟩,⟨⟨(R u14 Z453 14),(R Z5061 u84 84),(R u14 Z453 14),(R u14 Z453 14)⟩,⟨(R u93 Z1476 93),Z5826,(R u93 Z1476 93),(R u93 Z1476 93)⟩,⟨Z2495,(R Z7118 u28 28),Z2495,Z2495⟩,Z3563⟩,⟨⟨(R u7 Z716 7),Z5220,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1791 u43 43),(R Z6226 u116 116),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2676,(R (R Z7419 u16 16) u108 108),Z2676,Z2676⟩,Z3792⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4266 u90 90),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z991 u28 28),(R (R Z5443 u38 38) u102 102),(R Z991 u28 28),(R Z991 u28 28)⟩,⟨Z2074,Z6759,Z2074,Z2074⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z7645 u28 28),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4766 u84 84),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1207 u56 56),Z5670,(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R Z2320 u61 61),(R Z6913 u108 108),(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨Z3372,(R (R Z7828 u108 108) u116 116),Z3372,Z3372⟩⟩,⟨⟨(R Z515 u43 43),(R Z5090 u84 84),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R u63 Z1571 63),Z5978,(R u63 Z1571 63),(R u63 Z1571 63)⟩,⟨(R u121 Z2544 121),Z7166,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3620⟩,⟨⟨Z791,(R (R Z5261 u38 38) u102 102),Z791,Z791⟩,⟨Z1826,(R (R Z6342 u16 16) u116 116),Z1826,Z1826⟩,⟨Z2757,(R (R (R Z7451 u16 16) u28 28) u116 116),Z2757,Z2757⟩,Z3833⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4422 u96 96),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1076,Z5467,Z1076,Z1076⟩,⟨Z2136,(R Z6804 u116 116),Z2136,Z2136⟩,⟨(R u121 Z3059 121),(R Z7721 u116 116),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4802 u38 38) u102 102),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R Z1314 u28 28) u30 30),(R (R Z5715 u38 38) u102 102),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R u62 (R u14 Z2358 14) 62),(R Z6990 u116 116),(R u62 (R u14 Z2358 14) 62),(R u62 (R u14 Z2358 14) 62)⟩,Z3434⟩,⟨⟨Z550,(R Z5134 u84 84),Z550,Z550⟩,⟨(R u65 Z1694 65),Z6054,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2605,(R Z7244 u108 108),Z2605,Z2605⟩,Z3690⟩,⟨⟨(R u65 Z845 65),(R Z5315 u90 90),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1857,Z6418,Z1857,Z1857⟩,⟨(R u126 (R u120 Z2809 120) 126),(R (R Z7475 u16 16) u108 108),(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩,Z3876⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4018,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R (R Z5365 u38 38) u90 90) u102 102),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u7 Z1981 7),(R Z6586 u108 108),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u120 Z2914 120),(R (R Z7529 u28 28) u116 116),(R u120 Z2914 120),(R u120 Z2914 120)⟩⟩,⟨⟨(R Z191 u84 84),(R (R Z4539 u38 38) u102 102),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1126,(R (R (R Z5604 u38 38) u96 96) u102 102),Z1126,Z1126⟩,⟨(R u107 Z2232 107),(R Z6861 u116 116),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u126 Z3206 126),(R (R Z7765 u28 28) u108 108),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u65 Z418 65),Z4864,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1390,Z5769,Z1390,Z1390⟩,⟨Z2454,(R Z7077 u16 16),Z2454,Z2454⟩,Z3509⟩,⟨⟨(R Z625 u29 29),(R Z5181 u84 84),(R Z625 u29 29),(R Z625 u29 29)⟩,⟨Z1758,Z6138,Z1758,Z1758⟩,⟨Z2659,(R Z7390 u116 116),Z2659,Z2659⟩,Z3757⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4191 u90 90),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z968 u84 84),(R Z5399 u90 90),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u71 Z2019 71),(R Z6729 u116 116),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2951 121),(R Z7592 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R (R Z295 u78 78) u102 102),Z4679,(R (R Z295 u78 78) u102 102),(R (R Z295 u78 78) u102 102)⟩,⟨(R u71 Z1163 71),(R Z5648 u96 96),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2259,Z6889,Z2259,Z2259⟩,⟨Z3322,Z7811,Z3322,Z3322⟩⟩,⟨⟨Z464,(R Z5067 u84 84),Z464,Z464⟩,⟨(R u93 Z1487 93),Z5839,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R Z2503 u108 108),(R (R Z7135 u28 28) u116 116),(R Z2503 u108 108),(R Z2503 u108 108)⟩,Z3569⟩,⟨⟨(R u7 Z723 7),(R Z5241 u96 96),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u107 Z1799 107),(R Z6278 u108 108),(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨Z2686,(R (R Z7430 u16 16) u108 108),Z2686,Z2686⟩,Z3800⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4276 u90 90),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1044 u29 29),Z5448,(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨Z2083,(R Z6779 u16 16),Z2083,Z2083⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7665 u116 116),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u71 Z325 71),Z4774,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1235,Z5689,Z1235,Z1235⟩,⟨Z2332,(R Z6941 u16 16),Z2332,Z2332⟩,⟨Z3382,Z7834,Z3382,Z3382⟩⟩,⟨⟨Z520,(R Z5096 u84 84),Z520,Z520⟩,⟨(R (R Z1604 u96 96) u127 127),Z5994,(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,⟨(R u121 Z2551 121),(R Z7172 u116 116),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3637⟩,⟨⟨(R (R Z807 u78 78) u96 96),(R (R Z5266 u38 38) u102 102),(R (R Z807 u78 78) u96 96),(R (R Z807 u78 78) u96 96)⟩,⟨Z1830,Z6358,Z1830,Z1830⟩,⟨(R Z2766 u125 125),(R (R Z7457 u16 16) u108 108),(R Z2766 u125 125),(R Z2766 u125 125)⟩,Z3858⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4442 u96 96),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1088,Z5486,Z1088,Z1088⟩,⟨Z2151,(R Z6816 u116 116),Z2151,Z2151⟩,⟨(R (R Z3093 u28 28) u64 64),(R (R Z7739 u28 28) u116 116),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4838 u38 38) u102 102),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1363 u28 28),(R (R Z5730 u38 38) u102 102),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u126 Z2377 126),(R (R Z6999 u28 28) u116 116),(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3447⟩,⟨⟨Z573,(R (R (R Z5142 u38 38) u84 84) u102 102),Z573,Z573⟩,⟨(R u65 Z1701 65),Z6074,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2611,(R Z7274 u108 108),Z2611,Z2611⟩,Z3707⟩,⟨⟨(R u65 Z853 65),(R Z5325 u90 90),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R (R Z1868 u108 108) u116 116),Z6446,(R (R Z1868 u108 108) u116 116),(R (R Z1868 u108 108) u116 116)⟩,⟨(R u63 Z2836 63),(R Z7482 u16 16),(R u63 Z2836 63),(R u63 Z2836 63)⟩,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4042,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z926,(R (R (R Z5369 u38 38) u90 90) u102 102),Z926,Z926⟩,⟨(R u7 Z1990 7),(R Z6622 u116 116),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u120 (R Z2926 u116 116) 120),(R Z7550 u116 116),(R u120 (R Z2926 u116 116) 120),(R u120 (R Z2926 u116 116) 120)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4548 u38 38) u102 102),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1132 7),(R Z5611 u96 96),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R u107 Z2236 107) u108 108),(R Z6872 u116 116),(R (R u107 Z2236 107) u108 108),(R (R u107 Z2236 107) u108 108)⟩,⟨(R u126 (R Z3210 u125 125) 126),(R Z7772 u108 108),(R u126 (R Z3210 u125 125) 126),(R u126 (R Z3210 u125 125) 126)⟩⟩,⟨⟨(R u65 Z427 65),Z4884,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1430,Z5775,Z1430,Z1430⟩,⟨(R (R Z2478 u16 16) u64 64),(R Z7081 u16 16),(R (R Z2478 u16 16) u64 64),(R (R Z2478 u16 16) u64 64)⟩,Z3521⟩,⟨⟨(R Z647 u78 78),(R Z5196 u90 90),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨Z1762,Z6158,Z1762,Z1762⟩,⟨(R Z2663 u116 116),(R Z7402 u16 16),(R Z2663 u116 116),(R Z2663 u116 116)⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4211 u38 38) u102 102),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z974,(R Z5410 u90 90),Z974,Z974⟩,⟨Z2030,Z6741,Z2030,Z2030⟩,⟨(R u121 Z2956 121),(R Z7596 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4751 u84 84),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u71 Z1171 71),(R (R Z5657 u38 38) u102 102),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2264 u43 43),Z6893,(R Z2264 u43 43),(R Z2264 u43 43)⟩,⟨Z3333,(R Z7817 u116 116),Z3333,Z3333⟩⟩,⟨⟨(R Z488 u78 78),(R (R (R Z5075 u84 84) u90 90) u96 96),(R Z488 u78 78),(R Z488 u78 78)⟩,⟨(R (R u93 Z1497 93) u125 125),Z5848,(R (R u93 Z1497 93) u125 125),(R (R u93 Z1497 93) u125 125)⟩,⟨Z2507,(R Z7150 u116 116),Z2507,Z2507⟩,Z3609⟩,⟨⟨(R u71 Z739 71),Z5248,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1818,(R Z6306 u16 16),Z1818,Z1818⟩,⟨Z2719,(R (R Z7442 u16 16) u116 116),Z2719,Z2719⟩,Z3806⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4306 u90 90),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u93 Z1051 93),(R (R Z5454 u38 38) u102 102),(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨(R u121 Z2115 121),(R Z6786 u16 16),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u57 Z3020 57),(R Z7676 u116 116),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4787 u90 90),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u57 Z1251 57),Z5696,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R Z2342 u125 125),(R Z6955 u108 108),(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3388,(R Z7843 u108 108),Z3388,Z3388⟩⟩,⟨⟨(R u107 Z526 107),(R (R Z5121 u84 84) u96 96),(R u107 Z526 107),(R u107 Z526 107)⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),Z6010,(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,⟨Z2573,(R Z7195 u16 16),Z2573,Z2573⟩,Z3645⟩,⟨⟨Z811,Z5272,Z811,Z811⟩,⟨Z1834,Z6378,Z1834,Z1834⟩,⟨(R Z2771 u125 125),(R Z7463 u16 16),(R Z2771 u125 125),(R Z2771 u125 125)⟩,Z3862⟩⟩,⟨⟨⟨Z161,Z4488,Z161,Z161⟩,⟨(R Z1098 u30 30),Z5495,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2161,(R Z6837 u116 116),Z2161,Z2161⟩,⟨(R Z3120 u108 108),(R (R Z7746 u28 28) u116 116),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u71 Z365 71),Z4845,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1369,(R (R Z5736 u38 38) u102 102),Z1369,Z1369⟩,⟨Z2401,(R Z7025 u116 116),Z2401,Z2401⟩,Z3455⟩,⟨⟨Z578,(R Z5150 u84 84),Z578,Z578⟩,⟨Z1712,Z6090,Z1712,Z1712⟩,⟨Z2620,(R (R Z7288 u108 108) u116 116),Z2620,Z2620⟩,Z3715⟩,⟨⟨Z873,(R (R Z5344 u90 90) u96 96),Z873,Z873⟩,⟨Z1885,Z6498,Z1885,Z1885⟩,⟨(R Z2848 u56 56),(R (R Z7488 u16 16) u116 116),(R Z2848 u56 56),(R Z2848 u56 56)⟩,Z3884⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4142 u84 84),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z941,(R Z5376 u90 90),Z941,Z941⟩,⟨(R u7 Z1996 7),(R Z6674 u108 108),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u120 (R Z2930 u116 116) 120),(R Z7566 u116 116),(R u120 (R Z2930 u116 116) 120),(R u120 (R Z2930 u116 116) 120)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4582,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1141 7),(R Z5625 u96 96),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R u107 Z2240 107) u108 108),(R (R Z6879 u108 108) u116 116),(R (R u107 Z2240 107) u108 108),(R (R u107 Z2240 107) u108 108)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),(R Z7789 u116 116),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨Z436,Z4892,Z436,Z436⟩,⟨(R (R Z1444 u84 84) u90 90),Z5784,(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨Z2484,(R Z7097 u28 28),Z2484,Z2484⟩,Z3545⟩,⟨⟨(R (R (R u14 Z676 14) u16 16) u30 30),(R Z5206 u90 90),(R (R (R u14 Z676 14) u16 16) u30 30),(R (R (R u14 Z676 14) u16 16) u30 30)⟩,⟨(R Z1787 u43 43),Z6190,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨Z2669,(R (R Z7409 u16 16) u116 116),Z2669,Z2669⟩,Z3780⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4236,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z982,(R Z5435 u96 96),Z982,Z982⟩,⟨Z2061,(R Z6746 u116 116),Z2061,Z2061⟩,⟨(R u121 Z2963 121),(R Z7632 u116 116),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4758 u84 84),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1182,Z5665,Z1182,Z1182⟩,⟨Z2310,(R Z6897 u108 108),Z2310,Z2310⟩,⟨Z3353,(R Z7821 u116 116),Z3353,Z3353⟩⟩,⟨⟨(R (R Z492 u78 78) u90 90),(R (R Z5081 u84 84) u90 90),(R (R Z492 u78 78) u90 90),(R (R Z492 u78 78) u90 90)⟩,⟨Z1553,Z5958,Z1553,Z1553⟩,⟨(R u121 Z2535 121),Z7157,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3615⟩,⟨⟨(R u71 Z746 71),Z5254,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1822,(R Z6326 u16 16),Z1822,Z1822⟩,⟨(R Z2741 u61 61),(R (R Z7447 u16 16) u28 28),(R Z2741 u61 61),(R Z2741 u61 61)⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4327 u38 38) u102 102),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u93 Z1058 93),(R (R Z5459 u38 38) u102 102),(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨(R u121 (R u107 Z2123 107) 121),(R (R Z6791 u16 16) u116 116),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u121 Z3046 121),(R (R Z7695 u28 28) u116 116),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4792 u90 90),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u121 (R u93 Z1279 93) 121),(R (R Z5710 u38 38) u102 102),(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨(R Z2347 u125 125),(R Z6978 u108 108),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3425,(R (R Z7849 u108 108) u116 116),Z3425,Z3425⟩⟩,⟨⟨(R u107 Z538 107),(R Z5128 u84 84),(R u107 Z538 107),(R u107 Z538 107)⟩,⟨(R u1 Z1668 1),Z6026,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2582,(R Z7213 u116 116),Z2582,Z2582⟩,Z3661⟩,⟨⟨(R u1 Z825 1),Z5288,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1838,(R Z6394 u116 116),Z1838,Z1838⟩,⟨(R u62 Z2790 62),(R Z7469 u16 16),(R u62 Z2790 62),(R u62 Z2790 62)⟩,Z3868⟩⟩,⟨⟨⟨Z165,Z4506,Z165,Z165⟩,⟨Z1108,(R Z5588 u96 96),Z1108,Z1108⟩,⟨(R Z2183 u108 108),(R Z6843 u28 28),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u62 Z3191 62),(R (R Z7752 u28 28) u116 116),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u71 Z369 71),(R (R Z4852 u38 38) u102 102),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1375,(R (R Z5743 u38 38) u102 102),Z1375,Z1375⟩,⟨(R Z2423 u43 43),(R Z7043 u28 28),(R Z2423 u43 43),(R Z2423 u43 43)⟩,Z3489⟩,⟨⟨Z586,(R Z5155 u84 84),Z586,Z586⟩,⟨Z1736,Z6106,Z1736,Z1736⟩,⟨Z2635,(R Z7300 u16 16),Z2635,Z2635⟩,Z3733⟩,⟨⟨Z882,(R (R (R Z5352 u38 38) u90 90) u102 102),Z882,Z882⟩,⟨Z1911,(R Z6533 u28 28),Z1911,Z1911⟩,⟨(R u120 Z2857 120),Z7500,(R u120 Z2857 120),(R u120 Z2857 120)⟩,(R Z3978 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4008 u38 38) u102 102),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z5359 u90 90),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R Z1922 u102 102),(R (R Z6554 u28 28) u108 108),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u120 Z2908 120),(R Z7518 u108 108),(R u120 Z2908 120),(R u120 Z2908 120)⟩⟩,⟨⟨(R Z188 u84 84),(R (R Z4532 u38 38) u102 102),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1123,(R (R (R Z5601 u38 38) u96 96) u102 102),Z1123,Z1123⟩,⟨(R u107 Z2226 107),Z6856,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u126 Z3203 126),(R (R Z7761 u28 28) u116 116),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u1 Z392 1),Z4861,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1384,Z5764,Z1384,Z1384⟩,⟨(R u107 Z2438 107),(R Z7073 u16 16),(R u107 Z2438 107),(R u107 Z2438 107)⟩,Z3503⟩,⟨⟨(R Z597 u108 108),(R Z5176 u84 84),(R Z597 u108 108),(R Z597 u108 108)⟩,⟨Z1752,Z6126,Z1752,Z1752⟩,⟨Z2656,(R Z7359 u28 28),Z2656,Z2656⟩,Z3753⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4164 u84 84),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z964 u84 84),(R Z5395 u90 90),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u71 Z2013 71),(R Z6716 u16 16),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u57 Z2947 57),(R Z7589 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z270 u38 38),Z4659,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u7 Z1149 7),(R Z5634 u96 96),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2256,(R Z6886 u16 16),Z2256,Z2256⟩,⟨Z3318,(R Z7806 u116 116),Z3318,Z3318⟩⟩,⟨⟨Z456,(R (R (R Z5062 u38 38) u84 84) u102 102),Z456,Z456⟩,⟨(R u93 Z1481 93),Z5830,(R u93 Z1481 93),(R u93 Z1481 93)⟩,⟨Z2500,(R Z7124 u108 108),Z2500,Z2500⟩,Z3564⟩,⟨⟨(R u7 Z719 7),(R Z5235 u96 96),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u107 Z1793 107),(R Z6254 u28 28),(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨Z2680,(R (R Z7421 u16 16) u116 116),Z2680,Z2680⟩,Z3793⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R Z4269 u38 38) u90 90) u102 102),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z995 u28 28),Z5444,(R Z995 u28 28),(R Z995 u28 28)⟩,⟨(R u120 Z2075 120),(R Z6760 u108 108),(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R (R Z7648 u28 28) u108 108),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4768 u90 90),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u120 Z1212 120),Z5685,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2323,(R Z6915 u116 116),Z2323,Z2323⟩,⟨Z3373,(R Z7830 u116 116),Z3373,Z3373⟩⟩,⟨⟨(R Z517 u43 43),(R (R (R Z5091 u38 38) u84 84) u102 102),(R Z517 u43 43),(R Z517 u43 43)⟩,⟨(R Z1574 u29 29),Z5982,(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨(R u121 Z2547 121),(R Z7167 u108 108),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3632⟩,⟨⟨Z802,(R (R Z5262 u38 38) u102 102),Z802,Z802⟩,⟨Z1827,(R Z6346 u16 16),Z1827,Z1827⟩,⟨Z2758,(R (R Z7452 u16 16) u28 28),Z2758,Z2758⟩,Z3835⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R Z4426 u38 38) u96 96) u102 102),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1077,Z5468,Z1077,Z1077⟩,⟨Z2140,Z6805,Z2140,Z2140⟩,⟨(R u121 (R u107 Z3060 107) 121),(R Z7734 u28 28),(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4826 u96 96),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1341,(R (R Z5725 u38 38) u102 102),Z1341,Z1341⟩,⟨(R u62 Z2360 62),(R Z6994 u28 28),(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3443⟩,⟨⟨Z555,(R Z5136 u84 84),Z555,Z555⟩,⟨(R u65 Z1695 65),(R Z6062 u28 28),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2607 u116 116),(R (R Z7253 u28 28) u108 108),(R Z2607 u116 116),(R Z2607 u116 116)⟩,Z3691⟩,⟨⟨(R u65 Z847 65),(R (R (R Z5316 u38 38) u90 90) u102 102),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R Z1865 u108 108) u116 116),Z6422,(R (R Z1865 u108 108) u116 116),(R (R Z1865 u108 108) u116 116)⟩,⟨(R u126 (R u120 Z2813 120) 126),(R (R Z7479 u16 16) u108 108),(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩,Z3877⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4022,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z915 u90 90),(R (R (R Z5366 u38 38) u90 90) u102 102),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u7 Z1984 7),Z6602,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u120 Z2920 120),(R Z7535 u108 108),(R u120 Z2920 120),(R u120 Z2920 120)⟩⟩,⟨⟨(R Z192 u84 84),(R (R Z4540 u38 38) u102 102),(R Z192 u84 84),(R Z192 u84 84)⟩,⟨Z1127,(R (R (R Z5606 u38 38) u96 96) u102 102),Z1127,Z1127⟩,⟨(R u107 Z2233 107),Z6864,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u126 Z3207 126),(R (R Z7766 u28 28) u116 116),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u65 Z421 65),Z4866,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1391,Z5770,Z1391,Z1391⟩,⟨Z2459,(R (R Z7078 u16 16) u108 108),Z2459,Z2459⟩,Z3515⟩,⟨⟨(R u93 Z637 93),(R Z5185 u84 84),(R u93 Z637 93),(R u93 Z637 93)⟩,⟨(R Z1759 u102 102),Z6142,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R Z2660 u116 116),(R Z7398 u16 16),(R Z2660 u116 116),(R Z2660 u116 116)⟩,Z3758⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4206,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z969,(R Z5401 u90 90),Z969,Z969⟩,⟨(R u71 Z2021 71),(R Z6733 u16 16),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z2952 121),(R (R Z7593 u28 28) u108 108),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R (R Z297 u78 78) u102 102),Z4688,(R (R Z297 u78 78) u102 102),(R (R Z297 u78 78) u102 102)⟩,⟨(R u71 Z1165 71),(R (R Z5653 u38 38) u102 102),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2260,Z6890,Z2260,Z2260⟩,⟨Z3323,(R Z7812 u108 108),Z3323,Z3323⟩⟩,⟨⟨Z470,(R Z5068 u84 84),Z470,Z470⟩,⟨(R u93 Z1490 93),Z5841,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2504,Z7137,Z2504,Z2504⟩,Z3570⟩,⟨⟨(R u7 Z725 7),(R Z5242 u96 96),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u107 Z1805 107),(R Z6294 u16 16),(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R Z2689 u56 56),(R (R Z7434 u16 16) u28 28),(R Z2689 u56 56),(R Z2689 u56 56)⟩,Z3801⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4286 u90 90),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1046,Z5449,Z1046,Z1046⟩,⟨(R u57 Z2089 57),(R Z6780 u16 16),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7669 u108 108),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u71 Z326 71),Z4777,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u57 Z1239 57),Z5691,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2334,(R (R Z6942 u16 16) u108 108),Z2334,Z2334⟩,⟨Z3384,(R Z7835 u116 116),Z3384,Z3384⟩⟩,⟨⟨Z522,(R Z5100 u84 84),Z522,Z522⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5998,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2556,(R Z7178 u28 28),Z2556,Z2556⟩,Z3641⟩,⟨⟨(R (R Z808 u78 78) u96 96),Z5269,(R (R Z808 u78 78) u96 96),(R (R Z808 u78 78) u96 96)⟩,⟨Z1831,(R Z6362 u28 28),Z1831,Z1831⟩,⟨(R Z2767 u125 125),(R Z7458 u16 16),(R Z2767 u125 125),(R Z2767 u125 125)⟩,Z3859⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4446 u96 96),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1089,Z5488,Z1089,Z1089⟩,⟨Z2154,Z6817,Z2154,Z2154⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z7741 u28 28),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u71 Z362 71),Z4839,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R Z1364 u28 28),(R (R Z5732 u38 38) u102 102),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u126 Z2380 126),(R Z7018 u108 108),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3451⟩,⟨⟨Z574,(R (R (R Z5143 u38 38) u84 84) u102 102),Z574,Z574⟩,⟨(R u65 Z1703 65),Z6078,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2612 u116 116),(R Z7276 u116 116),(R Z2612 u116 116),(R Z2612 u116 116)⟩,Z3708⟩,⟨⟨(R u65 Z854 65),(R (R Z5340 u90 90) u96 96),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R Z1869 u108 108) u116 116),(R Z6478 u108 108),(R (R Z1869 u108 108) u116 116),(R (R Z1869 u108 108) u116 116)⟩,⟨(R u63 Z2839 63),(R (R (R Z7484 u16 16) u108 108) u116 116),(R u63 Z2839 63),(R u63 Z2839 63)⟩,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4124 u84 84),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z935,(R (R (R Z5371 u38 38) u90 90) u102 102),Z935,Z935⟩,⟨(R u7 Z1992 7),(R Z6638 u108 108),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u120 (R Z2927 u116 116) 120),(R Z7553 u108 108),(R u120 (R Z2927 u116 116) 120),(R u120 (R Z2927 u116 116) 120)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4562,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1135 7),(R Z5612 u96 96),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R u107 Z2237 107) u108 108),(R Z6874 u108 108),(R (R u107 Z2237 107) u108 108),(R (R u107 Z2237 107) u108 108)⟩,⟨(R u63 Z3231 63),(R Z7780 u116 116),(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨(R u65 Z428 65),Z4887,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R (R Z1441 u84 84) u90 90) u96 96),Z5777,(R (R (R Z1441 u84 84) u90 90) u96 96),(R (R (R Z1441 u84 84) u90 90) u96 96)⟩,⟨(R (R Z2479 u16 16) u64 64),(R Z7085 u28 28),(R (R Z2479 u16 16) u64 64),(R (R Z2479 u16 16) u64 64)⟩,Z3524⟩,⟨⟨(R u14 Z657 14),(R (R (R Z5197 u38 38) u90 90) u102 102),(R u14 Z657 14),(R u14 Z657 14)⟩,⟨(R Z1763 u102 102),(R Z6162 u116 116),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R Z2664 u116 116),(R Z7404 u16 16),(R Z2664 u116 116),(R Z2664 u116 116)⟩,Z3763⟩⟩,⟨⟨⟨Z35,(R (R Z4212 u38 38) u102 102),Z35,Z35⟩,⟨Z976,(R Z5413 u90 90),Z976,Z976⟩,⟨(R Z2052 u38 38),Z6743,(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R u121 Z2957 121),(R Z7614 u108 108),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4752 u84 84) u90 90),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u71 Z1172 71),(R (R Z5658 u38 38) u102 102),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2266 u43 43),Z6894,(R Z2266 u43 43),(R Z2266 u43 43)⟩,⟨Z3341,Z7818,Z3341,Z3341⟩⟩,⟨⟨(R (R Z489 u78 78) u90 90),(R (R Z5076 u84 84) u90 90),(R (R Z489 u78 78) u90 90),(R (R Z489 u78 78) u90 90)⟩,⟨(R (R u93 Z1498 93) u125 125),Z5855,(R (R u93 Z1498 93) u125 125),(R (R u93 Z1498 93) u125 125)⟩,⟨(R u57 Z2509 57),Z7151,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3611⟩,⟨⟨(R u71 Z740 71),Z5251,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1819,(R (R Z6310 u16 16) u28 28),Z1819,Z1819⟩,⟨Z2722,(R (R Z7444 u16 16) u28 28),Z2722,Z2722⟩,Z3808⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4308 u90 90),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1053,(R (R Z5456 u38 38) u102 102),Z1053,Z1053⟩,⟨(R u121 Z2117 121),(R Z6788 u16 16),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z3022 57),(R Z7688 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z330 71),(R (R (R Z4788 u38 38) u90 90) u102 102),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u121 (R u93 Z1274 93) 121),Z5700,(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨(R Z2344 u125 125),(R Z6957 u116 116),(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3413,(R (R Z7844 u108 108) u116 116),Z3413,Z3413⟩⟩,⟨⟨(R u107 Z529 107),(R (R Z5122 u84 84) u96 96),(R u107 Z529 107),(R u107 Z529 107)⟩,⟨Z1659,(R Z6014 u108 108),Z1659,Z1659⟩,⟨Z2576,(R (R Z7198 u16 16) u108 108),Z2576,Z2576⟩,Z3647⟩,⟨⟨(R u1 Z814 1),Z5273,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1835,Z6382,Z1835,Z1835⟩,⟨Z2772,(R (R Z7464 u16 16) u108 108),Z2772,Z2772⟩,Z3863⟩⟩,⟨⟨⟨Z162,Z4490,Z162,Z162⟩,⟨(R Z1101 u30 30),Z5497,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2162,(R Z6839 u28 28),Z2162,Z2162⟩,⟨(R (R Z3121 u108 108) u116 116),(R Z7749 u28 28),(R (R Z3121 u108 108) u116 116),(R (R Z3121 u108 108) u116 116)⟩⟩,⟨⟨(R u71 Z366 71),Z4847,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1370,(R (R Z5738 u38 38) u102 102),Z1370,Z1370⟩,⟨(R u63 Z2404 63),(R Z7029 u116 116),(R u63 Z2404 63),(R u63 Z2404 63)⟩,Z3456⟩,⟨⟨Z580,(R Z5151 u84 84),Z580,Z580⟩,⟨Z1726,(R Z6094 u116 116),Z1726,Z1726⟩,⟨Z2623,(R Z7289 u108 108),Z2623,Z2623⟩,Z3725⟩,⟨⟨Z875,(R (R Z5346 u90 90) u96 96),Z875,Z875⟩,⟨(R Z1893 u38 38),Z6502,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u120 Z2852 120),Z7490,(R u120 Z2852 120),(R u120 Z2852 120)⟩,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z4148 u38 38) u84 84) u102 102),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z942,(R Z5377 u90 90),Z942,Z942⟩,⟨(R u7 Z1997 7),(R Z6682 u116 116),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z2939 57),(R Z7568 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4584,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1143 7),(R Z5626 u96 96),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u107 Z2241 107),(R Z6880 u108 108),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),Z7798,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨Z440,Z4896,Z440,Z440⟩,⟨(R (R Z1445 u84 84) u96 96),Z5819,(R (R Z1445 u84 84) u96 96),(R (R Z1445 u84 84) u96 96)⟩,⟨Z2488,Z7106,Z2488,Z2488⟩,Z3546⟩,⟨⟨(R (R u14 Z677 14) u30 30),(R (R Z5211 u38 38) u102 102),(R (R u14 Z677 14) u30 30),(R (R u14 Z677 14) u30 30)⟩,⟨Z1788,(R Z6194 u28 28),Z1788,Z1788⟩,⟨Z2670,(R Z7410 u16 16),Z2670,Z2670⟩,Z3783⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4237,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z983,(R Z5437 u96 96),Z983,Z983⟩,⟨(R u120 Z2062 120),(R Z6749 u16 16),(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z7633 u28 28),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4761 u84 84),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1193,Z5666,Z1193,Z1193⟩,⟨(R Z2316 u61 61),Z6898,(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨Z3355,(R Z7823 u108 108),Z3355,Z3355⟩⟩,⟨⟨Z493,(R (R Z5082 u84 84) u90 90),Z493,Z493⟩,⟨(R u63 Z1560 63),Z5962,(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨(R u121 Z2538 121),(R Z7161 u116 116),(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3616⟩,⟨⟨(R u71 Z748 71),Z5256,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1823,(R Z6330 u16 16),Z1823,Z1823⟩,⟨(R Z2744 u61 61),(R (R Z7448 u16 16) u28 28),(R Z2744 u61 61),(R Z2744 u61 61)⟩,Z3824⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4328 u38 38) u102 102),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u93 Z1064 93),(R (R Z5460 u38 38) u102 102),(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z6793,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u121 (R u107 Z3047 107) 121),(R Z7714 u108 108),(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨Z334,(R Z4793 u90 90),Z334,Z334⟩,⟨(R u121 (R u93 Z1280 93) 121),(R (R Z5711 u38 38) u102 102),(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨Z2348,(R Z6980 u116 116),Z2348,Z2348⟩,Z3427⟩,⟨⟨Z540,(R Z5131 u84 84),Z540,Z540⟩,⟨(R u1 Z1672 1),Z6030,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2584,(R Z7217 u28 28),Z2584,Z2584⟩,Z3663⟩,⟨⟨(R u1 Z827 1),Z5293,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1845,Z6398,Z1845,Z1845⟩,⟨(R u126 (R u120 Z2800 120) 126),(R (R Z7470 u16 16) u108 108),(R u126 (R u120 Z2800 120) 126),(R u126 (R u120 Z2800 120) 126)⟩,Z3873⟩⟩,⟨⟨⟨Z166,(R (R Z4514 u38 38) u102 102),Z166,Z166⟩,⟨Z1113,(R Z5591 u96 96),Z1113,Z1113⟩,⟨(R Z2185 u108 108),(R (R Z6844 u28 28) u108 108),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R (R u62 (R (R Z3194 u30 30) u61 61) 62) u64 64),(R Z7753 u28 28),(R (R u62 (R (R Z3194 u30 30) u61 61) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4853 u38 38) u102 102),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1376,(R (R Z5745 u38 38) u102 102),Z1376,Z1376⟩,⟨(R u107 Z2428 107),(R Z7051 u116 116),(R u107 Z2428 107),(R u107 Z2428 107)⟩,Z3491⟩,⟨⟨Z589,(R Z5170 u84 84),Z589,Z589⟩,⟨(R Z1738 u38 38),(R Z6110 u16 16),(R Z1738 u38 38),(R Z1738 u38 38)⟩,⟨Z2637,(R Z7302 u16 16),Z2637,Z2637⟩,Z3735⟩,⟨⟨Z884,(R Z5353 u90 90),Z884,Z884⟩,⟨Z1914,(R Z6534 u28 28),Z1914,Z1914⟩,⟨(R u120 Z2858 120),(R Z7502 u28 28),(R u120 Z2858 120),(R u120 Z2858 120)⟩,(R Z3988 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4010,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R Z912 u84 84) u90 90),(R Z5361 u90 90),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1923,(R (R Z6562 u28 28) u116 116),Z1923,Z1923⟩,⟨(R u120 Z2912 120),(R Z7520 u116 116),(R u120 Z2912 120),(R u120 Z2912 120)⟩⟩,⟨⟨Z189,(R (R Z4535 u38 38) u102 102),Z189,Z189⟩,⟨Z1124,(R (R (R Z5602 u38 38) u96 96) u102 102),Z1124,Z1124⟩,⟨(R u107 Z2228 107),Z6858,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u126 Z3204 126),(R (R Z7763 u28 28) u108 108),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u1 Z398 1),Z4862,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1388,Z5766,Z1388,Z1388⟩,⟨(R u107 Z2440 107),(R Z7075 u16 16),(R u107 Z2440 107),(R u107 Z2440 107)⟩,Z3505⟩,⟨⟨(R Z598 u108 108),(R Z5178 u84 84),(R Z598 u108 108),(R Z598 u108 108)⟩,⟨Z1753,(R Z6130 u28 28),Z1753,Z1753⟩,⟨Z2657,(R (R Z7360 u28 28) u116 116),Z2657,Z2657⟩,Z3754⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4170 u84 84),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z966 u84 84),(R Z5397 u90 90),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u71 Z2016 71),(R Z6721 u28 28),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R u57 Z2948 57) u61 61),(R Z7590 u28 28),(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨Z285,Z4666,Z285,Z285⟩,⟨(R u71 Z1158 71),(R Z5636 u96 96),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2257,Z6887,Z2257,Z2257⟩,⟨Z3319,(R Z7808 u108 108),Z3319,Z3319⟩⟩,⟨⟨(R u14 Z457 14),(R Z5063 u84 84),(R u14 Z457 14),(R u14 Z457 14)⟩,⟨(R u93 Z1484 93),Z5833,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R Z2501 u108 108),(R Z7126 u116 116),(R Z2501 u108 108),(R Z2501 u108 108)⟩,Z3566⟩,⟨⟨(R u7 Z720 7),(R (R (R Z5236 u38 38) u96 96) u102 102),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u107 Z1796 107),Z6262,(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨Z2681,(R (R Z7424 u16 16) u28 28),Z2681,Z2681⟩,Z3795⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z4270 u38 38) u90 90) u102 102),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1023,Z5446,Z1023,Z1023⟩,⟨(R u120 Z2076 120),(R Z6764 u16 16),(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z7649 u28 28),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u71 Z322 71),Z4772,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u120 Z1224 120),Z5687,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2326,(R (R Z6936 u16 16) u28 28),Z2326,Z2326⟩,⟨Z3375,(R Z7832 u116 116),Z3375,Z3375⟩⟩,⟨⟨(R Z518 u43 43),(R Z5092 u84 84),(R Z518 u43 43),(R Z518 u43 43)⟩,⟨(R u93 Z1590 93),Z5986,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u121 Z2548 121),(R (R Z7168 u108 108) u116 116),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3633⟩,⟨⟨(R (R Z805 u78 78) u96 96),(R (R Z5263 u38 38) u102 102),(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,⟨Z1828,Z6350,Z1828,Z1828⟩,⟨Z2761,(R Z7454 u16 16),Z2761,Z2761⟩,Z3837⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R (R Z4427 u38 38) u96 96) u102 102),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1079,Z5471,Z1079,Z1079⟩,⟨Z2147,Z6807,Z2147,Z2147⟩,⟨Z3071,(R (R Z7737 u28 28) u108 108),Z3071,Z3071⟩⟩,⟨⟨(R u7 Z341 7),(R Z4828 u96 96),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1358,(R (R Z5726 u38 38) u102 102),Z1358,Z1358⟩,⟨(R u62 (R u14 Z2364 14) 62),(R Z6996 u28 28),(R u62 (R u14 Z2364 14) 62),(R u62 (R u14 Z2364 14) 62)⟩,Z3445⟩,⟨⟨Z561,(R (R (R Z5138 u38 38) u84 84) u102 102),Z561,Z561⟩,⟨(R u65 Z1698 65),Z6066,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2608 u116 116),(R Z7254 u28 28),(R Z2608 u116 116),(R Z2608 u116 116)⟩,Z3696⟩,⟨⟨(R u65 Z849 65),(R Z5321 u90 90),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1866 u108 108),(R Z6434 u108 108),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u126 Z2816 126),(R Z7480 u16 16),(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z3878⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4024,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R Z916 u84 84) u90 90),(R (R (R Z5367 u38 38) u90 90) u102 102),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u7 Z1986 7),Z6610,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u120 Z2924 120),(R Z7544 u116 116),(R u120 Z2924 120),(R u120 Z2924 120)⟩⟩,⟨⟨Z194,(R (R Z4546 u38 38) u102 102),Z194,Z194⟩,⟨Z1128,(R Z5609 u96 96),Z1128,Z1128⟩,⟨(R u107 Z2234 107),(R Z6865 u108 108),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u126 Z3208 126),(R (R Z7768 u28 28) u116 116),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u65 Z422 65),Z4881,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1392,Z5772,Z1392,Z1392⟩,⟨(R Z2475 u64 64),(R Z7079 u16 16),(R Z2475 u64 64),(R Z2475 u64 64)⟩,Z3517⟩,⟨⟨(R u93 Z641 93),(R Z5193 u90 90),(R u93 Z641 93),(R u93 Z641 93)⟩,⟨(R Z1760 u102 102),Z6150,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R Z2661 u116 116),(R Z7400 u16 16),(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4208,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z971,(R Z5403 u90 90),Z971,Z971⟩,⟨(R u71 Z2022 71),Z6735,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z2953 121),(R Z7594 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R (R Z298 u78 78) u102 102),Z4694,(R (R Z298 u78 78) u102 102),(R (R Z298 u78 78) u102 102)⟩,⟨(R u71 Z1167 71),(R (R Z5655 u38 38) u102 102),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2261,(R Z6891 u28 28),Z2261,Z2261⟩,⟨Z3326,(R (R Z7813 u108 108) u116 116),Z3326,Z3326⟩⟩,⟨⟨Z481,(R Z5071 u84 84),Z481,Z481⟩,⟨(R (R u93 Z1495 93) u125 125),Z5843,(R (R u93 Z1495 93) u125 125),(R (R u93 Z1495 93) u125 125)⟩,⟨(R Z2505 u108 108),(R Z7143 u116 116),(R Z2505 u108 108),(R Z2505 u108 108)⟩,Z3572⟩,⟨⟨(R u71 Z733 71),(R Z5245 u96 96),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u107 Z1808 107),(R Z6298 u16 16),(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨(R Z2691 u56 56),(R Z7437 u16 16),(R Z2691 u56 56),(R Z2691 u56 56)⟩,Z3803⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4287 u90 90),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1047 u29 29),Z5450,(R Z1047 u29 29),(R Z1047 u29 29)⟩,⟨(R Z2105 u43 43),(R (R Z6783 u16 16) u28 28),(R Z2105 u43 43),(R Z2105 u43 43)⟩,⟨Z3018,(R Z7671 u116 116),Z3018,Z3018⟩⟩,⟨⟨(R u71 Z327 71),Z4778,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u57 Z1244 57),Z5693,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2336,(R (R Z6944 u16 16) u116 116),Z2336,Z2336⟩,⟨Z3385,(R (R Z7838 u108 108) u116 116),Z3385,Z3385⟩⟩,⟨⟨(R u107 Z523 107),(R (R Z5115 u84 84) u96 96),(R u107 Z523 107),(R u107 Z523 107)⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),Z6002,(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,⟨Z2560,(R Z7186 u116 116),Z2560,Z2560⟩,Z3642⟩,⟨⟨(R Z809 u96 96),Z5270,(R Z809 u96 96),(R Z809 u96 96)⟩,⟨Z1832,Z6370,Z1832,Z1832⟩,⟨(R Z2769 u125 125),(R (R Z7459 u16 16) u116 116),(R Z2769 u125 125),(R Z2769 u125 125)⟩,Z3860⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4462 u96 96),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1092,Z5489,Z1092,Z1092⟩,⟨Z2157,(R Z6819 u28 28),Z2157,Z2157⟩,⟨(R (R Z3097 u28 28) u64 64),(R Z7743 u28 28),(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨(R u71 Z363 71),Z4842,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1365 u28 28),(R (R Z5733 u38 38) u102 102),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u126 Z2386 126),(R Z7020 u116 116),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3452⟩,⟨⟨Z575,(R (R (R Z5144 u38 38) u84 84) u102 102),Z575,Z575⟩,⟨(R u65 Z1704 65),Z6082,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2613,(R Z7279 u108 108),Z2613,Z2613⟩,Z3710⟩,⟨⟨(R u65 Z856 65),(R (R (R (R Z5341 u38 38) u90 90) u96 96) u102 102),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R Z1870 u108 108) u116 116),(R Z6486 u116 116),(R (R Z1870 u108 108) u116 116),(R (R Z1870 u108 108) u116 116)⟩,⟨(R u63 Z2842 63),(R (R Z7485 u16 16) u108 108),(R u63 Z2842 63),(R u63 Z2842 63)⟩,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4126 u84 84) u90 90),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z938,(R Z5374 u90 90),Z938,Z938⟩,⟨(R u7 Z1993 7),(R Z6646 u116 116),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u120 Z2928 120),(R Z7561 u108 108),(R u120 Z2928 120),(R u120 Z2928 120)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4566,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1137 7),(R Z5613 u96 96),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R u107 Z2238 107) u108 108),(R Z6876 u116 116),(R (R u107 Z2238 107) u108 108),(R (R u107 Z2238 107) u108 108)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z7785 u116 116),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u65 Z430 65),Z4889,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u96 96),Z5779,(R (R (R Z1442 u84 84) u90 90) u96 96),(R (R (R Z1442 u84 84) u90 90) u96 96)⟩,⟨(R (R Z2480 u16 16) u64 64),(R Z7091 u108 108),(R (R Z2480 u16 16) u64 64),(R (R Z2480 u16 16) u64 64)⟩,Z3528⟩,⟨⟨(R (R (R u14 Z673 14) u16 16) u30 30),(R Z5198 u90 90),(R (R (R u14 Z673 14) u16 16) u30 30),(R (R (R u14 Z673 14) u16 16) u30 30)⟩,⟨(R Z1764 u102 102),Z6166,(R Z1764 u102 102),(R Z1764 u102 102)⟩,⟨Z2665,(R (R Z7407 u16 16) u108 108),Z2665,Z2665⟩,Z3776⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4216,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z977,(R Z5431 u96 96),Z977,Z977⟩,⟨(R (R Z2053 u38 38) u56 56),(R Z6744 u108 108),(R (R Z2053 u38 38) u56 56),(R (R Z2053 u38 38) u56 56)⟩,⟨(R u121 Z2961 121),(R Z7616 u116 116),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4756 u84 84),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u71 Z1174 71),(R (R Z5659 u38 38) u102 102),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2267 u43 43),Z6895,(R Z2267 u43 43),(R Z2267 u43 43)⟩,⟨Z3351,(R Z7819 u108 108),Z3351,Z3351⟩⟩,⟨⟨(R Z490 u90 90),(R (R (R (R Z5077 u38 38) u84 84) u90 90) u102 102),(R Z490 u90 90),(R Z490 u90 90)⟩,⟨(R (R u93 Z1499 93) u125 125),Z5858,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u57 Z2512 57),(R Z7154 u108 108),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3613⟩,⟨⟨(R u71 Z742 71),Z5252,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1820,(R Z6314 u16 16),Z1820,Z1820⟩,⟨Z2735,(R (R Z7445 u16 16) u28 28),Z2735,Z2735⟩,Z3809⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4322,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u93 Z1054 93),(R (R Z5457 u38 38) u102 102),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨(R u121 Z2119 121),(R (R Z6789 u16 16) u108 108),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u63 (R u57 Z3029 57) 63),(R Z7690 u28 28),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4789 u90 90),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u121 Z1276 121),Z5703,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2345 u125 125),(R Z6961 u28 28),(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3422,(R Z7845 u108 108),Z3422,Z3422⟩⟩,⟨⟨(R u107 Z532 107),(R (R Z5125 u84 84) u96 96),(R u107 Z532 107),(R u107 Z532 107)⟩,⟨(R u1 Z1663 1),Z6018,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2579,(R (R Z7200 u16 16) u116 116),Z2579,Z2579⟩,Z3649⟩,⟨⟨(R u1 Z817 1),Z5275,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1836,(R Z6386 u108 108),Z1836,Z1836⟩,⟨(R u62 Z2777 62),(R Z7465 u16 16),(R u62 Z2777 62),(R u62 Z2777 62)⟩,Z3864⟩⟩,⟨⟨⟨Z163,Z4494,Z163,Z163⟩,⟨Z1103,Z5504,Z1103,Z1103⟩,⟨Z2171,(R Z6840 u28 28),Z2171,Z2171⟩,⟨(R u62 Z3188 62),(R (R Z7750 u28 28) u108 108),(R u62 Z3188 62),(R u62 Z3188 62)⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z4849 u38 38) u102 102),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1372,(R (R Z5739 u38 38) u102 102),Z1372,Z1372⟩,⟨(R u63 Z2409 63),(R (R Z7032 u108 108) u116 116),(R u63 Z2409 63),(R u63 Z2409 63)⟩,Z3458⟩,⟨⟨Z583,(R Z5152 u84 84),Z583,Z583⟩,⟨(R Z1734 u38 38),Z6098,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2632,(R Z7290 u116 116),Z2632,Z2632⟩,Z3729⟩,⟨⟨Z877,(R (R Z5347 u90 90) u96 96),Z877,Z877⟩,⟨(R Z1894 u38 38),(R Z6518 u108 108),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u120 Z2854 120),(R Z7491 u28 28),(R u120 Z2854 120),(R u120 Z2854 120)⟩,Z3895⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4150 u84 84),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z943,(R Z5380 u90 90),Z943,Z943⟩,⟨(R u71 Z2007 71),(R (R Z6694 u108 108) u116 116),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z2940 57),(R Z7578 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4650,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1145 7),(R Z5628 u96 96),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2253,(R Z6883 u116 116),Z2253,Z2253⟩,⟨(R u126 (R u120 Z3301 120) 126),(R Z7799 u108 108),(R u126 (R u120 Z3301 120) 126),(R u126 (R u120 Z3301 120) 126)⟩⟩,⟨⟨(R u14 Z446 14),(R Z5058 u84 84),(R u14 Z446 14),(R u14 Z446 14)⟩,⟨(R (R (R Z1446 u84 84) u90 90) u96 96),Z5821,(R (R (R Z1446 u84 84) u90 90) u96 96),(R (R (R Z1446 u84 84) u90 90) u96 96)⟩,⟨Z2489,(R Z7114 u108 108),Z2489,Z2489⟩,Z3547⟩,⟨⟨(R (R (R u14 Z678 14) u16 16) u30 30),Z5216,(R (R (R u14 Z678 14) u16 16) u30 30),(R (R (R u14 Z678 14) u16 16) u30 30)⟩,⟨(R Z1789 u43 43),Z6202,(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨Z2674,(R (R Z7413 u16 16) u28 28),Z2674,Z2674⟩,Z3784⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4240,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z986,(R Z5438 u96 96),Z986,Z986⟩,⟨(R u120 Z2064 120),(R Z6754 u28 28),(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨Z2965,(R Z7639 u108 108),Z2965,Z2965⟩⟩,⟨⟨(R u71 Z318 71),(R Z4762 u84 84),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1199,Z5667,Z1199,Z1199⟩,⟨(R Z2318 u61 61),(R Z6899 u116 116),(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨Z3357,(R Z7825 u116 116),Z3357,Z3357⟩⟩,⟨⟨Z499,(R (R Z5083 u84 84) u90 90),Z499,Z499⟩,⟨(R u63 Z1562 63),(R Z5970 u16 16),(R u63 Z1562 63),(R u63 Z1562 63)⟩,⟨(R u121 Z2541 121),(R Z7163 u108 108),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3618⟩,⟨⟨(R u71 Z749 71),(R (R Z5258 u38 38) u102 102),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1824,(R (R Z6334 u16 16) u108 108),Z1824,Z1824⟩,⟨(R Z2745 u61 61),(R (R (R Z7449 u16 16) u28 28) u108 108),(R Z2745 u61 61),(R Z2745 u61 61)⟩,Z3825⟩⟩,⟨⟨⟨Z88,Z4342,Z88,Z88⟩,⟨(R u93 Z1067 93),(R (R Z5462 u38 38) u102 102),(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨(R u121 Z2126 121),Z6795,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z3048 121),(R Z7716 u116 116),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4794 u90 90),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R Z1310 u28 28) u30 30),(R (R Z5712 u38 38) u102 102),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u62 Z2351 62),(R Z6982 u28 28),(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3428⟩,⟨⟨Z546,(R Z5132 u84 84),Z546,Z546⟩,⟨(R u65 Z1689 65),(R Z6042 u16 16),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2585,(R Z7228 u28 28),Z2585,Z2585⟩,Z3665⟩,⟨⟨(R u65 Z840 65),Z5296,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1848,Z6406,Z1848,Z1848⟩,⟨(R u126 Z2803 126),(R Z7471 u16 16),(R u126 Z2803 126),(R u126 Z2803 126)⟩,Z3874⟩⟩,⟨⟨⟨Z178,(R (R Z4515 u38 38) u102 102),Z178,Z178⟩,⟨Z1114,(R Z5592 u96 96),Z1114,Z1114⟩,⟨(R Z2186 u108 108),(R (R Z6846 u28 28) u116 116),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u126 Z3200 126),(R (R Z7755 u28 28) u108 108),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z386,(R (R Z4854 u38 38) u102 102),Z386,Z386⟩,⟨Z1377,(R (R Z5748 u38 38) u102 102),Z1377,Z1377⟩,⟨Z2429,(R Z7053 u16 16),Z2429,Z2429⟩,Z3498⟩,⟨⟨(R Z594 u108 108),(R Z5172 u84 84),(R Z594 u108 108),(R Z594 u108 108)⟩,⟨Z1740,Z6114,Z1740,Z1740⟩,⟨Z2651,(R (R Z7305 u16 16) u116 116),Z2651,Z2651⟩,Z3737⟩,⟨⟨Z887,(R Z5356 u90 90),Z887,Z887⟩,⟨(R Z1919 u102 102),(R Z6538 u28 28),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2863,(R Z7508 u108 108),Z2863,Z2863⟩,Z4002⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36670 ok36670)
