import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
private def s37745 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 136348770959367) (lf 7453232291282698944544) (lf 57349)) (node (lf 4362346513) (lf 9150638988642703196188) (lf 4362346513) (lf 4362346513)) (node (lf 106115691405471) (lf 1117024657037197384) (lf 106115691405471) (lf 106115691405471)) (node (lf 15772442819) (lf 8781559980984648679432) (lf 15772442819) (lf 15772442819))) (node (node (lf 221195) (lf 100064618414134) (lf 7305793449980110340134) (lf 221195)) (node (lf 1368229) (lf 9150422829054728552500) (lf 1368229) (lf 1368229)) (node (lf 1630279) (lf 9150639029324633423974) (lf 1630279) (lf 1630279)) (node (lf 16175177901) (lf 882806691430170636) (lf 16175177901) (lf 16175177901))) (node (node (lf 10805715081) (lf 1053954470104891403) (lf 118759604600920) (lf 10805715081)) (node (lf 7449468971) (lf 1080963973643829302) (lf 7449468971) (lf 7449468971)) (node (lf 130305886871693) (lf 1103492972131467326) (lf 130305886871693) (lf 130305886871693)) (node (lf 2007269) (lf 828759098391920660) (lf 2007269) (lf 2007269))) (node (node (lf 48380659286036) (lf 8486276978811053899804) (lf 48380659286036) (lf 48380659286036)) (node (lf 9002839869819446395028) (lf 105558888218688) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 119311307530437) (lf 7453205256490795139080) (lf 119311307530437) (lf 119311307530437)) (node (lf 3326235) (lf 855785094336987158) (lf 3326235) (lf 3326235)))) (node (node (node (lf 1597573) (lf 981870490002604060) (lf 7305793446681575456800) (lf 1597573)) (node (lf 11208532131) (lf 9150404810258172526636) (lf 11208532131) (lf 11208532131)) (node (lf 35738289045536) (lf 9150639015030982262860) (lf 35738289045536) (lf 35738289045536)) (node (lf 61029808136231) (lf 7453151215494289850380) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 112710479126669) (lf 102263910219834) (lf 101166479032362) (lf 112710479126669)) (node (lf 1400875) (lf 1116991671688036404) (lf 1400875) (lf 1400875)) (node (lf 44535120453701) (lf 134699301978120) (lf 44535120453701) (lf 44535120453701)) (node (lf 16175194347) (lf 7969930265536739541004) (lf 16175194347) (lf 16175194347))) (node (node (lf 14161191059) (lf 1117009263874179079) (lf 7969930296323065118788) (lf 14161191059)) (node (lf 62126769446959) (lf 1116992771199778870) (lf 62126769446959) (lf 62126769446959)) (node (lf 6375989323) (lf 6124949611188743929864) (lf 6375989323) (lf 6375989323)) (node (lf 2039929) (lf 7453367392674450538516) (lf 2039929) (lf 2039929))) (node (node (lf 102815008776339) (lf 8633895967397272535068) (lf 102815008776339) (lf 102815008776339)) (node (lf 105015642841255) (lf 981890277923536960) (lf 105015642841255) (lf 105015642841255)) (node (lf 48934106603593) (lf 7231871349203642138632) (lf 48934106603593) (lf 48934106603593)) (node (lf 3260715) (lf 7453376400973216923670) (lf 3260715) (lf 3260715)))) (node (node (node (lf 4630585349) (lf 954857688331354156) (lf 828755800930730020) (lf 4630585349)) (node (lf 55528894275589) (lf 1116987273641525292) (lf 55528894275589) (lf 55528894275589)) (node (lf 13624713411) (lf 9150611997831264501844) (lf 13624713411) (lf 13624713411)) (node (lf 1892581) (lf 7969669056758351577100) (lf 1892581) (lf 1892581))) (node (node (lf 647215) (lf 1053947875249963072) (lf 909828291610361904) (lf 647215)) (node (lf 8633913991695816810634) (lf 1053941275965440052) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 99739700883462732043010058) (lf 1103492969447112726) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 62129789599792) (lf 6272586620770541846548) (lf 62129789599792) (lf 62129789599792))) (node (node (lf 117108525670547) (lf 1026940571136852058) (lf 117108525670547) (lf 117108525670547)) (node (lf 132504104607917) (lf 7822284280641524072506) (lf 132504104607917) (lf 132504104607917)) (node (lf 62127843418185) (lf 7231790284410349322248) (lf 62127843418185) (lf 62127843418185)) (node (lf 3187075) (lf 7305604289999667413014) (lf 3187075) (lf 3187075))) (node (node (lf 17594132365324) (lf 1026906483658915868) (lf 17594132365324) (lf 17594132365324)) (node (lf 12953526453) (lf 981896874993221704) (lf 12953526453) (lf 12953526453)) (node (lf 51683154083866) (lf 7231916385199915925512) (lf 51683154083866) (lf 51683154083866)) (node (lf 3260743) (lf 7231844337501482516506) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1105927) (lf 98960878764043) (lf 7674755351953225105444) (lf 1105927)) (node (lf 125906229436549) (lf 9150566939844758159404) (lf 125906229436549) (lf 125906229436549)) (node (lf 55531042086981) (lf 1117019159478976598) (lf 55531042086981) (lf 55531042086981)) (node (lf 130307900334251) (lf 7231844329804901122060) (lf 130307900334251) (lf 130307900334251))) (node (node (lf 7600842271574581133446) (lf 128651921014856) (lf 909831590682116158) (lf 7600842271574581133446)) (node (lf 130303739125901) (lf 837769591081353270) (lf 130303739125901) (lf 130303739125901)) (node (lf 8634058123378647646346) (lf 1103500667102363686) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 811091) (lf 7969714097152671875092) (lf 811091) (lf 811091))) (node (node (lf 5838921751) (lf 1080990361923141643) (lf 5838921751) (lf 5838921751)) (node (lf 12282388643) (lf 9150539925943575281722) (lf 12282388643) (lf 12282388643)) (node (lf 5839167571) (lf 7453160220494521352200) (lf 5839167571) (lf 5839167571)) (node (lf 3326221) (lf 828753600967917590) (lf 3326221) (lf 3326221))) (node (node (lf 4228112411) (lf 981870486714236956) (lf 4228112411) (lf 4228112411)) (node (lf 104466155454634) (lf 128649974693960) (lf 104466155454634) (lf 104466155454634)) (node (lf 1769632) (lf 7453340364479616499720) (lf 1769632) (lf 1769632)) (node (lf 3244383) (lf 882806692369694746) (lf 3244383) (lf 3244383))))) (node (node (node (node (lf 548869) (lf 810733704162213916) (lf 7305703374689027883040) (lf 548869)) (node (lf 12953329823) (lf 7822230229749414133804) (lf 12953329823) (lf 12953329823)) (node (lf 12953575599) (lf 8486457149184428113996) (lf 12953575599) (lf 12953575599)) (node (lf 6778798148) (lf 972852292611670024) (lf 6778798148) (lf 6778798148))) (node (node (lf 1269899) (lf 981884783653765174) (lf 7969885243834116915238) (lf 1269899)) (node (lf 1368201) (lf 8043645206227906461748) (lf 1368201) (lf 1368201)) (node (lf 56630151028807) (lf 1103463281693196296) (lf 56630151028807) (lf 56630151028807)) (node (lf 8855504637150434525356) (lf 101164465766412) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 14027071633) (lf 1117004865827602439) (lf 7453367415764194721854) (lf 14027071633)) (node (lf 11879702699) (lf 9150503894947532996662) (lf 11879702699) (lf 11879702699)) (node (lf 130305886822541) (lf 1103496271203270726) (lf 130305886822541) (lf 130305886822541)) (node (lf 8121147495) (lf 7674638249566820237332) (lf 8121147495) (lf 8121147495))) (node (node (lf 50031738740763) (lf 7527082315773431414812) (lf 50031738740763) (lf 50031738740763)) (node (lf 34638307581975) (lf 1053947873035092032) (lf 34638307581975) (lf 34638307581975)) (node (lf 1098997070630109380) (lf 8781370829800298774536) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 3178789) (lf 936849887629803542) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1597575) (lf 1116978477548142603) (lf 882793494203629600) (lf 1597575)) (node (lf 11476983971) (lf 7822284272944942678060) (lf 11476983971) (lf 11476983971)) (node (lf 106115691323553) (lf 1035944469373567060) (lf 106115691323553) (lf 106115691323553)) (node (lf 15504007367) (lf 8781316788803793485836) (lf 15504007367) (lf 15504007367))) (node (node (lf 112711552835717) (lf 1053944576715079738) (lf 7453367404769078444074) (lf 112711552835717)) (node (lf 90067113590792198824411146) (lf 8486421107193269551156) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 44535120453641) (lf 134702523580428) (lf 44535120453641) (lf 44535120453641)) (node (lf 16175194287) (lf 6124994653782087483412) (lf 16175194287) (lf 16175194287))) (node (node (lf 12013756563) (lf 119856096297046) (lf 7969903275824812474438) (lf 12013756563)) (node (lf 11215908654132681342992) (lf 8855419040162426601526) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 7449862223) (lf 7231754255613330292744) (lf 7449862223) (lf 7449862223)) (node (lf 991320) (lf 7674737328758622568468) (lf 991320) (lf 991320))) (node (node (lf 8043492070650799079562) (lf 7822257242551085383708) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 7010591510958326464662) (lf 1116998268757917760) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 5973401673) (lf 7969741112153366380552) (lf 5973401673) (lf 5973401673)) (node (lf 3244337) (lf 8781541974282720559126) (lf 3244337) (lf 3244337)))) (node (node (node (lf 4630814725) (lf 981879286095626284) (lf 828759099465662500) (lf 4630814725)) (node (lf 11611185315) (lf 8043735273822407524396) (lf 11611185315) (lf 11611185315)) (node (lf 14161600707) (lf 9150639019429028773972) (lf 14161600707) (lf 14161600707)) (node (lf 2040037) (lf 6272586616372495335436) (lf 2040037) (lf 2040037))) (node (node (lf 1302673) (lf 112159246352456) (lf 7453340386469849055280) (lf 1302673)) (node (lf 26941055131685) (lf 8486484157588052852788) (lf 26941055131685) (lf 26941055131685)) (node (lf 120410416455883) (lf 134702523744288) (lf 120410416455883) (lf 120410416455883)) (node (lf 132507192107185) (lf 7231817312605183361044) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 117110136348821) (lf 1117012562409111563) (lf 117110136348821) (lf 117110136348821)) (node (lf 132504104607889) (lf 102260353335354) (lf 132504104607889) (lf 132504104607889)) (node (lf 101553901283135817486237712) (lf 7969660047360073564168) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 3318163) (lf 828750302432985110) (lf 3318163) (lf 3318163))) (node (node (lf 88521223348365) (lf 1116978477548503068) (lf 88521223348365) (lf 88521223348365)) (node (lf 1116998273120780468) (lf 1080976068271767624) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 14698561690) (lf 7969786148149640167432) (lf 14698561690) (lf 14698561690)) (node (lf 3195211) (lf 6272631660065350516762) (lf 3195211) (lf 3195211)))) (node (node (node (lf 581639) (lf 954862086377865268) (lf 7453250308979743342630) (lf 581639)) (node (lf 10846928735012479320070) (lf 9150638997438796218412) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 117111747289283) (lf 8486529214475047567450) (lf 117111747289283) (lf 117111747289283)) (node (lf 131407411765419) (lf 828752500785184780) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 3288473613) (lf 136347495497735) (lf 972885284000301124) (lf 3288473613)) (node (lf 792728653582860428) (lf 7822284278442500816950) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 44535388921869) (lf 1103486374122078256) (lf 44535388921869) (lf 44535388921869)) (node (lf 2023669) (lf 7305649324896429572116) (lf 2023669) (lf 2023669))) (node (node (lf 100065692762246) (lf 1080992560946429963) (lf 100065692762246) (lf 100065692762246)) (node (lf 6863008549520194945170) (lf 1080966172667199546) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 14295916739) (lf 8781325793804024987656) (lf 14295916739) (lf 14295916739)) (node (lf 3260687) (lf 7674593214670058078230) (lf 3260687) (lf 3260687))) (node (node (lf 6375858207) (lf 1116978477548617756) (lf 6375858207) (lf 6375858207)) (node (lf 855786745484361882) (lf 1035947767908483144) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 6913040483) (lf 7674728314962298044424) (lf 6913040483) (lf 6913040483)) (node (lf 3162479) (lf 101165405290522) (lf 3162479) (lf 3162479))))) (node (node (node (node (lf 286739) (lf 85766739034119) (lf 855785095008075808) (lf 286739)) (node (lf 12953329809) (lf 7084369473998944649260) (lf 12953329809) (lf 12953329809)) (node (lf 12819325087) (lf 1053954470104973388) (lf 12819325087) (lf 12819325087)) (node (lf 15906676963) (lf 6051198665889813790732) (lf 15906676963) (lf 15906676963))) (node (node (lf 42333143965709) (lf 1053942377691824182) (lf 7969930279830390702118) (lf 42333143965709)) (node (lf 12416491657) (lf 918833285130944564) (lf 12416491657) (lf 12416491657)) (node (lf 98530627489893313900199942) (lf 1103475376321282056) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 62129856929839) (lf 7305793435686459179020) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 1543675923) (lf 981901276328181844) (lf 909831584642318398) (lf 1543675923)) (node (lf 11745452199) (lf 8634031089679745056822) (lf 11745452199) (lf 11745452199)) (node (lf 1062962225558880396) (lf 1103500669518282826) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 7986798647) (lf 909828289731313684) (lf 7986798647) (lf 7986798647))) (node (node (lf 85232590957989897477251082) (lf 8486313007608072929308) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 531454995955236886) (lf 918839882871832640) (lf 531454995955236886) (lf 531454995955236886)) (node (lf 1098997070629994644) (lf 828752500516749320) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 3211559) (lf 7305766419586253045782) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1335443) (lf 819749699241558060) (lf 7969885240535582031904) (lf 1335443)) (node (lf 15235113123) (lf 918828887084433452) (lf 15235113123) (lf 15235113123)) (node (lf 106115624272032) (lf 8412697198885266473044) (lf 106115624272032) (lf 106115624272032)) (node (lf 16577781959) (lf 6272568601973985820684) (lf 16577781959) (lf 16577781959))) (node (node (lf 7527046280383705464964) (lf 105562444988480) (lf 7674737340853250474026) (lf 7527046280383705464964)) (node (lf 102816082665643) (lf 8043735278220454035508) (lf 102816082665643) (lf 102816082665643)) (node (lf 48933166948361) (lf 1103475377126588436) (lf 48933166948361) (lf 48933166948361)) (node (lf 16040943791) (lf 7010438369321756573716) (lf 16040943791) (lf 16040943791))) (node (node (lf 5704425491) (lf 126450683002891) (lf 8781587036667273412678) (lf 5704425491)) (node (lf 106114751783085) (lf 8855464076158700388406) (lf 106114751783085) (lf 106114751783085)) (node (lf 13893198023) (lf 7969624018563054534664) (lf 13893198023) (lf 13893198023)) (node (lf 2007277) (lf 7969903248337021779988) (lf 2007277) (lf 2007277))) (node (node (lf 1286173) (lf 9150422815860589019164) (lf 1286173) (lf 1286173)) (node (lf 9076653869361651826838) (lf 9150566950839874437184) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 8120901717) (lf 828755799051681800) (lf 8120901717) (lf 8120901717)) (node (lf 3244351) (lf 8781559988681230073878) (lf 3244351) (lf 3244351)))) (node (node (node (lf 13221568645) (lf 1053936880133685292) (lf 891813892295540772) (lf 13221568645)) (node (lf 125906229436579) (lf 8855392013067104190508) (lf 125906229436579) (lf 125906229436579)) (node (lf 8338874188302428700867) (lf 1053962166686400598) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 61030076604459) (lf 7231817308207136849932) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1433739) (lf 9060401224) (lf 7453376415266868084784) (lf 1433739)) (node (lf 26391299309604) (lf 8486529193584326639668) (lf 26391299309604) (lf 26391299309604)) (node (lf 129207314784459) (lf 1103489671851704356) (lf 129207314784459) (lf 129207314784459)) (node (lf 16175177937) (lf 6125039689778361270292) (lf 16175177937) (lf 16175177937))) (node (node (lf 954862087519248530) (lf 1053967666190827620) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 3959857203) (lf 1053944574500208698) (lf 3959857203) (lf 3959857203)) (node (lf 132505178595533) (lf 5903633718300100444168) (lf 132505178595533) (lf 132505178595533)) (node (lf 3227913) (lf 7969714098252183502870) (lf 3227913) (lf 3227913))) (node (node (lf 86321998758028) (lf 8633995046589074866204) (lf 86321998758028) (lf 86321998758028)) (node (lf 34088820293674) (lf 1026937269984591944) (lf 34088820293674) (lf 34088820293674)) (node (lf 52232909938767) (lf 882806691161735176) (lf 52232909938767) (lf 52232909938767)) (node (lf 3178833) (lf 828753601236353050) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1630343) (lf 1026919677798285323) (lf 882806693175001126) (lf 1630343)) (node (lf 12282290339) (lf 819754093999734836) (lf 12282290339) (lf 12282290339)) (node (lf 125907840311429) (lf 8855473103149164445786) (lf 125907840311429) (lf 125907840311429)) (node (lf 1062978719843958954) (lf 7453232280287582666764) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 5435957257) (lf 954875280248963148) (lf 108863999950918) (lf 5435957257)) (node (lf 1062946280693858444) (lf 9150449851752004452406) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 360330306353922060) (lf 1103496269726875696) (lf 360330306353922060) (lf 360330306353922060)) (node (lf 2023651) (lf 828753600833699860) (lf 2023651) (lf 2023651))) (node (node (lf 1543675913) (lf 1117024658043895920) (lf 1543675913) (lf 1543675913)) (node (lf 3557179412) (lf 8486529196882861523002) (lf 3557179412) (lf 3557179412)) (node (lf 981901281160872082) (lf 7305604282303086018568) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 3227927) (lf 7453250300183650320406) (lf 3227927) (lf 3227927))) (node (node (lf 10671579287) (lf 9150566931048665137180) (lf 10671579287) (lf 10671579287)) (node (lf 34638576148527) (lf 1035953265466703944) (lf 34638576148527) (lf 34638576148527)) (node (lf 6913024067) (lf 7453376393276635529224) (lf 6913024067) (lf 6913024067)) (node (lf 3342703) (lf 7674755346455666966554) (lf 3342703) (lf 3342703))))) (node (node (node (node (lf 1106053) (lf 954848891969896476) (lf 972878685319921696) (lf 1106053)) (node (lf 2885984291) (lf 8043600165833586163756) (lf 2885984291) (lf 2885984291)) (node (lf 1581121) (lf 8486529206778466173004) (lf 1581121) (lf 1581121)) (node (lf 15369543845) (lf 828743704692031500) (lf 15369543845) (lf 15369543845))) (node (node (lf 81000833945388945089052676) (lf 864793392365174842) (lf 882806693443436586) (lf 81000833945388945089052676)) (node (lf 1515697) (lf 1026919677798449204) (lf 1515697) (lf 1515697)) (node (lf 1035941177349128326) (lf 1103490769484300296) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 110620845065368920025317422) (lf 7969885229540465754124) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 5570224147) (lf 1035944469373550603) (lf 7969885260326791331908) (lf 5570224147)) (node (lf 16040452263) (lf 1026920777310191670) (lf 16040452263) (lf 16040452263)) (node (lf 5436465223) (lf 5534653800828964536328) (lf 5436465223) (lf 5436465223)) (node (lf 16712130743) (lf 1071957876316946452) (lf 16712130743) (lf 16712130743))) (node (node (lf 120407194837147) (lf 7527091322972686172188) (lf 120407194837147) (lf 120407194837147)) (node (lf 105015777091735) (lf 8412670166292385923136) (lf 105015777091735) (lf 105015777091735)) (node (lf 52232641372183) (lf 7969732104954111623176) (lf 52232641372183) (lf 52232641372183)) (node (lf 3326247) (lf 7674728322658879438870) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1089541) (lf 94567328710700) (lf 909815091967901728) (lf 1089541)) (node (lf 55528894275619) (lf 1026915279751938092) (lf 55528894275619) (lf 55528894275619)) (node (lf 4765294659) (lf 9150566961834990714964) (lf 4765294659) (lf 4765294659)) (node (lf 135805726941383) (lf 7231799293808627335180) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 647185) (lf 105562176667712) (lf 909820589526040618) (lf 647185)) (node (lf 129205167055019) (lf 8855392017465150701620) (lf 129205167055019) (lf 129205167055019)) (node (lf 1663051) (lf 1103492969312894996) (lf 1663051) (lf 1663051)) (node (lf 1974385) (lf 7674521155976508391444) (lf 1974385) (lf 1974385))) (node (node (lf 5704687637) (lf 136347495612423) (lf 5704687637) (lf 5704687637)) (node (lf 12953460909) (lf 8855491097756464660534) (lf 12953460909) (lf 12953460909)) (node (lf 1712209) (lf 5903624711100845686792) (lf 1712209) (lf 1712209)) (node (lf 16510730430) (lf 972858889681436692) (lf 16510730430) (lf 16510730430))) (node (node (lf 18143888187405) (lf 918820090991411228) (lf 18143888187405) (lf 18143888187405)) (node (lf 136901614297269) (lf 9150639008433912496192) (lf 136901614297269) (lf 136901614297269)) (node (lf 1794139) (lf 7674611221371986198536) (lf 1794139) (lf 1794139)) (node (lf 3227973) (lf 6272613645666841002010) (lf 3227973) (lf 3227973)))) (node (node (node (lf 11074183301) (lf 1116987274916986924) (lf 7674728330355460833316) (lf 11074183301)) (node (lf 12148056197) (lf 1080958476085805100) (lf 12148056197) (lf 12148056197)) (node (lf 55531042021443) (lf 1053967664244621398) (lf 55531042021443) (lf 55531042021443)) (node (lf 58830449360938) (lf 693631314737446924) (lf 58830449360938) (lf 58830449360938))) (node (node (lf 1695879) (lf 125353386082376) (lf 7969903263730184568880) (lf 1695879)) (node (lf 97318390292645) (lf 9150620987438333214772) (lf 97318390292645) (lf 97318390292645)) (node (lf 129207314768067) (lf 1103478676869480486) (lf 129207314768067) (lf 129207314768067)) (node (lf 1085498367919390896) (lf 7010483405318030360596) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 1237015) (lf 1117018059967332363) (lf 1237015) (lf 1237015)) (node (lf 12550840499) (lf 954865381355978810) (lf 12550840499) (lf 12550840499)) (node (lf 132505178579089) (lf 6493929528659879837704) (lf 132505178579089) (lf 132505178579089)) (node (lf 3195149) (lf 7231862349700968775702) (lf 3195149) (lf 3195149))) (node (node (lf 2214846487) (lf 8412670146501176623132) (lf 2214846487) (lf 2214846487)) (node (lf 105015911276715) (lf 1117009263874179144) (lf 105015911276715) (lf 105015911276715)) (node (lf 12913148743045081579550) (lf 972878683709308936) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3293521) (lf 7010528444612839030810) (lf 3293521) (lf 3293521)))) (node (node (node (lf 9740205138888510980100) (lf 1080962874132037643) (lf 972878685722574886) (lf 9740205138888510980100)) (node (lf 15503646887) (lf 9150404814656219037748) (lf 15503646887) (lf 15503646887)) (node (lf 1026932878448541828) (lf 8634112179761805312100) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 15906726093) (lf 7453250294686092181516) (lf 15906726093) (lf 15906726093))) (node (node (lf 9731940489) (lf 1026932874287022156) (lf 111063023206474) (lf 9731940489)) (node (lf 4228259887) (lf 981884780365283382) (lf 4228259887) (lf 4228259887)) (node (lf 130306155323595) (lf 134703463465030) (lf 130306155323595) (lf 130306155323595)) (node (lf 1859763) (lf 6494019607249497178132) (lf 1859763) (lf 1859763))) (node (node (lf 5972877321) (lf 774704902646890524) (lf 5972877321) (lf 5972877321)) (node (lf 99517816152213) (lf 9150639005135377612858) (lf 99517816152213) (lf 99517816152213)) (node (lf 48384216547348) (lf 6493974564656153624584) (lf 48384216547348) (lf 48384216547348)) (node (lf 3195163) (lf 7305703369191469744150) (lf 3195163) (lf 3195163))) (node (node (lf 1318945) (lf 9150611967044938924060) (lf 1318945) (lf 1318945)) (node (lf 11732417495893667069982) (lf 1053968763756265544) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 15369789603) (lf 8781541966586139164680) (lf 15369789603) (lf 15369789603)) (node (lf 9328721927) (lf 7453223284083444187168) (lf 9328721927) (lf 9328721927)))))) (node (node (node (node (node (lf 90117) (lf 136348502523915) (lf 6494019613846566944800) (lf 90117)) (node (lf 10625612834976808796176) (lf 9150666010240467468316) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 12953575611) (lf 954875276960628812) (lf 12953575611) (lf 12953575611)) (node (lf 15772442787) (lf 7969930263337716285448) (lf 15772442787) (lf 15772442787))) (node (node (lf 352267) (lf 918834388870463542) (lf 7674728331454972461094) (lf 352267)) (node (lf 12416589991) (lf 864790089333997620) (lf 12416589991) (lf 12416589991)) (node (lf 43435608825923) (lf 9150666050922397696102) (lf 43435608825923) (lf 43435608825923)) (node (lf 15906676941) (lf 891813890684928012) (lf 15906676941) (lf 15906676941))) (node (node (lf 11879456905) (lf 1053954472319729740) (lf 1071975470918910040) (lf 11879456905)) (node (lf 4228243495) (lf 1116992771199664182) (lf 4228243495) (lf 4228243495)) (node (lf 130306155323589) (lf 1103490773510832196) (lf 130306155323589) (lf 130306155323589)) (node (lf 2007253) (lf 7010555462912068419604) (lf 2007253) (lf 2007253))) (node (node (lf 48380659269640) (lf 8633850931400998748188) (lf 48380659269640) (lf 48380659269640)) (node (lf 1098977826827436180) (lf 981890277923422272) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 119311307530389) (lf 7674566185375712411656) (lf 119311307530389) (lf 119311307530389)) (node (lf 3178785) (lf 882806692101259286) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1138823) (lf 1026906486276390940) (lf 7453367399271520305184) (lf 1138823)) (node (lf 11476967587) (lf 837764093523214380) (lf 11476967587) (lf 11476967587)) (node (lf 4362469408) (lf 9150666036628746534988) (lf 4362469408) (lf 4362469408)) (node (lf 65427854647335) (lf 7674512144379207122956) (lf 65427854647335) (lf 65427854647335))) (node (node (lf 112711552868493) (lf 981886982677020730) (lf 1071957877793341482) (lf 112711552868493)) (node (lf 58827831877675) (lf 7822338320538517733428) (lf 58827831877675) (lf 58827831877675)) (node (lf 48933166964805) (lf 1103512759717183496) (lf 48933166964805) (lf 48933166964805)) (node (lf 132507192090799) (lf 5682272796012252938260) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 10403111059) (lf 1117009263874179083) (lf 936856480941473860) (lf 10403111059)) (node (lf 62126769446957) (lf 8412697182392592056374) (lf 62126769446957) (lf 62126769446957)) (node (lf 7449731147) (lf 6272523563778688778248) (lf 7449731147) (lf 7449731147)) (node (lf 8121139288) (lf 7674728321559367811092) (lf 8121139288) (lf 8121139288))) (node (node (lf 120409073901723) (lf 8855256896282189807644) (lf 120409073901723) (lf 120409073901723)) (node (lf 105015642841239) (lf 1026926274868330560) (lf 105015642841239) (lf 105015642841239)) (node (lf 66526426882133) (lf 7305658325498614562824) (lf 66526426882133) (lf 66526426882133)) (node (lf 3309867) (lf 7674737329858134196246) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1409392645) (lf 94567060389932) (lf 7010528450110397169700) (lf 1409392645)) (node (lf 10773132750418740527108) (lf 7822338316140471222316) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 14161584323) (lf 8634112170965712289876) (lf 14161584323) (lf 14161584323)) (node (lf 1974503) (lf 5903651734897633214476) (lf 1974503) (lf 1974503))) (node (node (lf 81605370723245044590002182) (lf 1116998269764829248) (lf 936849889374634032) (lf 81605370723245044590002182)) (node (lf 8633913990596238000266) (lf 1080962874132316212) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 99740291179273090748661770) (lf 1103500666028621846) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7583957040) (lf 6493947549655459119124) (lf 7583957040) (lf 7583957040))) (node (node (lf 117110136283283) (lf 1035947767908483083) (lf 117110136283283) (lf 117110136283283)) (node (lf 132503030833297) (lf 9150449853951027707962) (lf 132503030833297) (lf 132503030833297)) (node (lf 62127843418129) (lf 7305577260705321746440) (lf 62127843418129) (lf 62127843418129)) (node (lf 3195139) (lf 7453178242589612261398) (lf 3195139) (lf 3195139))) (node (node (lf 88521223397525) (lf 1035913683047874588) (lf 88521223397525) (lf 88521223397525)) (node (lf 136902151184565) (lf 1026932871938015304) (lf 136902151184565) (lf 136902151184565)) (node (lf 50033282596890) (lf 7305703361494888349704) (lf 50033282596890) (lf 50033282596890)) (node (lf 3293511) (lf 7305631313796454940698) (lf 3293511) (lf 3293511)))) (node (node (node (lf 73735) (lf 98965375221812) (lf 7969903257133114802212) (lf 73735)) (node (lf 8412526040113556504708) (lf 9150611975841031946284) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 55530505150469) (lf 1080992560946430038) (lf 55530505150469) (lf 55530505150469)) (node (lf 130307900137643) (lf 7305631306099873546252) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 1187857) (lf 128652189450312) (lf 891820490707484740) (lf 1187857)) (node (lf 97318390243469) (lf 8043618185729653817398) (lf 97318390243469) (lf 97318390243469)) (node (lf 8634058124478159274122) (lf 1103492970789290026) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 811059) (lf 720657310548230164) (lf 811059) (lf 811059))) (node (node (lf 84023517546408279781031942) (lf 1117019160485757030) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12282388627) (lf 981886979388653626) (lf 12282388627) (lf 12282388627)) (node (lf 6107603027) (lf 7674521149379438624776) (lf 6107603027) (lf 6107603027)) (node (lf 3162383) (lf 7231871356900223533078) (lf 3162383) (lf 3162383))) (node (node (lf 6375596059) (lf 1026906483659030556) (lf 6375596059) (lf 6375596059)) (node (lf 104466155454618) (lf 131948912230472) (lf 104466155454618) (lf 104466155454618)) (node (lf 1704096) (lf 7969849198544423469064) (lf 1704096) (lf 1704096)) (node (lf 3277151) (lf 891813891624452122) (lf 3277151) (lf 3277151))))) (node (node (node (node (lf 548871) (lf 819740903416971292) (lf 7453277327278972731424) (lf 548871)) (node (lf 106113677893777) (lf 8486313016404165951532) (lf 106113677893777) (lf 106113677893777)) (node (lf 12953575583) (lf 8634031101774372962380) (lf 12953575583) (lf 12953575583)) (node (lf 6778798116) (lf 5534689831825006821388) (lf 6778798116) (lf 6778798116))) (node (node (lf 1400971) (lf 1026920779659116598) (lf 7674755353052736733222) (lf 1400971)) (node (lf 12416589989) (lf 8486367063997741006900) (lf 12416589989) (lf 12416589989)) (node (lf 56630687899719) (lf 1103464381204840456) (lf 56630687899719) (lf 56630687899719)) (node (lf 1957999) (lf 1071957875780075532) (lf 1957999) (lf 1957999))) (node (node (lf 14027202705) (lf 1117004866834595916) (lf 7453376422963449479230) (lf 14027202705)) (node (lf 11879702695) (lf 954863182332723254) (lf 11879702695) (lf 11879702695)) (node (lf 1062963875027697860) (lf 1103500669249847366) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 8121147479) (lf 855785094202769428) (lf 8121147479) (lf 8121147479))) (node (node (lf 50031738707987) (lf 810733700605444124) (lf 50031738707987) (lf 50031738707987)) (node (lf 65424633159703) (lf 1080969471201968192) (lf 65424633159703) (lf 65424633159703)) (node (lf 1098997070630109332) (lf 6125057697579801018376) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 3195173) (lf 972878684648833046) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1204363) (lf 1116978478823964700) (lf 8781532972581023940640) (lf 1204363)) (node (lf 12013854883) (lf 864785692227010604) (lf 12013854883) (lf 12013854883)) (node (lf 106115288670369) (lf 1053958868151484500) (lf 106115288670369) (lf 106115288670369)) (node (lf 16577847527) (lf 5682272791614206427148) (lf 16577847527) (lf 16577847527))) (node (node (lf 112711552966797) (lf 1116994970222805003) (lf 7674728333653995716650) (lf 112711552966797)) (node (lf 90068884478223274941366282) (lf 8633995059783214399540) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 48933166964745) (lf 1103490769752735756) (lf 48933166964745) (lf 48933166964745)) (node (lf 16040943847) (lf 6272568606372032331796) (lf 16040943847) (lf 16040943847))) (node (node (lf 14161240211) (lf 125353386082390) (lf 909835982688829510) (lf 14161240211)) (node (lf 11216124826914795126800) (lf 9150566945342316298294) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 14027448523) (lf 7305541231908302716936) (lf 14027448523) (lf 14027448523)) (node (lf 16712130777) (lf 7969885233938512265236) (lf 16712130777) (lf 16712130777))) (node (node (lf 8043618172539944263818) (lf 8412553052910864777244) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 9076653869361651925158) (lf 8412697187890150195264) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 8120901719) (lf 747672311242735624) (lf 8120901719) (lf 8120901719)) (node (lf 3309873) (lf 7674755344256643710998) (lf 3309873) (lf 3309873)))) (node (node (node (lf 9463472261) (lf 1026915282100977708) (lf 7010555471708161441828) (lf 9463472261)) (node (lf 12148056227) (lf 8412670155297269645356) (lf 12148056227) (lf 12148056227)) (node (lf 15235342531) (lf 9150666041026793046100) (lf 15235342531) (lf 15235342531)) (node (lf 2040049) (lf 6493947545257412608012) (lf 2040049) (lf 2040049))) (node (node (lf 1433745) (lf 112159514787912) (lf 7305793455477668479024) (lf 1433745)) (node (lf 26941055131661) (lf 8634058110177997701172) (lf 26941055131661) (lf 26941055131661)) (node (lf 129206509478091) (lf 1103492970118201376) (lf 129206509478091) (lf 129206509478091)) (node (lf 16175194321) (lf 7305604288900155785236) (lf 16175194321) (lf 16175194321))) (node (node (lf 117110136283269) (lf 1117012563684425818) (lf 117110136283269) (lf 117110136283269)) (node (lf 8855301943827497320592) (lf 981886979388538938) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 12396716465226540220432) (lf 666607517949919240) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 3350935) (lf 7231844335302459260950) (lf 3350935) (lf 3350935))) (node (node (lf 720662262378037388) (lf 7822338307344378200092) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1531963) (lf 1117004865827602504) (lf 1531963) (lf 1531963)) (node (lf 14698496154) (lf 792708307516522504) (lf 14698496154) (lf 14698496154)) (node (lf 3244363) (lf 6493992588950267789338) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1122439) (lf 98965106901044) (lf 828759099599880230) (lf 1122439)) (node (lf 10847144907794593103878) (lf 9150666019036560490540) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 125908377182403) (lf 8634103167064992415834) (lf 125908377182403) (lf 125908377182403)) (node (lf 1071986469458690250) (lf 7010501415318493364236) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 5435957261) (lf 136348502523976) (lf 107764488323140) (lf 5435957261)) (node (lf 1062946280693907620) (lf 864791189785149494) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 42336231399437) (lf 1103489672657010736) (lf 42336231399437) (lf 42336231399437)) (node (lf 2007267) (lf 7453223277486374420500) (lf 2007267) (lf 2007267))) (node (node (lf 100066162565254) (lf 1117021359509012586) (lf 100066162565254) (lf 100066162565254)) (node (lf 1482805) (lf 1116994970223034426) (lf 1482805) (lf 1482805)) (node (lf 14295916691) (lf 5903651732698609958920) (lf 14295916691) (lf 14295916691)) (node (lf 3293455) (lf 6494019608349008805910) (lf 3293455) (lf 3293455))) (node (node (lf 10805829787) (lf 8412697168098940895260) (lf 10805829787) (lf 10805829787)) (node (lf 1564735) (lf 1053962166686400584) (lf 1564735) (lf 1564735)) (node (lf 7181475939) (lf 7969876220142187741192) (lf 7181475939) (lf 7181475939)) (node (lf 3260783) (lf 7453340374375221149722) (lf 3260783) (lf 3260783))))) (node (node (node (node (lf 548883) (lf 85770967253020) (lf 882806692772347936) (lf 548883)) (node (lf 864779649745649808) (lf 819749695013699628) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 12819292335) (lf 1080976068271849548) (lf 12819292335) (lf 12819292335)) (node (lf 15369789637) (lf 6124985642184786214924) (lf 15369789637) (lf 15369789637))) (node (node (lf 42333143932933) (lf 1116992772206690358) (lf 828759099868315690) (lf 42333143932933)) (node (lf 1515685) (lf 954862082686779444) (lf 1515685) (lf 1515685)) (node (lf 98531217785703672605851654) (lf 1103478674856214536) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 62129856897103) (lf 7969876222341210996748) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 1812111379) (lf 1026937272333533268) (lf 8781560010671462629438) (lf 1812111379)) (node (lf 12819226795) (lf 8855392018564662329398) (lf 12819226795) (lf 12819226795)) (node (lf 1062963875027648652) (lf 1103500669920936016) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 7986667575) (lf 936849887495585812) (lf 7986667575) (lf 7986667575))) (node (node (lf 85232590957989897410068490) (lf 8633886960198017777692) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 105015777091763) (lf 9150503900445091135552) (lf 105015777091763) (lf 105015777091763)) (node (lf 52232775721031) (lf 7231862342004387381256) (lf 52232775721031) (lf 52232775721031)) (node (lf 3227943) (lf 7453340372176197894166) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1597587) (lf 819749699509993516) (lf 891800693458386976) (lf 1597587)) (node (lf 8338730055520019054755) (lf 954857684640268332) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 106115624206496) (lf 8486484175180238897236) (lf 106115624206496) (lf 106115624206496)) (node (lf 15503777959) (lf 6493929530858903093260) (lf 15503777959) (lf 15503777959))) (node (node (lf 7527046286980976582794) (lf 918839882200645643) (lf 7969885246033140170794) (lf 7527046286980976582794)) (node (lf 102815948431523) (lf 8412670159695316156468) (lf 102815948431523) (lf 102815948431523)) (node (lf 48933703852041) (lf 1103478675661520916) (lf 48933703852041) (lf 48933703852041)) (node (lf 16040911055) (lf 7231799298206673846292) (lf 16040911055) (lf 16040911055))) (node (node (lf 29139004465171) (lf 128649974693899) (lf 972886377472131142) (lf 29139004465171)) (node (lf 132503030849709) (lf 9150611981338590085174) (lf 132503030849709) (lf 132503030849709)) (node (lf 16040714443) (lf 630578720930889736) (lf 16040714443) (lf 16040714443)) (node (lf 1999084) (lf 909808494898135060) (lf 1999084) (lf 1999084))) (node (node (lf 18143888236565) (lf 864776895194464284) (lf 18143888236565) (lf 18143888236565)) (node (lf 9076653868811560468630) (lf 8634103152771341254720) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8120901705) (lf 7231889363602151653384) (lf 8120901705) (lf 8120901705)) (node (lf 3277119) (lf 7969930271034297679894) (lf 3277119) (lf 3277119)))) (node (node (node (lf 10000375941) (lf 1080958476085461003) (lf 909828290805055524) (lf 10000375941)) (node (lf 12148121765) (lf 9150539918246993887276) (lf 12148121765) (lf 12148121765)) (node (lf 1613893) (lf 1080983764853276758) (lf 1613893) (lf 1613893)) (node (lf 60480320979018) (lf 7305604284502109274124) (lf 60480320979018) (lf 60480320979018))) (node (node (lf 1695883) (lf 5771952139) (lf 7674737344151785357360) (lf 1695883)) (node (lf 26391299309580) (lf 8634103146174271488052) (lf 26391299309580) (lf 26391299309580)) (node (lf 120410416439491) (lf 1103490771363348516) (lf 120410416439491) (lf 120410416439491)) (node (lf 16175177905) (lf 6272613642368306118676) (lf 16175177905) (lf 16175177905))) (node (node (lf 954862087049461892) (lf 1053967664244621323) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 3557187603) (lf 1080966172667084858) (lf 3557187603) (lf 3557187603)) (node (lf 16174948559) (lf 6051207670890045292552) (lf 16174948559) (lf 16174948559)) (node (lf 3293449) (lf 6272631657866327261206) (lf 3293449) (lf 3293449))) (node (node (lf 87971467526284) (lf 9150503880653881835548) (lf 87971467526284) (lf 87971467526284)) (node (lf 34088820293658) (lf 1035944469373550664) (lf 34088820293658) (lf 34088820293658)) (node (lf 12913148743045081579550) (lf 891813890416492552) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3211601) (lf 7453232287984164061210) (lf 3211601) (lf 3211601)))) (node (node (node (lf 1122313) (lf 1053941277911760948) (lf 891813892429758502) (lf 1122313)) (node (lf 15503515811) (lf 8043600170231632674868) (lf 15503515811) (lf 15503515811)) (node (lf 125908377182341) (lf 9150621008329054142554) (lf 125908377182341) (lf 125908377182341)) (node (lf 1071985919098699946) (lf 6494019602851450667020) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 3288604689) (lf 112159246434380) (lf 1071965575314260038) (lf 3288604689)) (node (lf 1433647) (lf 918834384642572342) (lf 1433647) (lf 1433647)) (node (lf 43985633099788) (lf 1103500667773452336) (lf 43985633099788) (lf 43985633099788)) (node (lf 2023635) (lf 7305658332095684329492) (lf 2023635) (lf 2023635))) (node (node (lf 5972877333) (lf 1117024657037197323) (lf 5972877333) (lf 5972877333)) (node (lf 29140413874196) (lf 8855464078357723643962) (lf 29140413874196) (lf 29140413874196)) (node (lf 48933972369429) (lf 7453178234893030866952) (lf 48933972369429) (lf 48933972369429)) (node (lf 3277079) (lf 765694406333644822) (lf 3277079) (lf 3277079))) (node (node (lf 12819095707) (lf 8486529180390187106332) (lf 12819095707) (lf 12819095707)) (node (lf 34638576148511) (lf 1053967664244621384) (lf 34638576148511) (lf 34638576148511)) (node (lf 15504023779) (lf 7674737322161552801800) (lf 15504023779) (lf 15504023779)) (node (lf 3252619) (lf 7969903251635556663322) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 1138821) (lf 954848892238331932) (lf 101165807943712) (lf 1138821)) (node (lf 2886000675) (lf 8412535047308448284716) (lf 2886000675) (lf 2886000675)) (node (lf 35738356162593) (lf 8634103159368411021388) (lf 35738356162593) (lf 35738356162593)) (node (lf 9003074083391570215076) (lf 7010429357724455305228) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 81000834017446539126980612) (lf 102263910105146) (lf 891813892698193962) (lf 81000834017446539126980612)) (node (lf 1450121) (lf 1035926877187407924) (lf 1450121) (lf 1450121)) (node (lf 126457193447558) (lf 1103492968507588616) (lf 126457193447558) (lf 126457193447558)) (node (lf 13503521126143666798638) (lf 7674755338759085572108) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 10134659219) (lf 1053958870097805396) (lf 891820484667686980) (lf 10134659219)) (node (lf 16040583343) (lf 1035927976699150390) (lf 16040583343) (lf 16040583343)) (node (lf 6376005711) (lf 5682227753418909384712) (lf 6376005711) (lf 6376005711)) (node (lf 2023655) (lf 7305766418486741418004) (lf 2023655) (lf 2023655))) (node (node (lf 102814874558611) (lf 7822239228152575868956) (lf 102814874558611) (lf 102814874558611)) (node (lf 135802505339063) (lf 8486457142587358347328) (lf 135802505339063) (lf 135802505339063)) (node (lf 4353854988144777773078) (lf 6272640657369000624136) (lf 4353854988144777773078) (lf 4353854988144777773078)) (node (lf 3162411) (lf 7969876227838769135638) (lf 3162411) (lf 3162411)))) (node (node (node (lf 872488965) (lf 918828887084204043) (lf 8781559994178788212768) (lf 872488965)) (node (lf 29140078338053) (lf 1035922479140896812) (lf 29140078338053) (lf 29140078338053)) (node (lf 5033730115) (lf 8486529211176512684116) (lf 5033730115) (lf 5033730115)) (node (lf 135805726941351) (lf 7305586270103599759372) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 385035) (lf 981890280943468608) (lf 8781559999676346351658) (lf 385035)) (node (lf 129205167022243) (lf 9150539922645040398388) (lf 129205167022243) (lf 129205167022243)) (node (lf 58829174317131) (lf 1103478675795738646) (lf 58829174317131) (lf 58829174317131)) (node (lf 62129856716849) (lf 7969669061156398088212) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 46732801187861) (lf 136348502523990) (lf 46732801187861) (lf 46732801187861)) (node (lf 11879686289) (lf 9150639002936354357302) (lf 11879686289) (lf 11879686289)) (node (lf 44535523156041) (lf 6124985639985762959368) (lf 44535523156041) (lf 44535523156041)) (node (lf 2015422) (lf 6272586621870053474326) (lf 2015422) (lf 2015422))) (node (node (lf 17594132414484) (lf 954848888547246108) (lf 17594132414484) (lf 17594132414484)) (node (lf 12953526455) (lf 9150666030031676768320) (lf 12953526455) (lf 12953526455)) (node (lf 52232909840411) (lf 765686709752250376) (lf 52232909840411) (lf 52232909840411)) (node (lf 3162439) (lf 6493974574551758274586) (lf 3162439) (lf 3162439)))) (node (node (node (lf 13221666949) (lf 819754097556504628) (lf 7969876235535350530084) (lf 13221666949)) (node (lf 15369412773) (lf 1116987273641639980) (lf 15369412773) (lf 15369412773)) (node (lf 46734412161093) (lf 1117018059967332438) (lf 46734412161093) (lf 46734412161093)) (node (lf 131407546245347) (lf 6272613637970259607564) (lf 131407546245347) (lf 131407546245347))) (node (node (lf 1433759) (lf 125353654517832) (lf 909823888060923952) (lf 1433759)) (node (lf 97318390292621) (lf 8855491096656953032756) (lf 97318390292621) (lf 97318390292621)) (node (lf 8043708269824413548682) (lf 134702523793446) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 974947) (lf 7231844334202947633172) (lf 974947) (lf 974947))) (node (node (lf 3691175955) (lf 1117018061242564708) (lf 3691175955) (lf 3691175955)) (node (lf 12148170915) (lf 8412670162993851039802) (lf 12148170915) (lf 12148170915)) (node (lf 16174948497) (lf 828744803935240200) (lf 16174948497) (lf 16174948497)) (node (lf 3244301) (lf 7305649325995941199894) (lf 3244301) (lf 3244301))) (node (node (lf 4228128799) (lf 8634031075386093895708) (lf 4228128799) (lf 4228128799)) (node (lf 105015911276699) (lf 119852807929928) (lf 105015911276699) (lf 105015911276699)) (node (lf 14564335777) (lf 101164197330952) (lf 14564335777) (lf 14564335777)) (node (lf 3342673) (lf 7305676349792728727578) (lf 3342673) (lf 3342673)))) (node (node (node (lf 79174032212100) (lf 1116991671687872523) (lf 101166210596902) (lf 79174032212100)) (node (lf 8486322024707295297670) (lf 837768491569725492) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1026937276495052932) (lf 9150621013826612281444) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 15906726061) (lf 7674611223571009454092) (lf 15906726061) (lf 15906726061))) (node (node (lf 10805715085) (lf 1026932871938015243) (lf 972891881070067792) (lf 10805715085)) (node (lf 7449485359) (lf 1026920777310076982) (lf 7449485359) (lf 7449485359)) (node (lf 114912724082829) (lf 134703731900490) (lf 114912724082829) (lf 114912724082829)) (node (lf 1728691) (lf 7010528441314304147476) (lf 1728691) (lf 1728691))) (node (node (lf 2214764553) (lf 7527046286976412385308) (lf 2214764553) (lf 2214764553)) (node (lf 101716973625493) (lf 9150666026733141884986) (lf 101716973625493) (lf 101716973625493)) (node (lf 396363501956268052) (lf 828750301493461000) (lf 396363501956268052) (lf 396363501956268052)) (node (lf 3244315) (lf 7453277321781414592534) (lf 3244315) (lf 3244315))) (node (node (lf 2214846493) (lf 8634112140179386712092) (lf 2214846493) (lf 2214846493)) (node (lf 11732412989545260630046) (lf 1117019159478976584) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 15772475619) (lf 7674755336560062316552) (lf 15772475619) (lf 15772475619)) (node (lf 9060286475) (lf 828753601639006240) (lf 9060286475) (lf 9060286475)))))) (node (node (node (node (node (lf 155653) (lf 774704907143184412) (lf 7453250305681208459296) (lf 155653)) (node (lf 106113677910173) (lf 810742495758942252) (lf 106113677910173) (lf 106113677910173)) (node (lf 106115691372703) (lf 8043735291414593568844) (lf 106115691372703) (lf 106115691372703)) (node (lf 8634112179769926238370) (lf 936823495592640520) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 614411) (lf 954863185889493046) (lf 7969876236634862157862) (lf 614411)) (node (lf 1450151) (lf 7822284277342989189172) (lf 1450151) (lf 1450151)) (node (lf 56629748359235) (lf 9150666053121420951658) (lf 56629748359235) (lf 56629748359235)) (node (lf 15906676909) (lf 909828289194442764) (lf 15906676909) (lf 15906676909))) (node (node (lf 14026940553) (lf 1080976069815566412) (lf 130854232637534) (lf 14026940553)) (node (lf 7449468967) (lf 7822338321638029361206) (lf 7449468967) (lf 7449468967)) (node (lf 114912724033677) (lf 1103496271069052996) (lf 114912724033677) (lf 114912724033677)) (node (lf 2007221) (lf 7305703368091958116372) (lf 2007221) (lf 2007221))) (node (node (lf 1269787) (lf 9150359765465805717532) (lf 1269787) (lf 1269787)) (node (lf 1098979476296204436) (lf 1026926274868215872) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 117112149942421) (lf 7969714090555602108424) (lf 117112149942421) (lf 117112149942421)) (node (lf 3211553) (lf 891813891356016662) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1204359) (lf 1035913683047514123) (lf 7674728328156437577760) (lf 1204359)) (node (lf 12013838499) (lf 9150422824656682041388) (lf 12013838499) (lf 12013838499)) (node (lf 106115691389105) (lf 981901273039814740) (lf 106115691389105) (lf 106115691389105)) (node (lf 531485236082262086) (lf 7969660049559096819724) (lf 531485236082262086) (lf 531485236082262086))) (node (node (lf 95118293049477) (lf 1026922976333217803) (lf 7453340383171314171946) (lf 95118293049477)) (node (lf 58827831894059) (lf 918833285802065972) (lf 58827831894059) (lf 58827831894059)) (node (lf 40136939708425) (lf 1103463281961631756) (lf 40136939708425) (lf 40136939708425)) (node (lf 16175194343) (lf 5903633724897170210836) (lf 16175194343) (lf 16175194343))) (node (node (lf 12013723795) (lf 1117009265149542484) (lf 972885277960503364) (lf 12013723795)) (node (lf 62125695672337) (lf 8486484158687564480566) (lf 62125695672337) (lf 62125695672337)) (node (lf 6375989319) (lf 6493884492663606050824) (lf 6375989319) (lf 6375989319)) (node (lf 991350) (lf 7969876226739257507860) (lf 991350) (lf 991350))) (node (node (lf 120409073868947) (lf 9150404801462079504412) (lf 120409073868947) (lf 120409073868947)) (node (lf 105015642742935) (lf 1053947873035206720) (lf 105015642742935) (lf 105015642742935)) (node (lf 5973401685) (lf 7453232278088559411208) (lf 5973401685) (lf 5973401685)) (node (lf 3178801) (lf 7969885235038023893014) (lf 3178801) (lf 3178801)))) (node (node (node (lf 2483134469) (lf 94567328825388) (lf 7305676355290286866468) (lf 2483134469)) (node (lf 10773348923200854310916) (lf 9150503889449974857772) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 15235326147) (lf 8855473099850629562452) (lf 15235326147) (lf 15235326147)) (node (lf 2040039) (lf 6051225687487578062860) (lf 2040039) (lf 2040039))) (node (node (lf 1187979) (lf 1116998268757737483) (lf 1071957878195994672) (lf 1187979)) (node (lf 8633913991695749628042) (lf 1116991671688151092) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 99740291233317385855918090) (lf 1103492969715548186) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 16175194349) (lf 828747003763834900) (lf 16175194349) (lf 16175194349))) (node (node (lf 99516339626117) (lf 1053962168901124186) (lf 99516339626117) (lf 99516339626117)) (node (lf 12953460881) (lf 918836583665827898) (lf 12953460881) (lf 12953460881)) (node (lf 62127843385361) (lf 7453151213295266594824) (lf 62127843385361) (lf 62127843385361)) (node (lf 3227907) (lf 7674539171474529533974) (lf 3227907) (lf 3227907))) (node (node (lf 88521223397517) (lf 1053928081825792028) (lf 88521223397517) (lf 88521223397517)) (node (lf 16711622837) (lf 1035940071326974024) (lf 16711622837) (lf 16711622837)) (node (lf 120410684874907) (lf 7453277314084833198088) (lf 120410684874907) (lf 120410684874907)) (node (lf 3342663) (lf 7453205266386399789082) (lf 3342663) (lf 3342663)))) (node (node (node (lf 188423) (lf 918833285130780683) (lf 7969930278730879074340) (lf 188423)) (node (lf 56628540137507) (lf 8855473077860397006892) (lf 56628540137507) (lf 56628540137507)) (node (lf 55531042021381) (lf 1117021358502264918) (lf 55531042021381) (lf 55531042021381)) (node (lf 131407411962059) (lf 7453205258689818394636) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 1140957193) (lf 131950455947336) (lf 909834889216999492) (lf 1140957193)) (node (lf 130304007577741) (lf 9150422830154240180278) (lf 130304007577741) (lf 130304007577741)) (node (lf 1679437) (lf 1103500667370799146) (lf 1679437) (lf 1679437)) (node (lf 679987) (lf 6272631656766815633428) (lf 679987) (lf 679987))) (node (node (lf 819742003734659206) (lf 1117019159478976523) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 12550824099) (lf 1026922976333447226) (lf 12550824099) (lf 12550824099)) (node (lf 6107619411) (lf 7969669054559328321544) (lf 6107619411) (lf 6107619411)) (node (lf 3211535) (lf 7305658333195195957270) (lf 3211535) (lf 3211535))) (node (node (lf 4228112407) (lf 1053928081825906716) (lf 4228112407) (lf 4228112407)) (node (lf 104466155389082) (lf 136347495612488) (lf 104466155389082) (lf 104466155389082)) (node (lf 14497218720) (lf 7305793433487435923464) (lf 14497218720) (lf 14497218720)) (node (lf 3318163) (lf 909828290133966874) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 286731) (lf 837755301926486044) (lf 7969786161343779700768) (lf 286731)) (node (lf 10805813393) (lf 8633886968994110799916) (lf 10805813393) (lf 10805813393)) (node (lf 12819325111) (lf 8855392030659290234956) (lf 12819325111) (lf 12819325111)) (node (lf 55531914428452) (lf 5682263784414951669772) (lf 55531914428452) (lf 55531914428452))) (node (node (lf 1663115) (lf 1026920779927552054) (lf 7969903258232626429990) (lf 1663115)) (node (lf 11879620745) (lf 8633941016587685855284) (lf 11879620745) (lf 11879620745)) (node (lf 47834057990211) (lf 1103472077786349576) (lf 47834057990211) (lf 47834057990211)) (node (lf 62129856929895) (lf 7453340366678639755276) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 7674638256168252833928) (lf 1117004867103031372) (lf 7674755366246876266558) (lf 7674638256168252833928)) (node (lf 12819243183) (lf 8412670160794827784246) (lf 12819243183) (lf 12819243183)) (node (lf 936861435992506508) (lf 134703462727750) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 8121147447) (lf 882806691967041556) (lf 8121147447) (lf 8121147447))) (node (node (lf 85231410240267290920763402) (lf 8043591149838238384156) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 531458844581576742) (lf 1116998268757803072) (lf 531458844581576742) (lf 531458844581576742)) (node (lf 9002984002601856041108) (lf 6272631650169745866760) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3227941) (lf 101165136855062) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1335435) (lf 810742499986800684) (lf 7453376406470775062560) (lf 1335435)) (node (lf 15235080355) (lf 8043645201829859950636) (lf 15235080355) (lf 15235080355)) (node (lf 869299194036617376) (lf 1080980466318360660) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 16040911047) (lf 5903633720499123699724) (lf 16040911047) (lf 16040911047))) (node (node (lf 6346382602072256233604) (lf 1116994971498381370) (lf 7969876238833885413418) (lf 6346382602072256233604)) (node (lf 90068884532267570048622602) (lf 9150503893848021368884) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 48933703852101) (lf 1103496267310956556) (lf 48933703852101) (lf 48933703852101)) (node (lf 131407411994799) (lf 6493929535256949604372) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 7748434236364146507923) (lf 125351037157387) (lf 7969930297422576746566) (lf 7748434236364146507923)) (node (lf 11216124835161333678096) (lf 8486529194683838267446) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 14027448519) (lf 7453115184498247565320) (lf 14027448519) (lf 14027448519)) (node (lf 16711884985) (lf 891794096388620308) (lf 16711884985) (lf 16711884985))) (node (node (lf 8043618171440365453450) (lf 8633913981795782049820) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 9076653869361651925142) (lf 8486484164185122619456) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 66526426865737) (lf 8781397851398063046664) (lf 66526426865737) (lf 66526426865737)) (node (lf 3326257) (lf 7969903249436533407766) (lf 3326257) (lf 3326257)))) (node (node (node (lf 10000343173) (lf 1026915279751708683) (lf 7453277329477995986980) (lf 10000343173)) (node (lf 15369281699) (lf 8486457131592242069548) (lf 15369281699) (lf 15369281699)) (node (lf 14161633475) (lf 1026940568519524438) (lf 14161633475) (lf 14161633475)) (node (lf 136355549855972) (lf 828747003226963980) (lf 136355549855972) (lf 136355549855972))) (node (node (lf 1695889) (lf 116557292929096) (lf 7674728336952530599984) (lf 1695889)) (node (lf 24741897609229) (lf 8855419039062914973748) (lf 24741897609229) (lf 24741897609229)) (node (lf 120410282221763) (lf 1103478676735262756) (lf 120410282221763) (lf 120410282221763)) (node (lf 16175194289) (lf 7453178241490100633620) (lf 16175194289) (lf 16175194289))) (node (node (lf 810733704834072708) (lf 1035953267681312868) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1466419) (lf 1026922976333332538) (lf 1466419) (lf 1466419)) (node (lf 12396716465226540187664) (lf 8781316786604770230280) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 3178761) (lf 7305631311597431685142) (lf 3178761) (lf 3178761))) (node (node (lf 87971467575444) (lf 8412634117704157593628) (lf 87971467575444) (lf 87971467575444)) (node (lf 34638576050203) (lf 116554004594760) (lf 34638576050203) (lf 34638576050203)) (node (lf 120410617757850) (lf 8781442887394336833544) (lf 120410617757850) (lf 120410617757850)) (node (lf 3260747) (lf 7453223280784909303834) (lf 3260747) (lf 3260747)))) (node (node (node (lf 1237127) (lf 98965375336500) (lf 7453277330577507614758) (lf 1237127)) (node (lf 10847144912193109417990) (lf 819754093060210740) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 125908377247941) (lf 8855464095949909688410) (lf 125908377247941) (lf 125908377247941)) (node (lf 1071986469458690218) (lf 7453223273088327909388) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 2214731785) (lf 136347495497739) (lf 936857586492899398) (lf 2214731785)) (node (lf 1062946280693907596) (lf 8043645207327418089526) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 44535388872717) (lf 1103490772168654896) (lf 44535388872717) (lf 44535388872717)) (node (lf 2007251) (lf 7674584206371291693076) (lf 2007251) (lf 2007251))) (node (node (lf 819742003734659206) (lf 1117021358502264843) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 29140413874196) (lf 8634058113476532584506) (lf 29140413874196) (lf 29140413874196)) (node (lf 14698569923) (lf 828747002958528520) (lf 14698569923) (lf 14698569923)) (node (lf 3326223) (lf 828755799991205910) (lf 3326223) (lf 3326223))) (node (node (lf 10805829783) (lf 8486484144393913319452) (lf 10805829783) (lf 10805829783)) (node (lf 35738356244535) (lf 1080983764853276744) (lf 35738356244535) (lf 35738356244535)) (node (lf 6778806339) (lf 882780300064096264) (lf 6778806339) (lf 6778806339)) (node (lf 3285391) (lf 7969876230037792391194) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 548899) (lf 85766739034123) (lf 891813892027105312) (lf 548899)) (node (lf 1335331) (lf 7527091331768779194412) (lf 1335331) (lf 1335331)) (node (lf 12819292319) (lf 1117004865827684428) (lf 12819292319) (lf 12819292319)) (node (lf 15906676933) (lf 6272559594774731063308) (lf 15906676933) (lf 15906676933))) (node (node (lf 42334217805837) (lf 1116992771199516683) (lf 7305703380186586021930) (lf 42334217805837)) (node (lf 1351817) (lf 98961818452020) (lf 1351817) (lf 1351817)) (node (lf 98531217821735768159698950) (lf 134702523547656) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 62129856897071) (lf 7453376395475658784780) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 1812127763) (lf 1026937269984591883) (lf 7453376426261984362564) (lf 1812127763)) (node (lf 16040452267) (lf 9150539923744552026166) (lf 16040452267) (lf 16040452267)) (node (lf 1695823) (lf 1103512765085892696) (lf 1695823) (lf 1695823)) (node (lf 2040055) (lf 972878684514615316) (lf 2040055) (lf 2040055))) (node (node (lf 87421711769747) (lf 9150395794262824747036) (lf 87421711769747) (lf 87421711769747)) (node (lf 101717107957911) (lf 954868679890862144) (lf 101717107957911) (lf 101717107957911)) (node (lf 52232775720983) (lf 7305649318299359805448) (lf 52232775720983) (lf 52232775720983)) (node (lf 3260711) (lf 7305793441184017317910) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1597603) (lf 864785695783780396) (lf 8781541979780278698016) (lf 1597603)) (node (lf 1351717) (lf 94563771940908) (lf 1351717) (lf 1351717)) (node (lf 106115221553312) (lf 8634058127770183745620) (lf 106115221553312) (lf 106115221553312)) (node (lf 131407143526599) (lf 828744804203675660) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 7527046286980775231620) (lf 918839886428602432) (lf 7674755355251759988778) (lf 7527046286980775231620)) (node (lf 129205167038635) (lf 8486457135990288580660) (lf 129205167038635) (lf 129205167038635)) (node (lf 396360752573235268) (lf 134702523645972) (lf 396360752573235268) (lf 396360752573235268)) (node (lf 16040911023) (lf 7305586274501646270484) (lf 16040911023) (lf 16040911023))) (node (node (lf 3557007381) (lf 131950455947350) (lf 936859779476357194) (lf 3557007381)) (node (lf 12953460911) (lf 8634112154473037873206) (lf 12953460911) (lf 12953460911)) (node (lf 16040714439) (lf 5534689829625983565832) (lf 16040714439) (lf 16040714439)) (node (lf 16577847487) (lf 8781559987581718446100) (lf 16577847487) (lf 16577847487))) (node (node (lf 18143888236557) (lf 8633941003393546321948) (lf 18143888236557) (lf 18143888236557)) (node (lf 106115288719541) (lf 9150611986836148224064) (lf 106115288719541) (lf 106115288719541)) (node (lf 16711885013) (lf 7305676339897124077576) (lf 16711885013) (lf 16711885013)) (node (lf 3309887) (lf 8781587010278994346006) (lf 3309887) (lf 3309887)))) (node (node (node (lf 11074117765) (lf 1116987274648551468) (lf 7453340379872779288612) (lf 11074117765)) (node (lf 11611185285) (lf 981879282807259180) (lf 11611185285) (lf 11611185285)) (node (lf 42336097181763) (lf 1117012562409111638) (lf 42336097181763) (lf 42336097181763)) (node (lf 60480320978986) (lf 7453178237092054122508) (lf 60480320978986) (lf 60480320978986))) (node (node (lf 1302663) (lf 9328836680) (lf 7969885249331675054128) (lf 1302663)) (node (lf 24741830492172) (lf 9150611980239078457396) (lf 24741830492172) (lf 24741830492172)) (node (lf 129206509461699) (lf 1103496268921569316) (lf 129206509461699) (lf 129206509461699)) (node (lf 132507057660081) (lf 6493974571253223391252) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 7822230220957683957892) (lf 1080989263955099748) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 3959873587) (lf 1116994970222919738) (lf 3959873587) (lf 3959873587)) (node (lf 16174948557) (lf 6124994647185017716744) (lf 16174948557) (lf 16174948557)) (node (lf 3326217) (lf 6493992586751244533782) (lf 3326217) (lf 3326217))) (node (node (lf 1302559) (lf 954848888681562140) (lf 1302559) (lf 1302559)) (node (lf 34088820228122) (lf 1053958868151468104) (lf 34088820228122) (lf 34088820228122)) (node (lf 1576312102422429726) (lf 909828288926007304) (lf 1576312102422429726) (lf 1576312102422429726)) (node (lf 3244369) (lf 6494019610548032061466) (lf 3244369) (lf 3244369)))) (node (node (node (lf 4899020805) (lf 1053941275965161483) (lf 909828290939273254) (lf 4899020805)) (node (lf 12282355879) (lf 8486322028001467220020) (lf 12282355879) (lf 12282355879)) (node (lf 1026937276964839618) (lf 9150639022727563657306) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 16175177963) (lf 828755799320117260) (lf 16175177963) (lf 16175177963))) (node (node (lf 5436088337) (lf 112159514869836) (lf 936859785516154954) (lf 5436088337)) (node (lf 3288719403) (lf 954863182198407222) (lf 3288719403) (lf 3288719403)) (node (lf 42336164282380) (lf 134701986332720) (lf 42336164282380) (lf 42336164282380)) (node (lf 2023603) (lf 7453232284685629177876) (lf 2023603) (lf 2023603))) (node (node (lf 2214780937) (lf 1117024658312331376) (lf 2214780937) (lf 2214780937)) (node (lf 3557064724) (lf 9150611983537613340730) (lf 3557064724) (lf 3557064724)) (node (lf 48933972254741) (lf 7674539163777948139528) (lf 48933972254741) (lf 48933972254741)) (node (lf 3293463) (lf 828759098526138390) (lf 3293463) (lf 3293463))) (node (node (lf 12819095703) (lf 8634103132980131954716) (lf 12819095703) (lf 12819095703)) (node (lf 96111964126363120197550110) (lf 1080989262411497544) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 15772459235) (lf 7969885227341442498568) (lf 15772459235) (lf 15772459235)) (node (lf 3187075) (lf 909811793433018394) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1204357) (lf 85770967367708) (lf 7305766425083811184672) (lf 1204357)) (node (lf 3422871587) (lf 8633895976193365557292) (lf 3422871587) (lf 3422871587)) (node (lf 4362584112) (lf 9150611993433217990732) (lf 4362584112) (lf 4362584112)) (node (lf 1892455) (lf 7231790286609372577804) (lf 1892455) (lf 1892455))) (node (node (lf 81000834017453136398098442) (lf 918836583665713163) (lf 909828291207708714) (lf 81000834017453136398098442)) (node (lf 1515657) (lf 1053941275965325364) (lf 1515657) (lf 1515657)) (node (lf 126457663250566) (lf 1103496267042521096) (lf 126457663250566) (lf 126457663250566)) (node (lf 13503521126143398363182) (lf 7969903243938975268876) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 10403094675) (lf 1053958868151468043) (lf 8781541999571487998020) (lf 10403094675)) (node (lf 1450033) (lf 1053942375477067830) (lf 1450033) (lf 1450033)) (node (lf 7449747535) (lf 5903588682303826657288) (lf 7449747535) (lf 7449747535)) (node (lf 2023607) (lf 7453340371076686266388) (lf 2023607) (lf 2023607))) (node (node (lf 120407060603027) (lf 8043600157037493141532) (lf 120407060603027) (lf 120407060603027)) (node (lf 101717107859607) (lf 8634031095177303195712) (lf 101717107859607) (lf 101717107859607)) (node (lf 4353827965996922093590) (lf 6494001586253917896712) (lf 4353827965996922093590) (lf 4353827965996922093590)) (node (lf 3195179) (lf 882787996645490710) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1409359877) (lf 954857688062918700) (lf 828753601907441700) (lf 1409359877)) (node (lf 55528894341157) (lf 1053936877918814252) (lf 55528894341157) (lf 55528894341157)) (node (lf 5033746499) (lf 8634103163766457532500) (lf 5033746499) (lf 5033746499)) (node (lf 9076870067985174806694) (lf 7453160222693544607756) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 385031) (lf 981890281211904064) (lf 882806693846089776) (lf 385031)) (node (lf 6862972516324592599178) (lf 981883680853770292) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 58829979623499) (lf 1103489670912180246) (lf 58829979623499) (lf 58829979623499)) (node (lf 7584202832) (lf 675621314274443284) (lf 7584202832) (lf 7584202832))) (node (node (lf 83418980840616371454885892) (lf 136347495612427) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 16174686381) (lf 9150666024534118629430) (lf 16174686381) (lf 16174686381)) (node (lf 62127843434573) (lf 6493920521460625080328) (lf 62127843434573) (lf 62127843434573)) (node (lf 1949886) (lf 828747003898052630) (lf 1949886) (lf 1949886))) (node (node (lf 17594132414476) (lf 85767678918684) (lf 17594132414476) (lf 17594132414476)) (node (lf 136902151184567) (lf 954875276826345544) (lf 136902151184567) (lf 136902151184567)) (node (lf 50033349713947) (lf 8781415865796572561416) (lf 50033349713947) (lf 50033349713947)) (node (lf 3211591) (lf 828750302701420570) (lf 3211591) (lf 3211591)))) (node (node (node (lf 13221798021) (lf 837768496066019380) (lf 7674737337554715590692) (lf 13221798021)) (node (lf 15369281669) (lf 8486484153190006341676) (lf 15369281669) (lf 15369281669)) (node (lf 55530505183301) (lf 1053968763756265558) (lf 55530505183301) (lf 55530505183301)) (node (lf 131407546245323) (lf 828750301761896460) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 1695903) (lf 126452897726536) (lf 7969930285327948841008) (lf 1695903)) (node (lf 130304007577771) (lf 9150639001836842729524) (lf 130304007577771) (lf 130304007577771)) (node (lf 8634004080183119200394) (lf 1103492970520854566) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 974931) (lf 7305631310497920057364) (lf 974931) (lf 974931))) (node (node (lf 3691241495) (lf 1053968763756265483) (lf 3691241495) (lf 3691241495)) (node (lf 12148170899) (lf 8634031091878768312378) (lf 12148170899) (lf 12148170899)) (node (lf 1080978823360118928) (lf 7231799291609604079624) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 3260685) (lf 7453223278585886048278) (lf 3260685) (lf 3260685))) (node (node (lf 6375612447) (lf 8855392004271011168284) (lf 6375612447) (lf 6375612447)) (node (lf 105015911211163) (lf 125351037157448) (lf 105015911211163) (lf 105015911211163)) (node (lf 1769680) (lf 1071957875511640072) (lf 1769680) (lf 1769680)) (node (lf 3162463) (lf 7453250302382673575962) (lf 3162463) (lf 3162463)))) (node (node (node (lf 1138699) (lf 1116991672963498036) (lf 1071957877524906022) (lf 1138699)) (node (lf 11879637157) (lf 8412553066105004310580) (lf 11879637157) (lf 11879637157)) (node (lf 8412670172895966150788) (lf 9150639028225121796196) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16175177957) (lf 828759097855049740) (lf 16175177957) (lf 16175177957))) (node (node (lf 11879456909) (lf 1035940073541779532) (lf 114361558089808) (lf 11879456909)) (node (lf 3154468903) (lf 1035927976699035702) (lf 3154468903) (lf 3154468903)) (node (lf 130305886871749) (lf 134704134553680) (lf 130305886871749) (lf 130305886871749)) (node (lf 1108019663920054450) (lf 7305676346494193844244) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 5972860937) (lf 7822194192156302082076) (lf 5972860937) (lf 5972860937)) (node (lf 1098979476296319140) (lf 918839882200711232) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 46734747664404) (lf 7231844327605877866504) (lf 46734747664404) (lf 46734747664404)) (node (lf 3277083) (lf 7674638250666331865110) (lf 3277083) (lf 3277083))) (node (node (lf 4362346527) (lf 8855473069064303984668) (lf 4362346527) (lf 4362346527)) (node (lf 106115691405495) (lf 1080992560946430024) (lf 106115691405495) (lf 106115691405495)) (node (lf 15504007363) (lf 7969903241739952013320) (lf 15504007363) (lf 15504007363)) (node (lf 9060401163) (lf 7231871362397781671968) (lf 9060401163) (lf 9060401163)))))) (node (node (node (node (node (lf 286725) (lf 810733703893778460) (lf 7231916398394055458848) (lf 286725)) (node (lf 10805829789) (lf 7527082324569524437036) (lf 10805829789) (lf 10805829789)) (node (lf 12953575607) (lf 8412670172889455689804) (lf 12953575607) (lf 12953575607)) (node (lf 1876069) (lf 8781587002582412951560) (lf 1876069) (lf 1876069))) (node (node (lf 1155211) (lf 100064886964278) (lf 7674737338654227218470) (lf 1155211)) (node (lf 1515687) (lf 864790090273521716) (lf 1515687) (lf 1515687)) (node (lf 47834058006599) (lf 1103458883646619656) (lf 47834058006599) (lf 47834058006599)) (node (lf 15906480301) (lf 936849886958714892) (lf 15906480301) (lf 15906480301))) (node (node (lf 11879587985) (lf 1080976068271767563) (lf 7305793463174249873470) (lf 11879587985)) (node (lf 7449600047) (lf 8412634131997808754742) (lf 7449600047) (lf 7449600047)) (node (lf 130306155323533) (lf 1103500669115629636) (lf 130306155323533) (lf 130306155323533)) (node (lf 2023543) (lf 7453277320681902964756) (lf 2023543) (lf 2023543))) (node (node (lf 50031738724379) (lf 810733699665920028) (lf 50031738724379) (lf 50031738724379)) (node (lf 1499191) (lf 1035933474257174592) (lf 1499191) (lf 1499191)) (node (lf 119311307415701) (lf 720650713478463496) (lf 119311307415701) (lf 119311307415701)) (node (lf 3277089) (lf 909828289865531414) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1335431) (lf 1053928084040663068) (lf 7969876233336327274528) (lf 1335431)) (node (lf 15235063971) (lf 864785691287486508) (lf 15235063971) (lf 15235063971)) (node (lf 106115691389089) (lf 1026937269984608340) (lf 106115691389089) (lf 106115691389089)) (node (lf 16040911075) (lf 666609716973174796) (lf 16040911075) (lf 16040911075))) (node (node (lf 112710479093893) (lf 1035930175722176523) (lf 7305793452179133595690) (lf 112710479093893)) (node (lf 58827831861283) (lf 8412634130898297126964) (lf 58827831861283) (lf 58827831861283)) (node (lf 48933703852103) (lf 1103478675124649996) (lf 48933703852103) (lf 48933703852103)) (node (lf 16175194319) (lf 6051207677487115059220) (lf 16175194319) (lf 16175194319))) (node (node (lf 14161207443) (lf 119855827861590) (lf 7674755370644922777670) (lf 14161207443)) (node (lf 62126769446929) (lf 8634058111277509328950) (lf 62126769446929) (lf 62126769446929)) (node (lf 7449731143) (lf 828739306377019400) (lf 7449731143) (lf 7449731143)) (node (lf 8121139288) (lf 7453376399873705295892) (lf 8121139288) (lf 8121139288))) (node (node (lf 6862900449933387776138) (lf 837755297430192156) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 135802505322647) (lf 1080969471202082880) (lf 135802505322647) (lf 135802505322647)) (node (lf 66526426882121) (lf 7674593206973476683784) (lf 66526426882121) (lf 66526426882121)) (node (lf 3211569) (lf 891795195900248086) (lf 3211569) (lf 3211569)))) (node (node (node (lf 4630618117) (lf 981879285827190828) (lf 7453250307880231714852) (lf 4630618117)) (node (lf 10773348927598900822020) (lf 954857684774584364) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 13624729795) (lf 9150621005030519259220) (lf 13624729795) (lf 13624729795)) (node (lf 1974501) (lf 6125012663782550487052) (lf 1974501) (lf 1974501))) (node (node (lf 1187975) (lf 1116998270033264704) (lf 7305766433879904206896) (lf 1187975)) (node (lf 1417261) (lf 8412697181293080428596) (lf 1417261) (lf 1417261)) (node (lf 99740291233317385788735498) (lf 1103478676466827296) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 132507192107217) (lf 7010456383720266088468) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 117108525670533) (lf 1080983766396960858) (lf 117108525670533) (lf 117108525670533)) (node (lf 16174817457) (lf 954865381221662778) (lf 16174817457) (lf 16174817457)) (node (lf 12396576851988690042896) (lf 7674512142180183867400) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 3293443) (lf 6272613643467817746454) (lf 3293443) (lf 3293443))) (node (node (lf 86322065875085) (lf 1080949679992668188) (lf 86322065875085) (lf 86322065875085)) (node (lf 16711688377) (lf 1053954470104891464) (lf 16711688377) (lf 16711688377)) (node (lf 14698561738) (lf 7674638242969750470664) (lf 14698561738) (lf 14698561738)) (node (lf 3162443) (lf 7969714100451206758426) (lf 3162443) (lf 3162443)))) (node (node (node (lf 319495) (lf 954862086109429812) (lf 828755801064947750) (lf 319495)) (node (lf 56628540203047) (lf 9150620983040286703660) (lf 56628540203047) (lf 56628540203047)) (node (lf 97926090784102505085681668) (lf 1117024657037197398) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 131407411962027) (lf 7969714092754625363980) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 2214731789) (lf 131950724382792) (lf 936856486981271620) (lf 2214731789)) (node (lf 130303739076749) (lf 864791188845625398) (lf 130303739076749) (lf 130303739076749)) (node (lf 44535388921925) (lf 134702523875376) (lf 44535388921925) (lf 44535388921925)) (node (lf 64877763379250) (lf 6493992585651732906004) (lf 64877763379250) (lf 64877763379250))) (node (node (lf 86871553228934) (lf 1117019160754192486) (lf 86871553228934) (lf 86871553228934)) (node (lf 12550824083) (lf 1053944574500323386) (lf 12550824083) (lf 12550824083)) (node (lf 14698586323) (lf 675614717204676616) (lf 14698586323) (lf 14698586323)) (node (lf 3244303) (lf 7453232285785140805654) (lf 3244303) (lf 3244303))) (node (node (lf 6375596055) (lf 1080949679992782876) (lf 6375596055) (lf 6375596055)) (node (lf 102816283967642) (lf 1026940568519524424) (lf 102816283967642) (lf 102816283967642)) (node (lf 1859683) (lf 7453367386077380771848) (lf 1859683) (lf 1859683)) (node (lf 3342687) (lf 972878684917268506) (lf 3342687) (lf 3342687))))) (node (node (node (node (lf 548875) (lf 864776899690758172) (lf 8781442900588476366880) (lf 548875)) (node (lf 12953329821) (lf 9150395803058917769260) (lf 12953329821) (lf 12953329821)) (node (lf 12819325103) (lf 9150539935839179931724) (lf 12819325103) (lf 12819325103)) (node (lf 6778552356) (lf 5903624713299868942348) (lf 6778552356) (lf 6778552356))) (node (node (lf 1155085) (lf 1053942377423388726) (lf 909818390502785062) (lf 1155085)) (node (lf 1450149) (lf 9150449850652492824628) (lf 1450149) (lf 1450149)) (node (lf 56630151012419) (lf 1103473177297993736) (lf 56630151012419) (lf 56630151012419)) (node (lf 62129856929871) (lf 7674701295563557027852) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 1204243) (lf 116557292945492) (lf 7969903271426765963326) (lf 1204243)) (node (lf 16040468655) (lf 8486457137089800208438) (lf 16040468655) (lf 16040468655)) (node (lf 1062963875027697804) (lf 1103496271471706186) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 7986798679) (lf 891813891221798932) (lf 7986798679) (lf 7986798679))) (node (node (lf 85232590831888008332066826) (lf 8412526031313100505116) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 531458844581576726) (lf 7822338327135587500096) (lf 531458844581576726) (lf 531458844581576726)) (node (lf 1098995421161226388) (lf 6493992579054663139336) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3162407) (lf 1071957876451164182) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1597579) (lf 810742500255236140) (lf 7674737335355692335136) (lf 1597579)) (node (lf 12013887651) (lf 9150449846254446313516) (lf 12013887651) (lf 12013887651)) (node (lf 106115624272048) (lf 1117009263874195540) (lf 106115624272048) (lf 106115624272048)) (node (lf 16040911015) (lf 6051207673089068548108) (lf 16040911015) (lf 16040911015))) (node (node (lf 7526974222789667537028) (lf 105562176553024) (lf 7453376411968333201450) (lf 7526974222789667537028)) (node (lf 90068884532267569981440010) (lf 954862082821095476) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 44535120437257) (lf 1103500665357533196) (lf 44535120437257) (lf 44535120437257)) (node (lf 16040943823) (lf 828744804740546580) (lf 16040943823) (lf 16040943823))) (node (node (lf 1220629) (lf 126452897726550) (lf 936857580453101638) (lf 1220629)) (node (lf 11879702701) (lf 8634103147273783115830) (lf 11879702701) (lf 11879702701)) (node (lf 16040730831) (lf 7674476113383164837896) (lf 16040730831) (lf 16040730831)) (node (lf 1121531563521802424) (lf 7674755343157132083220) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 8043618172539877081226) (lf 8855274910680699322396) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 9076626847213796245654) (lf 8855419045659984740416) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 5973385289) (lf 6494019600652427411464) (lf 5973385289) (lf 5973385289)) (node (lf 3211583) (lf 909809594409762838) (lf 3211583) (lf 3211583)))) (node (node (node (lf 11074084997) (lf 1053936877918584843) (lf 882806693040783396) (lf 11074084997)) (node (lf 125905692565667) (lf 8634031084182186917932) (lf 125905692565667) (lf 125905692565667)) (node (lf 15235375299) (lf 1035947767908483158) (lf 15235375299) (lf 15235375299)) (node (lf 1925227) (lf 7010456379322219577356) (lf 1925227) (lf 1925227))) (node (node (lf 1302667) (lf 116557561364552) (lf 7969876242132420296752) (lf 1302667)) (node (lf 26941055082509) (lf 9150566944242804670516) (lf 26941055082509) (lf 26941055082509)) (node (lf 129206375243971) (lf 134702523777060) (lf 129206375243971) (lf 129206375243971)) (node (lf 132507191877809) (lf 6051252713483388846100) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 954848892909928580) (lf 1035953265466703883) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 3691421747) (lf 1035930175722291258) (lf 3691421747) (lf 3691421747)) (node (lf 14027448525) (lf 5682272789415183171592) (lf 14027448525) (lf 14027448525)) (node (lf 3211529) (lf 7453205264187376533526) (lf 3211529) (lf 3211529))) (node (node (lf 87971467575436) (lf 8486421093999130017820) (lf 87971467575436) (lf 87971467575436)) (node (lf 32439015923739) (lf 981901273039798344) (lf 32439015923739) (lf 32439015923739)) (node (lf 120410617757850) (lf 855785093397463048) (lf 120410617757850) (lf 120410617757850)) (node (lf 3342667) (lf 6272640667264605274138) (lf 3342667) (lf 3342667)))) (node (node (node (lf 1368199) (lf 981883684142137396) (lf 855785095410728998) (lf 1368199)) (node (lf 88859811120685952352403462) (lf 7822239241346715402292) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 117111747289221) (lf 9150612001129799385178) (lf 117111747289221) (lf 117111747289221)) (node (lf 1071986469458493610) (lf 828753600296828940) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 3288473609) (lf 136348770959432) (lf 972886383511928902) (lf 3288473609)) (node (lf 1062944631225090188) (lf 8633941017687197483062) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 43985633099844) (lf 1103492971191943216) (lf 43985633099844) (lf 43985633099844)) (node (lf 2007219) (lf 6272640663966070390804) (lf 2007219) (lf 2007219))) (node (node (lf 2214780949) (lf 1117021359777448042) (lf 2214780949) (lf 2214780949)) (node (lf 3557179428) (lf 9150566947541339553850) (lf 3557179428) (lf 3557179428)) (node (lf 14698569875) (lf 7231817306008113594376) (lf 14698569875) (lf 14698569875)) (node (lf 3195157) (lf 7305676347593705472022) (lf 3195157) (lf 3195157))) (node (node (lf 12819112095) (lf 8634058096983858167836) (lf 12819112095) (lf 12819112095)) (node (lf 35738356244527) (lf 1117012562409111624) (lf 35738356244527) (lf 35738356244527)) (node (lf 7181492323) (lf 8781532959386884407304) (lf 7181492323) (lf 7181492323)) (node (lf 3309935) (lf 7453376403172240179226) (lf 3309935) (lf 3309935))))) (node (node (node (node (lf 77978150488493595035746308) (lf 85771235688476) (lf 909828290536620064) (lf 77978150488493595035746308)) (node (lf 2617548835) (lf 7822239236948668891180) (lf 2617548835) (lf 2617548835)) (node (lf 7084410014100092207262) (lf 9150566957436944203852) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 15906676901) (lf 6493920523659648335884) (lf 15906676901) (lf 15906676901))) (node (node (lf 80999653353768227677749252) (lf 1116992772475125814) (lf 7453277332776530870314) (lf 80999653353768227677749252)) (node (lf 12416589961) (lf 981883680853655604) (lf 12416589961) (lf 12416589961)) (node (lf 113263053914246) (lf 1103489669972656136) (lf 113263053914246) (lf 113263053914246)) (node (lf 13503521126143666995246) (lf 7674737324360576057356) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 3422740499) (lf 1026937272601968724) (lf 7674737355146901635140) (lf 3422740499)) (node (lf 12819226791) (lf 981884780365398070) (lf 12819226791) (lf 12819226791)) (node (lf 5436465227) (lf 5460866824533992112136) (lf 5436465227) (lf 5436465227)) (node (lf 16712130791) (lf 101165002637332) (lf 16712130791) (lf 16712130791))) (node (node (lf 102815008792731) (lf 819740898920677404) (lf 102815008792731) (lf 102815008792731)) (node (lf 105015777091751) (lf 8043735284817523802176) (lf 105015777091751) (lf 105015777091751)) (node (lf 52232641470535) (lf 7453223270889304653832) (lf 52232641470535) (lf 52232641470535)) (node (lf 3309863) (lf 7453367393773962166294) (lf 3309863) (lf 3309863)))) (node (node (node (lf 7158066364012550996100) (lf 94567060275244) (lf 7674755349754201849888) (lf 7158066364012550996100)) (node (lf 55528357404707) (lf 981879282807144492) (lf 55528357404707) (lf 55528357404707)) (node (lf 1597507) (lf 8855419056655101018196) (lf 1597507) (lf 1597507)) (node (lf 131407143526567) (lf 7010438364923710062604) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 253969) (lf 954868683179196480) (lf 7969903260431649685546) (lf 253969)) (node (lf 102816082649251) (lf 8634031088580233429044) (lf 102816082649251) (lf 102816082649251)) (node (lf 396360752573218824) (lf 1103490770289606676) (lf 396360752573218824) (lf 396360752573218824)) (node (lf 8855513644349823500462) (lf 7453160227091591118868) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 5704491029) (lf 131950724382806) (lf 5704491029) (lf 5704491029)) (node (lf 132504104607919) (lf 9150620988537844842550) (lf 132504104607919) (lf 132504104607919)) (node (lf 1071971074416656582) (lf 5682263782215928414216) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 2015470) (lf 936830092662407188) (lf 2015470) (lf 2015470))) (node (node (lf 15944730714125) (lf 9150449837458353291292) (lf 15944730714125) (lf 15944730714125)) (node (lf 12416639157) (lf 9150620994035402981440) (lf 12416639157) (lf 12416639157)) (node (lf 16644776148) (lf 7453250292487068925960) (lf 16644776148) (lf 16644776148)) (node (lf 3350935) (lf 6051252716781923729434) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13221601413) (lf 1116987273641295883) (lf 7305793448880598712356) (lf 13221601413)) (node (lf 15369347237) (lf 1026915279752052780) (lf 15369347237) (lf 15369347237)) (node (lf 55530505150531) (lf 1035953265466703958) (lf 55530505150531) (lf 55530505150531)) (node (lf 60480320782378) (lf 7969687071156861091852) (lf 60480320782378) (lf 60480320782378))) (node (node (lf 1433735) (lf 119856096297032) (lf 7674755358550294872112) (lf 1433735)) (node (lf 26391299260428) (lf 8634112153373526245428) (lf 26391299260428) (lf 26391299260428)) (node (lf 129207314800843) (lf 1103500666968145956) (lf 129207314800843) (lf 129207314800843)) (node (lf 16174948529) (lf 828750302298767380) (lf 16174948529) (lf 16174948529))) (node (node (lf 954862087519248516) (lf 1080989262411497483) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 12282405043) (lf 9150503897146556252218) (lf 12282405043) (lf 12282405043)) (node (lf 14027432081) (lf 6272568599774962565128) (lf 14027432081) (lf 14027432081)) (node (lf 3178765) (lf 828752501456273430) (lf 3178765) (lf 3178765))) (node (node (lf 2214846491) (lf 8043735265026314502172) (lf 2214846491) (lf 2214846491)) (node (lf 32438948806682) (lf 1080980466318344264) (lf 32438948806682) (lf 32438948806682)) (node (lf 1576312102153994270) (lf 936849886690279432) (lf 1576312102153994270) (lf 1576312102153994270)) (node (lf 3260753) (lf 828755800259641370) (lf 3260753) (lf 3260753)))) (node (node (node (lf 4899086345) (lf 1053941278180196404) (lf 936849888703545382) (lf 4899086345)) (node (lf 15503581351) (lf 8633895980591412068404) (lf 15503581351) (lf 15503581351)) (node (lf 954875284410613892) (lf 9150666044325327929434) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 15906726117) (lf 7305676342096147333132) (lf 15906726117) (lf 15906726117))) (node (node (lf 5436219409) (lf 981896878281670732) (lf 972888582535184458) (lf 5436219409)) (node (lf 3288719399) (lf 100061330079798) (lf 3288719399) (lf 3288719399)) (node (lf 114912724082885) (lf 134703329247300) (lf 114912724082885) (lf 114912724082885)) (node (lf 1859795) (lf 7674593213570546450452) (lf 1859795) (lf 1859795))) (node (node (lf 5972959255) (lf 6641602571436743295004) (lf 5972959255) (lf 5972959255)) (node (lf 101716973740181) (lf 9150620990736868098106) (lf 101716973740181) (lf 101716973740181)) (node (lf 48384216547396) (lf 6125039683181291503624) (lf 48384216547396) (lf 48384216547396)) (node (lf 3162395) (lf 7231916392896497319958) (lf 3162395) (lf 3162395))) (node (node (lf 855771900802187414) (lf 8855464061865049227292) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 11732417495893935505438) (lf 1117018059967332424) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 15369789635) (lf 891787499318853640) (lf 15369789635) (lf 15369789635)) (node (lf 3219847) (lf 8781587012478017601562) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1335429) (lf 85771235803164) (lf 7453340377673756033056) (lf 1335429)) (node (lf 6644097059) (lf 8855256905078282829868) (lf 6644097059) (lf 6644097059)) (node (lf 4362584096) (lf 9150621000632472748108) (lf 4362584096) (lf 4362584096)) (node (lf 56631493189671) (lf 7305577262904345001996) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 95118293082253) (lf 954865384912748602) (lf 936849888971980842) (lf 95118293082253)) (node (lf 828759099600830600) (lf 1080962874132201524) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 1035941177349128326) (lf 1103500665089097736) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 13503516619794991923246) (lf 909804096851623948) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 12013707411) (lf 1080980467862077524) (lf 7969903274725300846660) (lf 12013707411)) (node (lf 35737416622125) (lf 1080963973643943990) (lf 35737416622125) (lf 35737416622125)) (node (lf 5302214727) (lf 6051162634893771505672) (lf 5302214727) (lf 5302214727)) (node (lf 16577781943) (lf 7305793440084505690132) (lf 16577781943) (lf 16577781943))) (node (node (lf 120409073885339) (lf 8412535038512355262492) (lf 120409073885339) (lf 120409073885339)) (node (lf 135802102669463) (lf 9150539929242110165056) (lf 135802102669463) (lf 135802102669463)) (node (lf 1777753) (lf 828753600028393480) (lf 1777753) (lf 1777753)) (node (lf 3244331) (lf 8781532967083465801750) (lf 3244331) (lf 3244331)))) (node (node (node (lf 2483101701) (lf 954857684640038923) (lf 7453232293481722200100) (lf 2483101701)) (node (lf 55528357404677) (lf 1080958476085690412) (lf 55528357404677) (lf 55528357404677)) (node (lf 13356277955) (lf 8855464092651374805076) (lf 13356277955) (lf 13356277955)) (node (lf 16175128805) (lf 7674521151578461880332) (lf 16175128805) (lf 16175128805))) (node (node (lf 385055) (lf 1026926274868150283) (lf 891813893100847152) (lf 385055)) (node (lf 8633859947400709554314) (lf 1026919677798563892) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 58829979639883) (lf 1103490770423824406) (lf 58829979639883) (lf 58829979639883)) (node (lf 7584202800) (lf 6051225691885624573972) (lf 7584202800) (lf 7584202800))) (node (node (lf 99516339626131) (lf 136348770959446) (lf 99516339626131) (lf 99516339626131)) (node (lf 106114751766673) (lf 864793387868880954) (lf 106114751766673) (lf 106114751766673)) (node (lf 62127843434569) (lf 828743704423596040) (lf 62127843434569) (lf 62127843434569)) (node (lf 16510730430) (lf 7231817313704694988822) (lf 16510730430) (lf 16510730430))) (node (node (lf 15944663597068) (lf 981870486714122268) (lf 15944663597068) (lf 15944663597068)) (node (lf 16711622839) (lf 112155958018120) (lf 16711622839) (lf 16711622839)) (node (lf 51683154083914) (lf 828759097586614280) (lf 51683154083914) (lf 51683154083914)) (node (lf 3227975) (lf 7010483408616565243930) (lf 3227975) (lf 3227975)))) (node (node (node (lf 7231862348606289805445) (lf 98965106786356) (lf 7969885242734605287460) (lf 7231862348606289805445)) (node (lf 99517413499013) (lf 8634058105779951190060) (lf 99517413499013) (lf 99517413499013)) (node (lf 55531042054213) (lf 1080990361923141718) (lf 55531042054213) (lf 55531042054213)) (node (lf 131407546245291) (lf 7010483400919983849484) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 1695919) (lf 126450682888203) (lf 8781623053369664536624) (lf 1695919)) (node (lf 95119232770189) (lf 9150666023434607001652) (lf 95119232770189) (lf 95119232770189)) (node (lf 8634058124478226456714) (lf 1103496269055787046) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 974899) (lf 7453205263087864905748) (lf 974899) (lf 974899))) (node (node (lf 5838725143) (lf 1080990363466727526) (lf 5838725143) (lf 5838725143)) (node (lf 12550856883) (lf 8855392020763685584954) (lf 12550856883) (lf 12550856883)) (node (lf 1728595) (lf 7305586267904576503816) (lf 1728595) (lf 1728595)) (node (lf 3293453) (lf 7674584207470803320854) (lf 3293453) (lf 3293453))) (node (node (lf 2080595991) (lf 9150539909450900865052) (lf 2080595991) (lf 2080595991)) (node (lf 102816351084699) (lf 126450683002952) (lf 102816351084699) (lf 102816351084699)) (node (lf 14497218720) (lf 7305766411889671651336) (lf 14497218720) (lf 14497218720)) (node (lf 3211615) (lf 7453277323980437848090) (lf 3211615) (lf 3211615)))) (node (node (node (lf 106507) (lf 837769595577647158) (lf 7453340380972290916390) (lf 106507)) (node (lf 12416508069) (lf 8633913994989921583156) (lf 12416508069) (lf 12416508069)) (node (lf 1026937276964839556) (lf 9150666049822886068324) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 16175177933) (lf 7453277316283856453644) (lf 16175177933) (lf 16175177933))) (node (node (lf 14026940557) (lf 1035940071326973963) (lf 1071971072872398928) (lf 14026940557)) (node (lf 4228243499) (lf 1053942375476953142) (lf 4228243499) (lf 4228243499)) (node (lf 112713566560397) (lf 134704671424600) (lf 112713566560397) (lf 112713566560397)) (node (lf 2040053) (lf 7453250299084138692628) (lf 2040053) (lf 2040053))) (node (node (lf 5972959241) (lf 8412490002516081475612) (lf 5972959241) (lf 5972959241)) (node (lf 1098979476296319124) (lf 954868679756546112) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 48384216432660) (lf 7305631303900850290696) (lf 48384216432660) (lf 48384216432660)) (node (lf 3293467) (lf 7969786155846221561878) (lf 3293467) (lf 3293467))) (node (node (lf 4362346525) (lf 9150620974244193681436) (lf 4362346525) (lf 4362346525)) (node (lf 106115691405487) (lf 1117021358502264904) (lf 106115691405487) (lf 106115691405487)) (node (lf 15504007331) (lf 909801897828368392) (lf 15504007331) (lf 15504007331)) (node (lf 126452897726475) (lf 7305658338692754096160) (lf 126452897726475) (lf 126452897726475)))))))
set_option maxRecDepth 524288 in
private def p37745 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x37847c98e8d00ce0bdc040821b01de077c08a803b05960aac903879f0f3a1e8c30e87f30fee1f943a287510eca1e9c3af801700f2030c195809b08aa120c29f9109221645748864a73a52e29cc902cfd31fbe39547ee8067060601fc165920494e74a5c946808103c24a540f08081060629cc84b8f7b079a086c08a920383262b8e91c82ae94e70c0c94e84192482480c0b883e50b962b8c1e0917b14e549060f080811b6e35841e6924d022a49040c952038606019c0408f711c7a0f348e182cb24060ab294ec5cb164e2bb494c8b290646286494dc67b05d94a66350873ca52f4a5c7e983891e854a5e04081e125264a5683690691ece39c417c83cd022a0b2c0c982ad247348e43be529383c20204033830307123dec6b08f711c7a03bc1e6821b00760b2c157879f0f3a1e8c3f987f70fca1d443b287a70ebe01e4061832b0652025c04d81ff0a2a1ae429f84e51e9e3eac948c1090ab94a367f290e125164a3483a528f8fca1ed2946c30300ce0784040909d1f0e0f3408a91c3032648fe91f8796a51741d4944c3891f0d1f3e3db87ce8eef1fd43bb528780fe03a41678045012d4a160f680e0a42f485c15751538116454a941c05122b14a06033826aa4ff03dc28d80c28ed31da4061527d821614b4070527b8ac21b9a93cd1f5013549de14c8430a4eb1aec2a4527381fe074a938c7bb0e9949be03180850e96495a936c7790f7949ae0d88212a4d317bc32a5251887a49428eed1dd0185499e17e91c2a4cb042c93047c98fee1f22930c08b0612038226fc08d09bd1efe03180c30ec61fd43a68079000e471a1a1c34301c11d9e06187630ece1fd43f9874d0f7e498424844e3811a138a931c4af0a8d497e0f0808124bd49860048078a4bf04541c491dea4bb1c4c3735255a4aa138a92dc03b0135495e28b8063087a495a92cc06324af12a42495255805203828e6d1cd01851db63b680c2a4a7030c3b187f50e9a01e2928c651098d493e3b180c28b2f165c37351c7a38e09aa923d247018548c69188796a49b0f341fa524ba4221ea2924c41b065947768ee826ca48f1da43d9c7ed0f65474e00b80c323a61d0a922c7e50f45490e0f0808124851ee63f987b8a43b046c90e47c58f6e1f12921c3f5031a49063da923f8fca1dfa8fad1f5018548f63b280c2a3ab0f3406191d503194586061854d22c21d8a154c3cd055148ee04182a8a4731fb43d052378fb61edc3b05235812e48ce3d192318fca1d7a917c08701fa0b8c90447498e921f6a4edc1350272276a916c76b018545ee1a883708f371e6c8bd8328a4570d441eb5205843648148e1427d84fa0eaa914c20f0865489e2aa86d8a44b03ec8dd522386a20f4a910c52f01c1487e07c91daa43b01b40fa839902c9486e2138101042548661a8836ea42f030c8e9879ca42b1fd43cd52138fe61e4a908c7f30ea1477e03280c323be058a907c4410a2548363ce91e30655482e02691688eb31fdc3ac51bfa37e0caa904c0550159481e0418067043647ac902c2ab24071e44900c7f70f3947768ee8792a3ff083c21a51fd80ce47aa8fdc45d0c1d47e60eb81b523ef030c04c91f58ec61fd43ab51db810e012c05649919302264411e89f28e971f143a4c0c30e961db23a0c78f0f2e1d043a4874d0f86476a8f9c7670185476e8ed8078a3e31fcc3df51ef83ea47b6036839902d547ae10d826aa3d310f42cc8494a3cf03840158166a3cb025c194875923c71fdc3d351e18fe61dc28efc77123bb1fcc3b347ab8e921eaa8edc009092546ee04381c9237547663f6877ca39f473c3c751d78fea1e3a3bcc7f70ef11eee3fa87baa3ab1de48e9c7f70ec947368e6876a835702240d551d1823605923b9c7730fda1e528e7c7f50e991dbe3fb876ea38b022c8e251cd84d2472e3a48796a39317ac32951c78f2e030c3a4876aa38b0c4c16041af811206ba8e1c21b04d106be09181aea3830ca48dfc0c30f4a1fd43b151bd851e10d28ddc053015946e62cf8722a36f02240d751b58e121c92116c6a50e7108ae115822d0df946ce1a2843486db04bc11a836ca363028428951af8e121c8a8d6c187037546a638291a8a35715842bc51a986ae0dfa1dec7190dfe0ef439751a782c20e3a8d2c6ff078e1cba8d1c7150e7146861f183e506ca0afa8cfd1990df946761a4833701c1466e3628732a33300c40198604a32f028410681cea32b08c418a82bea3270c4c15e519186220afa8c7c68308da142a8c6c67909a2142a8c5c5a1231315842bb5187803a00cc23b51859d260b3c867518387c60f9c045822306260afa8c0c40307c545fe0468531088e138a8bec70507820df28bdc7f50f49125e0388496a2f3040403d47c18f8245de3f687728c5318a431886fca2eb0d641be517381a6036401b5171844a089c37e516f80e214c424b516d820207b4109516b824215c28b4c10122cf01ac03d47dd8fea1f728b2c11b029d458e37f87150e5d45863fa87d0a2bf1c5438d864ca2bb14b48adc071087e12628acc06b020a01ea8abc52d092d45563768732a2a70c54160515184520af28a7c4bd0cad4536376914b8d0e1cca8a4c4bd0b85451e38587278b561c9a8a2c12b0351450e3868726a28315a42b58036a27f1c9c36f836ea27b0c8c361513b86aa0fb41e8513984520c4413d45bf8aca16fa89bc32305a1) (ReplayFast.packedGroup 6 0x163a1bfc70506fd0e16382838486fb1c141be472f8dfe1cba3cdc089228906a604481a8834f02240d341ad811206b224dc07109351276038849c8f2f1c148ba4793888e45ba3c7c05122d109ae037913880f70c6c910400584d6001483f90c91fd6429417b8081043645e480f80f300f63a3416581b505561e8c3f2875f012e00ec022878f1bc101ee8bc901f00f637840bd87511e390fa63cd82aa80f7012c07c806d00f505a638886e681871a0c399400584d6001406181691fbe41b484b8e7f0102078418183cd04360abc3d187e50efe490492383e882d30be48bc81691fa639547ee8fc500fe0b2c10d91da82d31e5c0b487931b6d05a617c806d043648d40b4479781020be48348da5200239c41e680ef036a00ec1658796a11b07b43cec06d23a1030e13580c31fbe41b484b808103c20f34181821b055e1e8c3f2877f02ca0fa680583e90ea23c1a1f4c081022606cc0c6416580da07b40b2801d021e049408d83e913b5030e002826b018636dc8bc8793a00a05ec3a88efe8ecb180401b475182361266036816881870014135924d00da4a3c0618d731f8a05ec9468ecc818701b4061928d2119030e17c808304360f34157879d0fee1d943cf87f30f261d443a281e100ce044c57181b31b0203bc01e80c323d6005c03c85150c3a10dc24284992059423617c808304360f34157879d0fee1ebc0f0908d1dbd4a3e0368da5200205ec77a928d823605a293fc5070e6549ae39986830782098a4edc0fb010e0f3457181b1015e02b434387330e0a1c0c3758cb90ce2276c53f524da2f209aa0b5c06d02d5123e07d8087015e452c0564005800a123a923c06d03da0592920c081021e046c0c681b71e0d123e14e90c0800b09ac24780052405482614890468f0b1a1c175400585f2020c10d91790f0a001472a8fc50596476e155879d0fee1e9c904400584360be48ed8e85202e03a416581b5000948d6087811b15c648d40da81b31c4148d673281b71dbd476e10d91db05960b241488e6ca3b70be404183cd055e1e743fb87a70f3e1fcc3c692091cca03a400281b723b6013476f400581060f3415787a30fca1d7c5718005012d482617c9208a3b706c473281b71dbe046c0a6836b06f63fe402282428f0b1e1414e8fe48f0b086c04182f903c20f34157879d0fee1e148ed829d202e03cc20d8202a3b703e40d891db058e0a743ce87f70f4e0be480b920981e6106c19451e385561e743d187f70fca1e9c3af8329012e1064935517980da07b40b54ae3810607841e68ae30319123e8348fd3091e400420d80f3079a0be483a8083052240fc10c82c90f360aba8abd1e30f39123e03681ed02ca00742474797a46a0ab2247c06d22f109ae135848f0ee91e3e82a829121c11dd614e90e0891f123c7ef906d212e3dec04081e1079a0c0c10d83890ec60aba3b5d04705224272246c0e900ce01ac10b82cf008a09a43cb878f0fca1fd43b587470ebe1dd43d280c3002e026c0b1832b086e123429e90af22ae42d2247c455091e480e14e909ca3871a1c285448f85f2123c7a183890436020c03391c30f261fcc3cf82ab059246ee7e682911fc9123e10d808305f20f34157879f0fe61e4c03382f923860a749454455853a41d2135c45504d641fc8648feb214a37847c9806705ee020410d81df02ea05e40b8901f221e3c7407d848e94e700d40198263231e0552247d1bb058e4444155879d0fee1d9493f85db22190fde040920284d71154135906d20d236947e98f6705f2020c1e681e1022a1df4945848f031a29cc800841b24121e743fb87af07ed482604182f9055e0864847c293207d29ce0d8808305f203ec902908f0f3a1fdc3b28a72a40b020c04382af055a08641639209207d123e1e6808305f2123a3bec11503c203bc03183cd01060be43be8193211e47863da81630eea442694783fa8f6b174492383fa8efb020c247c77d0fda1e84156817502e20b1c80092251de909ae22a80670606123c1c48f431ef635847b8808103c20f3410d82af0f3e1e743f987f70ea21e4c3b287af04d618743da8faea11b106c1fb508b810206c40e4818d02263ada3dac0ef018649fc2928fab07ee3e848ae841b1f2e3d3c020807909621dc62ed8fac891f0c0c033848f1ae63f747a18083043605d48e18fc50f2605c43f98ecd0f3e489416382aa891f0c0c03380810ee2021c7b88db719c605d480280fb02e23bfc0e48053244a452c057445588aa123c3da906d20d236947e98f671ce20be404183cd01de078401d82cb055a1e743d187f70fca1d943af8097036a40048478a7380c60be493f908b02f2176c84647b587124a4c7a1448f88aa481422a8a7301020784247906d20d239c417c83cd05960ab43b1c79d0fee1ebc1fd448f83c2020403383030ec6371484b8f7b1cfe0f3410d811501ca00ec157879f0f3a1fcc3fb87450f261d9400b826f018610dc247861d0a2a1e26868849f80e2127a3b1c30300ce02043b18771879a086c157879f0fe61e4c8e147639ee236dc73c80ef0ee2078418181711dfe05e485b909d02ea401401d8067010242e42ed873b216a1c5493f83c90ec60dac1bd87f5208e1e2410b82cf04851dc620c877121711ec68f087b08ee30454181806703c202041fc87b10f6a1fcc3f287710ed6058c2e880c288ab41fc8648feb214a)) (q (ReplayFast.packedGroup 6 0x72416383e90832084a81fd03f1b01411e17a920d055540ee28a869301c20c6c81d503f853a405a800c2c90526365a7b3c6790e653bd61f5841e890f186423d4455890e400400284551b4a41d40bd8ef5243a05d47b34fd381fe14140584e71887e11ea66ec05302ae053405680b5006203fc8c782628efb011410c8777812e48cc155476f81060b2410c83e8890f0014243907507d639c484780e9059607e40418219091b107c1f44487890e001424690748887111422186fc8ea701541738509016113be0f187e8891b33741cc848f1ece3bd414e81711b49121e22a8da5000a3374243848f1de9121e0f7817102d63d9a156c34f06dd04f6121878d0f3d001600282ad027a3f7c84b90c904360bfc1fcc3cd07630e1c3be43a9836e40fa09ec3f9055a04f41d890a5213a39e4802841b1fba06d41d49047090e36dc0ba817b1ee23bfc08d805906f6073c0a644879cf2401420d8fdd036a48241d4c2f7043f03a402282cf23c904f600282ad07623f741fc8e79075242941c384871b6e427401d80e903c2020417b8067027a1e448e587590ea648b403c8515043e411c246809909ca14ec85a81090aba42e429486cb2175087e01d80e923961d4c03c91d70f4a1e443a3875905ee085c16782450fde0cac22e821d8a8213ba09ec1ed03c20bdc1c3826904da004410f821d042e411c246813d1dfe1dae08d8166827b00ec074808105ee019c3b5923d23e61d643b78779242202640c6818f00f205f490c813d0ac6116c2bb476b8c3a00ec07485150ed61d343a787770ede06340c79219027a158c373862324091dae9038078891b06c40db8fd31dfd121e3b580e905ee011410b82cf04d21e448eb87590f4a025c19481b1083245b21d4d0a507523dc41c380e905ee07840408115091a36dc01d921b00ce09a43ca91cb22ee1d4c91681630a2a01e400b8487086e41fa246c2f7052212348234fd3823645d21d8c2ad04360bdc1fc8005070e0ec472a82cb1bc30aac3bac79f242646421d8c21b05ee0ec415782ab079a0b2c74643f9855a00141c38fd30eea0ab40028de11fba42946db81e1221240141c390a505ee42741fc82692437085c149904687f3106c3ca87b307f1442685281e10102338c1c3848f1dfe044c8848217208e0a4c84e52078a2a18742449205893a42ba901d27f0ab94426671848f1dfe00f407782f700ce09a43c891cb0ea648b428a80790e8610dc241907f892e42ba247c0530392123a6f0c2ad05ee1dd40338005070e020c10d907f221237847f5901f01de05d40eb817b23223e4c78e87912396480491682ab059241540298d01010e05fc88791110a4a442c870811b00da0e7c1ca837b02a6160c37e9171089600da8ddc2af24021eba884c21b05ee0e1c8c887910f2a48043d982af079a3f1420d81db07f141fe10d808305ee019c1c3907f1bc23fac07791910f22472c90992010ea60aac16392251e3a044c01e874300f244248f981e32221442621b85150906125c885507f870e03ec10d808305ee019c8c887912426480415782ab079a0b1c1648d731f9a03bc02a80b120fe47cc0f48ff4a0ff331493f8ff10a363fd281fc11315c51dd61568005070e1dd47e9d0c91fbe425c539c2ff079a086c3bec2af07631e7c909826887530ea437a83b08eeb480c15682f7000a0e1c10d91910f22480415782ab05921dd41e691ba855b00141c38fd320fe41a483683cd05fe07843be8e7105961d8c156477d9fa641fc0f0906905fe0f348368005070e021c22a8da50efa3d9c03691092002106c1fa817b0f5e3bd4900805302360abc1568215002208641638037248640fc0d89205016a03fc539837b20e944267e9877d1ece07b40f083cd240e44240e48ef4a2133f4c1e681e10efa3d9c0f69109240f03ec17f8213240a10643d087b307e944267e9811303c20bfc1e681b1031a44243bf51e183d247821f4c2f507d129ce0108a72a3cb01fc8f251f980fe49e28e3c067238d477603391dca3d7039c8fc51e98a3e49ba3a0c0690e812b8e17f8ae28553020c15451db81e2498a8e8c2f92491465604292508fef0c0c92f47f58a4247a23f9c07124f91fc628c92588fdf01fc92d47ed85fa481a03cc06300f10636040818c84d3019c134409b80fe026a155c0830555063e040818e832702040c9449380d2124a04bc07f012d130e04284c2892301a4248449580d212520c8c081032109be033826e84db019c136416380ca058a260c0850981131604284c4813301fc04c409d80fe0272157c083055d131e04284c6855b020c15647458fe61d123c6c7f30f191fa63fa924e8fcf1fd43f447c78fea1f1a3dbc7b70fe11f963db87e68fb71edc3ed47e38fca1fba3c5c7ed0fc51e1e3f687868e871fdc3a147478fee1e2a00bc747002d1d163a280168e871d0c00b5193879a078417f83f4a323019c933517586f601640a6516f83de486a8a8c08b232945160459190a273022c8c944db811a136a05ac087016902c604380b087031c141c043838e0a0e0a26ec08d09b9138604684e084f701bc13d42c581160b1215ec08b05790afe04582be8583022c16047a381164542161c08b0585162e381858a82db01b40b640af810e02ba056c087015902ce04380b282cf01b40b3461b8e02186a2c8c7030b211636381858c8b131c0c2c4458f8e06) (q (ReplayFast.packedGroup 6 0x86c17b8fcd053a34b27e6c0f3036a33be16587768d27115417b848d000a1a4c7ee8e551f8a086c16580e903de0aac3cf924524221d7c6778d73007601e43f790470a821e540848ff099df0a448b78fcd03621df2349c45505ee019c246800507d239e480280e903de0a746db8cef0102077c0b881791dfe42dc2ed8e79007642d434987e90e9a01e425784a9215242bc02d843f0b0e11dc834c47b0d06143a677d1ed1ee1115622a9068891b001414e848d1b8a33bc8b6900aa2eb14b424b516d82f605d4783921d1ef542e6149904c99df33bc700848f1ef605c47834e9f99c603ec9014ce38da21cca246c29d000a12346718db71d3e3bfc90e8f71091e05d4802503f86a20f4274fce9f02f6401274fce0102e23dc2700c1ef23d9123614e80051c0242e470080f308aa00142468e9f243a05fc0ba8fad0e5a45b4164903ea2db086c17a82ab0fda411c3cf861d0d721e34326860705263d7401f8244a2bb10fc24b5109806a11e285ccd7302f63b3490e81751e8541fe1aa83d2a07f0a4c7ae503b8b0e400639685b69d3f05ec0ba91ef1d6d380614e800507d233146b98fc503de123c76691ed02e23d0a66ec59902c51a4e28d90b88be300c4131448d87d21154002848d0d26032c06480f901fe37ec07981d70436019c17a80830be248b43f491cb248a1e0c13482ab055e0e1c16382c90796365c20b837b083233740d882028d27001422a83e9091a0a7464d805301e6075c10d806705ea020c8008dfb0d2648b4922903a8d2740046fd921d1ac2045464d8053207e365c74f85151936086c3f690470c3a1ae43498e0106361adc65c87330cf202c281fc5150436019c17a808305921fb4155861d0f3e37fc2928df122ba379c24f8049086e1d12800c21b00ce0bd404185f1245a491480082aaa0770aac74fc2c724fe02c22f8c51b1bfd123610d82f5091a0aac16485f11a8a05bc8f78d609ccb481420b45f185223bac0b791ef1eb9123610d82f50f3e484c1348387053a35140b790c91ac10fa622a821b010600141f5903f01de0fa473283e9207e115400285f101960424077821b05ea123487a8e85059600ec15590470f3e4914908875f00f215043f7448da07603bc10d82f501060fac213921d091a07bc10d806701063a6c71e81df20fe0f2c20b83872322472c74f922ca0ff020c1579201247a3a7e28d8e9ea077086c17a907f1d0a0b2c81d9215055541fe0f7821b05ea109c7fc903b1c4205c48f68e3ca0771d343ab80ef059600ec3f78097208e01e40db85411e5d3fe610d91d7242a3b7e13482af070e332e1e584168be30fa481f8455000a17c40f780ef04360bd43ca8e851983086c0338083243a38f40ef81791d3a176c74d8e9f0a3648b43b491cb0f1609a40b085d68be3115410d903f000a07bc3ca83e90be23a123cac0ef05ea020c165803b23c517c60f784270ba3074410943e9a07e03bc22a80050be2442476f901707d203fc81b921d1e9e077c81d821b00ce0bd404182ab24021dbc91e43e98be2001422a903f22123b7c90e8f4f03be0fa406e903900a6332c0778cc10ba202c43ca927f206d1e5666580ef0436019c17a80830a3648b48f9924524220aac1648ff90e661d4c8118041095e01e22e8c21b00ce0bd404182c701560aac82392010d7248f428d855d206d0fa690e8f4f022a077c02980ef0436019c17a808307d20e1c8c887910f2a472c3bc920122ee48b41558163058e02b40d8818f0ba240e21f4d21d1e9e021c0778cc103620fa481dc2c920fd0fa608a81df0436019c17a80830fda0aac1f490470f42480420c91d9247a063481d83cb01ae105a660c053199602b40578cc10f0944260b88f4f23de405a864c1f502d541fe1498ff8a0a7063491c82ae99830dec66e8cb985ce1cca3b7c51b207117c681f80ef08aa086c041800503de03ec2f8907f01f603bc03382f501060fac788817d19f643dc3b7905300aa176c87a90f90e66078c28d82e70ea61fa405890e50fa213948ed45f181f607bc077806705ea020c2138213039217c48f68cc100aa32e2660c0fb007a05c40be8cc11f5a176c7d58faf0e66078c28d87531f2e47cc2579061a42201e265cc0fb19723adc0bc8f310bb63cbc399910909ca32e40ef8f330e66146c28487e91e421f448ed45f183de03ec21382130392086c17a85f10e9a475c90a826905560e1c1648eeb02e205ac7ae45f183de03ec2138213039203bc10d806707d617c42ed906102fa1dbc831506181f603bc17a80831dd632e479982c924fe078c155904724021ae491e85150ab917c607783eb2192044c01e817100f241842f882c923da3d722f8c21b00ce0bd404187ed0556411c3cf92130e8a09a42f884850e221aec31250618ede4182864c0ef04363bac79782c9007e1fb482380790c3a1aec25784a91e6a3c84793853522b5423e39987050dfe0f2281fc455000a40fc84780e91a5a0a74742508f8436020c1f5908f091a34b281fd03f000a45b407b90c9193637ec2478d451baa07bc2ed8dfd02e645d2902c31b0e6d45b600283eb21921dbc8b68d96a2eb47b46b0516d85263752884c2e701611dbe20f876ea19303ec85dc04b22cd429628380b09ccb3994246c2cb0919423e1f5908f05223a14165821b01061232847c3eb0436107c041876f07d20b2c736507fa44a) (ReplayFast.packedGroup 6 0x19c0418fdf0ede046c3cf910d222229ce28d87a1a45a472c854479fa12e29ca3bbc7770a3614948934777a26a1464895476f87361ddc06e8fdf05fa086c033853b079a480c157879f24261dbc0ba8fab0a323e8417e91fd0efb187424e46398c6a18e437e47778ed63f7c17e821b00ce020c29d83cd2406492408a817507120fdc8f090388edf086c17e83cd055e1e843d98f4f07120fea29dd01f02ea3e4a1cdc29907350ea63b7903687373c440bd9016802f00147758005020e485c6cb82fd04360ea400b853b0eee0c340f782130392176c3be839b1f0e42341c383a70e6e1b3c1a582c71bc11df608381ef042607240d8921d0efa05e414590628eef00146cb9217075214ec00b82990eee07540f690e105fa086c0338083079a4a2c87c921b1f0d1dde083821b042606c42ed87771f0e42341c38a7321c11d8e3b182ae8eef04540bc924c8a770bf410d84291cd9005e0028d97242e0ea408382fd04362b8c21481ef0426072400b839b0ed63e1a241c6c906950e6e083842903de084c0d8830d03be04548298e8523260f2c3bb8417058e1c741a586c90e6d005e1d48107085207bc10981c903620c3417e921d0efa077c76f83a903de10a418682fd020e084c0d881c9243a1df40ef821b022a414c1e5841707361cdc28a838700ce020c6608ff9232200ec3bb87570e9a472c00b82c7013201e421b8483069614ec89386a5093d2b8e0838f071e622b8c0ea81ed1e664382571c2130362438410d8ae3021e04540b38f869e630bf410d806701063cc40ea81ed1e664434888851b245a491415582c7244a3a3414582cd20a93cce17e821b00ce0f3490182af0f3e484c92192489e63041c17e82130362072490682fd04360f3457182af022a1e7c90991770efb38f43be828b1eb93c1e17e821b1cdb10ac78390e093b748940e4805305ca0b8c29e83f58e061cca1d4c107075241b40f683f5085242d21fac3a920da07b492789db020e0bf410d806721c20f340f09203055e14543d091d907ea3cd48458e6c87eb086c1fa8e6c8753276c1d481ef0bb647b43b8c77102e205f47d647719d6e05e479843a98856041c17e821b00ce1dc410992510362021c14583a88ee307540f68f3302e205f43b84f3385fa086c03380831e3a3adc91c8f32a437045490d52519e6a041c10987f30362176c9288f1d1e663c9c0f0852524053cd608380db061e084c0d885db1e6a4946089817d249b2b8c8874f359e3a3cd479981e10a52480a4edc1070532276c21481ef216b084c0e8906d061a021c8608515216a0c3476f506da49e3e1a4edc29904364384736829921c2041c1fa89db01b649324edc29921c20fd410d8107042606c483643f584360bf41e682af0f421ecc0f0841907ea0f941c392891e2207b40b68113003a276a927c1711e214836145920ca49b0bf410d8067079a078490182af0a2a1e7c3d0921323b2490c84581ed24933eac28d8faea117021c10980e100da422a921c3892321485e002921705323752831ce9d0efa418a920c30d069548e61e69235822a0e2490dd1e107ed46ee38e87369e0f0f348dd8f06a42f0a6c00243a987524836746877d20a90ea657183a902261df47105209872a0e7c903c44b240b112437e51d581060bfc8ea520381060bfc1e69216a13b0a6484e51cfa39e4a027f9c5db1fe5423e215908e87630a6480b416584360f341d88164a3c714b424f519399f61cca852c2e5214945de8c8838721191dd61c38774a2df1a9c39b516da39e09a286dc35706f9436628d87e8a18301b40fa80e09dd70a647f24e6da1823a121d4ce6d07523baa86bc6790ce143061d48f10a1771abc39b50b9884a105a85bc1d703be3d3a76fc2fd0436020c03391f3245a484c9228edea16b078c87c50a9a322425e1c38498a0db2b8c0898f10a09b0b94399504780da4a127efc1e103ae407a7eec0db04253f3636a87329ef717a43064f07883210ac8c98387211a4a2a77fc67f0e6539fe1e681e10319365e83a8299000935ce1af83e699df1004070453d829e055c08f837c891b10e42484005891a0014860407b83ea01b403d4005891a001484e4455888611ea1f4c5f50ce100162468fe508aa086c17b800505960aac922875f01d2020c033848d07d2075c0da8fcd245a1ddc04e80471baa439494190f50a7a411a002c48d1fca123474283e9091a00143498dd502f605d47888f870f1307d43b5469381f242ea246c005091a1a4c83690970f12402c677916d1b8933be73f906d05fa3f7c80581b501ce1df4148904c8efb0b343be4789a12e086c7ef808105fa39fc213829d1b8a039401d8cef1e0e48747bd81df022a05e486c878903621ddc16690b88f1307bc10d82fd00ce084c2ed80cb019a435c86d8ff90a361d348f991c700f21d1430e8485086e1e22677c1ef02e247b47bd4777807603943bb4693891a001422a82f70d26365c7ee8e55043633bc766921d1e860a740ba8d7299df03cc0dc804319dd365e6cb90a902f605d477f921d1ee142a617b821b215200ec7e650a982f6388490e81751c794016296915c9b2f365c14e8db69bfb13b404c4d97a00a42a48028039043603cc17b816f02ee0a746968d451bfa0b2c0da877d008e0aac6cb8de7248a0dec2c3875f02a6027401984e508ed42a614e8d2d1ac2010c90e8d44a00b)))) (q (q (ReplayFast.packedGroup 6 0x2247248fb903723b0294fc35525513efe0c389449d8f17ac3054e5f9cbe3b1a76cc70d071d397e94f8ed9036e397a763cec71f7d4ab604380891f7a39340dc8ec4a5571c1439952a9830e0f4a953c35506e14a9601580cf02d94a8e2b18578a5431a8436c4ec79d8e06e4727529f836606d470d529d836e399a3a5c74b09214a5e02b80b0a52b0a8c1e8422f845e08c437e529381060bd4916528f810a14843f4528d860607a48f9528b81d203cc68e5289842e090a942c1f307ba069a93fc10724fb07bc070527989fa1cca937cf13095e3c32933c5350939498e11182bca4bf07bc1868429082d431e2158427218d496e0279166a4b3117c30752518bd6183247cd20f01c202241f348c9a4a2232422f88f8a4a3118422d88d8a49f13a42738e1ca49b298463b924986461072923ce2502f2382a921c10901f6388a91dc5bb0981486e165921aa47312cc2578f9aa46b01640a9521b812e48cc91d52178ca2130a907c08b06260382906c6790cd9482609491b6a40b1d0c3a751ed80ba00da8f0c219059a48ea8e6c5fd23271c7c37e517781460bb28abc2f50652455c91d51358c361a0c34280b4a2570bd410c82c90555444e35d832ca22307c4091816ca0a714c4829510f83e60f741898416a21b0f7489c510b8e320ee439750e187d60a841f050b785ca42d607e80b0a15302ac0e9509d8bd21b9a84bc5e90c15423e19c8434a11b0f141bf508b84a60df2836c72516ed055e08e81a682a3055c00e8150a0c7159c2c450558cea1cca829c447093d40e603f808308ff08f416a447588ea008423f503781fe02c280fc5670b15405e1ac83e69ff3159c2c74ff586b20e0a7f9c0ab033e07427f8c25b07093fbe1ab83809fd711b430d4fe5856a0f9a7efc59f0bb93f162d185789f5f17d43354fab841e10c27c9c3eb07c53d7626885c69cb3067c2e4495d868e10d24a7c57912871b743914931828e163a48cc5f90bee00da453c5670b8d209637985c686870ccc1a147ff87521cda278c081010a13c42af87ff0b86250a3ffc95d09e21bcc39b86a10d4e1aa439d87ff00fa0204042807f010615b42b7849f126220942e584dd0aaa178c0f78cc11cb2394c2cc81671c5520962b786f30e6e1a9c354873b0b8a07cc47f80e1034e156c1ee85e3198239e2278c95d0ffe01f40408085129e246427888251a02250c2e488a703323cce47f873c914f0fac27888250102020c2e4819f07aa229a47fc6a90d4e038478888df8ab6178a278c94f12322574042807f1e6614e42aa88df11fe116c2784f358d520382799c5e303f2020403f81bc9e23083410380e0929f1c0c4a7895c9e0f07e42f1494f929e1cca74ec1490705259619182d292bb02140418e9d128625742e585c70dda1bcc39d87370d163c440f9831b0ffe01f4042807f01061abc07087330cbe39e407f89619982178a4aec9611e0e24644ae8f330e6e1a2c32e8f3512ca3d0e37f8732837f04ec0df4f358d7a14e42ee859f0e461c2c498495d810a020c4ae8f350d16195a79ac7371e671c1c38a893112ca3cc62d187229e3b096c1be4f118cae2572783cf070e0e1c5439289649e0f159c2e387030e761cdc18d85330d6e3bae32e87329d3b020404285c30aca24c274dc2b50cd93a3638587229cdb0d0436c4e5584460afa700c0850106365a6f0c339085d253e04280830cfa19d44a7895d1b2f17ac32c4d0f8a661ada680c5630b85331603387c323e2472c8f9800d2501330604380fb01c12b8e1e683fa94e7137c90784e293b7124c93880788f8301942cc87f50f82058a3d0c1b9012d1e7e2fd866a8eeb03a4275804723f11dc63b790d50962432a3b7c4a50956433a3b1c04b015d18d618786cf0a7714bc35b43f98246491a1f4c6870a210ec630c8478873f04740f581c3034d04ae33b83e8802f069c0d5812b0b8d0016002801721390e6e06f855c82cb0204033830303c2473200bc0051b2e005c90b80ed01e203941d8839b02ca0e7c4ed8e84873f05942ed839e87531ba4399439f9e2205f487b416582ca39541cf8ecd02fa3fca0b2c2fd043605941cf83a91c7a487484683f91d190ea60bc85db1d390e7e17e821b244a0b1c17282ab0eea423a0b2c39f0bb60594710817d1d39059617e8e0102ca3c740be910e873f176c3b8439b9d3643d4687839b1f5605c4797904d24490e6e7f882fd1c02059488641f78a6a114200bcd9705fa019c0419217002e07dc6628fc502f605d47f28ecd1e86046c90e8feb1fea076c1cd8ff1073e3fbc29287a0873f1264904917487373f940bd8ecd02ea3d0c90e8feb03b6046c7fa82fd00ce020c53941f7802e485c002839b03ee1e243cf439583ea059a0fbc0051b2e485c00b83a907360bf403380831fbe14ec06e81f702361d8c87091110f42340429485252226442c24c849d22ea0e7c1ca863524091d8e1d4839b0a7607dc08d8fdf212e1d8a3b2c03f00f114ee3b5853a8ec70bf410d83cd0ec514ee7ef810b05fa086c033853b079a480c1578515248a1d7c3b281751f5e14a42928fb11f420c3c36787f3010e157471e84e5007606d404c4765879a0bf410d806701063d3c91a90388c07180c3b243a98ede0ea40fa879f876205d414c8f8687531dbc1cd876b061a42dc1d481751f0e49243cf43a9861a0ea480b879f884a3b7a3b7c39b05fa) (q (ReplayFast.packedGroup 6 0x23de22e860891eb182c451c6db0e4922860f7920e913f073c0e680530161220e268851090ff17a4304484986ba050c1c148338d1a209e2f7865290471a1c05582ec903f0c7435f481b9b3e41c42529072902f419c83a865120f920362cd808701160ce4405c25305d1201612983848b3720142cd8e5b115920268e780788b37201443f92a5011a00ac00d80891042203445088090b6a227c0a78561026e05842cd8ea31d6e16ec2e588a2901302448b1480581224a9440588211012205c4229163100a0234015801b011216d40a788410ac204dc0b0859b1d463adc2dd85cb1091205e0488821254a20cc40f8817104e0a8c04581611ed9205e40f808d005e006c045812b0e2a208c39785b51036205c23d816108be3e0a419c0911066208495288f70b72061c8b18089010e393404a802b0036022c2da814f255a176c7f488831222240c47a89298546058479d4911811a021c017801b20d21432441c0c50036459c046802f01160224327812b1cd6001423d88f502c2220a47bc09110423bec76282a3128a1c5439785b51cd64a94043802b0036053c95b8929122223dc04a813702c2382a4a2c08d0112172c4a24efb87d63bbe38a873a9d8b0d541e84e73826e4aea404c82110162024048885910563b1495c8859104220ac1aa81871ce64aa44b74e739ce60234045812b0cf219c42fd864c9d8b021c044890d012a4adc4a581871c993b0e3888eab8bde1b9a116c71b045939d63838d4f87d61ce2444c2cf1ce922162a086bc9107021c044888311ee232c2dd8d4f1e8a12bc79f4883910638fc2738e38910713a42758f9890670344016864504f5202e404889701222214410880b030e1bfc4418832910b4adc4444809812220244108e4f10163aac44288871d631c2c7984eab8e06200444481871107021c04580891fae3934151809511223d9c4414e6b811a022c0958087005e006c33c8e6a99631a2c39e485d88c21822417c67d0e6520264198809105d216e76b8ec5036a3862417ceab108120264198091254a20044248089104220140c38eb11e79024695283c70122202442e885b10660f0441783551962210475fc13906e132c6410880110920f044178089100a32c409a81871d463ac60b088449d571c3439185a3108939ce33f8fb89cd711ec288485b8672021c04582e9046a0f04392870d2432216a72dc87f1c9f1c343924e4b810e022c1a092ae9c8b0d3c4464d57869e0dc2658c02b00360f040a64941810e02240e848099012217643f83c110ba0d3c410880d111b04d41b848099012208610783f090130f0416392a5011a021c015801b011600b4044814d128210ac213880910420a8c4468cb11c9e392c9608e450e0609fc131926b1c8e04ac04a8902996300ac00d814d010e061c1e68e5b1c360b2c781488d85460b1c04680870036022c016885b112204d40958e4f04c622341e6823d1cd52086213842b0056006c0a682c7010e022c016882110b604d46588e151df20254167888324d63b92410c02b00360534043808b011220840c38e731cb638541678d569cb74b04400813510dd355e7588efb1dca0e2413f8eee9043392479d8fd51fb20e241678fcf04fe3f22404c80b06aa20241eb82c7011a006c045802d0546392c4138e450256098a404c08d0116207c0b0882105460f34413812b10112086046808b01123dc42e58f730b762082404c809058e021c00d808b005a098c411823d1cd6410a4a0c3c1254a02340458941101620246ab82a3104e04ac4118e43847a48626abc02b003605340458d571c863aaa6abc0c50036022c6ab8f471c87058440f4d5782de05ec8b38d56928300ac00d83c1029a4a9404380891cb625047278ebf1c5605bc72149418782061c95b886f030e00ac00d814d1cb60a8c163808d010e022c0168fbf025604d41318941047a3b3c0da8e109d7f0b2c16681b91f760a2c7db4e4f810e022470682cb059a3b0c1458ebe9c8f38ac72383891c9d39ce043808b1ce606dc77c4e4b810e022416682c91c9539ae73582cb20953ee604680870aaa143a769c2a31cb7022c7dc8e5b036a06dc7694e5b9f72021c0458e150366396a7dfcfbf104d4af625e86529003023404488009d634af495f84271d614b069608137026a21a2960c8090272206a95fcea31c1606d475252bd9d560f3475151a78e26469a95dc561256b16942bc4091915a024495a882b030e4ae64a592b7811a02242e5459b8e2605842d2859aa56b225c1aa808701120f0443e8fcb83a23b3609783709d8317ac15184bd0cb10fce09c857887e3021c04481ce8123021c044809110560f0443e8ec107e621641f8808d010e022c0448e45047a256c095896f054639241678fd49c8b021c04580891c8a3f241658fca9d830f0443e8235243120062b385cc87e7021c045808905d20fc621581ce812302441f881b1010e00ac00d808b01120f040a6887d026a383475f82cd1d810fc60d880870056006c045808905160f040a6887d026a383476182cb1d81024644b835507a60fc41f98090897715948a4409190b2021c04592b510b206c44008419011a021c03e802b0036022c044828b04a60bb40a6887d0cf61a1c09a896f121a38347668ec3012212ec8e052b586720ba2959c6270df94ac629c86bca55f1a0417652a985460f5a7dcc0870116) (ReplayFast.packedGroup 6 0x1ac6a18c891a92128c6dd8d408c7f01ac0378d3b00e2350c01480190aaa1b2c23c8d4d0c7e18844974d4b80e201ac14c8d4b1d4244966e98dd9192a128c6dd8dd09d4301c40368ea121de43ee0bc8f849d43352c25284ab212236ec8744d4b80e24c446a584ab095243ea6a5d0ef096643b2686cd0b0962340a650cd4b1942343425484ab1d42449414c90faa24b129425590911b760a648744ea1994234346a58ea0a1bb086c8e35065847a0dd2750c4a5095642448328ea0a12337fc683506589561294399891f22493a8625584a5095201bc0368061005200648488d13224243ec7d990dd0e660a4c077861520ca11e401f84e50d0e142475082cf26264c22899c2fd23f934366a58d0d1941247e06c80c70a064bac2ae48b7916e0c8c48f4dab92e20c8c4614d0d81b2031c03891331a1a12c4259911b1b5644ba98ad1f92627057c421531180e201ac6e98dd9094e375a650cd4b19414c3e2518dc2a61b006481b930b8d021cca984c2f7042e0b3c8fc809b09121d6c983d21325014c16038806b193e32642518c96a60301bc03582f705ea366a814c0d700d6009c16382bd1b1a347c1648d229b1b0b2c1678d8c917324d445c832310853cb635587389bff00a400c87030e0211ea650c06b00e237dc70484a31bda129c7028ca11b7703640638dab99c61ccc281855c9a97352c0358f2d2052176c6ed8d8700d636ac14c8dca9b5701b40358d6703b203cc0358ca101b2031c75e806b194204646f6873309ca01ac0378dab05ee01c46fb80d700c2009c81286870cf2141c6ff82bf1a66147c6dd8047059647e208cc587023140a67968d4b00d640a47028ddb09421cb46f685870b6d046698081188f330bf403587989bdf14640358061260636cc04182fd0fd21d5c982930725e21e6636292e90da637bc6f387991b814c1e06c80c700d600a400c86830d0a185c05884dd1b2634a46f382cd09d2026a982c6750cee4bc2981c0d700d6009c98182bf0cea19dc33192f1010a379a981c6850d020b84978807f1a514c062c392d6a5fb009400c870525f94bfe955802500320fd40a952fd8e06054a819cdfb09d634ba489c8c911e2117448950299e5a01ac0388df69f3b0a646e14f2d9f3a3cb2812c0d9018e1b4427c855c9f3b1294257807100da3e742ed8fa702ea40ca7cec071225d3cb67968d4a9e73408425490249e5b00a400c8f2d0b0e11ec23b8f378e02030a796c07100da3cb4254911a9e5b448c2ed8f9d02ea40a2771c6df06e1352e0388d4b1e593af6671855c9a97352c25584a900da3ce479b8ebd0bb63b8a6a5c06b1a9534f6035806f1a760bdc1c5c2991a79004e310830523e647c424a801323be0e2c39152ada55a125297dc2cf23f1046601280192556054a08bc2f700c248f495287430c46187c08b81190dcd47ae04091ea9ddb0a4c77652f98e52215297bcf8302ea404a7e1d0ed1cc712948734487805200642434e539ca63f0c0db8e629ca706e40d98e52a5eb18543994f4d80e201b47a681711db94bce268866aa5e3193414c82930c3a37046c992ef842e4a92974c0d900524ba26b5c43d098134de2b1857691fb23cc24588fc9a37346c69c8d17036a34da68dcd1b1a3a06dc6b54d1b837206cc68d52ed847a183a975c029003219fc30a8478a5d319fc33a84dc8d9b0c1417b8ddd0d9a36fa973d2d91ba5276e00a800713b54b961a78ec2a5c70d0421a52e1895e3e5296fc06b1ba14b6e03892db25bb12a42578f1ea5b701c40358d4309423502966c06d00d64b3296cc4a9095e438a96bc0290032185423d52d5895243c2969c6850e654ae638c83b925714b4633c86b6a59b4b2c9668d3f00da01ac967c16f1ab54b3603692cb00d635ea965d2cb02ea05ec75752cb9dae05c47a452c982e23e22771c17102ea3b8a963cddb1f1a05c478b52c5833e0732961c40308654afe038806d00d63e146e9817520294ae6037806d06ae0eba957c70f21394ab617b8cc4a54b0bdc8e347418e824a0290dc35f07c5479e0f88166a39f085c830c30525011f2e2a387b9a0c21f52233c51709ce130423387b90f9541a629a849ea09717ec339504389fe3fa622084da9fb3044c0db818e9faf1c7439c4fd58b76064a1fdc1e9060e0fea7e7c2f52435058e0ef811502c53f2603281e724593efe07d81c501593eee22786fc9f730bf413747ed838e055a3ccc621010a194410d91c725021fb43cc83250f6e1a627b9c47300b2186a631c2110aae178a62fc1cf03a604748db4c138a66199422784dc963f3c442f1855701c124de384870b0e1a1c1c58f8c5f126e314c39d873707d6103434586ab16d2318c36f86db07a6194c0c284b90b9524de384870b18be1c3458f8f7307d6104c20a840d16d224dc49a87070e6e1a2c35986ab182603827dbc5571e8f3c442f14c1398c61b7c94a8a591f6e304c3438f469f6f1b6c95e4f738e0e1cea7a3c55718c616e47a392a914b2028c539850e9e8f06140c3919713cd3d160c392a89e7f0eec2184f3b82ce0eca798c18507a5206640c81350272276240cc98f026e2aca403cf31100e04e440c4f31826e04d44334f0380da479a2e0c1870b813b1636291a28d4b1a9475bc71b0e6d3a8e2b484789cd71c641df872e8af7117c2bd86e10c19396e22f89458bd61822488c6dd0af1240e38e84070e75))) (q (ReplayFast.packedGroup 6 0x45c2c980711f86176c95f41198b261cb400980410022167c65080d901ae031c038806d004e0a4c14c81190bc61b44812855d09ca1a1c34186790a0e0afc326863f0c3a060c7bc9009212a43440f380ed05fa14848e3418380e201b407782f725021e448e5875903063d6c3ca8e3a83073f240ba85212059046600984af0022164c03885db20ba434c00984af00da004403885930bb63e8c020859f1942036401480ef05ee04640c1861d25021e448e587590c7e3f2429085290eee44c432e84dd09ca140474b8795859e026a31fc7291005046606b80d5018e01c400c80270da219d433f86810d8a4ba408c418381b2035c06a80c700e200a400c80270c9a1a0c33b86850aba137435b8119857e02c489391312162046474b40138022045c2c98ca100e201bc03690e31e3e340c7ca908103ce004c88b80f10a361cb478390210e6624ec3ca82990306432c17b863f04d24a041c4861d220e1934213868511711e56038806f0f2a420249dcca1022e004403890e31e3e004c88b8f072042340c399851b01e201b47ca81e700de42040b0829921960bdc31f82690f2b085c14990568c7f01c4037908105ee018490991cb23e64a4c03f90a71d220b84912418380e201bc84080d701aa031c00c80270da619d433f86810d8a4ba486582bf0162447488a90a71d22086c08cc6510f29004e00885930a72167c25a4011822e164c038806d094a12a465f8077095212946508525022e01bc03680111f32420c0f385990ffa0a4c14c81188023129408b859300da176c00881831d6500462c985db002601dc03a84a5022e328497e863f0e66164c25281170bb605d40378ffd194216640f38525204a408c042843d05320044803463f89ca01bc03680611ec63d2c0ee92ff0a0e38e414982991eb24c247bb40138b26045c25284a90c7e4bf406c80c700da004c75e8f98802701dc2c98d350e5a12a42528ca10a4a045c03781e70b3205d43fe893b05260a6400990830233416486682170231004e2cf80d9018e01bc030855d0d96176c7fe8013205534d625484a5022e164c038806d197f3f0c7c181750bb6404a31fc06d1e463acc2ed818382ea3b6a08cc011090a4a9208bc593197e1cb40148019022e11dc2c38479194204642cf80d9018e01b40c184a90c8e157475c859907171ca449d41838b260064014811700d611dc2c38119194201b469a8599071618fc0c185e2871723cc06c80c700d6157449a85411a8d045e65f85932076045a132c06d00d607740f38d50822f164c1c584530b3e12dc2c98cbf194204641c581170b32079c292806f053209946a2850509fe3bdc7848f2f010a10f40084d459c4634f62ed8d3b82ea383a132c4e5022e079c14c82650bb60a4c69d80e5007605d403780611da24c247674d3b82ea3b52132cd3b1e11045e272806d1d7214142ed8e0b1d4a077408b82991d59045e036806b1a6a039401d806f1d52018498482931d4d004617b80ef00c247cc03a91f1022e1254008826523bd34ee072803b00de3bdc03093091dd90e2e65081190a4a32fc036806b095234d42cc806b1a8a34f40368d3503ce13940308d3b0e9203dc1c547498e92152a69dc5451a75351603f80851a2e13fc6a24d3b80d634f40368d3503ce0184123c5d70ed9060e2cf81f90305046665f8593194201c469d81191e5201c40358d431e0a1cb40368eb503ce146c078806f1de6018401480191e4e42248f9876d0f1a484c3ed824708f213942a586b90c9a18741499281042e3ba2123c6070c323ba401f8217048e05d4134836b1dba0e1c1c483c9084e3c6a793c07100d6350c0368eb51e4e05d476e4f278b7201c40358d431e0a1cb40368eb503ce146c0788dff00c23c9c8f9876d24261f942e985b70b02171c93c807100da3ad40378ef3005200641d881611dd2085c1344f27818e01c400c807f010a020470f8f271d96071427f80ae9e0b01bc0388ef305ee0a64782508981b201c403f80851c3e410c79341198232164a750c2a3227532fe69d8cbe9d3f37fc3994d4b9a7e3c3c2548f12997f164c65f81191e2532fe65f806b0b2612a408c8d3e8baf1f942eb4cbf8b2601c408c8f0e8eeb1dd46e984b121c51dd625584a31ba1164e2c985dc8edf4a9424281168b2701b42c98775094a12ac848876f1b763e6a3b7cca10eea352c2c98ea1094a12ac65f81e70956129484880d9018e0184671855d09ca34ec3b780ef00ea05d4149902720b63a7c9848e92997f01bc69d90848eeb164c038806f0eea42242588d3b21011dd62c9807100da1dd465f8fa5096236ec7ca47759a96164c03887750ee233b46dd47759942079c2c980d901ae031c0388061004e0bdc0bc81751a1640c4399891f2232338c74f90250aba0fa474c91290cf2148415f877521670b2c8594ea19d42164a6a6c4ab21f5164e038806b224a352c65080d901ae031c038806d00d600640138593193e37246fa8d650b32338c2ae892f0d0e19e428388b910860afc6a68d30925f01ac64f87328b2732844978d4b0b264bf4671459381b2035c063807100da01ac00c80270aba164c64c8dc31abe165439986870cf2141c42188b9057e35346954593818e03642ae806b0b26128c69d93051b8201ac06b8019004e1ccc34386790a0e210c45c82bf1a5235369358d8c9a7737fc6dd492f80e2) (q (ReplayFast.packedGroup 6 0x5c41c5824705150e2e0358011025e4b3403b876f25bd0a2e035801102e23254037828b07161ccc2ca829e890f006497a84788717004409792cd0516083c0978385103a04d4435428b8b3e121c2da838a848f16646ed418da20a43e432890a080ef091c008806d00e201dc0b88f8480ef01dc008824702e201c4036817d1f4901de2d08dff0022091c1458299007a01c4097806d0bb61cb4149817100ee3e8c7bc8f5b0f663e443bf8e3b100e06340e281131e811dfe036807100de05c47b2803d00c201fc167875b026a4a247d3878d0a364a323adc2cf042e0bdc10f87fd08321d6c3c69213251209a41b5838707910636036807100de3d9417b8dff0bb63e8c06380610032201c0e2818d1e821dfc8ec808103c21eac3b4853f0a2e0cac7d082c709fe02c2403c0c7003202bc401c5090e650636036807101ae009c0d881c51e82078473f818d1ede0f2c15e82e10e651ece036807100de3d941498f5b042e0bdc3968dff01aa031c0148019084e1ecc1098387036209a43c887590ffa38ec39986150a1211e23fec2cf012d1ece06b80d5084e105c7fa83c88c7f167c39445a1848e004414585a102e218fa3ccc29307051b4619184228c7f01c403692e11f45168614c8071025e036406b80c7004e1e642ed87710b2218fc65b86d10aba1a0c3438679057e1ecc45c87fd109620f422f85a122311ff603888b70b4242cc74c47b3841e0f0440347998bb6343231fc0710bb63434399459581ae031c014801925d60d2c343868508f10a2e008828b025e3d34123428b802205ec123c07100d600440368dd31abe0a2c123816f1afd120e0dc84828a8b020c10d87428907039c04c424780d601c42418df50bb637cc6fb87fd1f3a01ac038806d1abe079c28d806f1b46018417b80f7048d120e035807100da05cc6af428b80d601c40368d5f0b2a01ac038828b1be600440368d5f022201bc6d18dd31932036401480190b3e05840b7815f1afe37dc28d872d0e66120c34386850d0219ec23c84dd1bca37c431f84e7053219344828dc30c3a151417b91dc8907146c037807100d6368c06b80c70f321ecc17b8303060a370c86384831bf11ece401806f00e201ac6d180d700c2009c3b491f323b21ecc90991911b6a0af415f83cb0cc6197c6f88df91faa0fec6b883dd1bbd200e06b807100d6009c04180851b6a37c433182be8f33035c063807100d6006407580f71a56370c058867f08560d2a145c06b00e21e646bf8803002201ac0388dd300d601c46fb806d1abe07640378da319320a646e180f31a8e1ccc69580430515200e03580711932338a3ccc06b00e201b46af85db0b2b37dc2ca8df48d9b1bdc2c745d780e201ac2c9cd7d1b0612846bf448f8942369a08bcd2f094234a2009cdc10942371a008c011022e164c65080d700e201b40358061004e004c3668d8b1006175c6f28d7f1abe350c2ed873303ce37cc247851b1a5601fc02380eb09da0a646e182f70e9247e435d82c7059637e46da865f057d175e401806d00d614942eb8d411aba35f40f385db0e6637a4247872d1a5201fc0758def260601146d98d930f32185c97845d780d6175c2ed8c89053235e2644c5d70bb61cb440181838e660bdc035806d1aa209942928061196e060c812928b0c3a360466287f48baf1284292880300d601846448d351b06079c2cc848f1a5e0a646e385d700fe0bdc074876c9b171b3400881170b2601c40358dd31ba235ec3b7c4a10bb6375a366c0130022045c650807100d607743b78c951ba6374429284a11bae362c3668d471a4d1b363b080d9018e01ac030802500fe039c023876d0d9a0c0c17e855d1b9e36c42728099036206d49428d6c9b1701ac0388dd300da356c2cc85250bad1dbe0098011022e3284401876f00e201ac6f28d8b1a56011c07381dd03f2178c671828b0e65362e0fc85e31a8f32dc399428b81b2035c063807100d60184013855d09ca1a1c33c84f9057e37c46da852105fa47e416582cd1b860a2c6ca4cb781b2031c283930d0ab91dbe65081f9022e004465b85e30026200c0ee80d901ae031c035802719c60a4c14c855d0d0e19e428382bf00921dbc2cc8d251a46347c164884292770bdc49d4d3580da01ac6ae8cbf8942358a65bc01110061cca644c06b25b6351a401c06b004a0064382870302a632223b7c5930e5a039c03f81170022004c65081dd00921494035880305260a646c98dc1042e01143b748039942045c008801305261284073807f03ba01242cc852503f2036406b80c700d6009c14c88031926371c6c7821719c61ccc2ae81830d0e19e430e82bf238e24ee17e8dae9007039c03f852503ba018417b82468307036406387310bc6338c2ae81198d061932024c0d9018e01b403580611916357468c84a1008e039c6b18ce30aba0a4c14c84e51aa64c246ac40138022045c2c98ca100e201bc036806b1b46367c6aa8da10a4a079c2508da70bb635dc035806f191e036406b80c700c2009c3998ce30aba0a4c14c84e50d0e19e42838d8b1b3a0afc690804901e64c0497d40118b2601c4037806d0022004c25781191eca421c2ed81751ffd0466008811900e24bfc65b87328233004c257801100e2060c08c821b042e200c149905c9007036406b80c700e2009c368855d05261a1c33c82bf2089060e00984af0022) (ReplayFast.packedGroup 6 0x17ac1eb8a7c997b19642f58ad4996f1ccc650c6e90e75322e22f885e8f9703c43e543b180ba0ec2644c1e123a92b8e0f0920292d303a48f2404981e60122233c43b08cd257e0748fce92af117443f495381ee444a3e0c1e70f8124ee17f8ae2926b03c48f442478cf6091a3cac0450f2924ce0f18fd4925f03ac6fe492d861a49fa3d0c0430f410aa617f82a8925703cc8e849278a3e46523fac0690fe9123e28b848e8907010c241491f83da059a48ec12323cd24561e08ff0921f03fc85247ef81ca1fba483c35907c1241633b8fae90a7199c8a847a386221e8a425d0b1215612946dc483f8d0219d433f883f1096033405980b1117e0084270484b8d0219d433f883f09be137445f8021016920fe41d88f5016113c62788675107e19dc4ab884b0cf6214c11e807f01060b54429490189be13742b388fd8882163a47dc4df09ba00d42268e59058523d600f8021057e037c26e48f38e6e1cf437983dd0b911d06310874091db1b842e148d3833e172a45fc19f1173172437d83e6909f0204041922a9077032c06682bf006a1372278c83f109601fc04184f112d2213c33e847f12a513c6425883f10760214041864309e221c62f78658907720ec45c84e50d12021404186590bde21c245cc6850d0238044ab484f92d21a0442748b7847a23d2459c23d0c15229637a83e0909b0ce4219483f909620ec042807f107e177429c84f2907f2134452883f116622dc33b8879126522de43c892c916720ec042807f08c213d241fc07f0106247433d8677107e11fc48a48a58b3e20ec042807f0b6a21944768e8d11a521d6097837490d7083c2f14861833e1682426c0850106195c419868b1d6e13c241dc08500fe020c42686770d0a19f43418901120e20ec32b88330cb21a2c27886e30e361ce416983eb064622cc94a8860909b21ac03f808311f61a1c33f8679109a255c4a982d3064622fc04080850106195c41986590d1613c4371871b0e720f5c20188a490d740e443a867b0d0e21aa43ac83b0cf221d244ec35f075521e609c92ba90eb3804427486b9c022402430c4031139212e425808500fe2184435886510f121c632084f090cb1504279484b90ca1a0c33c884a90d719d433e884b90ea3804438483d87d63f5a40ec35907c5201e07f80b28ffb14cc18a86690d6d1d064ed87408f67086c7dc478d88c249420afc15f253a3f1a3bfc3e705b2460a3b7cc4708c2307a3b1c217060609a22ebc0f90ec516862b385c88b2b1bf422184b78bfe00da247c43b09ce1302243c62d20d10e2e1149144864b46ec20b42658cf21804267866a8443088413d4247856a0baa0c1c0570159045e02891668187008424b4077869e1b9a030c62120c1004e06c80d70cfe4b42008c011002601dc03084ab00da12a47d984a51f36247c661873280c301b40358c8b1aca129c2518d631b763572024c1b90ff9004600980770022018402484a50186176c0368733123e05ec7a540c380da37fc65e404980c201b40358013048e01dc64587330bb601b40358d6704ca35440378d551916247c65b804880c3167c036806b0026091c03b802900320184061872d0532356408b861508f2142434382931a32354c16792f8822f004c03b8e9f00c1030e03b801300c2091c008803d09521cb4036806f1ed237fc014801905263d7c10b82991efa03bc17b873325d6185423c864d09ca142430e8e3f250248c43ca406180da34d425284a91f31004e008817100c2030c008824700ee04bc0b780128223128470240138e5a036403580290b6e1c0c2c785670222175c0c184a10a3237b40f38599022e1ccc0098679087a138c6f34117924e128406c80c700d600a400c88f309b6379c27485bb022e35bc0e280ae8307036406a806b005200947028de903ce14942cc8439124e004c47984db1bf616ec2758d75022e07140d44013871601ac399867f05321a0c343893500261934421861d064a4ab2088c72d00de01ac2ed8d87053235dc0c18d7880c300440b880c300c2114c2cf84b680c3018403b84a90186091c24385191bfe01bc035872d05261ccc975850909fa185414c864d1a4234cc68f8d251a5a18740f3821701ee0bdc04291c680c301dc0088111048e010c2ca80290032018423c86470c8223f42a089350916257a030c0eb011e1464254853901ae009c272850f0d0e19e415f807f00de01ac0308293053216846ce8dcb1b8a36bc49d81e7087a123a2d0c06b00c24c046c693148b2b37fc93c8487805237fc24345458a72178a247c545247910ae1c3910e871701bc035848f1b410a2e2b886fc818700440b880c282bf06e40d98e56818700440b9806b193e01dc008812f02be37ac2c88e090b32243c22d845f11e6030c495415f802204bc123806b02de361464f806f1b5203540368029004a0064013815f0856109c1078dc91bc61ccc1c492d70c2a407c2c5847903521bcc37d914d0a1246041d9926b205220c20afc07700d60044097824702de36141458e030a3201bc6d480d5018e01840148019042606c4497829925ae4bac30a8dc90b1611e417b80f7229a139428488b91a62057c03f804323ed0a2e0358c9f1b75091e008806b048e0a2c0b881731bb10a2e123807700da01ac6ad84ab1f15091e008812f259a01ac03b806d048e356c25485db2591091e008807700d6))))) (q (q (q (ReplayFast.packedGroup 6 0x3da44bd4f6f93e63edc4fc499f8ae63d347b7897a8ae727cc4cf85ef0e220d3c03b87230ae60dc250eca151312264c7a6898e942b22fc6c688fa827b3c7c1998fb9027a13d409d84b91f7628546ab8cbd14393eee3258c7c89eb04ec74f894e827b0ccc7dc8f1f097204f409d84f51e9a472434587370e2a355c58444f582762c1c50d809509ea116c6ab8afa9437355c50d413d8276355c09e9065129e168c58c4fb989723bb435283cb0972024c3528aa71e9a2b465688ad51f6f17bc7d7c7150e6e3e9e3458652954f2ab45538f9d8e2a3df676a873681272aa404991b515a12aa68da8aa8941746d45054f7980aa02d27bbc23d1d8d3dbe4e68f6993323d8e11e82ac8f1b11846cb84f5059a1e3250ac64b18410c062268fba827b286c7a68a148127365c23091c9060213d43c680950126086409e91e09ebf1c7c44e4f5b8de61722776ca0d15a62aac65ec461012a13d24b0c055015d0cce7768d77197a0ccc4528411011a363426e802901c20d0c2ad896105d929d68a191af14e93d6629585dc8667032c06f833309ba0bb401080ae9e9b17ac42e4cbd8c8e32f2692c52b1a493d2e2b781a50b913d0625c8d96960f355c5834f278dea46026f7c52b09b935d611a860e997b0a846bb84b91e3e3d0c3528cbd1aea365c6f78c49236a310a6f7cd971bde28046b88b3a9bdf365c3528e9f1b2e253c8da8dee9aeb1a9465e8f271aea30f2793cf2710e230ea793c87113e635c45964cbd997a3c267848d97236a2b5a78fc40d1e371c7439d4f0995a621c45684f059a1a15f26bacc7d18b235d44fa4ef78ac23bce23085769aef067c6bb4eed899a22fc65b4d538882354a452c8a50e7532de6c58cb69dd30d3c2b286e69dab1a2c8e44cb7899a32dc1f38ecf8dde1cca65bccb7035200cc6c684e2996f1324266808d1b1632dc20784031d9e031c2aa8ed18426178a767c34322ee038275cc6cb0e6d3ace27b852b0b1215a42b384e29d5b16a45ff4ea98c7a1932753c4e30a56144a736c08d006e053447e493188de24c272bc39f0bc134be0089143110123b600888ea915f004445748e18022238216dc2df05b60a7a266c4cd11da02ac6978e571cda46dc0e8923502a60bc400f8309058939b60188033058a037c2714e5781b603747544d41830a48aa65eccbd15b9330e01891b696e714e436149fd805227f25b8c1f9083d2db62aa85dc96d30cf41784a7d806600840a949fd81b2138a4f7c44f09c526b6374873691db13346978a7d1cda26b44f78d1f045245fc15084b91d5a2dc44768eb913fa195c32c868d0db61c944ff49fd940646d44fe48ed96d223b432b8659030e1a342f386db198641b25b4cb6d16f62d7c2b1813b1f8a2da25b8cd9716e623b432b86590d1a179c6618b71030e27ca5b9cc3f13ee3acc5b94b678ac2314a4f7cd1f045245fc15084b91d5a27bc5b38e571a823a9c4f84e579d4e30e26a0c351027619642f386e11cad2d9e7538b6e93df365c63686570cb21a342f38cc318d126b62668d2f14fa39b44d689ee96bb159461549ad96ba0a844d683eb1a812d7675682a116da2d745bc856302762d9c2bc4eb98e3617cc31e4b678b462d9a4f7c4cd1a5e27bc53e4eb58b3e15e25b6c187245527be5b689ef186a04ec8bd4e6d9a3e1cf418982c5006a138c06e85511cda0c9268fc533062a3aa2476c8ed0cb129f62668d2f1c7e29f2661c71b0c7929f615084b91a3e3ad46cb8cc314fa2b1c0c3898e9d6b29fc5658eb3132520f6345883c9d67061c6804ead8e2a3bbc39b83130a663aa6162803509c53a9e45186589d3f168c2d68be09be30d346f84e7f83e2048c0d44e5786e615f411a84530c3538fe38087329bf3100c6a04d2f9a5e13343998d410dd2104439b853309c637e422085570146144a704cee30e4937fe6ab8b3a9bfb17a403b4df989c600a49074df1830a0f8a6f7c13b13f5378e2b1857c9aa30ce46a84ddf8bd2373e1a781689b97167c1de4d8fa4de34fa697cd8f1a5d36ee8b586fc9b3b1c548b74d8f8a66154419e86d89b1b0ea48b74d2f867a13346978d8f05be363427184410052144c2ac88a11b75363616f84e300520ac40468d9d1b1936ee1f18db58dde338a6cec559052a04326c7c4cd09c600a4178808d0562028c6c6c0e11b17104465b4d758ac235d26c3c5511a4b14cc36c44cd899a34926c1c3131f6e483a6bcc5611f892dc66cb865716e61a345b844cd811a13340558d831b0e07442e4856f1b160bc411180591af1362e18482c5003e054a6c3cd83099213340ce81990156361c6c582f09b0f02346c34d8b9b160cec9304d8b804e035c1624d87844609546bc4d8381561324266808d033e0acc7f981cf0b92048437d83e31b0600640a94d83806e24b402c82f09a4b34946bb4d81891618926bfc45f231535f619c82f09af30b1406b8036935b40fc4d64d77a2aa17226bac13b1f8935c609d8d569adf1b8c1b84d259a5e13240468d351a4a1324046873d1a820c542aa82c50bc6009c6b3c1eb01c1358e11a83749aa7095c30d485f8022217a6a8c25705e1351e00888129a870044466422984520c441624d418e7a1cec38d87fc9a6b032c06482c50062069a699c13b0afd34be1ee8cb69a4b0c4c94281f3004a0382690c3150e79347e5598d97156d34662bc8d0d8dca0dc2661c6590dc6) (ReplayFast.packedGroup 6 0x100c39d482f8e0220ba7b7c46d1ebf110426e4f3b851e186a744d0f921d613ac7444f09841610ca776c59f0b213b362af86e51d993ba634686bc9dc706148a4494f929e0dba768c12f1ac53b36766858e91fb113447e4eb38e320d7c736c3e107c60e2c0cb819b1e75381604781d09bf306146cec35f081a0f8a6c6c2a11b170d7c20683e09b0715d43944d6f8d161afa65ec3eb24351b0619186c098d70c8c35f4a5f847a425a2cac71b0b29286e167837493fb110427049f39bf227ca47aca5f18d63d8c59341a3838606a2049c0930e06068c47a483fa24644bc2528e048347024c38185670b92068c41f80930e06159c2e481a31e96218477f8a1a8fff192c04987030ffe23d64fe88f50bc6264426f84e1006a00cc010844d088239b42c781c30e661a044e786f522dd32de38f8bc78bfe1bf2553c38b07c1273e1f383e306260afa4c8c67f07e91ffe04985670b92068c3ff8703107f1ccc201883e904f3b8c39147ff8c8e024c3ff8bc7097221842b385c90346273a3ffc09310c2159c7a585c90346264425c8a1b0cfe1a943ff8c7b0d16209a4e7c67f0bd615542f18213020e3e9c36c4991939e024c5538bc7196e024c43089910b3e3acc2ee4cb78ace17240c285550bc607e409a81ba978f024c43085670b92068c7a58a1a93231c8c89f87090d4a2642553c09310c2159c2e481a31e962a9c50d4b0789162b460b08f84954f19fc25c8aa723921a2c3ff4aa7a28e2afa50dca1b09ba00d401480211cd9286e066852b1da1282e11a8ec693eb1a041fa49cf8d020fd40494573825e06ea266c56700ba01642c740938c96133404986a51e3e15ca049c64b012526062b28a468127191c4c084cd01261a944e784b914361a2c4fa49cf9e3e137c8b787070e4a30e46208b15185e17ac77449998aca30ba4c0c4cd15761a948da8ab4899b192c04989810cfe133447a89989303273c04984df22de1bd4383898109c200d406f82bf09720f9c0c287251a0231d24e7c64b0c8e024c47a89cf0cfe13344ccc5e3141626624e7c09311ea137c27080df006a2a9c15f89ce9553158c53ac56118a9273e8b787070dea12e453a85dd07ce167c0c289ce94eb45bc37a8f1f0d4a12e42ee83e70b3e06146808a75159d2a9e04989819302137a50dc67f0ffd282e33f8d8c899b19fc04989fd011a13346c58d8d0685273e3918d01139d2606340898093f7118469b49d188c2117c5e348f58a5623d24e7ca611eee31ba4ccc9fd011a138c539802101f61ccc7df80ad0dde0f9c1f182071b05263e02e847a93030cf4692497b830a0a841f3482384f23d7a266ccb7099a208a4a7c34d07c123ee09c894e91eb155426f48b988c215f23c6c031057d19f69518c6e89eb35bc329415581f602b209ec34d07cd024e25c813d0e621a0433e867f01261a9478f815509ea15ce6218b1112f6312227ac6a509ea27447b78c4089eb2ad4537897b1575024e09e867f0cfa1a0439884b90d4a055447980930ae613d450091b513f513d627a8c2118fa32f453445739dda264a049c13d0d0219fc479873102aa024c45c88f50cfe19f425c857313f21e344e945739e3e1a9433f92e9011a12e42b9878d130123ce45f88fb0a6623ca4c0c9cf12f626622b9cf1f0d4a19f44c1857291eb1a9434084b911ea261453388bf054221c247ad2e9011a23d435286810972365c8da82a1117e260247ac67d0d02260c4bf48b98e6219fc0aa86a50cfa1a0425c88f51171260e7db88bf11fe23ca47ac8f5155a1e3456a48f591ea1e3455448f5931e22fc1508f089173282c507483f8cfe4ba4340808d0e7a229429986a9107603820aac7151dde367439b84dd182611342e483db0df9024e0d8813d1e3e19fc33e883f09e21a0425c8093027622e40aa9065160d22e609d8f1f1436365c15088b9114a061420181bb03fe260a049c6a50cfe19f447a80930f1a2aa455349f388062292049c3cb01262b4247ac6a50cfa1a0447a8fd5141d23d634086a514150cce2d7857a82ab025409d8f4b097206fc0c284f30382172445c81d701ea1134150838b11ea137443882d305aa055428a92ef1c2504f632389f3027a3c7c1998f7b0ffe1a2c35284b913e93ede0d184111aef1724508c6f30e7527d68e48827187527ce09e87ff0d161a9425c8ab7104e2ad209ec6470279260e09d8d57142104f66bb8f1f066604f44f98993130627d47b189a093e71ffc3458d7709721a948e489f29bff07e477a49f3904e27ca09ec13d1f9e12e47db8f1f0c9604ec27a8dfe9f6f1ffc3458f1f1e86472409d8fb71aae2cca7e7c6a51f9e2b5c32591b515b93f3e35284b91f9e1c847eac7150e6e1a2c8e48ad09f9f15542ee859f1e3e1a9453a8ad51f8f396c5504fc588460b5c0dc83749f870d1c2174fbb8aaa178a7dbc13b1f6d3ee609d8e089f6f253c2aa8fde943b07e4211499f8e2a1cda09ec3330c8e04f478f899f143a3dee5278b111ec630f250ecf1f0972274450e8f6fa3921a2c39b87151ed32c547b18a52956708f41b74a1d8d4a12e461d8fb71881274635289d123921a2c39b8a158e0e1c924e8cc3b12f62c324cfc647027a3c7c35284b9156e2acc55a8a6f12f63e7455d497b8e221c9209ec333142a1a9409e8a1d12f627444c189fb13ea118411e8f7a92f712e478f8a150d4a267c3528f6f1e9a)) (q (ReplayFast.packedGroup 6 0x103c69083e0905b15dc9288c488d831c543748eff0e3600b41f189cf07d6103c20880271b550b567bd8227105a20c416a8a5310f2296a16ac99911e64024016823d05aa06140cb85c309721cec39b840f0d161b04398884311da4c02421c5e3038a143a360c1971dfe4c1437e85e70c1a114c981896b11861b044b842d591e600b41f189cf07ce465c891840f0822009c150920f0e624c0416a808f0e6e14cc287483191e6402401686ff1d66448c98286fd0bce22cc433884710864a2441848478dfe00b480488f322464c1437e85e7032e22ec20788b310ce113c4b18605003e211a433c5631301211e0c285c3097211ec981482d844e23cc4168c3910f23152416c8f3201200b437f8eb322464c1437e85e711ea3ddc50c8a4924f62952113c847044e219c7bd882c90cf1ba438a871b1dfe2b745078ad9249a2b7a416c847044e20b455d8d3708be2a82416c8f3201200b437f9123030a065c98288bb081e219c5068a09105a25145458d0090cf1bfc016900911e6448c98288bb081e0fac0cb81852406219c5058ac31572159469b85c31517114c25c930290cf219c6458d36941700b44b19249151a49345454963832e4c0442ac7370bc61acc7884227844e083c20183c10861089e3828eff044e1c5438d8a0b12d621544b8924d12c5282e8468197030a1c6c38a87051dfe00b45058a5314d229ac533868d128a340422984b92606103c96b83e0941742340cb802d0e361c543828eff1e0e0f841508a0b190a32c48f04a0b94160c8c21181f90e7a178c18a853a9333158c4cc4f078e361c543828eff07d6103c6d5cdab26023c1a846c71b0e2a1c1477f802d23060f8c4e7838307d6103c2088027025e4c042f181f91b564a8c5294dab883e282c5dd42278e0a3bfc4799009005a448c982894711760fac11388c310aa36ac20e42278e0a00b480488f322464c1445d840f25921bf40cb9301089e408411393090705113e221844f2605282e5dc924d176d251e3828eff2326423401382bf07c20fac00890b3106e4924457484791e6211c55e8ab10ac215dc22f8a96908f13944799009005a1c149669123108e4c1420188bb90a61ce2423c8f30e0a3bfc505802701ae211c45d8947057e49e2966c7150e3631d49668a6118e6493634692d0941723cc3828eff249a423463a8c3918aa15842bc812f14160e0a846c197005a464c986908ca6234c0c81c84e2a61b4c04984c1c30bc54c160cb86f30ae200a4221844d26063f3e2078fcf07c14c0e980850d038a178a980c5570a9e0382926c70507c6448c1f58715249a2ec2479c02d033e0f8c4e78fb711a6103c01388f3232e475407051fd8df647f297fd1fd0b1d4386870841ca54b100c7ea8739032e4a92527cab716223d8c52745fd847a494225bc5fd096d32de65b8036a5fb067c1f152fb88d2163a97cc3bb1f852276206871d113943ae0a490eaa5eb092c12c8036a5e319fc28952a58d4e4a92974c70b0e1a2c6211fcd970bd619542918e5b064644dc4b289450d8608fc075892f08c24b8691b8546a57f0a8495f8654a5bf2ab47b18b08a5b71f1c3ab52d785424782968cec70d7e0b248f052cd98ee3bfc60b52c9828a09641c152bf8d161cfa844c18521114ab677b8c16a54b1aa48ce8f0901c14a76230845f17914a4e22d8f9a954f0a8416845d38ed21e2c2e9433382720cca44ec35f154e2272360c6c1239140260189008a51b15842d28ef2a5170f143975255811a4952944c34f24b949ee1a7871324f517c602c85f0a50b12e42864df187d637c293fc281075d49e61f0926b87d649228f3c23506f91b0625c832305ae023c89b92510ca2114c8f386c0a46317ac373521b8e5a0a7a901c67f1e8547f64988469200d47de11e91e986de1b8c3054d6f864649241f58d6f2345479e29c850ca23b0d941ec911ca3cb0c548d151e18bd619528eac4c90b954746299830109c5465601a8570a327103c8d18315120d45de4e88576a2ab2a5411e8a34a2a32bfc51e8f631539451622f8d369f5f04e46ab497b897a365c4bd8faea27f1bfc898c64b225f1a2439951298bd6449e1a791258aca4972891c9cf07ce00c401a8571045d44768d19115862a0afa75ac12f1d69444e0e681cf220f014c0a950fb8d1a299a87cc561174143ae3cc837ea1a3049c24c50c786461b0420e868b07d6468a859c01111c942c629584dea157416402b81d09f5f12f48a486e11f5d429e345899ea14b0e2c1cb83e0a14312f441950958d1a31aa759c40d1d6542462af85cc9fab100c7ea5089825e0732836c45b231541862a0913c91f716c447d413d8bde21c437382a10279250e4a18576a0bb393c57a5059839a074407d80b0a08b1c042f9919280470f8c1f2802306ca40a2011c0890046409281fd00707c140a68149020805b022401689cea0333e2c6ec8175203140ee888816d01b64682126c5f9049a186a81cc533133d40b62f7868d0ca929c6386870b14e140a606b82bea04b0f8c1f2808b200d408e044808b07c9408680380372013066c4e74fa79b3a066c6ce8fa7032e059a803c36506ce00da7ffc70d0e162baa7eac3e507c6022c37a8fd49e4f3c9c7bd4ffd880610c2753cea70a213fce18482be9fab100c8d083e51f9f0c5439c4fbf88a200da7d3c35f081a1c7455383b290a70f8442986fc9ef7) (q (ReplayFast.packedGroup 6 0x162442891fc827b008c2cf833706ca218c09e8367223a178410388b311ea103c452486390be00447b1888086cb167c11386fb06ca24c42c48f7708d2217c81088630b5221b2113c95f1e6504f638a86ff11e604f411391229e7f16bc2d28a349de716bc2d28be09a5f30ac2d48bd4866f008c2cf83370bc1251e61785a917b10cde011859f066e140638a928a866f07e4280802310860cdc62485af17fd210e52985a514b50cde2808023128e34bc1ac8b9f18960c8c35f88430d1a0cda4a3c70506b223cc38a8947224534be2d28c670da22ea219bc71b188d04f64799009005a1bcc9829122804704f438180230e660cdc011820f1de6008c7b48d2f1f4e3cfa7b4c023027a1c0c3998f69066d35767cc8d5d09523e527b4cf691f4f1bd47bd4f699ed216d44768f3e866f0cdc3444f698e061ccc10785e50a06162437d84031e653cfe410820f1ed13b160b08f869bf32bbc0b08ba49a43117497640238e52008a42ac011106d196615086588d8f1a2c8f0465989721962013ca67047a2b62011cf3f027a1c0c39988550046009c69086fb0dea0d942c588470e720afc3638fa707c934863818733004e3b14016900907c637e481d873b0de6162c2c481c3079217949419018804f1c0c39980270dea3482013d0290b16009c0e185e0804f104420789cf004e3f2c2ee50298e061ccc3798d218bba1b1c39b402390aa04f438187330d12348479986fb0b16162449884690a06008c7d3c1c30bc93cce01688f107c23c1c15b83150e721bcc2c4893108d240a2783cf0711e9348609e87030e661a2442a8f3f12be1bec2c485030bb9214643b88911ec621424afc411081e103401688f510be00444408f63106d23d698085dc90ab348437a873b1a421bd442a813d0b6a23b41ed895f128223d40e6495f9a4210441b288550dea211c15f813d0e063cfc2da8fa7079223b439983cb028e161c13181b10d4a0b5439b827b010e216443e86c9047a257a690c13d10aa16d4476802d11e23ccc478802d027a215479f85b511da103c7e58d21211a178a859c4e70f95423620788f51e221bcc38d8735012614dc2c78fcd887e126a690c5b511da23c42078fcb1a42178a4afd03d209239a4820904f0436011c4af4fcb8aa6156c47c4d21881e00b447a81c30bb63c4438d8735139e024c29b80350935215609e85b511da1c0c399868910aa1bd439d908d0df6396437a8703081e10441ed91971f9634840e74fcb8bb63f347e58736a11b1bec4a092fe9f9b161c0e4850c9f9714cc92a4855827a1c0c39986890b6a23b40168f690bb620c48af88550c993da647888312602178a79fc50102793b8e25e8c148a030d648754337841e0cdc37786f50a021cca5b3c56316cd0cde410820f08063b8c1f084330dd20cdc9528f07804e0afa779c3fd1e7d3b8e107840308663f344354eb387822572736c1611f1537e638e840d1cd936ae0b0848b0b3904f6394813c9b034bd41be423f847e0c8c8704cb18ac643e2449c4611125140620184330d921ce209ec13d0a0232c2690c7330a0e178a227ca53089e2aea658c35f06b20d3437d8e5913f63afc7b449fb959e2b745628a791332246e2f5925c8a03140489f48f5840e0b52459c01b02a62502280c8b306be0d64527891b0a0227ec47a45019e860d3437d819f0b9a14047e5491b86be0d6448d49fb8ac627ea5aec23d24b1246e560856113f522ce48d88b294a308f41b9491b86be0d641a686fb1cb2246c5288b5d0ac617ac69b845f146a4a245094b5d9cb62812528cf770ac617ac8a28a9524ba29b248dc91b1eee396c54b48b38dde3bfc1af8359069a2a2c2f588b314a2291c50b87130c8a28cc5268a6f8d1a3602459c5eb16ba22cc557912514dd322e7b18af496bb17ac4598ab095171bec72c4a1da46e152a2bdc1390af52836535823d15bd282e8c2905a93f715dc22f91509303319477b8c2092e305844b8497b8b6e1782218c3c3086125c61e28f8292d73ebc54a49638646287248dce5b146d22ee3228c3290872e7c52988f3201200b44218abb0e0a448c9828eff117649ac62542278dfe1c5445d840f044e1bf2478c411032e0f8a360c4610d81230e3968f82908f103c35487389087294c7d3844f9ec62c52113c1970dfe23cc016844f12c6181400f847b262104f611388f310861c5442389990e2a1c6c38388c3027a27ec69b889388be2f2a09ecc0f188e12f48a481850279211e38a86e9259a30e477b8c549087089c42188471126294c4fd8a449127210c11388471332230c2f5889306d623c44fd92df1217362c20692be91e326646178c0f251245246fc8b14918731247798c209127210c113884711e600b444989fb155a242c382873322461a240cb82d49127266455d8c0f0e0a3b8c891484791e61bfc8918197005a211c449856316b9224e7a1868922ee246c16a4847908e158c2b2897b1805211e7a1868911e61bfc8918197030a00b4423857711920b52423c2d5229223c2421c22711e644fc61c92ad18a91b0622f8bc085ab23fc39b422791e600b4272822705aa1ba438a92cd13321b041078fd5080610cc0cb83e106120afc013882da60221aa360c7150e3a1c1c3608a69144201de2f580768d8323cc38a84e50dd24b3438e802d047a1b040c281970b8612e4416845310624c0c7b188929063) (ReplayFast.packedGroup 6 0x1e5412285ed08ae1822090c11d024217229c3c3b721b54e160dc8e4ca70731842d28c46a70344e415f90d3120a098a3a0c5270e814dfe07280789f830c541624fbd8a5a12727bfd2ad0e753b2e2ee81090bc1394672881b703663982728ce5103723f0272ece1f1dba06d47654e4d9cba06cc7264869836e3ef2420c869108208f448b4d599ab205fc0ba8f7e9ab335640bb8dc8a6fb00c40a6437386a20dca9bdc02f08f14de601d8096a6ef04540c75375845e0af29b9c1f307ba005a9b8c9bd1d1a27229b7c5b90351492e11791388653492c194536d8e464dae386870b15ed4da606480dd0ab94d9e2958f5ea6cb1a0433f8a41012a2f2a9b1c1a726bb00749ae53618066007433c867708f14d7e04180811c91455e10c82c922ad4d760198478a6b700d4019836908854d660b78e18a383020c17a82c923814d5e0da804501314d5633d8f42a6a701340a9535182d61264064934f803a459a9a6c00f002a471a991c67726451a7e294869ea6971a4c14f53498d020baa9a3c4d10b993d667ac85c6a4c327ec4839261085d088618c82208a93145c2a4534580ba098a9a1c1370afd4d060a491a8908716b4421511d8e0a447299fc6791e854cf63248688a67745042c4533984b64cca99bc4d90b8d08ee11d9218a66b0ed48d45333876a436a981c5eb2606182a998c05d19dd4cbe0f581a6a4eb03dc93a532d838e06a2929c06324a54cae319915a8f5b1f6c3d65329a1a644e2993c51f087a1242992c2c1057a08c43354cdd83ce3372991c5f50cd94c86350866ca63f197c399438f86aa0e3a98ec0ef00f14c6e1f7841ca63317ec74d53178de6396298ac4b90cd54c4e00888d0a62319a426e530d87d60e3a984c235212d4c1637c86f1075d48169028078a607478411a82a105d53fae38186fd0b060e0a74dc67b1d350126021804892a70bec4a9493b83c224ea1f4c0ab07d1347e3348d1e963b1a0c7f5479581d21e52441c67911051e8607387a09437046c48f475b81ca1d6a211ca1b08450cc619f833101c1224658e88910bc54bfe02d9187029d4b7e38a873706363bba966c53925992ce62db8cfe963b2ce43658b1ca5af01348b34b39963a14e49658b38963b267c58e52cf8e361ad439c46358c6a1cf2966c73725971a2c35e4aef80b611da4d0c35d06fd22464d0873b11220fac5b88aee91232684448873a963b2c7459d4f3585620f9259ac21125592c768a38b1c88430c8c210488d86a22232593c6a71e69224644889a18e0e1c5458e87271675224610789a10806223c4488211255a082439b86b30a6614bc59a80170bba172c2cf8b2725922c442da8b1d16761c3c39152c98ac64afe09b8578a55b102c20480e0a54b102439c830f24514a2e78a8dd902e23e2a93dc66d0f4618f293cc087011a144293bc089011a173292cc3ad04fe0eca92ac0f90161480e107895c91ab16ac2d988d4a3fb18ec37e51cd841e074a7c6c4731f1946162b3856b236d45de0f981cea2a307ac8db513f83a6073c08e9234a24b016c0a9512383de072a88ec357239943e69658d7b259e34fa849c46d0a25410623585690b1d3616044808b07cd222684988892081330e66182bc99df02346c2419d833a33ba875c309057924be023892ea1c3088c16150d386b20dfa771c1f3236d3b86151922a9d7731547718c649b0b110401b4d499b0a3b846a481751d7543361a082f09b0b36146b2817b1ea136160b781711b091dde2908776a1330c4c162508da012283a226c44d09b540ee1d78395075536c684c8db1094a426a0cac195039a07b40964dc79b8e433425290d294eb266453a8c38a05306642e4502186a24a5280dc3af2033049c37e500995020a8c56e46a38ce21a8c15e4fd3827e00da7d3c35b06ba00da7c6c46b1f193e561b08f949f33015c7e94f9586c600da7c6c1491e7d3da66ed8f8d02ea406a79fc84907060d6c01b4f3382920e1211fc44f047d3c1e055850e9de7047c09086fc9d7f0d8c1d54ead823a073a571c21b15c53a7e2a086c29aa7027c0e74d2f9e22038404f8c5e99df15bc2e44a4f856a22fc527867b056a02ac12b82ee949f0ad42fa867b0ce219b42998d5309b527ee1ff8cee92bf19ec3994947813e0cfc176493194aa16a451b48f5926216bc47a4931972a16a45bf423f847e2e7a227c5b1089d23d62d28b8091e7396446988b38ada1372016c02d10db083c09ec40324ee10ca016c0230b3e00b409e48639d5a319242acef31a5d21464a385af0b4a2f92418cc4b0b4a319a11fc5a5175100b61af802d1b1610347eb88f1062a3c1a09ec0230b3e2db4011813d047e20c42d585b3146920c62d585b31061211601588b290632bdc7b18a94847f167c1ac823f02920e0c2c882350bfb114c307423f847e16b62fe85ad0b4628d22feca470b4e28ca11fc23f1d3e2f542d38c2a847f0d640d885fd0b5a168c5f1823f170117f62d985ab1799113e5bf85a717290d961b285ad0b462f6a1b2cc250b4e2f3a19bc4f90e65089e37d8588827b04f419b80230b3e215479f8365044e1bec2c491fd107216a44224365946616a4523413d866e008c09e859f06ca113c2fe86fb069a396475f89fa8bfb3f7c476802d11e220c49804365844e1bec2c488ed08a647f44b785fd10f904f619b80230b3e04f41b28ef3149d0d9647082270df6)))) (q (q (ReplayFast.packedGroup 6 0x1da43c580dd0baa16e42dd8e2124a63fa40208e1c92574f4c70980670efa388c3fb8e0b03da383c07a851903e2383404081d503ea386c18191f3242624ac1c39350891b1284246492ba7a6384c064925b12551fde3fb8e0f02ea23f23fbc77d1c4614649e98e13279607ac0f78d171c1a389c70d80f10b321fda495c7631c211df647e877d0f6f501c70d477d9a7a382c0f68e0f01da07c470680811c4e4f4c70983030a72019c0ea80dd0efa1edc70c872d2806387c29287e90f4a0a6470b86bd125534f669e87b6a80f07bc0fa8e0f280b05d47055401845e0b129ffc0ef11f94ff68ae8e1e872f0e5c70d48fda796345a3bec77d0f6f3894923817f03da383a3bed40100c61edc70781ed03d607bc7058e0d1c4e386c9e98e191c264ffc14c93fd0ef91ede70c87b7050e384a3dbc0dd280205d47058e190e5a03b40ea806303ea386c18381f11c1a02043b4878b245a1f8c71387b70d3e193c7138e0d03aa03742db85a10baa16ec71088fd09c5500e8ae84970b6e1126224858e8f6f1874310849d1c3d1df6183808103aa03743b687f70f6e166434e877d1c3d50062948e26a7ff0a6470b86bb0bb6388a9fec0ef1c2d4fd617d93f485070a0c70c53fba2ba38729fcc0f124a54fde0fa816ca08f041c82353f5850a385a137ce17053238620b1c26f0ee6058a80cc12520314fce71090531c3d4fc60ba8f02a7df166478151618a364582195c6bb065542e685c8e18a7db386413f8e10a7af193c16253cf80d6040c07053a383b60be43f4526585ee0bf470b92651c2947b628c85170a3a387c7108e290f8718b482947b9888647b21fcc12302cd059610b82f70a3201a407b80cd0a66389c710808502ca383c0ee87e90fa20fe425081171c390fe628c8547022e493a0b2c0850a3201a49f381650f8647c48e591f304d2079c0f183871c160fe470643a5a7ce01a470b80f7007e01e43a691d7074a384c17b821726ce09a471483870a66389c710928f03ce078c9e78e0a874b4f9c70b80f7007e01e43aa87db0e9a1eec28a93ed0c3a4f5c71485331c4e388404293270b32382c9d1891d074a383470d81e10f714fb628a80f724ae38842998e2927d71aec2a651598202490c68b93e7007e4fa2781c16d1c15124e2928e2682cb10f428f93270926059471486210512384a0b2d3eb1e06382c0f681649e07166471341658202059c48e816b1e0600747068387061e0c6c18a831922b2385c70d8e151c26388c07b821b02c94fae06e8e270b32382c0b3801d22d14fa60788078a7cf12a42508d170f1e38729f2c3150a6619a43fe84dd006a4c2c15f439d873a38621cbc3971c314f8e3c98e1e8eff019c3b691c70f9e0054263469787b2033418982d90efe0d2c32786af0d721a5c71450dd810643729f0d10f1c194f7e9b393daa7bb0054030536781ee0c142548740a37f13dc9b3469985ee019c8e3922d237e085410d87e3058e385434c910d2272193c1ec89cea7b7345c1488e188fb31f8c3ec48098006003440453d984fe38629ebce1705f603dc254874127ab384c9e9c2871c314f460ea816aa79f444470653cd80c2387a9e5c29d1c314ace31592b2a243027c0e94f55a2de0382701ce031bd612a48904e03894212947014ea586fa46a402c814e90b70d5494a45ed8bda216a719c17902fa05fc7524e2f9c5e0b341648e329c5f38bc1658f5492ef4f2c4be813912ed4f2e09a81371411397e72f93cb0bda3b5a9e5c41b0bda3c0297bd2f71ba14f269278f229e5f4f2479784eb1c454f2627684e71c411ee617c92528a9303c43dc8548a77f4efc689454989ce15229d3c057274d4af61f381f307c139267a886fc93ab04a40d348c1820a4b5a45ec8bd13aa16bc4de48bd8b5216944dd48b58bde4af241ac1491281203e407883491531a0c9e4489983fe06ea407c80f118222f445a889905460234043808b0112025473c8e49097a061c4544827826a209a9e4c46d24f135463428d508123109c048527185464782773c2cd05963b9a825c03b24e24dfa406d01710193976046808b2095394e7298e5ca78f0344067859b082d36b615188889ae7022c0448d729b37366c3288daca4db161c23d4091811602241dd83e50121405e0458089202d1fd63fa926d1265478e82991e30a1d3d4601a803306d11b3623686cd16392f1e38d8bc69e933d443968f48a78b13242e353c38116023409545f9856a091c17780fd015d093e2fc824f16390d4e12982ea82670d4c0998370a77b4ef455d53c18202496a725ce4b0b354efe2548d0aa77b118455653bb81e203bc67853b9914618229dbc4fb01fe14ac2ae53b5841e1782682c4b1096634129d9c21727630bdc94053af852632529d6c27b053d4eae27487caa75304ec4e453a78e021c0c73853a593be04e44ca53a382da00c413d53a18dfe1c149cfc13915b14e761e08fc2a73707ac793539988063bba9cbc5fb0d5619b29cac40d27270d7c6ce891d07654e461f6841ca6070c74981538f854644da9c6c70327170eac1d781f52036059a6f0c4071bc14e26201842e9047103441153858d16353a884c01f221102d602980b4a52f1aac4cf52558e021ccc2848685252d3936031806500d2357a434c06301de0bd43b4421f88360be410f404b809649522f6d38510d23932122c2cf002a00243c887590e8e) (q (ReplayFast.packedGroup 6 0x2ec652861d0c72387c493923f25010c2e03d83111c2e0c241858e151c260fdc3c885970c3a44ca2cbc3f70f2201ec1888e170616384c1848e1504364f3403d80df0066127a1fbc1231c1a01ec1888e17061a386c1848e15079a0c2c709821b079e037c05d810f006648043bc82af0326193c328839d8b72138c71043118622387c1ce8e1300f6037c0198277093d0c461ce8e132796345c03181231c1a01ec18b8e1b062238541e693ff0196043c3be8527191206c41fb84190836084c70743f7a7fe455c9f6439d80660e749ff83cf0246383404080bb00f6037c019877d092e387c31091dd070e05aa1e7c12301734884706407b824e04940198ca500f602e470f8629093d0d0e8ba8e2285b3388430e905281730b64714802b004a1df403d80e101c602e470d83431c26048c70680bb0c42149c1fb8e0f03ae0f3a1fbc0e32796490c9f387411a2d0f3e04091dd070e432216cc02b004a1df403d80e101c602e470d83431c26019c0918e0d0102049c09280bb021e00cc0188ca50e6a1bf471381e305b23884290928f0b761da4916876d0f4a47648e587cf12660f2c1e782c51c2a43748c8861d070e1adc20b86b9083246741968e16879f193c2fd91fc85b31994571407b8686384c3bf82d91c2a086c28a80b91c36019c0918e0d0102049c05d810f0efa01ec70f85310a6a389c2e78e211c52078c2dd8651245a1db43a283f71dbe472c3e791910d3e24549538aca80f701ec71183431c261dfc16c8e150436145403381231c1a020405d810f0fd638a42998e271c42078c060876923e6471c8ec91f10c3e188c4999327079e165a3f5c5150246383405d87eaa443078c713407b8efe0b6470a8515019a02e470d83431c26048c70680bb005614b403d8e1f1c521fae713862103c643723bfd3cb1a2e03bc13742d98172386c16c8e1907324f4216cc5150686384c03381231c1a020405d801d0ed248b48f9876d23b2472c8f887cf05b238a43f585310a56387c711862127ba03343f8877e8fd7048c7068081017614541a18e1300ce1da48ec876d0f9e0b6408780311c421d1416283cb1266389a3bfd1671a2d1d167108515010202ec033876d0f9e193c482869f0b76389a34fc5150066007426384c50876139423c8e1c85b3145408780310a6a14cc70f8e271c4216ec499843d05b102e61a18e1300ce048c7068081024a02ec087803107d6078405c86370d3e47643bf85150a6a14cc3b68e1f1c4e38843e785bb126610f41e68745098d1dfe34f91d9017218dc0918e0d03c20fac1a18e130102049c09280bb006232943f5861d0c72387c4938e15072e193c3348e271c4214942dd877e924f078405d810f0066086c1e690dd2266064c28f87910b72388490084e30c9e0aba3f5c0b90c6e048c7068081017607841a18e1300ce00cc09281270fd61db43e7869f23b20fac08780311c4e249c71085bb12660f3470a83970c9e47f6263843d0f99249e706892715c71724271492780ce193c3348ae31c291fae71385250f9b41a470f469f8066049409380b9024638340f0808101760d0c70980670c6e1da47138ca50a4a387c31c90688c6f0094015877d01c634f4070852f1c4502e60918e0d03c20fac1a18e13024a02ec012802b00621df4714863701c634f40708e230a5a14ac70f8e271c4218842dd80b90fd61f3434f89270e8b193c1cb8e14817334f47118e270a5638842dd80b90f16175231bce290e8a048c7068081017607841a18e1300ce47f491687e30066389c31b86210936387a31bc0bb0d3e193c31b51fd8a4e148c9f947458e361d1231bc1231c1a07841f583431c26049405d80310c6d1d1630e8e29024638340f083eb0686384c0938125017600c465286fd0bf618de1cb8e1521ba00cc1cec51d0a4e388c8ba8e1e872f0f8c1624343873a0a0a16cc4c707964f5a141c77d02d502ee17982d91c5200c405d82830c5e09ea141c0bb0506385c17c839685b34fd405d40c1895223f205ec63723f902ee1798033003a009401580310efa384c182830305ee0bf47148e1b1c2e385405d892d279e383c68b82d9200e030415f83430d6e02f465292b28183389c70982fd1c2a0c1471486691c42193c1818e1b05b20f7470683cb017600949108e230182043c2dd89330f021f3c26384c5087a4ff492742d99c260bdc70b877d00560bcc05d93cf1a2e0c0c70d8025125a383c07082fd1c2a0c147148031194a0b1489c833f082e0d8c8f680bd824e501205dce13060a38a42998e210a6a387c21e8e2705fa385417b8e170606386c05e80bb05e6043c01886af057e0b1416c83cb07ba3844706821712661dec3a2803f11f948861828e290efa14bc93251ed8e6a199c37e516183ce078c7058e0d024624ae3be81668fef07748b04163860a166431081628f6f0c3c910477d91fa1edc3be8e230fee387c06e84af27f51ede3be8e2323da1edc68b87f71c3e037406484970f7f00848b347b7a6a2383c3db80811c1a07c4a0247b78efa388c69e892b27a6384c0ea87b70f7d4d463be8e231a7a24ac9e98e1303aa4f2c0f581ef1a2e383470d808106061efa69ec0f111f924ae30e87f71c3e037424e47b786061eda3fbc77d1c461fdc70581ed1c1e03d428c81f11c1a02040ea93d31c26019c0fa8e1b06061fa43e88e271256345c254854709ca) (ReplayFast.packedGroup 6 0x4f64709416580f64f2c68b80150efa112c92181648173021471081631c16386c03d80b91c1e4f4c70983890ec6475c3a6915927c502e69e582971a2d000e00193d4800f01ec06691592656387a001c38702c6382c70d81e500f6038c06693cb1a2e05d47079243020e385c05c8e1d22ba387c2548007000600348b6931c8173010422584af24a61d3400691d704d101ee10d807b1c460c4405c8e1f04de4f4c70982f72796345c9ff84251c3a010425792531012021416c44258172387c21f80b91c3e125c03d8e23062202e470f826f27a6384c9ff85350a6238a471086bb010a126c30e84250d32386a225c041095e4fa2212c31104de4f4c70982f727fe00543be844b23b90c469e58d1702c6491c0b18e0b2796345c713851b1a890abe316926685070e1c00a877d02ba3c0a10dc0150efa059c15740b98172030603d8e228173120413793d31c260bdc9e58d1727fe1df49b380c10952146471480b91c2a022c18a80e100da382c14187fb000f018c8f992530ece484c003816104d102e69e98e132796345c13793671c52120406084251c360c6c10d82831c16430404480b884374f4c709821b010614649e58d17095209bc17b93ff00c600543be91f30ece484c1348161062110969e98e130436020c28c93cb1a2e09bc17b93ff00c600543be842523e6484c134844b87120c42212c0150efa079418843fb808212bc2a443a589ee15721cec4a927d105969f88e0e8183387c70980c11c220594714936711f9030617b80691a7a145400a877d27be38a42998e211c4e021421e80c122c248b43f491f323961d348f8849127de0e1c1ce93da82cb0bdc18e85331c42389c06080851a7a145406f877d02ca345c01f83a524a6077470743f78bea186a1a1c62d22b6121c35b864d089619dc30d431182ce382a03dce19053a345c03d8e0f052f058ca02407b8bb638949e58d17002a1df42cf807a834b10fc2434163802a24aa05dc67b05e101ee0b3924680c3042c3db40158686387c2498e2727aa005414b8e0e802b058c70b83431c3e06947148621017601ec705877d002a01841fb8387071242e470d40bb8686387c03d8e0b021e0c241868e151c360e241888cdc802b069471481631c2e005470683431c3e01ec705810f0796066c05d830d1c360e241fd87b119b902ee0b18e17020e0d0c70f81a51c52188403d8e0b0efa01841fb83891c363864212821280c30d0c70f81a51c52188403d8e0b03ce166405d8060834b058c70b807b1c16079c1a18e1f0b32005470680bb021e1df41878637034a477c14b83870712383c70d8429020e105c0cd8212834b005470680330062020c0428e15034a388214bc1631c2e01ec705817526b20a5c68b416382c623f2185c6691f81058e9ff807b1c16079c1a18e1f0b32005470680bb006600c403086211c52058c04180851c2a388418a81a58a6619a416281a509c5058e03d8e0b0176079c70c83431c3e166400a8e0d0252043c8ef8175248e0e1c1c48e0f0e5a386c213879907910186662934d0929005603080151c5201ec705802500561df4187863706160054714807b1c16077c04083431c3e019405d85150a6614bc3b68e211c4e388c3e2859680c30054714807b1c16077c04083431c3e019405d8e1727fe01843b687c502c614cc2978e211c4e388c2cbc43d0b32030424841639c2e4ffc03d8e0b03be02ec040806500c21db43f28e270686387c03d8e0b0b32005471481df006632942ec85b90b76388477584e280c30d0c2498e1e802b4f4c709807b1c16077c1a18e1f01761884293801500c2385c9ff85cf0712188c70d4061802a0d0c70f93d31c2601ec7058309061a385470d821b0712058c71340158686387c9e98e130c4201ec705810f004a00ac3be8597002a038c69e93ff07ee03847118e17071214ac70d8e191c4e38842128ccb0fe900561a18e1f0a4e4f4c709862100f6382c0ef808100ca02ec916876d23961f142e78061002a058424a45cf8686387c293807b1c16077c05d808127a6384c31091dc8b2f0d0c70f852727a6384c310807b1c16077c04080bb070e47741fbc3431c3e01ec705810f004a00ac3be80e31a7a0384711852b1c4e1f0471043438b2e0d0c3198e12868701ec7058283006600ac03d8e0b07ee0e2470d80bb0b2e18742e78623070e1df470c83431c2e109420b87f31c4634f403290dd1c2a443c7068081238e48b410b87e31c221a5c24b43438066121c05d93ff0b9e165c30e90dd1c2a01ec70583f70712386c1c38e2906861a6431c808108324f821a1ce2900661aec1a14639a7fe1a64196800d260e1ea2311c30d0626385c70a93ff21b9173e0198515092d165e019849a87ef00cc24d83f71c4e01ec705851503ce14b47118d3d017614c4710808500ca48b48e5861d0c6609b470943f78066125a1cec39d00f10f3e98e839d800e09a2188c7730f650c2e07093cf020e34ec68b42af9c160a0e0f38e2683270e24134407b80660c2c71483110f9a01ec1858e290632384c0c983151c2a46441c38282832701ec1858e290632384c03381231c1a0c6c70d83151c2a0f3410d830f1c2e4ffc1e780df010202ec08780330f22484c900877923e60abc0c9851f0c9e0e72188c07b061638a418c8e13062a385410d830f1c2e4ffc18d8e1b01be048c7068127024a))) (q (ReplayFast.packedGroup 6 0x46a2807c6fb0ad215ac97a8e9ca017143c0c1850a85b3095c16c4ecd88a63b32802c413259d26761df899ca007061c76f4fdd82724a8a2c6c7290b3e16327dfc01b26f53e0609a89b29ed704d44d34f5383de1f32719c08705d134e60ff8e331a713c2e2cb87248d5b1ab43cf4e7180ba186473842498492095401b4f079d96084c2f04f03a74a04dc09a8aba825b04b425b4edf87da41fa686c1351a1a4afa76cc9d5233e069a745c1f30f993996785901102de3e02718c28504520ba2717d35d0b1d0bfe18182ff20cd38a660985c69c4f1bd437786fb2801389609293f69c4704a40d64e21a0464682708c5fb1c21385e0848e1690d3020c43440e781ce4d5a70fc51d24e900b6303802c8047181c0114d6b8a3e35aa55bc6eb156d123628c848c9c3b1a1c9554075821601d26f0c3bb1bc1386e1a093489c3300ec9bf4e0d8cea4c82701c68121991dfe0e4877e8f03070c3c04dff80fe4d7a0d7c1f1035d37a61b1901a8d4719d435148519c1a21426c3c67f1b0d112621f84489bcb1e4c802850e95bb05340a8805b20c52b6e165937895af015c22084ff08f10e9629583a4848b091470184ab094e128c6f44245848a2b5c25884ad1be52b5e88b84b31bc90916122911895a74b9c8764ac18b6a177255bc6f10df21dca555c147028212da54ec6872605163639286db0dbe18241b88453025e1632546c3ed071d29fe09b8f2494ef16d42c541278b6a059c08d81270b15264e1d68e7f07c521de2f98b1c90e71c0496947438ac24afa1e7ca8d10e621dc1e78add0b6a3bbc96f8a9d156e0fac560874320da2aac9808415082229dc53f838f8e2605841c74743951a0f3c56e8ac1133e1a2c2da8ab7153a264c3a1906d1555264e54683cf15ba2b042da8ab70ac24b7c2cf887310ee3d1c95f89928e8703345b4903915ae1c3c2458adb0e862b4a56dc6830a16495428743cf951a167c1e74a8d8b4e21cc43b8ecb0bc2177429c8dff151a240c53b8ac102c22b6c1f584031c2e29fc4cf83551db22b726ffc5dd0a72169c6ff8ada9c2f14bc0b14dff9bfe178256dcadb25961cf23a3c1371af1169e3a385a715811d1e32583cf15b9169e3258add0b4e2a723a1c5e90c490f3e7468ac0848b0f3c89642439d9615742ee4133a1463a2c16590c480cf085c03382cf008a01fc3c882450eb21d1c3a192870266090a70ad0bb1efd384e04a82d69c231aac3cf86730cf61e8a707c71d207538362d985ab0b622f32565c5871595382e02d926c931b26347178e30830305840c04de79ff63d840ba8d9e9a8b0a7c69ec31704f534ee1dc90da9a2f0f147c54cdd87863312665c1ff235933161be86f50e5d330e2f4885c84fb101c13e43f78cee0fda31dc25f0dee4d1a262c51709d2131205ec2790c7602f41158368981b4a745eb845d181932de0a385871f7d3296364873296d31c6c3598736801b148c0064ae39bd213a46f34acb80b629f423d498d811e38bc7a982cf1ed524ce04782cb111124ae01d8045008e364a493d207092d23f600f8031029d20260658fdc8ff7051409f84b68fe7016c22a47eb86f648d23f2c0fb01651f8e02b84548f9f1c6c39d47cd9cca1cea3e2c52b09b51486290923a8f83073c02981cc8f6f0a8c81647b3878a422a3d8c357223a32da3d4c11d03511e0608e81eb03511dfe07d8053015d060609a81808efb0ee48d44773a40e126a3b6c67105de14cc82147678cea19ec1a547638cf24bca3aec6e922951d1601a82bd05860c5413247419b7e430c25790bc8d3f19ec15a82ee8d33434c397812f0b3e15fa34bc68104aa2da231cc6a10e7118de237858e8c474ccc02c93348bb307fc20f45cf84a64e1a1dac68705e109f61ab9333076a09f421745978a621c2c5ed45498d7a472427389448a6316cc39444cd806600840a64495892a275c09a8ab0892b04dc09c898c8927280c09a8ade89033e2478981711bad10ae945842b1d5e05f46ad442b82f205cc69f4425868210ba1e7ce03095e37d21c4c5fb0bea19321b6c6810d0e1572188c6e30bce11b458e836d0b1d0b66342861a852f1a2c99142838b463bda13fc6f50de605241c182350bfa163a137c67b056a19c2134c14b099a3fd212fc4d121ad086e12f814b070507960ff83232016403c3289002834703fc056419383d6330c869811d0345063e3438f0682cb146c0f487e882c70c6c93e40c1823a4cb205ccf3d036a38d2004c51b01d613a42dd818f0f0247643e7875d0982002404c407b83e6448a03ac30f0d9e0d2a00ac0f521b1003621d9216800f19e43cf4003a7aa386400182f70532385a001c31127aa058c705800d1c22085c00a874d23ae09a470c800300f6038c9e58d1700c605d41418e0f0fd2109c0034015801a38449e58d17007e058c705807b019a05d4707924308960e749fe8e1c801b0a4c70c4007810602040068e151c1a10ac134400382c6382c03d93cb1a2e000c70b81071a75000e03d80e32796345c03181631c16386c0f280b923e6484c3f4874d000603340b28e1d000e384c1c491dd079e030430e8075073a456c70f40078006058c7058e1b03ca4f2c68b806300f6038c05c87e90e9a059470e80150efa4fc47078e1904fe001c70840b98006386c0b18e0b00f6031c00a8083010a003470a8e210172384411193311c3a05943a691d70326) (q (ReplayFast.packedGroup 6 0x3dcc6c0846110be420c8d59150a10736042308dcb07e6217c94b8185210621fc5c3508388c221fc69b859f1dbe39ac57e4d8187e6217c0c28be717ea420c5c291510b3e34dc6808d81133d372e42f92971b962d12757cbef05062f6a451c34d06a20df454945bd914621721f9ceaf252e16f4757855f07e6465291bcaf31f5e2a428cacbbd178a2d121f9ceaf0b7a48dc37683f326aa4c7c8d191391fa700c48ca4dcb969a372c5a34eafa3423aba7dac5a316913abe7e98fb51d5d48de37990bb08993ed62de855f1f6a118443f857724672fec2d18bde978b2f0c5e285e9212e08d46628a9106a21b9c3878bbe998b0f141c28eb5198946ae2cf8d36a1072fd46b7935514713dce43f8be88b7b16f442f86ff0e6619744cf4dcb99862d3a42fd1a10c9916f642f902f21064d541f98bc117922ef45188bc50ac616f45be91510b3e2f0c5de8579025e425c11a823d078e0e1454845bd978631ac84b868b046a08f433991ab15210fce81793551ee640bc32783f31b962d1c5eb8a3324662dfc5e98715212e08d411e83c715260df4481834d06b61cec57a83eb1a7a1c441e980050b7a4272919d02f17a60c8c863887f09da0b5c6358235047a1a2c549867323570f1437c837c9b9711846e551518e2a46926e5cdcb10fe28ec9768a9a9b9734dc2cf850087e72d345e88a3917ea35bc5c291511532158c7d783f31b962bea8a8c71512060f0c57d91630e760d542cf83eb22a1467e357899ea03700447bf8345203545462b18579025e0f4c1c2818704b241644e0511d90fe2d3a841c85f0c9a40be2fd86ab0ce53f4e5e591b51789217e42f8fd30dfe4c7c8d150198e46168c5df4fd390be1934796c71b1e593ed65e88bf717e23ec688e8bdc9ee72f9c5e78be90d8221fa757cbd9236a2f4a6c0c4e72595217e189885f0e6219ec8af937490bf3d0c39986eb10be19aa6a3d1af1535350e2398f730b1d34e6268825f26e6172a571cbd911262fda4f9c01122b24cdc01b49558dee1bc42e386650e6d254632f873c91db0d9c1ac814c91d71c542da88dc8c07004430148dd80224adc70b873691b34ea45ec48d18d564c62466c0111b01232633b864c917f1ac439c429785420a5a445cf7b0dd21bcc20187cf0e7a22942e3873313e619fc9f2485f8d561932409cb490b462d1a38bd1110b41183e81487cc8553004445f8e590566456210cd15103a501b60f581c3042501ae1ee81aa805301141668219012e48cc1544025802205147e94019a032059a009cae31a510046008806b119200641e18013070a33742da859f025e23448d588cc8033232403583c712a223242da885e802701ac46483c726260094464881311d64aac39786f30b1218642298717257208d4014801908f24bac99f801311b2222c307816100da255246cc8dd11b123ae40985b511910096409806b1192009400c85b50e5e23ac379820f029a162a409c8ed002223342b088eb119a01ac10792bf102529be252908292a3458c46448ed80d623241e388ec929b17bc53748ed9192167c8b148eba37a01aa46ed09711b9209e2d5882691cb159484e48e18cf24aaa457c06f0705031e0a480c6911f05248cf8e9c80e31294817406d80e201b44a6895109161a347d4485f9a860044468807100da009400c81531d5e217a440c359218120de2d2918888cf05242c740d984a63fd206ac2931fe9031e74e806f8df6163a035c0c700222374035806f002223ac2cf91ae80df1cb403740c78022035406340d784a63a7206ac63f00d7004403588dd111e031e32288ea80d7351c8da861d00de004406c80d7018e01b4014801911da236432583c5077e0a6414985e911ca217c4409097047a090441b923711a2058403593552442238435b84dd08f215743468fb11f3e3ed4893846680d7217c45780d5018e01b40358025003234e291bcfaf10bd351e8da864911d934e61098d47029a04d469c8d48a45b1a341e7522181560ed278bc6851e853abe09c8eaf1e1e166478b52178dea1f328fec14923bf163c37d837e922716c4394406f80de2326476888f8022451c468406f8c8a192432591630dfe035c063806f00d6004446e88d90bd24c2414f834b0c12452c2da88c912262332445c88b128a223a8eccdc1261e37228ebc6812555354e09785908417082c6a951cb8cf63b3c7f251c78ace1e6a8d6c6fd07be4dd28d0c6ab1d6d467e37d858a9d530a04754519197e64a5451c516d8626389a862c3eb0e75430e8648eee9cf31a3486286bc8fdf13a43f74d678112359a734ce691d0e03dc73e4e6981d203ac86142c9859239a23ecc43f019a125a34ed12d0fb2147417d86bb0d3924ee28b84e90a8e48dc04d47af810601fc0428e7883c345042c7419183c224ec1e687af0ef206428b0c565172d45662b7856d006d455e59e8bbb07da2dea899c3ed136104b637b812ca25b14749f55123820e10a41a54e178e76178470b85dca23b168c8d7511784de14cc74d42d98bea0b6286ec55b0db1436e06480cb064a1cf286cc2b525354336299931089df020427749d583e60f6c4ea4c19978a302422f8c18a18b139c32950c188060f8285cc093114d428e51a8a13140a06044bc5063a0c616942d88b20a0c72c2c2d58b14a087159c2b7814e9dcf3b9c001502d81060bd48f9501b885e2cd421a5011876e) (ReplayFast.packedGroup 6 0x192c0b44a37a5522ffa46cc6f50df20d6c31c91391c19228e2aa886a905b2a847218a408efb1ca45fb4313858a3f0418987388ebb1a8439b43f382d20fcc32ac5b716d9115e3828efe877317ec93d418f8aaa19fc055818f067a34949508a7284fb16c495f416987e605a41dc827d168e0f5638a89030e762bd41f583550d1e28cc94a933f17a909f61dc816907e609f45fa8b530d1e28fc1ea8655153d0f565f688e70786458c2cf92c9105a271a13ec45707e605a43be827d07a20f5454b8a370cab0d4409c8a5087ab0fcc0b483b904fa0f548b1859f0caa3f7496489868cab208446c8faa87ab05a41e383b887a32a6443c8bdc84fb0fcc0b483b908ae1df4451827d146e0f444708bea87a317ac15186550d1a19145f4427d87861c5413e873b07d6458c2cf8563153a0f544cb83550af21d74097867907a20dfc1c282a10df208d433690970d56270a3aec3550eba25e44e889c4953b1c5413e859b105b004438a882d0e75228e38a873b04fa2bec1aa83eb267e46423becb4d267e2d44511924d0c8a2d3a22bc3f30d1e05a21ead1630b3e4b221dcc1690dfe0fcc1dc8bd717a20f54549914b146608f484b8bc487ab0fcc70e8a331ade2dfa1dcc16907e6115c1dc868f0efa2f9c5f68b83152e28dc11e8c6b1eee1a2c5f5867907a91df63be8bf5147e47dc54f477d91461df451391f715051df66b78563140a0d443228a3b213a1c3c51a475d830e1d72347c6ff22950ee63be868f17ce2fb45c18a3707722be41f6924887730d5c1dc92ab06fa19e411a8ec717d51a3e54e868f171628fc6628b011d4223845fe4cc5a216167c1dc85630af204bc8d44b4b86aa4aa2347c68f06aa158c95586791696289c4e88b8896970d542b183ed249228f42f586e70e2628d2347c56306e61bfc5738d6f0d1d2a765fa88a3970a35bc51c477d86d60b1c45185630a851d7677d907e88af1bfc5a68b4b16a62cfc3ae8a7b2296288c322823d08ad1d762b185431ade288a2a1c25319890dce8858eb50ef905a60b4837317b2240c82e437382d20fcc1b2854311d22fbc54e8aa10eba290411e8e7506e634da73ac71b1b07425c5fd4d379a6e1ce21b9c23d11de23641b94d4fa112488a46cc011105b1024205882c86e723641b94d37847a3ddc84b8bff0d562fea3aecde11606452c37488ef17de1d744e4873b17830fac94f4a9d9802158c382890316060d548a58a4113a223845ff49d18bd64b4494a86e70d1639d23aec75d015615d2474c8510e51228e51b8e1d152d15d6008857490bf1c7413e468fa296284a2a1cb550a861c2c5a44575841e317c06480dd1efd115e84b8b4e82d305a415243d5a26e182c15085e70cd90a965ec87250e162f320b4c3f302d2204c1528be717da2fbc5c18beb0e7e251454b84531c3a28dc19182a3227a0b4c6cb8539011e4a12152c3f302d2204c1b284e5054a23a46008b8d17fe25147638465046a115c58189d10aea1a1c7eb8a4107d631ac19182a308420f54347869123d60b4a2bacbff128a2f049558aa110be15d41b8485fa5563f74550445786aa0fb489d8edf252a0a840c38a411392113e34380ab05dd0a96152844f0e510a9615289370e490a961f9816906ca115c38e873f10be1a1c1528c6b140a28f47638235270d217e39f87290b46228a39fc4632771115e7278aff10be2bf422b868b1d6d118e6c18e0888af31ac35f8a9d14250d965fb84570e5105a60b48bef0b2e0d94391416987e6118c409867902d21c7469b8d4f17f617ec355866d05421cfc1f58bc107a1353e8dd86ab1d622f7a69bc6791026158c8da8bc1213a1c3c5f24bc186a24aac55049d18d1631ac35f8a41063a48841da89c9011e173c0c381bf1541228e9558a9482d319e40b488a313a22e34386844f0e45274689d82a11c9e4e5c5fd48a3a3422bf20b4c5630bd2217c1aa816890bf2c0c38487230b462bda409cb5510261ca22a1cfb50e45118e23191a117e1118e5fb870908ae1c8a1f9c4630c960fca231c4630a862f9c7578bce8d8312f48e4454387e6150c2decbd9236a1a945e9454387e6190c2a184611a6e21fc919454387e62f445fb8fb10d4a2fc222bcbf70b462f721f9c45707e62f045a28bbd0c8a228a1f9c3f30a8616f45e786c110bd16f62a1845713a216f25e2c64517a5274625e8f9c8b7b150c1f9845717aa274443f864517f1150e1f9854317a22fcc5f384bd0ac62fd48a48187106627047b98bf08a872d445a68f4d168d115e22b846397962ef480c870b177d115e1f985bd179e2f545e884bd178a2f4c153c71b1ef90a963458736831712f44a28d972392115c23182a7054a1a2c3478543031245243728d4f07a506260c4818b23a5150e2a183270d852f164198bd690bf25145f545bd87e6217c5e2908308c225142de8bfea107420c5f9420b80222da4399820f04161f040e792ad216e10ca841cbe70ac645240c389c11ee7004446d871b1d6e2da439d831b1e8e3c449b4855d01fe317a6e5c0110e363adc5b4873b0d160c6c6c0d2b11e8d2f165a88f4d1699217e42f846110fe25145fc485f97ce2fcc5fa90a117e10fce42f8dcb07e62ef494b8bc11147158c5e243f390be0fcc94b8dcb1b023dcc5bf8bd117a61c540c283c7212e08d445190c507a53dce6c0885f17ae4d546b78a329b03217c94b8d8108c2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1bfc39f8b8111ea3bdc5be420188223bba098c5430262271c7398be28263150c12186ff026208048a5823703fe04dc0e092bb152a108c51a4237937a21e44c3420187a208044888461046e1b842b091550c1908de2bb857d026e22f2100c169040224442308945106d08064888cc3147d04c6121854307a21bfc0b4896b22961ccc33c87150d321164232813103fe04dc36892bb146904c640a881112f227144de90c70da231ac76392bb0a3a07f41008691046e04c48e9496b8a8625ac4dc813725762efa4b5c543048605a41e8871508c21a6241bc83717c10f464e083d102d207fc1ac86d112d528fe15a88d11b162bf47d78a9a92e3067c6ce496b8f6628e22a1c16904861bfc7a185430e7e11d44b58c0d12e22a7c5c1935517d628fc7b18b0097071bfc39f8b8b179125c637f873f17c63d0c1ac88f117061a245f58b0102d625c25c1c6ff0e7e2f145e4496b848605a42a18b8312d52fae2068d8b0cbe468a488c911177d25ae37f873f108a004438a899f1e3e385c2cf923708c23bdc4b58bea970705a437f85430e7e3d0c5c1868902d2464c80b8be88d330f1434c4beb906e2bda5f4c011133e1a2c3578d80978b4d545c5cf4d17f923ce469903911e52e0e5b681688a872fd45ee854310f22a622a1cbdd0ac23bbc1f592490a8628e25b6c3590f650eb66ce891d07592d1e3968f8694a3180c74d48e9948208f41918f6305a23634581424394a2090c5a388e917c92d1e5a38eb110f22a825a3c70522963ac45a2cc01171a2c7e4e48a4103fe1b42539c59f0bc12946008836502d2090c39f86ef0dd236144788fcf260222ce2db85dc8e7f452c7b3802c84870d941218be5177e11847a68be111661cfc54a48b382d2274443f8bde84870d943268b691166167c12149d186b21c1438d8b690d5617ec493863d050e0a043cb48b39dee3a345e5481383e6069c2b78ed88cab172445985ca82d305a43258b450caa05a236ac7930c790fce00892b710d60fcc39986d50ab6154c956922885070a0c5be45a3904a1cda264c0110e3a1cec20a82d487e7004495b86ed0dd240a416a428385062e021eac70520a90dce350873712aa4a64379871d1c1a443c2e4416987e6168c1b984c907aa13245eb8b7f06e6168c1f987150e760fac0b489bb03fe22345498e1d084228ca0b4c5a30e2a05a439d8373133e1a2c96f84c917a20fcc46786ff229628cc409927117a9204e0088b830d5e105458f44c98b4605a41b984c90c1f4adc53944c986e6168c3078b8b10262f8c2648e73138d13262d181690e2a0dcc96f899f0dfe0fcc8a584c9147e390c54f44d189a2172a409c5a302d20fcc1b987150e760fac46e859f13a229444de8813257d294638a873b07d6267c3458a511c3a2d1c43c8a8294a315845288e731365294638a873b07d623742cf8579249204dc4bc49d182d20fcc2d183730c1e2e2c38a873b07d6267c34592df0dfe452c2648a5113a2492451a4a51944e2db452f8a82899300440ce873b256e4aac52880110e764adc20a91a906ae4c043f98e0f0bc618bc2644b8b8b461c540b4872d11b92db65138b87252e49c45c44b47883e07e45b64a518f9a03740f98f4709f2172a4e8c71511ba167c96f899f0ac21a2c95b86bd0aee14e42298dcb0bc6081c264460f933e1a2c37f8bf5170a452c6358a3886e70dcc2d1871507e605a439d890307d6183c5e6838f15e9217600b85ca8c1f1c5439d840b07d62d4c2cf8903256e267c307885d177e274431d8e73137127461e1891190f22a4242ecef710ba17ac2f48be1252e2f7a307c60f17b918ee008886b00c247fa1b9c1690c760dcc5eb8bc916a6167c77b8be290b7004406e93691e8d0dce31d85a307e605a44cf868b16a6167c1b98b7f179a216c1a6835115261ecc6358a3290b73bbc1f5881307a606142e485cb0ada40e426e9297255e2f4a1b9ceef07d6204c2bb846106e62efa409c55f0dca3cc42e443738ac23bdc2bc813915220dcc1c78af28c77168c1f98bd11dde0fac5ee856110f22a641b9860f871e2bea2d1c3f302d2204c5a285a30c1e30044818b0306aa2f6431d914b14822f942b08713213a2fec4e891a117fd18ee37686e91eba171c39b8b4717fd183e6008b8d17b2183c4e4863b0e0e1b7c46e873b07d60f4c42d859f1221216e09d8aa11c3a06cc2108a408c1f29445c68b0307da183c5208b8310b62ffa5c1c4d112aa3d742e5825f0de6443c39d460fa2964534374860e8c7700445c688ef0c762c0c38e87370e760fac18d841526022dc42f1463b86aa3b7c89d81850542172431d855f24622ffa5a7c9370e452d1e3458b4e8b4705a45a381690e52167c2d188dd0e3a393c57b4b6d8a8a1af2264d18d0d6e13248ea850d038a005a5a7c4b923912d160b48b45169d2d4e46e82430de63d625a7cbd9168f393c5a38af4968b05a44098b4502d22f2c571887f17f61c6c46e859f1dee2f925a2cb45168f1c7431f88dc968b393c579828315ed2a76008871b16d23dfa528c71d0b6e2372409c36517a10fce1f9864b10250fce4098b47169a226c0b48a5107e62d14539c0110e2a4b7c7778c6308163dfc98090390b9621ac00b4a5196a6204c5288b3f0dfe3bbc1f5914b14460c8c20e8b3e94a32d344098b47168a1184322911c87e7118438a88dd0b3e46245a4416987e6) (ReplayFast.packedGroup 6 0x22c638188b10e65086610c81d09163473413fc50710d5082e05e81310416457c13f4575a36e073a173d1cd0b1e3e64435427f8e061ccc344827f0282051c17387370cba229a173c20f10d61cec81b8ee3039d09fe41092a50e6e216c3578af4841704c405e8903276a457c13f87030e6619ec410820f05ce160c10585750bc61cdc453852f182620e672484dc841720840e3820b0c990b9e10787030e6647340e680a505ca10cc20591850b1e4d6c23c427f841e1c0c3998149239a073417382e51092031c2198ad7114e3b8a05ec0bd026209fc2da88b111c509fe41c80bc846f03841529120817b163409880bd046e09fc5c28b8d144e22dc54191b5170e1c0c399873f13a21a2213fc0bd046e04c4381827f0efb1cfc0b4427f826209fc2cf877d111e25ac47488b70b5628d24b5caa10b562a52447c149111e16442c5805d1d451df65fb85ab17b909fe13f877d0e5223a249bc14921a509fe13f81310efa1c0c399868906b2274474e82350e52360a472cb8d10c3451c5c04237846e163660089370e4e2f8a11bc8e5017a04c438187330cf63c7c05e813110c205a44b5859f026208dc37992cd0bb908de2c5858d025e08da4b5c72917ca2ffc5f791291605239605e813111ca2a848a38a9491cb0d6406b48d78e1e239245ec715133e4b7c45e87cc817b25ac46b80bd026216d453b8b3f150619145c385e90c12114c6a9917a94ef02f441cc839026126e684b8afc91cf356480648398b6a1c0c4cf8ac10bc2238c765852f03f2239c2ae86d1229620e24b5c0bd170a04c42da8bdd1cd62d345468afa91c71c544e3899e91af02f409887030e6605242da8a77111e16442b4805d08f2140c560489b8b3e1df23fcc729105a2d520fbc1f715411bbe3948b5484ff1ca455041f7847a290205ec0bd1101062e3c7869303a502f609887030e660fac580818b017a22c44739249107102f609887030e662c040c58aab0282059c0a3827f0dde1c7439b8413138e161c2c187f9017a1be41b083a10dc2098c44d853303ed226e4a180e1020a01d414f40bd817a0eba3fccaab13721bba0c5c13115561bbc38e81690e06452c33d896b00fa1fe445888cb1136239c95b88d70316238a4b5c67b02621c0c5558141025e09fc377871d0e6e104c0b489c70b0650044dc80bd1c1e1be41b08b350a6614d44b54b3592860384030809f05d208d430585eb16a245ec1e740bd817a19324dcc1310e3a1cdc4e385830e060e4c37e89b90c992c0609887030e662aac377841312822bd45b4864c95eb250c152927301c12aae06780db01ba07cc0f7885b1286141c0e746efa2be1f3213fc1690dde04c413f873a8ddf04c40a4901102621c0c3998835029205a44dd858f0dde2bd475b8aab16021a22377c1490b1e114c41a92fb08de35d43774b279dbe2c0a580c7030e6620d433c9361221244e457a87370dea1bc474e892d0ce52bd639a831b10b61f32555c2530cf60e0c37a87370f9a0c6c45ec0dd0d6d05a65fb914717b904c60b48131273222f254dc8fd070522f642888bc947f0d2454d48bd8b6e05a40988a3f031e064c2019023068e3f0c481843303f2084410488bd0e721ba43838eff261611d43f290a30526282c3918ae2953722f439e4a938196157251fc1690262100c440c7cf0c9916f68af873a832716dc9da418f9116100c40e888106b20f049c48ffd21160cd40c941318262192c0c785bd0261078607e80b2830307fc0c0401180220782519c0111acd27ee0089158825b004409649c78022385a4ddc011201d09260088248937300445554983802238524b5c011196d250e0088f46896f004425b47fb80221fea3d8c0110f611ee600887b8925b00449984061802201820b1c01102c524660088f549223004448c48ff80223dfa47dc011267523e6008903e8663004419848f580224ab2479c0111669233e0089260917b004459348a1802233ba423c01113f50b5600882d4906f00447d3481580223e32408c01126011d1e0088fca8ddf004479f46e180223e5236ec0111a5d1a6600892f48d2300448034595802240922b1c0110b29158600888a08a8700449074465802223e21e8c01112590d960088cc0854b00447884283802223fa13ec0112339038600880e0806f004401b41bb802245020c7c1310c9604c40b481bb170a2e340c789b30506115c541813b1af22e020c7c8b1171a063c14142379aae2c0a011d30b20aa008a0ddc237037609f44e48aa110a2343213ec8fb130e1d1c54a423782d204c41b281bb108a063c13e86a5046e2a845f781390ac60a920c7c01104fa3bfc0c786ef0dd21bac01688f1108e45bc31c8e0d01c20f748cb42a595c615f213ec011130508de2d888fb1a8d06ee09881690e0a3bfc1b2823706ca09f457189c9026e07fc2be81bb0abe158c0c285c917dd09f62d889430e46118436e827d137108de382930b07aa2144011413182622dfc0b48237054a26ec1e88a931376116609a81ff0bb20dc46f881ba87a32f5c1ac81ff0da21ecc5194237826208dc0b48f4317a20f44549845926aa2fac6458a3288b31bfc39f8bbd179a2f542f5845911e62f3a22cc56522924a240c28d9d15e90f460b48bd10dfe1cfc7a18bd7119e464c5b68be90d11090e5a38fac846f0a94098c131048608dc4d9813725762e0211bc169170a)) (q (ReplayFast.packedGroup 6 0x46ca2d3c11d029d11661ac83c121150f5e41a89ba87670ce491442e787822012117c6d50f3d08b611782c283ef39fc1d94131a6ba004205ec0bd0c9602f409880d9045a07dc2d3422d845a2d5406c80bd02621c0c481930b160629041aa82e7139211643819055146d0b9e1168b55017a0364098870326162fdc173882c845b036405e813107ae08b42d3c9910806408c381888b20aa3f542d38a3f245218fe3cd81a90f5238ba2d3c40327361cf46528432845b02f406c83d7080637841168e4f236a2bf21ebc63f01b2169c36d86df0d4a240c09880bd0dde1c9c1aa87f907ae0d5455943d7879e0f5c54b47f98e064152393d36b15f246e45a346ef8e064c2c502888d12f11a9606c89030db602f431f81310b4e1b7c381930b0dde1c9c05e86a51ec625ac6a3472794da08f435289b88ddf281451a8a130aca1a946ef8a3a8dbf04c438180bd01b24c2c42f8eff20aa1bbc36f872717b61fe45f0472790be1c9a1ebc2a30ace17240c283d68ff30a8c7a088a68ddf1c0c985885f26d61bbc3fc8813177e3b045f0481386aa159440981870d4a4aa45fc85ab235d204e91889c48ff32bcc7608afe8ddf25e451a8a31113628f236dd1471691169e0988703017a0364985863f11460fcc173905512061b6c2d38e430dbf28d450985ab2285169e5028a91152e3b042d346db944629ec7b18ae08c7f2d3431f8a9903ee28e41a880bd02621c0c39990550cfe2fcc5e182a3245646440c283eb045a2fc438488710bde12e425e86e721222f9a31fc0d9169a02f409887031dfe41548eb8bdd17862fcc51c82a305ce270444d8be70d4a229c5f884b910e10b9e8eb83f3041e052417381cd0de615ac45b41f7826227d405e416986e642e206cc13101b202f438181690c7e4c2c36d81f7154204d41ba463f8262036405e870323ae18fc22b83f520aa1b6c5c6936503fe1b7c2b385c9030a06f236fcbff17962f940d88bef0aca12f42e181851b3a1b7c0b08b028dbf0d6440e89cf219200d42708e3d0fca3d3a36dc86103fe107c1f59147236a08b45ef463f82d218fc09880d916aa116452081b1017a1c0c37783730ace172436f86a516061c7436d46ef826203645aa8459148202f43818bef0dde2ffc7608eff17951bbe5aa8b8d017a1d7438e8b268db7204c39d463f817a451c8da86a517bd036606c83870c7e209c09880bd0e0605a436d8703261625ac37785ab1ec62902377cf6314691b6e985838700461bbc36d87f88c7f03641c3863f104f27244de8727a6d61c9a31fc0bd0262475c3818149106a0f544dd81691dfe163c2c590ab0b3e061401183870ff218fc37747f9a6da2f9231fc63f0dbf3b7c5a58b8881b303645be8131017a1c0c0b486df00461fe46b984c88ff32c0c2d58af68dbf2cfc0b480bd02621c0c98587f90992235447746db8c7e390c7468aa08c7f3a3452040d996fa02f40988703106a3bfc447859f09922b0205ec131017a0364305c5b522a116f61e185018b6a458a22cc185030e16845f7418f88a604bc77640d982d202f441e80d9031e2a8409a8e4506ea2c0c6f081f6831f1c94383870d0e16063c7bd8b48831f240c5c140d9831e03645aa80bd12062c0c22c83eb0b7911661c78be4831f02f40b487250db6182c11a933326d503660c780bd8c7e02f406c845922c626cc2808a83077e391457345018c7e140422cc8e501b304c405e863f01b2116436f81ff1df6107a36fc8eb22c626f44df85650a02261c32283bf1386377c4cb445981b218fc46d88e281b3036441e845918022a7c4138be288b31b7c06c883d02d22db422c896a907b02f45be40d98b1a04c405e86df0e061ccc06c8b7c8ae73edc78340d981b2393c41e8725167e19ec36d87070e16242c5f040d983fe107c36883eb1482207406c81850ae52cfe581914715ed269e38e90c48dbf1b7c59f80bd134e2a0c7c0917a934f18fc28088e50dbf18fc05e86df0a02458c4d383bf17022e0c1f685d8970722345364b8194f62b847b58d56934f458c4d389bd077e2a344cb46df8c7e04c45a380bd16fa1b7c5aa88ef17de061c76f8b030e3a271e4e387368dbf46d439286df0e16165c5a48bdf030e0f4c1f587ce96fb27248a389bc96a304d47044b478ace407c72b85c8907b1c94385936b107a28d244dc187097518fe098889b0b6a18fc5c6489b826216d42cf8b4716a2226c2cf8b6d82621c0c39481ff0da2107c52083eb22961ccc5e5867b17fe17ac3e78bfb1cf225125a8c59f16a1226e44d85b502612d4605e9370968f2d3c600483d864631ac41e841c8737032c1cd4b35865e0cec0704b01a6d2178a57dc5e326d21f3256bc7030dfa47442c0850a864b1cf40f7832495831ca458149d18d6e1df606680dd042505061d0829e817b02f40a09399028204c4381877d13a12aae38e890a93a302f40a0840302621c0c39989d10d123dec54ac6f512a325441f049d1828202f44e88339258529de71a8f57059a3db2513c4290e75050605e81410e2a469409885b50281274610780bc84ff09fc458c8b109d2139c74048b1a1ca13b47424013802640cc27384ed1a5909fe74390f509d6439a105c407278e23d20a0c131017a082c45881410e061ccc33c820f04fe073c5138ee30f9e2742513c5e309f2229a4e8cee3236e036c06e88e98d6e1cf245bcee30e75) (q (ReplayFast.packedGroup 6 0x1c4c39d83552619218e1e1894d102a1c549cc89dd162630b45af81610e76102c54c8f3d030e30dc3d8c60f10ba40e432a47438e862f923c2c7cf11d11d0e4e4874317b117064ef8b61187226642e046db8a1a1a222f6d2d909423742218c4310bda10d2311d2d521f9089e11383ce8c230df41bf805922c917b68698385153248bc2f643bd9bb212948774227936a089c431859f077a2152113c9b513ca0f044b786110f0a4aac113880b14721a242c5858908d21b6c31142278c2e1854113837c8f0b2804624874318c9188e59d8c65102a39b2308c96f0b6e184499993350c46160c0a187b12556185c32646118b6e1e14534896f0e0a2cec63288150e66058430889a195821932308c6170c2a18441be8797070a0d6c161814b226a29da22cc9a107090b9e19c82e708b2094c5c1853c93cb0f0c4f29162877b0f0c39786f506fe1bcc66e83bd0b12050c9558619101a1e14125869908d21a224f2c3c30b6a253440a864913ca11d45368b1117aa2c6c61e8c0b08ba3e0a536c64913ca191457080bd1afe30446618c5c93cb19141e185b5129a20544f28b1117aa30ac58d8c43091638747c2879309363f347de8c6314d927962da894d0c9219141e188150e2a02f430788910e6e499c56889e525923142568cd7f16622b425c4cf8f1f121aec7ba4ae1983631648368bf2929b0f0c999933506ae1c644a6811b24fd26d65dc89b5171216a45d249b5936a19245c48bb315c22e745fec45f26852b862da910b1bf22b8468b48a98e3a2372127c6cd115211b434190411d4e0154008824f015a033407f84e3231d2fe6485871d1e3e1cdc42e853309ba19545fbc033034d2fd6924938518d52fc691280ad0aae179218cc3190e711c263848724864f0c9c8e94bed8dea3f045df873897d715946e74be98e362f9e51a86fc94db29b42864afd99622bf25f1c46d1ff12f861f392bd0f512a9e31b837e910f1ca472785ab110e167c3928707138d241e3cb8907046a2a9a5edc235025e1b325e8c46b106d2f3624c90f8966331e42458bf2965f291c2458a4c88cf20241b243d787ae119a42dc0db10b5031e12d80c6965b0bac178826b2695065624c816b024a065258ccb31165a2cbc32c8b188c6f1bec31b4bc9a56e2bda0d0c02b0341082e201820a85534adc154460f9116183a56dc0f7225909ce0728ada840703d410140c784e6031a51ac6f51469031e41a80c680d707cc0354bc58aaa4bc25e1c30d22452efe1ec916c977b0e8c71245698ad24bea5c5c22327011db63b6866c970f018c902475b80761d6a3d8c7050f610d0e29a8342929b0d5c75248cfa02e233a499c31d126503ce07993a2802b077400a400983c600222fcc67b0bf116c62d893828407077410148f9a04623e232cc70f12990fa6227865907d12e1614791fe9343016c29e48158ea2268424c480b88b20ce41e0880504a62e0c29e8785878220140a5845906721e144054273906a2052119c27304652e0e029804d1c620a7a405c33905ce0f041298f330296202c71880af01f610d23c2c2530f0a08a44054b478df60ddc5a3480ba116094c14f869322ce202c0658e269703229c26e80dd02ae168251ac6fb146a17225bec44316db016c23e48db81ba236a451c71b1145158e2c285628a6319042984b4d8dfa110c2c28aee914712dc4514b4b84f20eac20a83989693096402d838484d31c6c54f85b706b2405c134888f1e9612da5a3d2fb0c6d2cfe41a802508d247f2298c53101792c9e2b385c91d161cea34cc8130d320e1231bc35b102618dc41b44658822103c2324b1b82c230aa57fc4110f9d2bf68b08b9495f33d4c39d4a3987821bec2b5856911990ace1078ead2399098613982b2818f0524063858f04c228e257bcb691d6e1ad44a14af38d124aaa4cbc11d02a50b8e4cb82e321692b9e1e08ac095c312643a8856b0b152b0e01984dc95831c6c5b4901a9567014c29e42b3856608ca54fc71b11b918d631a8432953716ac56147f58a5e1cda364c1150fe9156634085591c350686019801d11f2165415881a101c10816205820508661b2439e470d8e461c26384870c953327540f9815706fd009654c82590496009254cc37d070a051441b4025804a20dc1bf4a978412178a34ec0f70d392a461ac87971caa0f82541c059006d29ee1ad8a9a94db0084056470d8e161c3458d4a3d8ab20baa4dfc6f1137d28ee07d82ec947309440dd4a3786aa3d1251ac9d50e7528c638d8f7a944711ac1ad8812942722dc0cc87cc940b1a0c95549c582a2000a4e1c73713f6343c2e349c1923a49622efc77d0bbd26fe37b8e290e6d26f681b81ce937741a439b49b9a64604ac35784da93673bcc0a7499780aa01640e9498781b600624bcc25b270d25ae19c91fe92c31df42f1455992c20bb22a8c5590aa20382485c71d082a1cea2d8c5b10b5630a21fec3fd25f1239600e80b091bf4c9433748db9ff24d8c2d0439987320eba451c1bb0df9223e38185670df921c60c3914890c301342c7483d88260382416c56d0ade137499785ca87330d5c1cc816702360dfa409c14b1025209e46f80e08fc7142c3f1850e903b04740d646db82861b6a409c143006d1c9e2e393c510d6134c26b8dee8d671ad435980e0875b10341d646ef85f2059236fc11b075d1b6e34c93328dab19e42ae46a58422) (ReplayFast.packedGroup 6 0xf2c13b43438b0e238448a8fbf13410cd628080b884ef09dc6ed8d9f1ada374c6ee8d5b0d92375213bc6ad1a9a44047c590ef220643dc3648fe684a3129c6af418d800a02e40c6838904a20fdc326837d06b60e140a59333101a089c37a86fb0f2e4aac33d8277053e43ac55984510cba18f213bc6a5050a09dc104843484a3063405c825b073219344068a390b1202e41258259101a089c019825b0e0a11648ef837909a906362de80b8800b02e4405800526660df41c2874306b6052c9558227031a11a451186110d110636002837d0dea202c99987430d4a0634128853311fd0946002837d0dea1cda0c6c18d000a0a7c19a80b906fa4aac369880b070a052c37d85890b6a4ccc3a1835b044e1be437a845106861cda0c6c00506fa0d6c37a9333050a26bc3178736800b1c141288ce30bba094412c880b0d4a02e4382885f0e86338c1fa86c50496089c002843f0882161c1bf85370dea23fa009c9dd1b3d001612d80bd04a2217c05c880b0e8628e475985890bb629dc128834710be092c9ce80b910161d0c51c82590d4a02b48ef8eb30b12176c14083f50d8a089c21b86310d7210644538781041614547348741002600140c682f7065a1e9c3d287c90fce130c263869b1d1222c42dd8ff6831b41c483b83fb1b3d004e3a08e690f5e004c40b818d12fa018c17b84af11621d240f18fe085fb35744da8404802726a400989e705fa14f407b832d0c6f1eb42a5453d8ca23712128c80b017214f402e88cf0e86094440588cf0e8602e429e805d0eea18dc57948cf8a7a186405c853d101601743ba910b07311dd62c3933506fe1d0c41b897f255611ac344453d8172202c29e858910be28e43a1d0170b3518c615f82c30196036c06f88ce8a7b02e412d85b508b2477c1bc814302961c14326824b09ab2a6451343998c9a0a041cc44598bb646f2202ccbf1abd0946128846b044f20dc3a140b9844e02e43829055080a0f0405c84d50a7a4ccc53d845915a60fdc326453d878202e412d82590496094c318853d01791ab683c81791ec118c623a847b088219e413280330c0219c418a86308a7b02e41e0840509aa096412987750a7a1ab412247758f26126c24e9267156e00cc06f8673029e2e2c21746ad8b6e0ef41e085ec8a7b10141e084350bb613547de82e78eea0b9a26ac405078202e42fd86450c8216dc26a845906fa1e5c1c2829f0dea02f429e86330c5e008402982450d5a1e8c1dc86730cf228d43e246ad8cf635f226ac0b90c820f0412c824b04a61ab426a80bc8d5b17ec23a847b088219e486b80330d5a18c615e814f21a5135626a82530496096432285b7017210141e082450f2617ec382862d0c6219cc4d99329085d135605c86410c8a21442db83c111c21a9423a855d0a5a0b9c05e4405878202e41a3834506720a3c9998a7b08b20df43cb838507ee1bd437c90eb0a7a008426a84050c9a2b8477740e5a7f2494c0728e8695c342ec1054405901a0d1c32285b7017a0914142840511c24da226ac793090e19ca13bc27701c213547084ad38c8a26ba559c7930c5a19ca53bc7930bd9289e2f680bc8d93188436449dda0e612a483b41119bda04446fb4291862a0af205cc0b90522277475983c113cb482c1c249dd852229ec99980b9078218461a38643135d0c1602d89b2852302e4182829127822572182c3c1060a02e4382861119c6191c3218259255619fc2158475029e00cc24d824501790c1605c864b0b6d0bf617e83051b79215685f90bd094a36fa05cc0b9044f0f0414a89dc81730f04113933322fa1bd41ad80b90b6e215432089af144e178242ac80d0782268205cc0b910aa2792537ca6f14ed089e20c836b0172096c559822695a300cc010814e8e1b14f41c240b981721c844288ab30a624ce43864ac18e6620443444ab38e4214c43264611902a0d5c308440580c245d431e439986ae1c7c1d5840506ae1c7c1cc4aa794a6396c5314a998c62481c8b9892694ef369c6d084a11b4519466e686511b5d29be53784af09524202537ca6f210d29b624e824494af37042508dc293cf366c6d249dd870a013429e49b5895e12947d149af9a8a10ba4d5c52f133d26a67038dfb0ca236e24d1c5a9127d266692d916702960e122f6cad30bda398c6eb497f8b0e11a4553497da1fe43d4328909e8c6f28e42c4858b08d2050c31b88cc80cf085c03393b0929b1664879474390260dfa1ded267133d02e605c859f10a20f0c8b140b981720ef43a147b1985e058458a43bd87820ef225ad0c90e7510c6245854108b612d21dec0b9077a2b9c42f880c877b16dc326825b122a14f4010805b009a126c173c3bd21d102e643180b907864e643d886450c920b9c2188e5b18ae295c3db8b6488631c541e1894d0e764e6417391c50c92191405c88150862396c58c443182c23db472d8e7313560a8c4bf40b9a7321ec405c8b59078619141738c290f6e291a05cc7b10786253440a871507864e644a686450c920b9c39d91c5086205847b68999017226a4151897c93332d6c1518a4a8863196458740b9a7320f0c38a894d101a1cec54c9163133210d42188f49051e2acc05c4999944e23cc2ed8b890a6a3e247c284a11289218e32480bc8f630f0c9cc871510c626644f3873b08162a6496487b118a526664a68715273239cc4d189af02c2)))) (q (q (ReplayFast.packedGroup 6 0x1e0494883e305fa0fac20f8af102c22ea2038c1ad225e1ccc30a896115c201c45c68bff154e2d52038cae115a601c4458827706463a7c31740718582471406580df1012290c2ae832305fa01c46e3817514ad0d4e1db83530c8e02f414e83c500562d943d684750b6e21447928deb02f605c481391791f35236e46d88a696cb0d4c3cc86f507ea1b1439b4277934a261413b89e896bf3ae42f14b59a2a6471439c4b4998de27e45ba9003166522be77b8b9e86a70a4c457838306b63fd45738299078a2fb41a986850c9922be1498ff5076e001445783830dea2c6e1ae82079426073410387cc954f3a8458141e581a2034c41588c710b225bc4ba86b703c922be14983830dea3fd4573829d076e0f140028aa7115e2c6c404873b03de105a457c7050e661a2430a88ae966316dc5a94b1b8b6e21446a449cd902e273497f4b1994261722589ca4514ce294c6618a62935326a420f4aef95de205a4a0c46b102d22fe15e9139117d19464a0865095a7280c5bd8ad3177518f6418863c962341543264b0f92ca289489d8a20956f2adc5da4b05883e1b4451283ed14412bce41588ad118e332c4a54ae787aa0f1446492aa95c328bc512898519962982569cccb18ed2ade5db8b9319862e7a559c66d0cde180426d4aa7a3de1cea54cc1ab03e61cea521cb93136e2bc45a18bb1012a290a53dc2890bd927be35585fb0e3619ec143822e805700ac320802b12f21c22056cea700a6068c056850b019a27ba53bc55d0bd900fe01f839c9487061c72349cd88d6204a406c6770e6520067738ee48517110c14547c58d36136a2d8c71d1c1e46649c545318c0a36ea22dc45b08be27321dcc00506e50eae33a86a107561d7436c86f121d638321d5c75d0f8a2032015c5310772221c1ab871d0b6200ac1d5880105024e32400c71d2332290a015c887077216c438e83570756092c12c88010056290e140903a90030d5c38288010066089a2d8c5310b610eae9c3888684eb1c7420982750755136680b84d9004916c63948721236a16c2400c71d0c061bf49c682710375164e400859293831c746ce840d1381270e95b89c294733c6c48591bb0826343c42e44518b0e258422849f3a56e06740128035004227ca513ca350bc223741c086f3073e1722508c9550ace2fa432649fd82ae0e7c58043b9876e221a003c6790e361aac1dc800693cf25547ae8d3914210ee63c983b893cb3d2c4f9457fa54615fc2308c1684632f8411889bc93bb414c45349bd939e0afc3d445938c06223a038c5931e7212bc03842bf81b60afc95e45ff97fe2f2c25e8bee84c317fc13049b59892294c5b08b151d422e7a4d4c1ff1309268681480e0821b22c45b8810c93333e7c7d484a51ad113e639984f90b8d26067cb8fa1094a35824bfc65100ae0862351c8db0b8d19ae82986a3006a19aa47dc14b11f525867de8961093911ce2398bd080df01bc1c0497d983a31fc5319061176924565ba82a314c5236e4fe88db1201217e42f8b56921f4adc4fd85c88e8b35ec3a29012919f40ac81a84a51b11232e2ed89bc91632bc45178277175119461ae82190ca2416405880c9236d13660cf856d09b2173242fcb93161229147508c20902f096c1fb466b8c0219aa40ac30f06951ec65828b0d12ae2c3a3d6c7ad0f6231022becaa90af92036378866a9017260462447e7a12e494464047b188b6117c60e47ad88ba117c607469990024cdc34c474181b603243a047a7967a058463347a59eca12ac6aa47238b661c8a3cfc27f0eeb18bc4e946738bc63ef433947498d120fd23a2c4a5202918be5ab8c1719962e4a308c7050c5e1a4c08180cb0c2119461ac88370e8a1942351c49f20d2414c06f88de8cd719d4351866a8e87036c064834a8e830d2c9d646d393be2d845298c0f18721ec404a81871c551b2655485788d371abc39e4673a1621142328c6f90c7620da31ecc4b14064b2463b46358b6218d231dc4cf21ad18d663992a3188d18c69518c768c5f496c8b3804d0709184617482f10cf65002307c08d010e09fc46545bd88ba117c52145ad89523e1229ec58725fd13564fc8c6f25923102234c5af0b66277a1e0ce531a3612947288003078206d47644459a5ba3c8c2528f28880b149428d8df287f712bc25490ca87873cbc9e48f2087833b6c2528edc873316b42d78a52866b00cc23d42e3a7822792002c005066a0f0c171820f1f560f04869837f073207321e0c005066a0b8c1e18145170a0f0c7d591ff041e1e5c1be8f430732073c48785e2873307cc307920885c7001419a83c3073247fc107838505c647321ccc005028a0cd41e18fab23fe20841078f43216e073c0f9863b133d0cd619a80050e0a0f04107882123fe16dc0a491fd03a62d24399897f216d0e267d992391ac90d0e5538a68866b4ed4002c3c100090a3e3c087a926d2179213bc161131906368e7928105ee437a05cc8f50c69001605c800513320d140808434800b1c140029055000a02e40c68b49066a09dc424933306fa1e5c1c2880d06b6288c450864d051e0d0c708829e86871934875902e851f19ec19c879f0c5e0a7a13bc0b9000a063419a834304b60e644068a390b1606345a482530172001419a834304b60e64406824b044e10fc2208a390c9a2054147828107121c141bc92b30ce610bc8869139017a) (q (ReplayFast.packedGroup 6 0x96c13b85450c9902d6324913080df02ec038870500de02d40688715029e0d5c2d88271050205e41c0414f81a21c54002864b119d034605a806f017601c438280d106ae1c742d88271029e05e65688530829f1c14068835700e202ec037823081a300ac05a806f017601c400280d1025e23f456884e116da053c129908b0e1a2fb4029869705d20c7431a414f89aa0d4c3ba867d10590346002802b00de02d426a80bb00e220141a9882d0b6e214423a80bd112629fc23440b580de02ec03887050a0203448eb80bd029e0b8c1ab871d0b6209d4485916f0ee61dac1388357051202d40158005060a0384109880f10562164486895b08ba05e2182c705018a156c40984430bd90b8e0a7812f00de001405e802b00e2140405d83430eea117417182350fcd0b8e002802b01a2475c0388501029e04bc5708af301760d4c05a814b00de02f446d86fb0dea1be441b830522de0b8c46084df08a21792182c12f0eea0d0c3a8862f10121df426f83050b12176c3cf4305a212161c13d829f0dae17720a7c06f00e202ec382814f06ae08c67f7822d850216c20a7c005005603448eb80710a0202ec1a9814f1ef222e437a8e23096a2be487c828d24b6032c06484171cca397c89989a4829f0014068807107021bd457c8b5e81a301c4280864d00df191c05d806f00e23fc4097802b0c9208c4428885e80df21cc32389790c9202ec038802b000a01bc097814302962bcc4888f1d0df61bd4511883715f219ca037c25b0c9201c401580050e0a0e04820806f0df61bd42708473045a2be406840bb87560d5c03885a506f20d741dc814f009a014c2fe80bb06761a5c5688aef0e0a1be437a8305000a1f3406e849f14ee02f231ac63d16e61e7a2fec3ab0b4a01c4002835706f20d6c1ae83b9029e013446c8741242d16961d58071100a23641ab86f5000a233a1dcc3ab06ba0d6c37d80710d3201c428083b88b2749048d143b98e0a257c1dc800500560eac0978af306b6273446c864c877300ac1d5835b0dea1bec0388005100a236445f83b9070a08d405e858f0bfa25f21dcc94113710eae45c83b90756236c12c90430b4e17221dcc3ab0e0a169431a81430296164c38a83b9142118d61d58567266e01c41c083b11ff116961d5807104b6205c1c08587144d0eae038908b0e0a22e409787f911fa2b448b583ab15de2db4369871d0dfa179c31a9163077a242c3b583af0512167c05e85a50e3a4b342f6463580e200ac26a863523ce425a369c8b90ff22b4457788fd00e2422c1d5881d016a04bc01580050ea21b4c473c715119f2be457d45a58b4a303430445a58b4a27da369c4d50da619f43ba47f980e2140446788b900e2422c46d82350ff20014015812f017a25f48fd877491b701c41be48cf80e23c7245cc07106fd169661f92c918d9135662d84d50b4a31021a5c41f160a455a0f2ca53181e02544ef40d1818a03441a581e488d3277c4f889f908d24512458cc412576316a2bfc689116231fc2bf8c4a91632c4c92483eb12a1217e3648c391892303c8508c4690772c546178a8d16c120b658a8c4914a63a845b047a797524aec5cf475b833a1bec37a8b18863309ec69e83188cfb2aa445c462f88ba05e44a28a0082f307fc04a8e2d1a3a39840bc85871ccd15161b9897b08631df441686550b8e2b0c9974353936e2e4c5d48b431762226c5dc434393f22ed46378ccb16e90a3e0ff89a513d22a344d8427791b63fe2118cc851846319c5018c7711362dea0d6caa9256904366208c5b0b4a19f4620407180e2475c03883c50e0a4b4c326407180e2191c05e835315ce0a74143829905260f14015810d08ea1eb42db8851210a37ac82d90cf035a06c40a2875b1d2602c481b80cd14d906b63d680b514160d0a086c3b700e2191c1a9875100562b9c1e28377053a0a6414980050e0a05243998ce30d8a02d405e810d145e26dc5da8af117262ea404a845d0b52058472085871c71043605a80bd035a08c42b385c91f6e178c39e821307d60f7408642318bc607e43c08f93083d06b60d685670b920e7c2f141ad9692217c47b89570bd63202038c071076e0d4c3a8802b15ce0f141bb829d0532001438287330d1218542db8851166208c40d68bb717262ea45c68431173d08c642885b71846300462587a7252506b60d68a4514ce296c520843114a506b619188e71ab210743c08f93160901c61db83530ea22b9c14e829905260f140158005029201c44ee8b45114e12e45a98587016a08c40d68bb910662eda0d6c0b5035a08c66118c830f4e319c5358a03012a122c71d41ad816a06b42f185390a561574065883b0d6e09dc0ff913d119e43ec53441ad83f220243be86b71dea1cf2038cae70e0a44bc38287330c2a0edc573835302920ddc382800500560f141498299050e0a740978751028602d403889bd006a126c2708545130222c40d6828f048a0f8c29c83eb0c5d06b601583c515ce0d4c0a48005076e1d4405a83770e0a0a4c14c8287053a04bc0a18071137a00d42708545130208c40d68fea93032c7c6004545945e26dc5788bb917262ea45d8809502c212f471e41ad937a00d4270849b116206b44c083e30e6a15145788bb9176e2ea434681611331260658081a88a8b0fac2a2862e916332146118c770f4e12f44c0462fa27a26a20d6c1f90efa) (ReplayFast.packedGroup 6 0x4bbc1439084816b1c140378025202e0d64038814b0286228c01a824b04c22f8415d82b7178e160c2c286410c862da439984e315fe1a244088bf10a1901c606a802580de1914012806f0e3e0d5c05a8b4a804b02d403780c700e22cfc100806f018e190405a8071167e00ac70e8007000a00945da8af117522d0c5dc8afd06aa246a012c06f018e190405a8071167e00ac70e8007000a190c38d80bb107604fc55485eb01ae0434510889716420a8c01292bb006604bc59e8b0f116e3812086cea106aa497452d40d780de1c6c03880b5005600144568b6b004a4aec019812f040d01c6063806f1c3a00ac002864300e201bc38d84b5018e190470e8007000a2c9c54c802b16b2190c05a80bb02be114c8ef812f15c205144db8af117522d0c5d88bb9030e24a2063c00500de02d4015812d04a6422c4028641069a04bc8d081bb018e3ccc08680d7027e17ac41d8aa90d9215f4373906308c21c4c60a41bb805602d4096908b146a00140378641100a04bc3828733068619ec05e877508ba057e4a28bb9027f2de44488a8d18c9031e5b4871b04b102d605a83b7018e01bc38d8005027e08040dd815f163508062db8a9e83771e640afc0050056031c05a83b70e0a1ccc7b3813f0d0e26d409788510d9104fe382873300de1c6c002814907ae142457c81d2818f02d403783b70e360014063835d06ee081a06bcb93175208fc45740c7800a00ac03783b7016a1c14096887304a6031c06b8383025e2da438d813f14261954086815f0ff624fc486928d1249057e5b4871b1426195437e855f0ae200bc75b8873021a2da434586b5054a29cc40585792392303c25e8c38825b01bc32187050e6646843208688816b02d41db806f005600143828643025a3d9c70e815f136a05144db8e731751057e1db8e1d0e0a3d9c1bb806f0e3600ac0028b4710562164456896f15f23b4a096c3b7000a01bc321871b119d031e4f7806e816b01bc321829300de0edc38d8005016a2a7c59385b6816b00ac0af83b71c3a001403883b700de1c6c54c815f1c3a001c5ac80c7096a00ac00280bd040202d409685910b1223ec37b8232825b01bc382846f025a050c2b1412d8b1604b411981ba816b268c05a8af2840301bc38d802b000a0e0c097814302962bcc25b8fea82bf0edc0378b690e3600148d08259005601bc1db80c70e0a468438d838304022b445be84b516d2086c26a84dd046202f442884971f36446488f815f1d76396c2cc85c0843716dc100c06f076e00140158201070604bc38d8b271092086c57984b71fd6271a100cb690e36468410082598caa3a2c3e74201828a0d4a063c64100dd03062da8e6a80df031c1e2828f21a61e5c12c824b06b21ecc80b806f0e0a464c32587150402096c8c1811d119a1ee4180881113860304286428f84b60a3c06383c506ae192438285b1050234ea147c005018e096c32588bc84eb371c1fd8a5681ab0354869425b91c201ba063c06f08ae031a116c48b1f09057e5008c7525923122038c14500e21e9a0a2c28f0695031e063864c826f490439e40c7940a01ba05ac089010e0314067882b0426057a038c9b7026e2e7a037c0c700de01c405a90d3025e1e5c12d83592116405c01289370e0a270432582950e2a481c39986890c021bf42af91630e2a167c2bc859f08ea02f43d885ed0a721cdc34586bd185a31143878daa818f00ac03880b506b2422c3cb825b21a604bc03789370e0a031c39988b10d12214401140c780de02d41ac870500e2422c3cb90d30056096c0978937000a13641ea8ab7018e15fc39940c7908620c4191926b120d02d60378071000a02d42e7825321161bec37a835b0c220c6414f92ab05ca0cbc39d841724be45da05ac0c70e0a02d40a24227a5be1ada0bcc0c522cd051606380710e0a05141ab8979045a4e1a0a2c06f018e01c40158005028a096c12c82270292438411a847510a208c42db90ad0fce05e2113c37f20b21bd41ae875b116d0516038806f000a1c141c2837d028a04fc37a835b0632284c57c873305c6073a063c06f0e0a01c44f987330cf6089c09f80c706ae383c1409386818f01bc03889f30e0a1ccc33d8227027e051433b9055018e001413a837d0dea0d6c45b831905c62be40e742e3809642dc14f427580e201bc23a80bd0c9a458c38a83bd052a22dc46585ec844f0dfc1c282590ca1031e0378071000a4d04799814923fa20d4063825306fe4d743ad897e80df089c038806f06b2422c3cb825921a609d42d3918284eb09d4038806f0f2e0964125901713c9089e038806f0f2e096412d824b06b2422c869822705c6192c3a4422780e201bc1ac908b0f2e096c86982590496405c113827513f6001438289e50ae61ccc4df84511f6e25842c3868901b2134c182840f104e1d1c8b485ec860b2a44354873c84eb01bc03890d30f2e092c12c8359211626f413a82e317c21c1438a89b30cc21cca171c359202e1c140a181bb0c0609de38a86fc84eb01c4037879704b60d64845824b21a626f43828b1084631eb457140bb81762ed20bcc91518f902ee05d8b3281a314cc39b40bb98fa2dd47508a6280df02ec0378bf901a201bc05d8071146a4adc090817915a223320bcc0050862178c2d089fd02ae053e0f986cb0e79034600280d10c96239a068c07100de02ec0028a350702))) (q (ReplayFast.packedGroup 6 0x11745fd438d8d32307c3518c7b06d60e343998703188e1dbc9cf8de2871b0edc5db924914ce107429d8b770cf6320425e85eb23921aec55584f323d22cdc05d8067069e0e32351c3b7176e1c044178c8324924b4c5334699876e2edc34c8c832492299c20f841d03f20c748548ed124411a661b5833d105e3bfc4c88c7b188e009c9d083748a770edc5db802515b21a6429d8b370d3f0fb41eb453b8a761a664ff8025111a2b6229dc3b7176e009456c89a707af107c0fc83d6867b0cf44fa8c470d3227fc29d80251e3e2b646b88b368d3314ec34089671d9e23c4141453b8d0227d45bb930b25562b6462393a122f50cf619e868107ea1b642aa853a8343068407081a91e690ede0128ad9076e27fc4818e45166d1a5e630802515b221e462343b78ce6240c59b834f041e355c09791cd039a1a4c6309111234e43e41f583b68d230eec847467d8c8e31ea339c02515b109266be8a7d049119be79b802d18f511ce882894d1f1d0bb630c84748147279c34386ed0dd2172439b873b03e60c6c2398811014634d42f1810705d913ae21d84eb0a424b6c04c46618b0e44922e7c38702c21cb41c48661053a45e43a88df5206205ec79543898b9e3f3424d8fbd006612641c446618e5a3e92328d037132e074a2c6c58108f5137e26f880084bf007c9be423f90c61632119c6850bea293c15a83f7047e097c119463d8c7a2f7c32891b517c91946328864917b9194630380bc8c7b190405e463b96d2242c80280e082f3006c0bc439387260f2231acd231cee12a473d462f8dfa45c4094892c8c47074c0e7811d26a51846111802504c50fa64a28ec708a608d41f4426f9fca1be4137460f811e13ca301c23d004a29e228bc0cb0192105a074c0e920590f6e28b84e723b50da61ed83688bfb0f6c90445f99fa645c22f2c1ef1ddd177e99785c8827f1aac09f449d893a3ef42ef4335803a0cd22e7c49d093603343df45c18e321cba2d8ce831a4e129474044498892126a294ce831a4e12a474345278a52149c87845a79e1e34fc2528f0c8b4b00741b184548b1745ec5aa4585899a053437086de8b07499c39b457f8c46376a15fc2bf209d12de37984b6828721440a1457d806200741314579a0e6149483d45759e263c342508f0e8ae7459c08b8860844f089c4cf4111907e044425484af223515a651d8a3c8ac70924174455f98fa04b44194559852a186a2a8cbfb14ce320c8308c1e8a8b052c2f1453b97f63184623906d183d14c62fa87628a1f228428744e3988e04ec4ff44df80063b9c1678ef88893133422444d9826a261226ac0192332059a269c4cd0ad1133e11e938e89971c6437f84b78dee1bec9c5405580aa068a230c7931bca144220ac4151885104e3038c1908c2104a24fc67f0aa203846c3900a80b3016413143ad8e3a0d7c1d6414b92161c740a54147814a051a24ac01b005e11ec93c4473a4ee4f14070408b811638ca138c03106c209c481d4037899e00da237c6f30e4d0aee07b80ef1bad0996132920d057600da232c46508d32084107886b18c62a742a780b888cb3d9c374882110d6318c2a788fe88c7251c42344578e52063c2cf93b487af353c8bd43b7853248a212dc25904b646da054c679056a1a7c05480a3076e021c34888f9257a119406b84cb0cdd063e01283d7031e0f5c22b8e4f1f72451c58544579c9e244c4cd4451a2124d12217c025045e10bc228914716a22afa228d14713c510c6485871d01ae1cda217c025085e10c40c79147154910c6012842f277210c42288e0902761c943858c0288a32a8c7588aa48863262423189ca87f71c0c2b389bf17cd03661fd822f0e4203620c7d3b91c12063c394442fa7720fec117872108ba036220ac67b0439104e22e8bd287f7240c44343d794e21c921eac1050ab90f168b38117009a3fe21dcd0dd0db2154c10542e38c0e0b8a1dbc6010c750eae4478ad6831302040c443858112209a1c1c0f50fed0e061a0855886ff1c749ca4169911605a21bec2811c610dde0d8849486bb2fdc6f7435ba09a093a1a9c1d3023a3b8a1a5c6b70e7614cc41243439eb61cda197d2e90e49094e41087271341092e2b3824b0d46094a182c70312bd0b8e22e80bc857f3644252905084fb09f4423842e856f17b4307422f845e1c74394859f11aa271a147c7370a76178a134c0eb12750876442821d0d164c52130c40d0e75051e00e81470431096e472824e84b3083c44f425384963fe2127c20f056615d2125c4cd170108fe15a876c846717e402b869e845f1904384422b8cee38fa10dcc45185a122c5eb4207859e3a620fbc1f707c5077e7e9822a83774f0c06b415f882a20f20a5c81108261cea0a2c52f0e79050e11890e8827f17ec117412d983a31bc25e8c7c821b273c15f879a81af1ac435780e081ab19d495040c788124b3a05dc0bb16421c3c59b40bb8e221c4c63040b597c6093a038ca5b012a3052037c40b034d00ae06d80dd081623a2012c06f004a00ac1db8822805701bc322802500de0d6403890170056052438d8b691f9e0a944bd402b805601bc1348024805700941ac807117c202d447e806f0e0a1c6c568916b0dfa17ec4de82b12116094c2f98751202e18740158b691c3a2bfc5be8b350f52038407184e30b6e214449382312232416c7cd8fed223e433c28f81df0102) (q (ReplayFast.packedGroup 6 0x1f443f484ef03ce107a007c00b20e601a483d804909c641dc07e80fb20d63fec0079075010a010483e82fb0d760e0a020d07501f2367c271907720f60124020806b20e1010628d8041216501ae83a808501f63fec0ee80fd20d603e46cf806909c641dc02480cd019601ac83382f5126a0e0c30e86b90d6e04ac05e406b80ae41d407d8ffb01fa41ac07c8d9f09c641dc035803f05be1864308403f9b3e00fc81e406b887a021403484e320ee146c02480e3019a03240658cdb0e9a1d543dd80f30fb6495c248906f0a9a18742cc86b90d6e3d8439a86670031003e07d8ffb03ba03f4835806909c641dc28d804901c6003c3a6875524221eec3ed902d0756151c56d9067086e1394866907c801f03ec7fd81dd01fa41ac03484e320ee146c02480e319b601ac2a3854d15b6139435c907d0602419c17a902d001e47c41d54301a19a1ff43158300801f03f4835806901c603340078439247a41c4900805708850eae02484e320ee03f48358adb20fa146c071854709ca304c2a686b901f63fec0ee80f91b3e03340648cdb09221fc42cc861d1ec21ff483388690f1617542dc844d09b61bf4019871d02d901ae07d80f900d2138c83b851b01c61f4427e80fd20d6033466d82f905f60bd4837907d20ce19a403584dd0e6a0c02035c0f91b3e138c1ed90768017138c83b907b001601ac83a8447090639bc07c80fd1b3e41ac17d82f5075641f483387d5219a48441edc4ff07b5120e83d800b00d641d424187610fb60eac0d2d06b020e040c7fd81a51b3d120e83d800b00d641d422380c5091e367c081810120d63fec17d82f520fa419c866866909ca45fc3ca8483207a3bc409082231505123e0359075091e41ac0838ffb034b06940bd8ef0891f01241d587d50847484470c43ed836a3f420d2c07301920fb2035c4e320ee146c06481a50fa61f243ac806b20d603f408381031cde3fec274848308450fb63b58de680d7138c83b82f905ea41bc83383ed1cde01ac3ec907080d7123c49785b90b7606c40358fd087db03e407d8d9f1ff605ec6f387891de10f6e2259070834b0124271907701c6151c27484e71cde41c407e906b05f60fb2005c4e320ee41ec024800b1cde03e407e80fb1b3e41ac29d8adb075641f483a81a507b641c229dcd9f00c6138c83b851b01c61f4427ec4ef1bce130e48e8fd087570124271907715b61f0c83e400b89c641dc83d851b0092038c066807f00163d8403281e70fd21f442a384ed0755002e271907720f6146c02480e3019a032c062800b1ff604048238d9f20d600ec03c87cb0eaa13b43ed907115b60fb60d2907c84d3367c01d84e320ee146c02493aa801701fc271907720f6146c02480cb07da1f1c00a80630002002c6cf810320d61e4c83a84e904d2130c16382cf0596193c81e8e5520cd0fb602484e320ee038c3e8854709d2075e3c990748093138c83b80cd009241e425684a720e24574839404980920abc02480cd20fa075c1d5d15d20e1075e27190770a3a038c2578d9f020603e48358e6f0d7613b450e83ec8093138c83b80e3002641cc08180f9020201a428c84a120d639bc7fd907100fe01243ac83ab20fa0bec0eb923c875741ec081906b01f239bc02884e320ee04047fd80490eae485427e87610fb6146407181dd0a961ae41d544fd89c641dc06684e509d241d4221c441219a137423c90670c9e1864895903c809301441f684e509d241d4220804908ee161c77843ed8f2a0a5481e43ab89c641dc28c806908860eac83a404987da012430c903c8757014407c8e6f00fe04047fd810320d6038c14a903d008a0b3c1d5875701361e8494384e51de206c429e43ab8882138c0718cdb01e61fa483782f520ce433433487fd09fa2efc31586270c820eac22a444380a203e4737807f02023fec081906b09c641dc28c806901c603340658cdb09d210f414a903d008a1e54167875723f21f1c07982f5098641bc833864f0d6e2efc39a86412566110c2c644e3820a367c0848ffb03b303246f3817b03b1108e6f381d98ed63bc20ebc1d703b2107e7e8891d1ec10fb623c8e0b09ca120c77843e99ff6367c6f3817b0f3a3bc21f0c1d1054235021dbc19f23950e3640a8592867b00cc9ae8ff909b50ac64438bb916760fb45bc4027804e1a5a05dc2b10d6d009e0088703261621cc3264011804a2b6453383b7176e02ec4ff801109c60dbc05d89ff076e07fc5db4011876e2edc53380110646320c33e802515b2009c8f44011804a2b6453383b7176e02ec4ff801118f6009c7e24011867a307c0128ad912ce1a0c236824d071a08d412e887500210e3619e8c1f004a2b6453383b7176e02ec4ff86cd025e07fc1b7c42303810cf60128a67076e2edc05d89ff09ca384c0138c7b0c8e154215cc2a107d6253a154c5eb07d102ee339853b16ee3c7c154833d18e60fac63085650a762ddc4b38b3701760d3c1b783e307c223c40c2838d083e0ae41b8812f0d362bd220fc53b16ee32043379149183d0e3629d8b77056a21cc640807718f50dbe15483eb0dea1cea19ec3eb0a762ddc54592fc85530edc5db853b16ee0dbc639819f067a320c9248a67083e07e43e082a8867b0dbc639853b16ee0edc5db833d105e299c63d823d083e07e443a92c486df0dac34c8c1f0d4631ec1c68c83067a009c1b786e30c1a) (ReplayFast.packedGroup 6 0x2767b0800119b64c14012871d1bd2027408b8661042a367a04ec00101371ab408b8d9e80930b747f9400f808600548388e6f01d614e40058ffb0002336c0f68a1b02d6059c48e8ef1070e00c408781251fa206dc024907300d2013c6cf801302fa18f483c809b0b6e41ec00481e320ea02741d3906f001e0c241cb866307e9027675f84290ba1026e0f68167006600740b5872b1bd2184c093847a809f000408b404980163fec50d8ef11cde24747e881b703da059c087879320f6002483a4043802a41c4000811700163fec6cf8043008f41e4356817d14363bc2021c01520e20a7c30c805d1b3e010c0128e6f00163fec66d8acb1de205c47b0804720e6146402484e509d203a423c404980761f2a023c43f02ee163402440438a72002c7fd800119b6045c6cf8013053e12cc21f8e7120f216042c38ef102e23d840bb8048802b39bc075800109da005425084af20e6367c14a9167053640f4010906b059e1e54243875f20fa1eac17d832a802b39bc00a8d9f09da011c02187ca809318a424d40159cde0054010804f009240f2028c91f1ec1012627680eb053641ac3ca87610fb6387c83e848720e614642a340438a3641ea005c0010016367c0218f6102de4b5c7784043923a002c6cf800100864d3c77880011fa206cc92d8693207a39bc14d906b043e0e5483740438016367c02680158002459a005c00b00e607e40bd8ef1002a379a014c02502a1005608d8e0f0931002e03981f902fe41e483d817b1de2379c08d80ed19b61bd437c800b1cde00ec014838707460d7c1b083570cc241c4021804920e615e44c384c3007641ec0ee80ed036a13ac83a808d030a41bc01d907b00c60054028800fa0ce0bfc007405180fe0af418582c720fa025c18391f4809324747e881b509d6075a021c11b0cc241c401d8073103612bc3c9907722ea247483a84cd1fa206c4275402980e607e40bd8ef10ea2379a00acfd120de41ec00a907100b6161c0a9837906b220dc81e8437088200a4248907520ce1ef42dd8e270f92193c26340158872412c248400b80e607e40bf907902f63bc46f380ed00c606bc3a881f11fa202040fa906f01b6014c043907b03ba046c1c3835f06c20d5c370814d02a610dc0d8890f0b0e002c83382ff079a003c5b185bb20ea111c839857910361d2a007c3cd01021ed40c8400b85b60af2000c0c50192002c37a809b1ff6000473780f91b3e003c0d8817b07d23bc41ab80530b09003e00081231cdd000683d809b1ff6138c83b851b0092038c03f80e50a8e1f4c3e887d70eb21e1c007820301320004022803b002a40f46cf828d20d60c7c04e400f80863bc404d8ffb00a203240d881b5001d0396271907709da0394838404389c641dc83d809b1ff6146c02480e3008606e40d2907101ca4b8404c40e580a2138c83b80cd09ca13a47f490748137026c77881011b3e002c0b881771ec1026e028907b0f023f440f1800b0136089406480cb019a0d94737807f0202367c01d810720d6138c83b907b0a36012470c80e50e9e0be417d82f50eb241bc83e9067177e0f6415e8669058e1fbc83a409b8192032c06683651cde01fc0808d9f0076041c83584e320ee41ec28d804901c640f470c80e5059e1d3c17d82f50eb241f483387ef0136076483a405180161bec2dc85c9008206c400580c90252069c1af80511cde03e407d83e880a3002c02081b1025203240d383df20ce020c4ea906f05fe41ec0f480511b3e04047fd81b901e63bc2028c4e320ee41ec28d804900764fe2020c4e320ee41ec005804901c6048c737807f00823fec08081071b3e41ac031803b020605dc7b0826926ee3f440288223012e41bc377875684d3108c3bd42238202367c00589d5038608560b88ef082ef049448f4103a0f6002c0f181e703d23f447b0906f07464442020c1231cde138c83b907b0a36002c02480e3020641bc5de8f61034a41c40b78ef102ee010483c41a589da4b844974103a0f6138c83b81f9001603240d28203083641ac08181af9bce04940b341a5a0f6077427190770a361e0c3ee85d48247138c83b907b0a36002c07180f901fa03ec6cf906b1ff6018c0918bbd20de106c17c82030f0613bc261412381f603e46f340f3809a23b2074c44120e9014600586f90dea1bec0658cdb058e0b2c8d690668083009408f8660801f1ea47e8400ba0f6002c839800f1cde01447fd8101008209a483a40418202367c01d804109c641dc28d80490f96041c83581011b3e01fc03484e320ee146c02480e3019a032427284ed03b241c4833844105ea137432780e92402491491e8fc903c63d841fc8fd081d30b2c17a8069055644ac10a903d125a108c07481e303ce3f440918f6080a3010403f806909c641dc28d804901c603340ee81a5002a48f43e880f32402151c6cf84e509d213b4081907520e241ac0288442834b010427190770a3601240798d9f020641ac17c82f520de419c0d287d50fa647c43e48759044641d421e84e9264e148426085991fa216e47b083dd035d088e271907701c6032c33481d90f2a40f41118e5506160b1c1ee83ed0139076627284ed219a110483841a58092138c83b80e319b6151c2a684e509d21ae4180907481e701cc0fc81d8808341f402081a480d716e47f4404180fe01a427190770a36012407182fb15b6))))) (q (q (q (ReplayFast.packedGroup 6 0x28c0b1831b0a6601b420b40a38022267c326401780164adc083801724be07bc1e880a30e6e4c5c10940a383de002c299806d91a6084a00bc1070e761cf4379830f0b8e14cc00b403f902a04da008c647001600442e585c703d61bcc39d87cd00861cdc887819f02562742008c01100161cf439b86f30b92443c991806d007e040479b87bf09b900fe00580110e6e1bcc2e4899f004a0f24888803f0bb610aa04dc1c508cd00fe008873d00161cdc37985c9221e4c8c036803f00df3dbc7fc406d81be1df40cf8324807f00444cf88b28023191c29980110d6e197471f4017a56e28cc0b18d76802314cc96f86b11e6e240445986472521002e95b888b00de002c107820911e60314108885d01c23bbc39d873d0d521ac437985c9073e4cbc01984dd0022177410785b7016a1932008c06f0016083c445820910ba4adc479873d04220384358873b0de61724997803309ba1ba419b400b80de002c44585e10bc6004401f899f0e6e0d0c39e86f30816082c2e381a702ae318c0188017221a4c8c19e85b6807f00442f1806f111600fc0648c6300da468400b865480db0044445803f01922174065806f0bc6156c35b865d0bc20fd47a185b6807f00442f185e100de002c44592b7041623fc77786f30b8e172401f80db0d62055c8df858f0b6d00fe03792b7153a004401f92b700de0384005820b0022178c4459369253203e201fc9e71f761ada008c5e3002248a439d873d061e042c036401187e6178c037800b1206222c95b83eb0816082c2048af5021603fc00291ff039e48740c2803f133e3adc39b897b0dd20ea446482c115820a4c11780110146488c512809b1319028e56f8115079d026e5b5816115c900fe04d806f0016082c0028c63137e240c4458735007e25ec1fa888f0cba04a201fc5e3001601bc10580ff039e026c2e2800518c626fc0ce89030dfe23ac01f86fd003e0da204dc5e3001601bc10585e1021647fc45383c70b6d01be005888b01be033406e806f0bc614ac2a7852f01362172037cb6901ba002c481888b041e217429980d10e7a009437986e90bbe1ccc2138429006200748b489af003a00c430b82628017222c95b88730016047c03780a30b8e048c26b8f592072009412585b68247222c005811f00de171c95b80a30246257c374873b0e6e260c4798669067e178c07f929a823f21cc1f9915f024e171c95b886b0016066408f84091116240c0928af50fda001440889bf033a053c39887030491053e4af883882533d4426e4127a76a4adc435800b0332049419891ff0ace4002092c46f0fe9028e44580a32295048e445800b00de171c26e8033034e4cbc0648a97153a02e2037c6f30ade01bc39d400b8b92172c1a186ed0ada4534299800a823f48a40a28330822b1a342f788a70972194a089c533114d043e9168ade82072b3c4f88e451655031e0638a2080a7220c2b38ff900a64d1a07cc5530caa053c00bc35d002d03ce24585ce81e330e42d78bee81db1cec5de86fc81d7009455040e986be07da072c5f70c35031e3018b32818b084410480c716d2038205fc0d70e7902de3a890d10b1d02c63a890d10329027678189c4802b073c3e080ff0029026e39b825b00db1bcc12940698d26188a032c2570465016e54d8b4e80af061465e405380a604740e3814c80a3017423c404f93d2122c4e4404d81560f842274035806a00841314047854a010e39b831b0e7500fe0a981d2802b141c1b690368027191c05e400f81ae2942005c95f09b900260268025029900060058ffb0002367c023800920ee002c2ed8ffa8003002483b800b1ff6176c83c800920ee002c7fd80011182459c778801d02e60142004c0150012002c7fd8cdb0026013c6cf8057000200540058ffb0026084c02180b7017e106466d8009009e003c83982c70e6632e4172906b065200fa009c0090d26003c839800b1ff607b47b0907b0b3214e4009863c80870054004800b1ff6336c104804f1b3e010c02bd22502aa3bc400e817102ce3d82021ccdb001200540278d9f01e2106400790730a3201a465c8733207a0b841728042809f175c8a5921e8093240c0b54043a0d6470483340158012002c7fd80151b3e03c40e28fd1001e41cc28c80690002336c83d873303c6010c83880570ea6142485b80b1007e41ac1709211205a419a021c00900163fec0e28fd103923bc400a8d9f20f6078c0b88f6103da00f400785390026044c0409073087203c428c807924a61f2c5c3875505e6139c4ed87db06ca41d42a685330d2a41f200ac6930011003e0048693001214e40058ffb1b3e003c00a8ef10f2648948e1877e802b367c007907100163fec0b88f6103da05dc48f803319b605ac25b84af0936411405e400f8012002c7fd8cdb001e3bc40b88f6103da05dc0b584b70c523f32007c8030efd002600a9071001203748ae800f00863d8483d853920e6004c2cc863c8087005402790708013003c00a90710002026c00a90710086003c04e8f6100ca39bc075800b1ff6000466d81171b3e05c4778805b009241bc062821300da06c47e8873320f6045428d8009191241d483384410cc60c2416e85950581031666d800100163fec00a90710086003c04e8f61022e367c0b88ef10092161c7d5802880930c34214925f004a01b433087330062047c3b3804907cd) (q (ReplayFast.packedGroup 6 0x47e14c85ec822716cc0894115804a016a089c5ab0c7904462138212821b036c777410782723c1207dc025156903b63b891d881c719ec02340df801222da02dc05b15bd036e0f985fc81a3085c0c6409b8df6043204bc7c509c101be33a866a80a72e341918a40808f23dc22e85e70439010e38a82608083430c7c24029a26e0a5c63540178e5a36fa008c48b0b52173a005c3eb234d00260048eb7001628d400b80288017002c004871b256e2da40238bc90022010427d81d2808300240058eb70d6a46843e78b69256e19540f98af4802300240088a9f114e16da005c0090c8200940048eb7001628d40a880178e06159c959400b8016005c0088009153e2f2402085670b6d002e00b8121004a002438d800b114e172c0a8819f1425010601280091d6e1ad48d087cf0e36002c95b85c903e61f344088e5900a5005e00b80298022080400440178012468475b86b512164adc78f802910222fe40d880bd137e18ec07f8105153e176c00b80e3070e004401287cf0e36187400585b90e06159c4538587111e03b4a00879307260e843a2804110aa16c47b482f700fe077413691dd0f2214943ac8dd304e6426a014c0250012178c5e4839f0b42054200bc1070216178a008c64500134adc00485e30052010c38a8eef25be005c2ad891903e6004200bc04300121784396804300124b7c2f192b71dde00a41138097002e01bc07081050dfe1c5400c90f8812f07cc268936880df00242f180290de2255404b4043804a01bc00485e30052005c2f0800b256e026c485871d1e3615140308043137e038408285b70e06159c2d088a71ff2223c31783930281026e04d802500160f2400480170bc20a242db871721f1026e012800b079201bc00b80090bc6178495b86cb0c9a16dc04d9041114e3fe403084f725060ec414f409b819216dc2d088a71ff207cc8df9299074901be03787370de6171c4cf80090bc600a400b85e1001619342db83731f762402037c99f2376002c39e87370de6172488785c70012178c01480170bc24c8c03785b680e329144ab8a62807301c44f440298a5614bc2d14017802e00e42b38028807300e44aa8017146a026c37f82768137026c01c85c70cba4aac00b800900160dcc4aa812112f605346a1864c8137002c01c8373133e46ec39b873d0de6172488793230c9900e600485e300723eec2a780970de61ba427c409780861adc39b4039802e00242f180970e6e14bc01c8654812f178c37985c7004a014e2668dee8073002439d80430e6e07cc1c286b6802f00242f180170de61ba498b85c70a5613e41d4803900a600242f186f30b8e14ac81492b70e6a0a0c549834a80a7002c86d8ebc8073178c295800b06e6197486d855c802f00242f180430e6e14bc00b85c70b9240a41c2828f0cba1ccc7a187010c99005e00485e30e6e14bc021873b03621784460812100164adc37686f70df6159c3b9801703e6071c0cf8733070a204403080e10f9a0a3c5a680e30c9e19dc32f929b017a16dc0128651246a00e41df88550b620afc49980970eae48548958db0802f1bb400485e30e6e14bc02185cb00223bac147401180160dcc7dd865480134adc0088009038617242e586f301a2011a004c0110242002c00b800915f21bcc2ef4009802200940908add00a61bcc2e390530022005c04d802502420024005859f0bb60f240a8866102d217b4326822f0c7a2c0c55089c903022e32029c011004a048400588dd00861cdc3be81510cc205a41fd80530d6d026e4758028802f00444858f1f02ae16840144011a56e0044454871d1e3e005c04d8047146a16dc2b383fb111e177c4f380b52331026e0088017237622a408985b6802f004438e91bb1e3e242c95b80170d5e011c42e865d1e85005e00888a90e3a010c2ed8f1b23763c7c3258a390d6e067429985cb0b8e071437d801717860efc1be903a802f3d0c8dd871d00861adc29985c70df6242c4548f1f147206740b38515077a1cb481d8e6904520a04174933d0b8e1bec0d888eb0dfe167c2dc84e51e6e143405e818b08aa15fc294803901321d5c3e387dd0baa079c1218d6b1f09004600b80110dfe466c4cf40118016005c1b988870022009401380db03de03ec39b81110de61ba42e385c90126414c28b925f082e037c18b821301360f240d880010a4e3bfc67186211ebe240473490ed1d06438c3d681a481f7036c07d8016822307bc012800b06e6221c39b86f30dd2171c2e4809320a64444887925f082e037c1e4809b261611cc0998a5a81f707bc012800b110e4adc18d8283082e0f240b48f0301f332d48cd40db804a002c00b8373256e1cec39e86f30dd21a9c35485c70b920a94049932f00663bfc26e40a3804a0f2200bc0171dde0044326406d9e06063c40c40178022005c00581ef00da0334071820d1d96042408080fb0a2e28d47a5816d0c9a1bfc38a88eb133e0ef411380bd1c9a193c4f3895521b211d437e827505fa044439690d301460f7433485ca8147079c2dc80a30b8a37fc06d80f9080a146c22c8e9710960b2c4bb40f99bfe17543ef878b0ef21da417a8fdb0c6a3f6477e40db83ce14942cc85d50ba61f8417a91f1109612342548db281471ebc3bb85d50fc21f7c3c592110f921da417b82f514de18d44258221098a24ac857839d1b6d01b60f7800b256e) (ReplayFast.packedGroup 6 0x5945cc8b7f12ae2e3a0b2c15b0c922e7a0aec645173e056e7278ae882af19245cc40e588d603920aad0a52725054e0c28e04829f1a0c849406d80da05920a6c06d23e503d620e8b8c81cf01b42fa8323083a1b440ed89390c7a1b0c6358e9f01ea14fc3458307182a48f499189050a621d6415084b918aa44dc169823501ce2c746808c2e82870c8c0a1806d0bea0c8c20e86d103b624fc49c86c318d63a7c07a853f0d160c1c60a923d264609943ac82a116d644dc16980e72455050e361825d0c7a0fdc2a084711829050639685ec826f1b2c4cf4133a8023f4c16241218c96005a07cc01701f22eaa083c1ff13c103e606c8715002e192462683c70c8a240c63483bd164612d4583401781f2009456680d9002e041c61b40f981f2005c090813301b230949aa8c350cb222ea090c12101b2041e22f8106826704cc09b8121804a036422f887f024104de099813701b2117c43f864514b904de5ae80d8826735bc52440f9802e03e406c802502662e5c5448b5d145904ce0128133156229243228a5f186504ce06c8025026635fc55e4133a2a2167c06c857b01b208f46bf8a5481f303e45d791510b3e036400b8c3708be2d9c2bb40f9802e04cc07c80d9172e35fc5d040f9802e181c6f080f91bc204dc43c8b16826f036422f91510b3e005c3038d3322a21c5425a868f08ea230c0b089e1078e25aa099c0d9004a2a248a883c70c8a0ce42cf8ac923fe1a3c0998136802f005c01285b510de238a090c6451591005e28083c7077e005c0a080d90e2a16d4322829305320ef40a181210116271a0a1cba115da00445d64121824212cc89e8930824304841918a55143203cc52e4121a1aa12a43614017877e0a7439683c702821c5406c8645050e0a6425a83bd0286191438a80d9096a0ef46278b171742425c1208239002e05343d28d5f0242188435e414d82e6355a00bc06d1c9a35946fa8da9002e056c0ae8489090a099c19341438b5235946fa816109162c920a0c5b522c6036462985a9077e191459480f318e104a606580cd0db9036643180d917dd005e00b8dc8824f222449982cd2091045638186ff0b6d044e3f5837b0be1018639e80610bc503e65e78c3108ae30e41e386451866297c524908f0672425c11a9151165a1a1c602847508ba15042ed90e681bb083c435811516f6001402d80f907ea044c06e81970029044e08a8b7b10d620841078112822b049c07c8114824f319c05c83eb071e240c59e40b990d6083c219810b10422a740a283f50daa02e2089c4030e7a018496140f9989604e407c917b16f503e6625836b276a167c1078631033e067488940d5a046068204dc85b049d01fe3db807e8127255c0134085a12e190c01340838e3e09e49ca4081906601fa026c12f009901fe320802680fb2ab44ca8095141d01b6036807182261ca2036c02509e23d0c03888c500da20a4040807f03fe06f2036c09b00da215c03888c500fe020c4b289730c8e256423f809280db026c036807d076e02144b6407d813601f2042c09b1c0221cc4ac407d80fa2522036c09b00d901f604d8081010a01f2053cfe5056a0d9c1f28411001d026e37f809b0e6501c6038800509e23d0a03ec0a70b8501c6049836b09e21ccc3988703124601c4414808100fe06fc955887a80e301f4040808301aa03e4012887b024e25b44af86eb00e2445c33d82b508c5049e0938e0112b1049e43980f990ae03e44b680d5004a21ec0408ee1080622aa07cc85704562564012890310f63d8c44a40d5a4520c7403f808306720b4c42b40a78aca24f204dc02509e101b6012806d10f5024e012887a80e348ac455406d909e22aa01bc6790a16144c053803680b301bc7e1840107fe192c02c8db50e8d016603783fd00e21a9490186471f8610041a384190d72190c06a867f0d021b14059806d0126097c96b8059135d024e32384490136024c29b827d1f7e0ada04dc11722ce15cc7fc801f013501b6734815100da11d47808f131e32000c78689530a3a13b431b40d58c8e0fd436c815100da03e2038d2030c8e19d41fa864b02a201b4093406f868e04a490180d50c96154c2aa855b00de10949718561070101be0948647120602f432192030cea0d1c36585530aaa156c037829525064b5c217802700e2176c2c8814280e3459c00f842f25ae02cc05e842d22722acc1e2806d09be01c2037c347025219d4321864700de1b2c2aa8141053e114417385db12b90506481826b0cda1bac3994129920604a2095c8510b6e3c52094c64b028204a4323920302561c0c0368cb48257480c3258647017a392c0a0895d0252190c1a384190d7208441048049085605342ed82bb26161204963851b025611242f681830a5201fc0a782f3065a1eac7e485ad1ab5053e1a3849f221211449d6412b80da363c6a5847522b614d4095414d9e023dd40b88dbe8253190c32389031f86480c1a3825f02a226bc84c8991025201620a0c95d0d26040408b8bc5052a1a4c701810122ce007c16181172416192c32380bd068e480c2178141029a283c5228a6309b21174786414d9112137c09a9008828328044c28dad136104de5578bfd131504ce6bf8957154504ae33f922682531a041a0856925c500de0468036824f32d4399412589b2283a091c161091616a41c48fa50ea23caa090c4b304a1))) (q (ReplayFast.packedGroup 6 0x1465081150e021bfc01a864d0c3a01fc3168633013e1c0c03885af0b5230ba04fc52d00c601046798d1519c203bc17d80d100ce1e449098caf0f9203fc9db93a70aba344468384e5001a148c672814d03aa150a03fc00500821c04381807f013e0292053c287192902966798d0b094a341c23a8505195e33fc033828719c1027e00280410e021bfc3818731096212ac6818ced08ea14141788cab01030b3c1cc407f991a334c2558cd680a7335c258915d19a100d6149828100fe33dc64a80630082339c07787010e061c1400082f71ce20bb4002898f19f2139427b8053095600d467d803b19fe0b1c28f85db23f233240fd81fd12d101fe64a86ff0e0600142588b3880a733dc2828ca880831bfc38188510b6e0102021c0710461010614c8cfe805333f42548cf8800b218c00240138d264b5c0e9400580e203ac05e8873002608fc0028b8d1482258c5208005002608fc02980a5046a010c5c6802917fe010403f8b54808300145c68013047e29040218053013e04bc052823500522ffc02089c9258a17fc04040a5802608fc0028b8d2432492416882b916a9027e1ba8a410b1601044e4823500862f2c0028b8d002608fc6ab837116061b944b88d9d17de06148a4802917fd010e79b80bc808322345aa8e451e3e2c0a002c005154201044e489031c8a2c0a020c041045602f2020cbff10da2d54009823f11de02f400488731e6e2fbc5208bcb0bfe026c04782a305a613cc3db869d229d00de32280370c96010410d8c2d188a1c3c2f4809e8083010434780bd006e010c1718413180617a4245870f013f429c312404390fe302430489450bce1052020c0250c9602f401b809d0c8a160c021809f1082029411e804108ea16f48714041806e191452685e9001204844338a47013a160c37f80250082285c485814b014e059c26a876b0b4a10c433c8f0f236225da053c70f0dfe029c7c280d5069a1b9a020c38702c20102052c645004a106455c8a0901f60c8c2f490bf0c120a6c1c6810b08a6047a04fc09d0c8a160c05e802520a20a5401a857d131e48d42d38dd30bda176c0bd87448087086c6b78b2e806f01c462086450c9630fc61d80711882027405e809f0b06029401b8c070a82429c35e403780e2310405e8c2709160efc0128f85013a09c448b86ff1206010c2e0800918621ae40a580a701aa0d7c0868b5b1fc6061c4ec914b14960c8c3db90bf187a0e3407e8037041a2b2c0e540d5817a027470782891ba617b40b887f31e1d029e05e809d06c6169453d83ae814b00246188071188230ec05e809f184e1594245870f077e17042cf81590b39027e58680bd187601c4620809d184e160c25a848b0b5205840798f84801f0ad433d809f05de436419d8255001e09bc04680a6801f0ad433d809f05de095486c833b0112003a04fc087013e0294053800f8336065c007409d942a01de0128715017e01dc5568ac5013a41b4550407780ee1ba47b340bf942a035405f807681ab035443c809c821f0d3c5f581610722187c2ce40d58e2a002453a871b004e1c743838b211bfa316a03bc09d0012043c38a871d110e035453a870710f22c84632807718b5043e38a871d110e035404e802515aa3f1c1e740d58c8e002401287150e3a1c6c0138a7501aa321402d92e51679035600487150e36009c323802501aa2b3c08783cf1e6e22d455640d580121c5438d80270e3a03544488b2b21423cdc58440d580121c5453a871b004e02741a78ec3018f21e4632409d8e2a1c6c04e8647142a009c6178c4b018e312432c8bd8818f027405fc6e9101902be00f813c813b002401287150e3a1c6c3838a15004e29d455d8b151bfa3102048c01f258501462f485ef18f900e60ef8318803f3dec107801f00e2002402c840304224e6c01286f5218246043d481a9003a00cc05784e100a23c0c04e803901aa35440a2847d07862ab460a8879181d00e603881e5035a00e2028c009035200c41fa863f0e7a1a1488a401f8e2a3dec4cf91511dde109c2ed890324be191402c864b044e14d4028864500b2192c11380cd01a61c543248eef1206497c3499167003e007401083130ac61a247a140518e2a192405e86ff004a17b4884935b00a226ba02cc0590d5639740624059842201642138091041202fa04bcb33018e425a02cc025012e059402c864c82cb1c547bd821112064d542cd919f11fd025e108890302d2002410481bb26460594482826b0c32110414f8429012d059699185f50cee0b640b2824d271244e439e41698bea045c0b441279112049c1648e7c82d319dc2ac41658cee3cea0aec0ff02870d4c0e7413f88160eca07ac20f1042018491440e796d21c6c2ab88fe81cb115c19740458e3604fa014c3f7064610640148c6b0d16241422080f507d6002404b402987ee114c19185f501ca139458e8c6b0d861a2c28e93230ec600a415082d3008a0c8c345932305420b4c48284b914ea050c8c580e68287248461c92490da2170c18391ea81cb00941fb8453064603948c38e9f155a303c8c5814281cb19dc0728c6b0d162414004924907d6025a0adc6611799055e0ad8043808619145cd404382b6055c021815b80e22e7a021c15b008600945428b4106a200245ca8afd255d056e0b28b9902b62e7c0b4815d173600943478a8514be28a20b4c15d1736) (q (ReplayFast.packedGroup 6 0x38a017c0eb003601e400d80090e2a16d406a80051e2e050423a805d066a1a1c28740198e2a430c48580188037022c19d808b00360a648b1401b8116006c06980d8803700142da80d9003600bc0bc849701de11dc0a0855d0d9e267a077c68710e61252071c0250b6a0544861872d21f103664cf87150e7601b4343887301b2058c1b685e281b3267c2978535053616d423a81410009022e00487150116038c17480f1138e1cec4cf92df000a16d4077919f0a5e14d406c85e3076a3dec1ee877d1e2e074423a92d7028103be04580e30e2a0ba407889c70b6a4b7c4cf873b001203bc2b0815f0bc610441b680d91a3e1d7494b855d0002144408b921a806f16d401b815681e3192c32280cd26aa089a077c0e10a864792071c64b01c6014c2da864901ca00143498475028203ae32283bc81cb03fc4d5855c81c7022c47140c18c921c547a189c70bba140c7df4047808e2e9c32580e2808f038c0028025150e011c5c880e5174603ac515823d1ec60ccc57580c102ad03ae34780e2808f03945d18025150e001422e8945174a3484023867b1455039632480e380e22ea2026d21922f608d4026403980120032000c0010071008e000802281b3000409940d5800217e2068c00106b5030e000828a817b00043f1401980020062056c0010e7d029e0008f66814b000482a409f800247b204dc00124950266000930a81030004779407f8002214a03cc001197101ce0008ce280db0004399406780021bf201fc9a50e2627a201ecac5026a27a201dc00501ca3ffc39140218002257a006c03b004a00340108ac6801b0484006403b801a048401e803b004200fc006812101b231342d4800d0242140432280f318d100fe00681211f5e30c201ec00d0c92313400680c110f230c2010c649001b3c2c06c803d001a31bc63b8067182e1174010894501c631d201ec067182e0034637845d000200346379055128a31d2010c025159e003401e8c6e801b00343428067182e008463a85f505b2191c0028453043a31da010c021001a190401382570d0a1a3493482a1103e0baa006ca610c8e31dc0068bb10646019c60b8e9f01b1003601f864700ce252c006809b00da4da407f825a80db21ac006403f80ce02bc0368b2b14c2019c60b864718ee03642a0800d17620c8c62a80b1014605847c48f75021600fa036c22b1b161c741c5939480cf019c79b8001004a452c5308acf18de297c7bb8027000e31d2033c001001a1cfc79b8c6e80af1504002404180023bfa006c00d01b1005e2ec805711310036000801700ce01cc09a8041001a31bc03c807f00da305c985845d18ee45ec74f894516de0c741238c7480db01fc34383f500d901fe00b8041001a31bc0338073026a4194530407980ce01cc09a8d62801b019c03981351ac6000400680170082019c5d881ff00e604d4036802500f2305c0e0809525a6298203cc4d308da1a0c3668b1d07ee21cc0564073804a005c039406d802e0094036807380822b3a036c067004a0ddc00b807101e2346461c4067802e27c4020c5970e45005e020801713c216a40068645093a27b424590ef0b9e267200bc04100ce191473581350c96192400b8b23189a048c6344041808201b42da807303fe275c3248d7f13d501ce325864901f101b600681071741010603385b5008200940a8800d0e5a3b5c3be85db00da34fc3c79169018615d2036c07324de45746a540678c9600943248017158d018e1af899280a700048a54041826a04e44eb400d9206003201ed1f714c10036038800d004a040a010c64718ed003600690c30242008401dc649164500860908715000a058432283c70c9231a42c1822c801b009455e8b171c8a2782000c9ad00020a740064001801a00840208ce70e021bfc14a864d199e0a2430e800100ce1a4c65440218d96003401d8cf9090e00848b485e2807700340028cfd094233dc3c785e2801b00343748eb91fbe003402087310db21bfc3818005055e00ec2db93be80773f7c029402980e24ef2006c005007600a400687010dfe1c0c01e8c9d191e018c64b806d191a193430e8067190e4e9c64c84a70b6e327a036c03d275d018e006803d193a12b4029c115193d00f6006803d00a634140314053801a00f40298d090956018e08a8d1280a71c043818475001a00a466f803b0e6210fc9d3898f23c632b466a861d00cd00f625484b3095e1bfc381803d0b6e341a01ec6ff0e0600f42db8d0a807b1c0c38084750e62014a01dc041001a33c4649802919b24eec01e874f0eb21d34031804119ce00ec6598171197647bc674830300da33d201dc0410e021c0c3828a7d02a206c403c8ca7007624bc04c8ceb09ca2db203cc7030e0a054402091070392046c6638175197500f602087010e061c142258ceb00fe1d9470c8079199a329c01e8cb319ce044c53e815101562db203fc041089633ac38087030e6212a423a8ced00a74e9c230402980521c0437f864c8053029c0068633050e00a4002403580e2009a006cca1006a010438086ff000a0454326861d00a6324c64f8c8d00fe325c2518c990a5a18b43198ca3191e4ecc0338791190e1f2407f93b70aba326c272800d192215842f0407f991a327c0208c93000a1c0437f87030e6211d428282f10102321a029c7010dfe00d408a864d0c3a001403f852d00a6) (ReplayFast.packedGroup 6 0x2ee432380b900e2008c632802717722de41f58407071e2cea013c07100ba191c642802714d2008c5bc832300be4e4459d405d80e2008c5bc8025079e009c5348e430015009e0388009001a00941e7802316f20d444b7801b00ba21cc5dc800b07ae0ac431d8c6511ae009a011c023013221cc033402380e221b45dc896f14d201bc1f580750016019c011859f081e104416a86f50e8e177203ac0710c8e4924642406f80e221b45dc8025079e01b4037805f16760d3c39d83710de601dc09786150b1d01be0388a69004a0f3c0058f6300762cea033c071004a0f3c78f8b3b001625bc03680ad18421a246ab812f00ce2da40138cc310fe377c7668c4880cf019c208840f046d019e452873d0f9e02ea02fc71d00e221cc3238a6917ea321202ec0c902510156190931a80a32da4802890b001218ec152805c807701b46c5840d06fe0e2c01bc65f1fad006e439833924520fac4b583c7041e1a4402988210832001401d800b00124b0c2058409003204a40708b690125006660a8b57071e2c2200bc3c7032500460ff813506dd002e0128ad5002227e409a8037002200640128ad513f204d40058017176900660128ad5002201444fc4011804a2b5400c8b750022006c005805f113a2ccc1a7805518b6469c1f5888080bf028c38e835f081a055202ac01916ea002c02a8f1f01450156012800900322dd40088c7d00821ffc62d812d075a2ccc0588ec4803700645ba8009001a06c40128ad5003631047d78f1f16650066004800d0362009456a80190036017a00cc01918fe316c0058bb5151a2ccc38e805480bb028462f405580162ed45fa8a628033316c0058bb512b62a342648b328017002c02e846513f1002e00c800b00ba27e200cc05d13f2106402a801918b501760128ad51206014200cc02515aa006443c8c40803300445ba8903166600641c783eb0171006600c8675004a2b5402e83f5017d017600c83470cea1a8404c83b90c71006600c809900b900664fc8019004a01bc0128ad5077601467228b328033006400f83472585006e4fc801b000a316c2b28053183a014404c8c7f0a82004460e85b918fa04b48a4815309e5014660e80050b72256c0a380510432023c4fa802118fe04b44324051806204c200dc12f1aae01445998f1f16e9002e00d841900ce2ccc0128ad5069e002409f80d118b6002c914406792062ed202ec04100b9017e004809d0796256c02f8bb500ce0264010805318fe157c09f802702522a72033c20f10d61cec3fa815d0415017e04e8419218a009456a83d71769017620c8055976a256c107806d0d12081402e805516e901762018a3f258501565da806d0d120814004802515aa31f453183cb04b60d2478483eb20410146097814922f62b5201bd17b16e9006e2018053003e213200cc02515aa240c59980a70012003462d85651462009c02892888023003c5318011176a006c1f592490031006e0368a950e7500660528c7e8023100c0128ad51ef61bd405f895107e9000632480190bc60024008872d0b6a1c5401b86450002192c4cf82af0e760064002801b004a2f0c02a81410d2604040bc85e502c6035c81c86db1e8501563c7829f01aa4d1201bc3bf133e015431386f900221c541578019000a16d43248271006e0a240a0844508ea181432d8665017900de02a86f9121600442da8715075e383c3b58335006d015600887150e7600642da801b0012009402a83bf0c9619241388335268a030c2f183a10f1e2f0c14f4055804a1c5400885b50032267c02a83bf006f004400c80050e2a1cec4cf82af028205e4349801b1e3e009420392df0b6a15d414a829b00ba049c4bb894320721924286827f006e04e4503405d8f46132c04d4055800a29f40408487224a4d4c0a0401980aa04dc0048019002216d40128a7d22d605444cf852f25be1c5439d85db003610447a183f1002a204406d80670cb6089c2f9868880ab006400885b5133e1c5401281510a5e176c02a811d002a01b202ac02502a21cec00491070285006602a80110032176c0e9864b01c90156008871500321cec96f85db00f2072c03d8089102100be41088ff01fe473200cc011133e14bc38a85db16be19141138019014e0f5200cc0110e2a176c5af899f0a5e006c3968645044e1cec02a802f0c02006487c40558a5e042c1058074805f004438a85db16be267c2978025003616d439682af005e1914113864925be1cec002800910aa169c960897700ba00742b88055053e017c000814b01c9015602a85b1059636c493183d9013d01760d185b105960b3c6d88611057d00be38a80110bb62d7c4cf852f0b6a19243228475014e089a008c0c122c6006c02e80050c9619141df829901d600bc5328a1f0022296203cc50700d900be01780790116021c471405da14e4ac401780eb00b9022e076808b01a6364c1678d2881a7034c1678d31094634aa069cd9509463662045c08b09621294103905e8117282c2559057059e3a42017c29d22c5006e00d802f00f30a4c8b1405d848a0012017c01b052a006c12b85b5004a006c01785db00f244fc0a880090e2a03ac4cf852f000a022c39686cb00ba15740858435006e034c78f90c321f1034e54c83c108b61d142d3817b1ba101760178025003616d42ed8079227e1a1c24a805c8117014c23a405d8296)))) (q (q (ReplayFast.packedGroup 6 0x4dbc18a878c8007029c02c85e3003a02444818001004a001400180290159000e0028001003600644818027003a02448d0803926d204841cd8807005200740488039003200fc00d8001004a001400f807d01720fac00181870ea2097c13d8e46803300749148019045602a4017401988d2000401980dd0046007491483eb23fe0eec01c8091005e1c6c01a90a1003100be205886b00da083c3fa8015005e0474027403f800200fa00dc001003a009400d800500a6378404880288037006c09440739e6e025c01a404b82a204aa014c10d06e1007600e834506722da410587ce803b0d1c000806d023201b41a28339068e012c05990b701620074014404b80020d141a3804b007e02c415980298052013e01c80f50806047a025c90300020ce40128005013206c448180010672001403a804b012a045a025c1b1000a000419c890300e6027403a804b004a01b401c80350006133405a80d7012e19dc224804e816b00146ab4075804a01f405680e1000605843a8807480e706c4481800106720094039807d015a038425a816100eb0a6471a40738362012c19c8001004a01b401c8035000a240c08b8095000613344dd8d57012e19dc027c1250046048c25e8e94809700044818e4501c900fe012800500c6240c6ab805e802f355c03c40058002009400b800501f5005e481812f239a083c2f1801b00da141c02581cd000a444400b90f88067083c03985e2800b00cc097803f0b1e15ac379812f000a3dec024c0df039900fe2f1812f000a473400d8f988067083c002c60b025e0094013803901f200fc0318903015a0014011804f0206012401a802b00ea00cc7a280b88067182c011868d00c6013c01c84031faa4dbc8e388b5003a00cc2c780d311f211b4150811280eb1a3401c860b069a0d5405c91812182471c15088b50b1e034c236811280930014024404f8072182c0298126809300e43058063146202e407880c5004600f444d80d301ce178a002c60b015a018c01c800514623cb45e080b8800b182c01a803d015a058438980390aca0014092859c807f182c0978025007a00e42b281351206017c01f816101fa002c4398005020601248d0810f0069012643990410c16240c01c8023016a030409184bd00921c6c5188b59096a01d41518f708093182c01280350056112402780491f4103f630581351206017c012803d01fa3d8c08140fd8c1600e41829129004502de03380fd0131010609880bb016e010409b854f18c603c407388f5006a3ef40708133024a407209bc131017604a400fc903015a034c09c8137003e02e2099c0f11206031439e80ad006a03848bc926702c204947c84041826202ec09481330bc6019c79b80a70082002c02d83cf01e2493406280348267034c03e85e30fca04f402b8132827b3a3c2138e86816f04a409880bb03f203c448180ad0272034c6318a9d0bc6178401a854f11fe23d407085b71f7a04940b08f91015211b405b4139920602b4033806309ca025409b80b91e4e100c961911101c207840b08e36826f00e494f8062826304c4099c02700b504c60948067025b31ac345926b0e7904a601c805300c6049e00480b9030e034c01083cf09760382002c5a9000904962458004824716e427041218b7206aa08fc5b9236d00362e6800c819f067c00640b180360962015c027005502a6013915e80cb176c4e34029819e216a004c05301a600a4011802700b600240068065214200d2032c0d30052008c004800d097a0194153800a80cb01c4069802700b600a4011868d001222d400640298152234433d8065006a002c43f83f5005102a6468803510e602a4984800a80c301c4005403b8176019c07880270076016c05880e1015a028c3688161083a07e47ba83eb0e86018208dc6851d6e002c01a868d0a91045e6ab80d6822b034c52f80d4822747840054081804a002c04d80811c8603c2086c351069e021204cc0671aae01ea013c0410132000408686470016009406980d5047a009a086c009001a0004323800b021a1a2c35086c10045043600086470016001439b871b12ae00d2085c05f1ec602f2083c3231d3e0012038c641006900660388018801701c4005403f80e200fa04bc071012d00f6038803c80fb01c403e40dd80e20372081c0710249013e038804e820301c484640ff80e2283207ec07109b103ee0388f0281f301c424940f380e22432078c07110f903be038889681db01c44ba40eb80e2231a074c07118cd03960388b2081c701c45b540e180e22b1206dc071168503660388c0e81af01c458440d580e22912069c071155903460388c14819301c45c940c780e2308a061c0711211030603889d2817f01c450140bd80e2261205dc071151d02e60388a80815b01c453c40a580e22bc2050c07114d5027e0388a2e813701c442c409380e22d5a045c071144902260388b7a810b01c4572408180e222b203dc071144101e60388b3c80ef01c44db407580e226c2037c07114b5019e0388a0e80c701c44ca405f80e2269202ec071005a3cdc005402380e2008c5dc890300b9009e03880848047009c02f840d0e3a008c0048063050e03a202fc07100bb2cec0118a01004a39141e7402780e2008c5008009001a2de40c38025079e0d4476f83d3134e2cea011c0710046312401280c7079d008e038805d004e) (q (ReplayFast.packedGroup 5 0x468401a811505c621fa006c009004a08ac005917b243208f40814009807200cc0128015001e018c001800d004a002400f8066801f00540198009001a003c05e80c1015e041c03b400f801a003c038800d1e3e00a401180150d1a17bc45a8018802b00cc0068027004a03b4063805b01d202fc2b280291e3e008c03c9149069e061476180350e360052019c00d1e3e000c0128033017600940d881308067000c0048e4500f60044052400d8126002404580270112000c08380da8013008400480930046009c0448039097a20cc01a871b0c823df400540098046003478f8025001200cc0138016806700940048d5701ae00e425e803710661a2c75b8034801b00cc0118f1f001a0094004803907ea1a1400585eb007a04d42b2928900bd00ce01c800d004a00240118f1f00da1a140058033097a00ea019c033022d00ee76a809d0e6d00de25e802509ea0022019c0d902760302018c70f1d5500be38e8039086217d41fb80cb019a083403588df0ce20a440188048800b08ac0028022805b1c6c01a402b8056000c05d402b80ce04b402d401580da271c5b48af70bb60052014c22b001d00768bd9223025e06142dd860f0395003e012806d0026002c0068027005200ac0078003003a002a015cd8b081a00da00ec01d23ee0074006801f81760c8c01d401d801a007400f800b005a00a6013868900d9007e01c800d00de159400e80230136191c050806d1e6e035425e91491066061401a87cf1d6e2bdc5b484110d66042400a401d801a00e401280670456002c03785651e3e468403d8ddf0069004e006867900b9003e03c805b01fe0ab2006c00d1b160a8438e840d10e6002c00786c70e710036029801d004a0024439800d0822100c013800b014605ac00f80290c9a00ac2ed801280572bdc043808d04fe03ca014c5890de61bec6c289c68027028c0148105002500a687c92f7025e0b8c08b401f8146009400f92831f7e4d74054806502b6271a00fc0271f7e2bdc326401d804a002401c800d0822003c422809d0e6e1a2c00e820d0d6600d445a80d71f5e036200ec00d0806028c04e8737004a01b443985e30a5e010c23a8069002a444497b400d80a62294150800f004a0024439800b003a033c1f186fb0019007600582a10bd6365c25e801981ae449c068400f801e008a006cf410019001634680708007000c000802f003a001404889030051000e0178003003200fc00d8001004a009c00f802b07d6032c0668784805f318c000801b120600bc0778a9d00e500be01280010036006401f800318c602d4015c9030072008c0788067015a2a740158a370172100c79388a50e7a) (ReplayFast.packedGroup 4 0x4d4722801700f631ac05240198e361ce49678e21238e4dbc1b3807e802b000c04180a28027004c036400f80a60012004c97b013a00140fc85b70012083c02980270e76271c1f580ed01d6108404d40098b6e027401280fb00961cec76581ef022100160138005001e028401c802500b6002400a8023000a009c012800f00b6002490c80ff0456002a00ac0e90aca0d44721803100c1003e01380050042008c439800b0bd6031c1718608800b003c00d800f000a008c439800b002a00e425e91c90d16046c03640158192002401280d3002a48648bd8241047204bc02a8019003a1a7c06b401d8012030c01280d301e600e438e863b006a1a3443f88331dd21afc21d84bf01ee06248629222803308348904015804a034c004888d0181003e00280030012008c01c8015001e026c06a84bd106600d438d806f0aca16fc43880bd0e76271c57b83eb0a72176c00e400f802a00e40118009054648ac81083eb001e453c32b80c3019212fc1f789650da208ec8f54015804a02ec01c802301a612f400483cb0202019c32b924907d6003e345868d005a1ce2002c02100060014006c025004e00aa002c00d001e005400280c8802b003c00a83230cee4f0c00483cb22f648649c8812f046a041c01780d6802b0354002c00500ae1af2007c0250016))) (q (ReplayFast.packedGroup 3 0x3e003800901c602e401380050aca022492483eb0e763c6c3e786f3010a00d41888dce801707fc368801100b5001e013864d002a001401380250016000c007804701c2038c0748017000e01bc2678022802f038c01280e1002e00f48bd4017800a009402680e0801f1c6c0028027001e005c34380ab08c2006401185fb0d56011475482852441006600282a90015005e0058015000a001c011800d001e02040288f770006027c0458a8d00f5003e00a80250016003c00b91f70019005e033808b020645ea00ac005014e009c3268009002a0eb400580270006009400280130072014c57f801907d63adc020868b0216) (q (ReplayFast.packedGroup 2 0x1c43980250006002400280c91e6e001a002c4e50009002601c8005001a004c01380091e3e02da004c00d0012004c00580be8013001c004846d001e08d443b83f7006a4254011400f8646001c00482d7227a023c29c814e801b0034045806700220012006c005001a003c008c351000e00241b88bdb2431) (ReplayFast.packedGroup 0 0x2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37745 : (runProg 6 (evenMask 217) (s37745,get4 s37745 0) p37745).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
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
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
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
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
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
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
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
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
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
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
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
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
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
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2752 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3926 := (m.poolC true [35] [2, 4] 0 1 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4073 := (m.poolC true [13, 35] [2] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4479 := (m.poolC true [35, 42] [4] 0 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4505 := (m.poolC true [35, 59] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 52] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  intro h12 h28 h30 h46 h54 h58 h61 h64 h76 h84 h94 h100 h107 h110 h111 h112 h116 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u48 := (R u112 Z2454 112)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u190 := (R (R u62 (R (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) u61 61) 62) u64 64)
  have u63 := (R u127 Z3211 127)
  have u128 := (R u127 (R u126 (R u112 Z3293 112) 126) 127)
  have u206 := (R u190 Z3873 190)
  have u207 := (R u190 Z3874 190)
  have u208 := (R u207 Z3875 207)
  have u210 := (R u190 Z3876 190)
  have u212 := (R u190 Z3877 190)
  have u214 := (R u190 Z3878 190)
  have u205 := (R u206 Z3881 206)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3433 u208 208)
  have u142 := (R Z3456 u213 213)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u164 := (R Z3653 u208 208)
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u178 := (R Z3778 u209 209)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s37745 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3966,Z7417,(R u1 Z3 1)⟩,⟨(R u12 Z775 12),Z5052,(R u12 Z775 12),(R u12 Z775 12)⟩,⟨Z1582,(R Z5705 u100 100),Z1582,Z1582⟩,⟨(R u121 Z2550 121),Z6873,(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4322 u100 100),Z7605,(R u7 (R u1 Z205 1) 7)⟩,⟨(R u116 (R u84 Z1000 84) 116),Z5338,(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨Z1765,Z5864,Z1765,Z1765⟩,⟨(R u126 Z2813 126),(R Z6993 u28 28),(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u71 Z365 71),Z4539,(R (R Z7763 u28 28) u111 111),(R u71 Z365 71)⟩,⟨(R u7 Z1145 7),(R Z5451 u100 100),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z1960,Z6578,Z1960,Z1960⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7118 u28 28),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R (R (R u12 Z569 12) u28 28) u140 140),Z4932,(R (R (R u12 Z569 12) u28 28) u140 140),(R (R (R u12 Z569 12) u28 28) u140 140)⟩,⟨Z1338,(R (R Z5589 u100 100) u107 107),Z1338,Z1338⟩,⟨Z2164,Z6787,Z2164,Z2164⟩,⟨Z3449,(R Z7248 u28 28),Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z4092,Z7461,(R u65 Z23 65)⟩,⟨(R u65 Z840 65),Z5220,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R (R Z1630 u30 30) u64 64) u160 160),Z5748,(R (R (R Z1630 u30 30) u64 64) u160 160),(R (R (R Z1630 u30 30) u64 64) u160 160)⟩,⟨Z2632,Z6895,Z2632,Z2632⟩⟩,⟨⟨Z288,(R Z4388 u107 107),(R (R Z7649 u28 28) u111 111),Z288⟩,⟨Z1023,(R Z5361 u100 100),Z1023,Z1023⟩,⟨Z1819,(R Z6018 u111 111),Z1819,Z1819⟩,⟨(R u127 Z2853 127),Z7027,(R u127 Z2853 127),(R u127 Z2853 127)⟩⟩,⟨⟨(R u65 Z422 65),Z4581,Z7808,(R u65 Z422 65)⟩,⟨Z1191,(R Z5479 u107 107),Z1191,Z1191⟩,⟨(R u7 Z1992 7),Z6718,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3071,Z7146,Z3071,Z3071⟩⟩,⟨⟨Z637,Z4962,Z637,Z637⟩,⟨Z1378,(R Z5617 u107 107),Z1378,Z1378⟩,⟨Z2244,Z6810,Z2244,Z2244⟩,⟨Z3522,Z7272,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4216,(R Z7502 u28 28),(R u1 Z39 1)⟩,⟨Z884,(R Z5256 u100 100),Z884,Z884⟩,⟨(R u65 Z1692 65),Z5777,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u116 (R u84 Z2696 84) 116),Z6913,(R u116 (R u84 Z2696 84) 116),(R u116 (R u84 Z2696 84) 116)⟩⟩,⟨⟨(R u7 Z316 7),Z4456,(R Z7691 u28 28),(R u7 Z316 7)⟩,⟨Z1073,(R Z5386 u107 107),Z1073,Z1073⟩,⟨Z1893,Z6210,Z1893,Z1893⟩,⟨(R (R (R Z2902 u54 54) u64 64) u184 184),Z7056,(R (R (R Z2902 u54 54) u64 64) u184 184),(R (R (R Z2902 u54 54) u64 64) u184 184)⟩⟩,⟨⟨Z473,Z4628,Z473,Z473⟩,⟨Z1223,Z5511,Z1223,Z1223⟩,⟨Z2042,Z6740,Z2042,Z2042⟩,⟨Z3318,Z7181,Z3318,Z3318⟩⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),(R Z4996 u100 100),(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨(R u84 Z1431 84),(R Z5655 u100 100),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),Z6831,(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩,⟨Z3647,Z7299,Z3647,Z3647⟩⟩⟩,⟨⟨⟨Z88,(R Z4267 u100 100),Z7552,Z88⟩,⟨Z910,Z5290,Z910,Z910⟩,⟨Z1729,(R Z5809 u107 107),Z1729,Z1729⟩,⟨Z2752,Z6938,Z2752,Z2752⟩⟩,⟨⟨(R u71 Z333 71),(R Z4498 u100 100),(R Z7735 u28 28),(R u71 Z333 71)⟩,⟨Z1112,(R Z5419 u100 100),Z1112,Z1112⟩,⟨Z1922,Z6434,Z1922,Z1922⟩,⟨(R u57 Z2945 57),Z7078,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u12 Z503 12),Z4699,(R u12 Z503 12),(R u12 Z503 12)⟩,⟨(R u121 Z1276 121),Z5549,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u57 Z2086 57),Z6758,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3380,(R Z7217 u28 28),Z3380,Z3380⟩⟩,⟨⟨(R u7 Z719 7),(R Z5021 u107 107),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R Z1495 u94 94) u125 125),(R (R Z5676 u100 100) u107 107),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R (R u112 (R (R Z2503 u110 110) u111 111) 112) u128 128),Z6850,(R (R u112 (R (R Z2503 u110 110) u111 111) 112) u128 128),(R (R u112 (R (R Z2503 u110 110) u111 111) 112) u128 128)⟩,⟨Z3753,(R Z7354 u28 28),Z3753,Z3753⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z4060,Z7437,(R u1 Z7 1)⟩,⟨(R u112 Z794 112),Z5198,(R u112 Z794 112),(R u112 Z794 112)⟩,⟨(R u127 Z1588 127),Z5712,(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178),(R Z6878 u111 111),(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178),(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4340,Z7614,(R u71 (R u65 Z231 65) 71)⟩,⟨(R u116 (R u84 Z1006 84) 116),Z5344,(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨Z1771,Z5958,Z1771,Z1771⟩,⟨Z2821,(R (R Z6998 u28 28) u111 111),Z2821,Z2821⟩⟩,⟨⟨(R u71 Z369 71),Z4545,Z7770,(R u71 Z369 71)⟩,⟨(R u71 Z1158 71),Z5462,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z1969,Z6634,Z1969,Z1969⟩,⟨(R u57 Z3020 57),Z7123,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z615,Z4941,Z615,Z615⟩,⟨Z1358,(R Z5594 u100 100),Z1358,Z1358⟩,⟨(R Z2183 u110 110),Z6792,(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨Z3488,(R Z7252 u28 28),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4115,(R Z7465 u111 111),(R u65 Z27 65)⟩,⟨(R u65 Z849 65),Z5237,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1640,(R Z5756 u107 107),Z1640,Z1640⟩,⟨(R u116 Z2642 116),Z6900,(R u116 Z2642 116),(R u116 Z2642 116)⟩⟩,⟨⟨Z292,Z4408,Z7661,Z292⟩,⟨Z1044,Z5368,Z1044,Z1044⟩,⟨Z1825,(R Z6062 u28 28),Z1825,Z1825⟩,⟨(R u127 Z2860 127),Z7040,(R u127 Z2860 127),(R u127 Z2860 127)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4592 u107 107),Z7819,(R u65 Z430 65)⟩,⟨(R Z1203 u20 20),Z5485,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u7 Z1997 7),Z6723,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64) u188 188),Z7153,(R (R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64) u188 188),(R (R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64) u188 188)⟩⟩,⟨⟨Z647,Z4969,Z647,Z647⟩,⟨Z1388,(R Z5623 u107 107),Z1388,Z1388⟩,⟨(R u12 Z2251 12),Z6814,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z3547,Z7277,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4224,(R Z7512 u28 28),(R u1 Z45 1)⟩,⟨(R u84 Z891 84),Z5269,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u65 Z1700 65),Z5784,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u116 (R u84 Z2707 84) 116),Z6920,(R u116 (R u84 Z2707 84) 116),(R u116 (R u84 Z2707 84) 116)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4470 u100 100),Z7699,(R u71 Z320 71)⟩,⟨Z1077,Z5392,Z1077,Z1077⟩,⟨Z1899,(R Z6310 u28 28),Z1899,Z1899⟩,⟨Z2908,Z7060,Z2908,Z2908⟩⟩,⟨⟨Z485,Z4643,Z485,Z485⟩,⟨Z1228,(R (R Z5523 u100 100) u107 107),Z1228,Z1228⟩,⟨Z2053,Z6744,Z2053,Z2053⟩,⟨Z3326,(R Z7192 u28 28),Z3326,Z3326⟩⟩,⟨⟨Z689,(R Z5000 u100 100),Z689,Z689⟩,⟨(R Z1443 u76 76),(R Z5660 u100 100),(R Z1443 u76 76),(R Z1443 u76 76)⟩,⟨(R (R (R Z2344 u110 110) u111 111) u125 125),Z6835,(R (R (R Z2344 u110 110) u111 111) u125 125),(R (R (R Z2344 u110 110) u111 111) u125 125)⟩,⟨Z3663,Z7308,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4276,Z7572,(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z938 u20 20),Z5308,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1743,Z5823,Z1743,Z1743⟩,⟨Z2761,(R Z6949 u28 28),Z2761,Z2761⟩⟩,⟨⟨(R u7 Z337 7),(R Z4505 u100 100),(R Z7744 u28 28),(R u7 Z337 7)⟩,⟨(R Z1123 u94 94),Z5433,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z1928,Z6498,Z1928,Z1928⟩,⟨(R u121 Z2949 121),Z7088,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R (R Z543 u76 76) u107 107),Z4711,(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨Z1282,(R Z5556 u107 107),Z1282,Z1282⟩,⟨(R u121 Z2117 121),Z6763,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3386,Z7222,Z3386,Z3386⟩⟩,⟨⟨(R u7 Z725 7),(R Z5027 u107 107),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1499 u125 125),(R Z5682 u100 100),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u57 Z2509 57),Z6858,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3818,(R (R Z7359 u28 28) u111 111),Z3818,Z3818⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4073 u100 100),(R Z7444 u28 28),(R u1 Z15 1)⟩,⟨(R u112 Z804 112),Z5209,(R u112 Z804 112),(R u112 Z804 112)⟩,⟨(R u127 Z1595 127),(R Z5721 u107 107),(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨(R u116 Z2587 116),Z6887,(R u116 Z2587 116),(R u116 Z2587 116)⟩⟩,⟨⟨Z262,Z4356,Z7623,Z262⟩,⟨(R u84 Z1010 84),(R Z5352 u100 100),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1787,Z5982,Z1787,Z1787⟩,⟨Z2829,Z7009,Z2829,Z2829⟩⟩,⟨⟨(R u1 Z389 1),Z4560,(R Z7784 u111 111),(R u1 Z389 1)⟩,⟨(R u71 Z1167 71),Z5469,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z1975 u110 110),Z6658,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u57 Z3033 57),(R Z7131 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z623,Z4947,Z623,Z623⟩,⟨(R (R Z1365 u28 28) u155 155),(R Z5599 u107 107),(R (R Z1365 u28 28) u155 155),(R (R Z1365 u28 28) u155 155)⟩,⟨(R Z2188 u110 110),(R Z6796 u28 28),(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨Z3500,Z7258,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4194,Z7470,(R u65 Z31 65)⟩,⟨(R u65 Z856 65),(R Z5247 u100 100),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R Z1655 u94 94) u128 128),Z5762,(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨(R u116 Z2647 116),Z6905,(R u116 Z2647 116),(R u116 Z2647 116)⟩⟩,⟨⟨Z296,(R Z4424 u100 100),Z7668,Z296⟩,⟨Z1051,Z5374,Z1051,Z1051⟩,⟨Z1833,Z6122,Z1833,Z1833⟩,⟨(R u127 Z2866 127),Z7044,(R u127 Z2866 127),(R u127 Z2866 127)⟩⟩,⟨⟨(R u12 Z444 12),(R Z4603 u107 107),Z7826,(R u12 Z444 12)⟩,⟨Z1210,Z5496,Z1210,Z1210⟩,⟨(R u71 Z2016 71),Z6727,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u126 Z3204 126),Z7159,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z652,Z4977,Z652,Z652⟩,⟨Z1392,Z5630,Z1392,Z1392⟩,⟨(R u12 Z2258 12),(R Z6819 u28 28),(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨Z3609,Z7282,Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4240,(R Z7524 u28 28),(R u65 Z65 65)⟩,⟨Z899,Z5274,Z899,Z899⟩,⟨Z1706,(R Z5792 u107 107),Z1706,Z1706⟩,⟨Z2735,Z6924,Z2735,Z2735⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4478 u100 100) u107 107),Z7712,(R u71 Z325 71)⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),Z5403,(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨Z1905,Z6370,Z1905,Z1905⟩,⟨(R u116 Z2916 116),Z7069,(R u116 Z2916 116),(R u116 Z2916 116)⟩⟩,⟨⟨(R Z489 u76 76),Z4678,(R Z489 u76 76),(R Z489 u76 76)⟩,⟨(R u57 Z1242 57),(R Z5528 u100 100),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2059,Z6749,Z2059,Z2059⟩,⟨Z3353,Z7198,Z3353,Z3353⟩⟩,⟨⟨(R (R Z703 u94 94) u110 110),Z5008,(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),(R Z5666 u100 100),(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,⟨Z2412,(R Z6840 u28 28),Z2412,Z2412⟩,⟨Z3689,(R Z7322 u28 28),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4291,(R Z7589 u28 28),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z945 84),(R Z5318 u107 107),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1757,Z5829,Z1757,Z1757⟩,⟨(R Z2770 u125 125),Z6965,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R u7 Z341 7),Z4514,(R (R Z7751 u28 28) u111 111),(R u7 Z341 7)⟩,⟨(R Z1128 u94 94),Z5441,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R (R Z1946 u46 46) u166 166),Z6514,(R (R Z1946 u46 46) u166 166),(R (R Z1946 u46 46) u166 166)⟩,⟨(R u121 Z2955 121),(R Z7097 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u12 Z548 12),Z4722,(R u12 Z548 12),(R u12 Z548 12)⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z5572,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R Z2131 u107 107),Z6772,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨Z3425,Z7232,Z3425,Z3425⟩⟩,⟨⟨(R u71 Z742 71),Z5034,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1564,(R Z5693 u100 100),Z1564,Z1564⟩,⟨(R u57 Z2521 57),Z6863,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3825,Z7383,Z3825,Z3825⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4082,(R Z7449 u28 28),(R u65 Z19 65)⟩,⟨(R u1 Z817 1),Z5214,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1606,Z5738,Z1606,Z1606⟩,⟨(R u116 Z2602 116),(R Z6891 u28 28),(R u116 Z2602 116),(R u116 Z2602 116)⟩⟩,⟨⟨Z269,Z4372,(R Z7644 u28 28),Z269⟩,⟨(R u116 (R u84 Z1014 84) 116),(R Z5357 u100 100),(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,⟨(R Z1814 u100 100),Z6002,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2848,Z7018,Z2848,Z2848⟩⟩,⟨⟨(R u1 Z402 1),Z4571,Z7799,(R u1 Z402 1)⟩,⟨(R u71 Z1174 71),(R Z5475 u107 107),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u7 Z1984 7),Z6714,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z3048 121),(R Z7136 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z629,Z4955,Z629,Z629⟩,⟨Z1373,Z5611,Z1373,Z1373⟩,⟨Z2207,Z6802,Z2207,Z2207⟩,⟨Z3506,Z7267,Z3506,Z3506⟩⟩⟩,⟨⟨⟨Z35,(R Z4208 u100 100),(R Z7476 u111 111),Z35⟩,⟨Z873,(R Z5252 u100 100),Z873,Z873⟩,⟨(R u1 Z1663 1),Z5766,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2656,Z6909,Z2656,Z2656⟩⟩,⟨⟨(R u7 Z306 7),(R Z4434 u107 107),(R Z7675 u111 111),(R u7 Z306 7)⟩,⟨Z1064,Z5379,Z1064,Z1064⟩,⟨Z1871,Z6146,Z1871,Z1871⟩,⟨Z2878,Z7048,Z2878,Z2878⟩⟩,⟨⟨(R u12 Z456 12),(R Z4613 u107 107),(R u12 Z456 12),(R u12 Z456 12)⟩,⟨(R u84 Z1219 84),Z5503,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2030,Z6733,Z2030,Z2030⟩,⟨(R (R u127 (R Z3259 u125 125) 127) u128 128),(R Z7167 u111 111),(R (R u127 (R Z3259 u125 125) 127) u128 128),(R (R u127 (R Z3259 u125 125) 127) u128 128)⟩⟩,⟨⟨Z663,(R Z4991 u100 100),Z663,Z663⟩,⟨Z1424,Z5648,Z1424,Z1424⟩,⟨Z2295,Z6824,Z2295,Z2295⟩,⟨Z3635,Z7295,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4248,Z7541,(R u65 Z69 65)⟩,⟨(R u84 Z904 84),(R Z5282 u107 107),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1720,(R Z5803 u107 107),Z1720,Z1720⟩,⟨(R (R (R Z2744 u54 54) u61 61) u181 181),(R Z6929 u111 111),(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R (R Z2744 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4490 u100 100),Z7719,(R u71 Z329 71)⟩,⟨Z1103,Z5410,Z1103,Z1103⟩,⟨Z1914,Z6406,Z1914,Z1914⟩,⟨(R Z2928 u128 128),Z7073,(R Z2928 u128 128),(R Z2928 u128 128)⟩⟩,⟨⟨Z493,Z4687,Z493,Z493⟩,⟨(R u121 Z1268 121),(R Z5542 u107 107),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2072,Z6753,Z2072,Z2072⟩,⟨Z3373,Z7207,Z3373,Z3373⟩⟩,⟨⟨(R u7 Z710 7),Z5015,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1484,(R Z5670 u100 100),Z1484,Z1484⟩,⟨(R Z2427 u63 63),(R Z6844 u28 28),(R Z2427 u63 63),(R Z2427 u63 63)⟩,⟨Z3694,Z7334,Z3694,Z3694⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4303,(R Z7593 u28 28),(R Z164 u20 20)⟩,⟨(R u84 Z952 84),Z5325,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R Z1761 u100 100),Z5853,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u126 Z2806 126),Z6976,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R u71 Z361 71),Z4530,(R (R Z7756 u28 28) u111 111),(R u71 Z361 71)⟩,⟨(R u7 Z1137 7),(R Z5446 u100 100),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1953,(R Z6542 u28 28),Z1953,Z1953⟩,⟨(R u121 Z2962 121),Z7107,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u12 Z555 12),(R Z4925 u100 100),(R u12 Z555 12),(R u12 Z555 12)⟩,⟨Z1322,Z5582,Z1322,Z1322⟩,⟨(R (R (R Z2159 u46 46) u58 58) u170 170),Z6782,(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R (R Z2159 u46 46) u58 58) u170 170)⟩,⟨Z3443,Z7241,Z3443,Z3443⟩⟩,⟨⟨Z758,Z5045,Z758,Z758⟩,⟨(R Z1578 u63 63),(R Z5698 u100 100),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R u121 Z2542 121),Z6868,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨(R Z3926 u100 100),Z7405,(R Z3926 u100 100),(R Z3926 u100 100)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3967,Z7423,(R u1 Z4 1)⟩,⟨(R Z782 u48 48),Z5054,(R Z782 u48 48),(R Z782 u48 48)⟩,⟨(R u127 Z1583 127),(R Z5708 u107 107),(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨(R u121 Z2551 121),Z6874,(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4328,Z7607,(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z1001 84),(R Z5340 u100 100),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1766,Z5866,Z1766,Z1766⟩,⟨(R u126 Z2815 126),(R Z6994 u28 28),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u71 Z366 71),Z4540,(R Z7765 u28 28),(R u71 Z366 71)⟩,⟨(R u7 Z1146 7),(R Z5452 u100 100),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z1962,Z6602,Z1962,Z1962⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7119,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R (R (R u12 Z572 12) u28 28) u140 140),Z4933,(R (R (R u12 Z572 12) u28 28) u140 140),(R (R (R u12 Z572 12) u28 28) u140 140)⟩,⟨(R Z1339 u94 94),(R Z5590 u100 100),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2166,Z6788,Z2166,Z2166⟩,⟨Z3469,(R Z7249 u28 28),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z4100,Z7462,(R u65 Z24 65)⟩,⟨(R u65 Z843 65),(R Z5223 u100 100),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z5750,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2633,Z6896,Z2633,Z2633⟩⟩,⟨⟨Z289,Z4392,(R Z7651 u28 28),Z289⟩,⟨Z1032,Z5363,Z1032,Z1032⟩,⟨Z1820,Z6026,Z1820,Z1820⟩,⟨Z2855,Z7037,Z2855,Z2855⟩⟩,⟨⟨(R u65 Z424 65),Z4583,(R Z7809 u111 111),(R u65 Z424 65)⟩,⟨Z1197,Z5482,Z1197,Z1197⟩,⟨(R u7 Z1993 7),Z6719,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R (R (R Z3092 u52 52) u58 58) u64 64) u188 188),Z7147,(R (R (R (R Z3092 u52 52) u58 58) u64 64) u188 188),(R (R (R (R Z3092 u52 52) u58 58) u64 64) u188 188)⟩⟩,⟨⟨Z641,Z4963,Z641,Z641⟩,⟨Z1379,(R Z5619 u107 107),Z1379,Z1379⟩,⟨Z2245,Z6811,Z2245,Z2245⟩,⟨Z3524,Z7273,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4218 u107 107),Z7503,(R u1 Z40 1)⟩,⟨(R Z885 u20 20),Z5258,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u65 Z1694 65),Z5779,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u116 (R u84 Z2699 84) 116),Z6917,(R u116 (R u84 Z2699 84) 116),(R u116 (R u84 Z2699 84) 116)⟩⟩,⟨⟨(R u7 Z317 7),Z4462,(R Z7692 u28 28),(R u7 Z317 7)⟩,⟨Z1074,(R Z5387 u107 107),Z1074,Z1074⟩,⟨Z1894,Z6218,Z1894,Z1894⟩,⟨(R (R (R (R Z2904 u52 52) u54 54) u64 64) u184 184),Z7057,(R (R (R (R Z2904 u52 52) u54 54) u64 64) u184 184),(R (R (R (R Z2904 u52 52) u54 54) u64 64) u184 184)⟩⟩,⟨⟨Z476,Z4631,Z476,Z476⟩,⟨Z1224,Z5519,Z1224,Z1224⟩,⟨Z2046,Z6741,Z2046,Z2046⟩,⟨Z3319,Z7182,Z3319,Z3319⟩⟩,⟨⟨Z679,(R Z4997 u100 100),Z679,Z679⟩,⟨Z1433,(R Z5657 u100 100),Z1433,Z1433⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),Z6832,(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩,⟨Z3649,Z7300,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4268 u100 100),Z7553,(R u7 (R u1 Z89 1) 7)⟩,⟨Z915,Z5301,Z915,Z915⟩,⟨Z1731,(R Z5811 u107 107),Z1731,Z1731⟩,⟨Z2755,Z6939,Z2755,Z2755⟩⟩,⟨⟨Z334,(R Z4500 u100 100),(R Z7741 u28 28),Z334⟩,⟨Z1114,Z5423,Z1114,Z1114⟩,⟨Z1923,Z6470,Z1923,Z1923⟩,⟨(R u57 Z2946 57),(R Z7079 u111 111),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z519,Z4702,Z519,Z519⟩,⟨(R u121 Z1277 121),(R Z5551 u107 107),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u57 Z2089 57),Z6759,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3382,Z7219,Z3382,Z3382⟩⟩,⟨⟨(R u7 Z720 7),(R Z5023 u107 107),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R Z1496 u94 94) u125 125),(R (R Z5677 u100 100) u107 107),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R (R u112 (R (R Z2504 u110 110) u111 111) 112) u128 128),Z6852,(R (R u112 (R (R Z2504 u110 110) u111 111) 112) u128 128),(R (R u112 (R (R Z2504 u110 110) u111 111) 112) u128 128)⟩,⟨Z3754,(R Z7355 u28 28),Z3754,Z3754⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4064,Z7438,(R u1 Z11 1)⟩,⟨Z798,Z5203,Z798,Z798⟩,⟨(R u127 Z1589 127),Z5713,(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178),Z6884,(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178),(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4346,Z7618,(R u71 (R u65 Z232 65) 71)⟩,⟨(R u84 Z1007 84),Z5347,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1773,Z5962,Z1773,Z1773⟩,⟨Z2825,(R Z7000 u28 28),Z2825,Z2825⟩⟩,⟨⟨(R u71 Z370 71),Z4546,Z7776,(R u71 Z370 71)⟩,⟨(R u71 Z1161 71),(R Z5464 u107 107),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z1971 u110 110),Z6638,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u57 Z3021 57),(R Z7128 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z618,(R Z4943 u107 107),Z618,Z618⟩,⟨Z1361,(R Z5595 u100 100),Z1361,Z1361⟩,⟨(R Z2185 u110 110),Z6793,(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨Z3489,(R Z7253 u28 28),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4116,Z7467,(R u65 Z28 65)⟩,⟨(R u65 Z851 65),(R Z5238 u107 107),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1649,(R Z5757 u107 107),Z1649,Z1649⟩,⟨(R u116 Z2644 116),Z6901,(R u116 Z2644 116),(R u116 Z2644 116)⟩⟩,⟨⟨Z293,Z4415,Z7662,Z293⟩,⟨Z1046,Z5369,Z1046,Z1046⟩,⟨Z1827,Z6074,Z1827,Z1827⟩,⟨(R u127 Z2862 127),Z7041,(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4598 u107 107),(R Z7820 u111 111),(R u65 Z431 65)⟩,⟨(R Z1205 u20 20),Z5486,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u71 Z2007 71),Z6724,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u116 Z3105 116),Z7154,(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨Z649,Z4973,Z649,Z649⟩,⟨Z1389,Z5626,Z1389,Z1389⟩,⟨(R u12 Z2252 12),(R Z6815 u111 111),(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨Z3550,Z7278,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4230,Z7513,(R u65 Z62 65)⟩,⟨(R u84 Z892 84),Z5271,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u65 Z1701 65),Z5786,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u116 (R u84 Z2710 84) 116),Z6921,(R u116 (R u84 Z2710 84) 116),(R u116 (R u84 Z2710 84) 116)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4472 u100 100),Z7705,(R u71 Z321 71)⟩,⟨Z1079,Z5393,Z1079,Z1079⟩,⟨Z1900,Z6326,Z1900,Z1900⟩,⟨(R u116 Z2910 116),Z7061,(R u116 Z2910 116),(R u116 Z2910 116)⟩⟩,⟨⟨Z486,Z4644,Z486,Z486⟩,⟨Z1232,(R Z5524 u100 100),Z1232,Z1232⟩,⟨(R Z2054 u48 48),(R Z6745 u111 111),(R Z2054 u48 48),(R Z2054 u48 48)⟩,⟨Z3328,Z7194,Z3328,Z3328⟩⟩,⟨⟨(R Z699 u94 94),Z5002,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1447,(R Z5661 u100 100),Z1447,Z1447⟩,⟨(R (R (R Z2345 u110 110) u111 111) u125 125),(R Z6836 u111 111),(R (R (R Z2345 u110 110) u111 111) u125 125),(R (R (R Z2345 u110 110) u111 111) u125 125)⟩,⟨Z3665,Z7309,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4278 u107 107),(R Z7578 u28 28),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z940 u20 20),Z5310,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1746,Z5824,Z1746,Z1746⟩,⟨(R Z2766 u125 125),Z6950,(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4506 u100 100),(R (R Z7745 u28 28) u111 111),(R u7 Z338 7)⟩,⟨(R Z1124 u94 94),(R Z5434 u107 107),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z1931,Z6502,Z1931,Z1931⟩,⟨(R u121 Z2951 121),Z7089,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R (R Z544 u76 76) u107 107),Z4714,(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨Z1288,(R Z5557 u107 107),Z1288,Z1288⟩,⟨(R u121 Z2119 121),Z6764,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3388,Z7227,Z3388,Z3388⟩⟩,⟨⟨(R u71 Z733 71),Z5030,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1553,(R Z5683 u100 100),Z1553,Z1553⟩,⟨(R u57 Z2512 57),Z6859,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3822,Z7364,Z3822,Z3822⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4074 u100 100),(R Z7445 u28 28),(R u1 Z16 1)⟩,⟨(R Z805 u76 76),(R Z5210 u100 100),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R u127 Z1597 127),(R Z5722 u107 107),(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨(R u116 Z2589 116),Z6888,(R u116 Z2589 116),(R u116 Z2589 116)⟩⟩,⟨⟨Z265,Z4362,(R Z7633 u28 28),Z265⟩,⟨(R u116 (R u84 Z1011 84) 116),(R Z5353 u100 100),(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨Z1788,Z5986,Z1788,Z1788⟩,⟨Z2831,Z7012,Z2831,Z2831⟩⟩,⟨⟨(R u1 Z392 1),Z4566,Z7786,(R u1 Z392 1)⟩,⟨(R u71 Z1169 71),Z5470,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z1976 u110 110),Z6674,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u57 Z3034 57),(R Z7132 u28 28),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z625,Z4948,Z625,Z625⟩,⟨Z1368,Z5606,Z1368,Z1368⟩,⟨Z2194,Z6798,Z2194,Z2194⟩,⟨Z3501,Z7259,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4196,(R Z7471 u111 111),(R u65 Z32 65)⟩,⟨Z859,(R Z5248 u100 100),Z859,Z859⟩,⟨(R (R Z1656 u94 94) u128 128),Z5763,(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨(R u116 Z2649 116),Z6906,(R u116 Z2649 116),(R u116 Z2649 116)⟩⟩,⟨⟨Z297,Z4427,Z7669,Z297⟩,⟨Z1054,Z5376,Z1054,Z1054⟩,⟨Z1836,Z6126,Z1836,Z1836⟩,⟨(R u127 Z2868 127),Z7045,(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨Z446,(R Z4607 u107 107),(R Z7827 u111 111),Z446⟩,⟨Z1212,Z5497,Z1212,Z1212⟩,⟨(R u71 Z2019 71),(R Z6728 u111 111),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126) u128 128),(R Z7160 u111 111),(R (R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126) u128 128),(R (R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126) u128 128)⟩⟩,⟨⟨Z653,(R Z4979 u100 100),Z653,Z653⟩,⟨Z1393,Z5639,Z1393,Z1393⟩,⟨(R u12 Z2262 12),Z6821,(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨Z3610,Z7283,Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4243,(R Z7525 u28 28),(R u65 Z66 65)⟩,⟨(R u84 Z901 84),Z5275,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1712,(R Z5793 u107 107),Z1712,Z1712⟩,⟨(R (R (R Z2740 u54 54) u61 61) u181 181),Z6925,(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R (R Z2740 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4479 u100 100) u107 107),Z7713,(R u71 Z326 71)⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),Z5404,(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨Z1908,Z6374,Z1908,Z1908⟩,⟨(R u116 Z2917 116),Z7070,(R u116 Z2917 116),(R u116 Z2917 116)⟩⟩,⟨⟨(R Z490 u76 76),Z4679,(R Z490 u76 76),(R Z490 u76 76)⟩,⟨(R u57 Z1245 57),(R Z5529 u100 100),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u112 Z2064 112),Z6750,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z3357,Z7203,Z3357,Z3357⟩⟩,⟨⟨(R (R Z704 u94 94) u110 110),Z5010,(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),(R Z5667 u100 100),(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,⟨(R Z2423 u48 48),(R Z6841 u28 28),(R Z2423 u48 48),(R Z2423 u48 48)⟩,⟨Z3690,Z7326,Z3690,Z3690⟩⟩⟩,⟨⟨⟨Z141,Z4298,(R Z7590 u28 28),Z141⟩,⟨(R u84 Z947 84),Z5319,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1758,Z5830,Z1758,Z1758⟩,⟨(R Z2771 u125 125),Z6971,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4518 u107 107),(R Z7753 u28 28),(R u7 Z342 7)⟩,⟨Z1129,(R Z5443 u100 100),Z1129,Z1129⟩,⟨(R (R (R Z1948 u46 46) u54 54) u166 166),Z6518,(R (R (R Z1948 u46 46) u54 54) u166 166),(R (R (R Z1948 u46 46) u54 54) u166 166)⟩,⟨(R u121 Z2956 121),Z7100,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u12 Z550 12),Z4723,(R u12 Z550 12),(R u12 Z550 12)⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),Z5574,(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,⟨Z2140,Z6773,Z2140,Z2140⟩,⟨Z3427,(R Z7235 u111 111),Z3427,Z3427⟩⟩,⟨⟨(R u71 Z745 71),Z5042,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1565,(R Z5694 u100 100),Z1565,Z1565⟩,⟨(R u121 Z2535 121),Z6864,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3854,Z7384,Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4084,(R (R Z7450 u28 28) u111 111),(R u65 Z20 65)⟩,⟨(R u1 Z823 1),Z5216,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1614,Z5739,Z1614,Z1614⟩,⟨Z2611,Z6892,Z2611,Z2611⟩⟩,⟨⟨Z270,(R Z4376 u100 100),(R Z7645 u28 28),Z270⟩,⟨(R u116 (R u84 Z1015 84) 116),(R Z5358 u100 100),(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨(R (R Z1815 u100 100) u107 107),Z6006,(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨(R Z2849 u63 63),Z7022,(R Z2849 u63 63),(R Z2849 u63 63)⟩⟩,⟨⟨(R u65 Z415 65),Z4574,(R Z7800 u111 111),(R u65 Z415 65)⟩,⟨(R u71 Z1175 71),(R Z5476 u107 107),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u7 Z1986 7),Z6715,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u127 (R u121 Z3055 121) 127),Z7138,(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩⟩,⟨⟨Z631,Z4956,Z631,Z631⟩,⟨Z1374,Z5612,Z1374,Z1374⟩,⟨(R Z2212 u171 171),Z6806,(R Z2212 u171 171),(R Z2212 u171 171)⟩,⟨Z3517,Z7268,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4211,Z7478,(R u1 Z36 1)⟩,⟨Z881,(R Z5253 u100 100),Z881,Z881⟩,⟨(R u1 Z1666 1),Z5774,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2657,Z6910,Z2657,Z2657⟩⟩,⟨⟨(R u7 Z309 7),Z4438,Z7677,(R u7 Z309 7)⟩,⟨Z1067,Z5380,Z1067,Z1067⟩,⟨Z1874,Z6190,Z1874,Z1874⟩,⟨Z2888,Z7049,Z2888,Z2888⟩⟩,⟨⟨Z459,(R Z4614 u107 107),Z459,Z459⟩,⟨(R u84 Z1220 84),Z5504,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2031,Z6735,Z2031,Z2031⟩,⟨(R (R u127 (R (R Z3260 u111 111) u125 125) 127) u128 128),Z7176,(R (R u127 (R (R Z3260 u111 111) u125 125) 127) u128 128),(R (R u127 (R (R Z3260 u111 111) u125 125) 127) u128 128)⟩⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),(R Z4992 u100 100),(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,⟨(R u84 Z1425 84),Z5650,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2310,(R Z6826 u111 111),Z2310,Z2310⟩,⟨Z3642,Z7296,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4256,Z7542,(R u65 Z70 65)⟩,⟨(R u84 Z905 84),(R Z5283 u107 107),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1723,(R Z5805 u107 107),Z1723,Z1723⟩,⟨Z2746,Z6934,Z2746,Z2746⟩⟩,⟨⟨(R u71 Z330 71),(R Z4492 u100 100),(R Z7720 u111 111),(R u71 Z330 71)⟩,⟨Z1105,Z5412,Z1105,Z1105⟩,⟨Z1919,(R Z6410 u28 28),Z1919,Z1919⟩,⟨(R u57 Z2939 57),Z7074,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u12 Z496 12),Z4688,(R u12 Z496 12),(R u12 Z496 12)⟩,⟨(R u121 Z1270 121),Z5545,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u112 Z2076 112),(R Z6754 u28 28),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z3375,Z7208,Z3375,Z3375⟩⟩,⟨⟨(R u7 Z713 7),Z5017,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1485,(R (R Z5672 u100 100) u107 107),Z1485,Z1485⟩,⟨(R u112 Z2498 112),(R (R Z6845 u28 28) u111 111),(R u112 Z2498 112),(R u112 Z2498 112)⟩,⟨Z3696,Z7336,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z4307,(R (R Z7594 u28 28) u111 111),(R (R Z189 u76 76) u100 100)⟩,⟨Z969,(R Z5328 u100 100),Z969,Z969⟩,⟨(R Z1762 u100 100),Z5855,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u126 Z2807 126),Z6977,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u71 Z362 71),Z4531,(R Z7759 u28 28),(R u71 Z362 71)⟩,⟨(R u7 Z1139 7),(R Z5448 u100 100),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1954,(R Z6546 u28 28),Z1954,Z1954⟩,⟨(R u121 Z2963 121),Z7109,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u12 Z557 12),Z4926,(R u12 Z557 12),(R u12 Z557 12)⟩,⟨Z1328,Z5584,Z1328,Z1328⟩,⟨(R (R Z2160 u58 58) u170 170),(R Z6783 u28 28),(R (R Z2160 u58 58) u170 170),(R (R Z2160 u58 58) u170 170)⟩,⟨Z3445,Z7242,Z3445,Z3445⟩⟩,⟨⟨(R u12 Z759 12),Z5047,(R u12 Z759 12),(R u12 Z759 12)⟩,⟨(R Z1579 u63 63),(R Z5700 u100 100),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R u121 Z2544 121),Z6869,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨(R Z3927 u100 100),(R Z7413 u28 28),(R Z3927 u100 100),(R Z3927 u100 100)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4056,Z7428,(R u1 Z5 1)⟩,⟨Z787,(R Z5196 u100 100),Z787,Z787⟩,⟨Z1585,Z5709,Z1585,Z1585⟩,⟨Z2556,(R Z6875 u111 111),Z2556,Z2556⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4332,Z7608,(R u7 (R u1 Z207 1) 7)⟩,⟨(R u116 (R u84 Z1003 84) 116),Z5342,(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨Z1768,Z5869,Z1768,Z1768⟩,⟨(R u126 Z2816 126),(R Z6995 u28 28),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u71 Z367 71),Z4542,(R (R Z7767 u28 28) u111 111),(R u71 Z367 71)⟩,⟨(R u7 Z1148 7),Z5454,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z1963,Z6610,Z1963,Z1963⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7121,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z599,Z4935,Z599,Z599⟩,⟨(R Z1340 u94 94),(R Z5592 u100 100),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2171,Z6789,Z2171,Z2171⟩,⟨Z3470,(R Z7250 u28 28),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4103,Z7463,(R u65 Z25 65)⟩,⟨(R u65 Z845 65),Z5233,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1637,(R Z5753 u107 107),Z1637,Z1637⟩,⟨(R (R Z2634 u52 52) u179 179),Z6897,(R (R Z2634 u52 52) u179 179),(R (R Z2634 u52 52) u179 179)⟩⟩,⟨⟨Z290,Z4399,Z7654,Z290⟩,⟨Z1038,(R Z5364 u107 107),Z1038,Z1038⟩,⟨Z1822,Z6030,Z1822,Z1822⟩,⟨(R u127 Z2856 127),Z7038,(R u127 Z2856 127),(R u127 Z2856 127)⟩⟩,⟨⟨(R u65 Z427 65),Z4584,(R Z7812 u111 111),(R u65 Z427 65)⟩,⟨Z1198,Z5483,Z1198,Z1198⟩,⟨(R u7 Z1995 7),Z6720,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64) u188 188),Z7148,(R (R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64) u188 188),(R (R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64) u188 188)⟩⟩,⟨⟨Z644,Z4964,Z644,Z644⟩,⟨Z1384,(R Z5621 u107 107),Z1384,Z1384⟩,⟨(R u12 Z2246 12),Z6812,(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨Z3545,Z7274,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4220 u107 107),Z7505,(R u1 Z41 1)⟩,⟨(R Z887 u20 20),Z5266,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u65 Z1695 65),Z5780,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u116 (R u84 Z2701 84) 116),Z6918,(R u116 (R u84 Z2701 84) 116),(R u116 (R u84 Z2701 84) 116)⟩⟩,⟨⟨(R u71 Z318 71),Z4463,(R Z7696 u28 28),(R u71 Z318 71)⟩,⟨Z1075,(R Z5388 u107 107),Z1075,Z1075⟩,⟨Z1895,Z6270,Z1895,Z1895⟩,⟨(R u116 Z2905 116),(R Z7058 u28 28),(R u116 Z2905 116),(R u116 Z2905 116)⟩⟩,⟨⟨Z483,Z4636,Z483,Z483⟩,⟨(R u84 Z1225 84),(R Z5521 u100 100),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2049,Z6742,Z2049,Z2049⟩,⟨Z3321,Z7183,Z3321,Z3321⟩⟩,⟨⟨Z680,(R Z4998 u100 100),Z680,Z680⟩,⟨(R u84 Z1435 84),(R Z5658 u100 100),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2339,Z6833,Z2339,Z2339⟩,⟨Z3651,Z7301,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4271,Z7557,(R u7 (R u1 Z99 1) 7)⟩,⟨Z932,Z5304,Z932,Z932⟩,⟨Z1732,(R Z5812 u107 107),Z1732,Z1732⟩,⟨Z2757,Z6940,Z2757,Z2757⟩⟩,⟨⟨(R u7 Z335 7),(R Z4502 u100 100),(R Z7742 u28 28),(R u7 Z335 7)⟩,⟨Z1118,Z5429,Z1118,Z1118⟩,⟨Z1924,Z6478,Z1924,Z1924⟩,⟨(R u57 Z2947 57),Z7083,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z540 u76 76),Z4703,(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R u121 Z1279 121),(R Z5553 u107 107),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u57 Z2095 57),Z6760,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3384,Z7220,Z3384,Z3384⟩⟩,⟨⟨(R u7 Z722 7),(R Z5025 u107 107),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R Z1497 u94 94) u125 125),(R (R Z5678 u100 100) u107 107),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R (R u112 (R Z2506 u110 110) 112) u128 128),Z6856,(R (R u112 (R Z2506 u110 110) 112) u128 128),(R (R u112 (R Z2506 u110 110) 112) u128 128)⟩,⟨Z3756,(R Z7356 u28 28),Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4068,Z7440,(R u1 Z13 1)⟩,⟨(R u112 Z799 112),Z5204,(R u112 Z799 112),(R u112 Z799 112)⟩,⟨(R u127 Z1592 127),Z5714,(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨(R (R (R Z2585 u54 54) u58 58) u178 178),Z6885,(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R (R Z2585 u54 54) u58 58) u178 178)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4348,Z7619,(R u71 (R u65 Z233 65) 71)⟩,⟨(R u84 Z1008 84),Z5348,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1776,Z5974,Z1776,Z1776⟩,⟨Z2826,Z7003,Z2826,Z2826⟩⟩,⟨⟨Z386,Z4548,Z7782,Z386⟩,⟨(R u71 Z1163 71),Z5467,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z1972 u110 110),(R Z6642 u111 111),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u57 Z3022 57),(R Z7129 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z620,Z4944,Z620,Z620⟩,⟨(R (R Z1363 u28 28) u155 155),(R Z5596 u100 100),(R (R Z1363 u28 28) u155 155),(R (R Z1363 u28 28) u155 155)⟩,⟨Z2186,Z6794,Z2186,Z2186⟩,⟨Z3491,(R (R Z7254 u28 28) u111 111),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4190,Z7468,(R u65 Z29 65)⟩,⟨(R u65 Z853 65),Z5239,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1653 u94 94),(R Z5758 u107 107),(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨(R u116 Z2645 116),Z6902,(R u116 Z2645 116),(R u116 Z2645 116)⟩⟩,⟨⟨Z294,Z4416,Z7663,Z294⟩,⟨Z1047,Z5371,Z1047,Z1047⟩,⟨Z1829,Z6082,Z1829,Z1829⟩,⟨Z2864,Z7042,Z2864,Z2864⟩⟩,⟨⟨Z436,(R Z4599 u107 107),Z7823,Z436⟩,⟨(R Z1207 u20 20),Z5494,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u71 Z2010 71),Z6725,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u116 Z3117 116),(R Z7155 u111 111),(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨Z650,Z4975,Z650,Z650⟩,⟨Z1390,Z5627,Z1390,Z1390⟩,⟨Z2256,Z6817,Z2256,Z2256⟩,⟨Z3551,Z7279,Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4231,Z7516,(R u65 Z63 65)⟩,⟨(R u84 Z894 84),Z5272,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u65 Z1703 65),(R Z5790 u107 107),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u116 (R Z2713 u100 100) 116),(R Z6922 u28 28),(R u116 (R Z2713 u100 100) 116),(R u116 (R Z2713 u100 100) 116)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4474 u100 100),Z7707,(R u71 Z322 71)⟩,⟨Z1082,Z5394,Z1082,Z1082⟩,⟨Z1902,Z6358,Z1902,Z1902⟩,⟨(R u116 Z2911 116),Z7062,(R u116 Z2911 116),(R u116 Z2911 116)⟩⟩,⟨⟨(R Z487 u76 76),Z4674,(R Z487 u76 76),(R Z487 u76 76)⟩,⟨Z1235,(R Z5526 u100 100),Z1235,Z1235⟩,⟨(R Z2055 u48 48),Z6747,(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨Z3351,Z7195,Z3351,Z3351⟩⟩,⟨⟨(R (R Z701 u94 94) u110 110),Z5006,(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨Z1461,(R (R Z5663 u100 100) u107 107),Z1461,Z1461⟩,⟨(R (R Z2346 u110 110) u125 125),Z6838,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3666,Z7314,Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4280 u107 107),Z7582,(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z942 u20 20),(R Z5315 u100 100),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1755,Z5825,Z1755,Z1755⟩,⟨(R Z2767 u125 125),Z6953,(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4507 u100 100),(R Z7749 u28 28),(R u7 Z339 7)⟩,⟨(R Z1126 u94 94),Z5435,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z1937,Z6506,Z1937,Z1937⟩,⟨(R u121 Z2952 121),Z7090,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R Z545 u107 107),Z4715,(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R (R (R Z1309 u28 28) u30 30) u154 154),Z5562,(R (R (R Z1309 u28 28) u30 30) u154 154),(R (R (R Z1309 u28 28) u30 30) u154 154)⟩,⟨(R u121 Z2126 121),(R Z6769 u28 28),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3390,(R Z7228 u28 28),Z3390,Z3390⟩⟩,⟨⟨(R u71 Z736 71),Z5031,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1554,(R Z5684 u100 100),Z1554,Z1554⟩,⟨(R u57 Z2515 57),(R Z6860 u111 111),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3823,Z7373,Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4075 u100 100),(R Z7446 u28 28),(R u1 Z17 1)⟩,⟨Z811,Z5211,Z811,Z811⟩,⟨(R u127 Z1598 127),(R Z5723 u107 107),(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨(R u116 Z2598 116),Z6889,(R u116 Z2598 116),(R u116 Z2598 116)⟩⟩,⟨⟨Z267,Z4363,Z7636,Z267⟩,⟨(R u116 (R u84 Z1012 84) 116),(R (R Z5354 u100 100) u107 107),(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨Z1791,(R Z5990 u28 28),Z1791,Z1791⟩,⟨Z2832,Z7016,Z2832,Z2832⟩⟩,⟨⟨(R u1 Z398 1),Z4567,Z7797,(R u1 Z398 1)⟩,⟨(R u71 Z1171 71),Z5471,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z1977,Z6698,Z1977,Z1977⟩,⟨(R u127 (R u121 Z3045 121) 127),(R Z7133 u28 28),(R u127 (R u121 Z3045 121) 127),(R u127 (R u121 Z3045 121) 127)⟩⟩,⟨⟨Z626,Z4950,Z626,Z626⟩,⟨Z1370,(R Z5608 u107 107),Z1370,Z1370⟩,⟨Z2196,Z6799,Z2196,Z2196⟩,⟨Z3503,Z7265,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4204,Z7473,(R u65 Z33 65)⟩,⟨Z864,(R (R Z5249 u100 100) u107 107),Z864,Z864⟩,⟨(R (R Z1658 u94 94) u128 128),Z5764,(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨Z2651,(R Z6907 u28 28),Z2651,Z2651⟩⟩,⟨⟨Z298,Z4428,Z7673,Z298⟩,⟨Z1058,Z5377,Z1058,Z1058⟩,⟨(R (R Z1839 u52 52) u164 164),(R Z6130 u28 28),(R (R Z1839 u52 52) u164 164),(R (R Z1839 u52 52) u164 164)⟩,⟨(R u127 Z2869 127),Z7046,(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨(R u12 Z452 12),(R Z4610 u107 107),(R Z7834 u111 111),(R u12 Z452 12)⟩,⟨(R u84 Z1213 84),Z5499,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u71 Z2022 71),Z6731,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u127 Z3255 127),Z7162,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z654,Z4987,Z654,Z654⟩,⟨Z1421,Z5641,Z1421,Z1421⟩,⟨(R u112 Z2280 112),Z6822,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3611,Z7286,Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4246,Z7533,(R u65 Z67 65)⟩,⟨(R u84 Z902 84),(R Z5277 u107 107),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1713,(R Z5794 u107 107),Z1713,Z1713⟩,⟨(R (R (R Z2741 u54 54) u61 61) u181 181),Z6926,(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R (R Z2741 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4480 u100 100) u107 107),Z7714,(R u71 Z327 71)⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),Z5406,(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨Z1909,Z6382,Z1909,Z1909⟩,⟨Z2920,Z7071,Z2920,Z2920⟩⟩,⟨⟨Z491,Z4682,Z491,Z491⟩,⟨(R u57 Z1248 57),(R Z5530 u100 100),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u112 Z2070 112),Z6751,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z3359,Z7204,Z3359,Z3359⟩⟩,⟨⟨Z705,(R Z5012 u107 107),Z705,Z705⟩,⟨(R (R (R Z1471 u30 30) u61 61) u157 157),(R Z5668 u100 100),(R (R (R Z1471 u30 30) u61 61) u157 157),(R (R (R Z1471 u30 30) u61 61) u157 157)⟩,⟨(R (R Z2425 u48 48) u63 63),(R Z6842 u28 28),(R (R Z2425 u48 48) u63 63),(R (R Z2425 u48 48) u63 63)⟩,⟨Z3691,Z7332,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u12 Z156 12),Z4299,(R Z7591 u28 28),(R u12 Z156 12)⟩,⟨(R u84 Z948 84),Z5322,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R Z1759 u100 100),Z5833,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u126 Z2800 126),(R Z6972 u28 28),(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4520 u107 107),(R Z7754 u28 28),(R u7 Z343 7)⟩,⟨(R u7 Z1132 7),(R Z5444 u100 100),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),(R Z6522 u111 111),(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,⟨(R u121 Z2957 121),Z7101,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u12 Z551 12),Z4724,(R u12 Z551 12),(R u12 Z551 12)⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z5575,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2151,Z6774,Z2151,Z2151⟩,⟨Z3428,(R Z7238 u28 28),Z3428,Z3428⟩⟩,⟨⟨(R u71 Z748 71),Z5043,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1574,(R Z5695 u100 100),Z1574,Z1574⟩,⟨(R u121 Z2538 121),Z6865,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3866,(R Z7385 u111 111),Z3866,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4086 u107 107),Z7454,(R u65 Z21 65)⟩,⟨(R u1 Z825 1),Z5218,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z5741,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2613,Z6893,Z2613,Z2613⟩⟩,⟨⟨Z271,Z4379,(R Z7646 u28 28),Z271⟩,⟨(R u116 (R u84 Z1016 84) 116),(R Z5359 u100 100),(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨(R (R Z1816 u100 100) u107 107),Z6010,(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,⟨(R Z2850 u63 63),Z7023,(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨(R u65 Z418 65),Z4575,Z7802,(R u65 Z418 65)⟩,⟨Z1182,(R Z5477 u107 107),Z1182,Z1182⟩,⟨(R u7 Z1987 7),Z6716,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u127 (R u121 Z3057 121) 127),Z7139,(R u127 (R u121 Z3057 121) 127),(R u127 (R u121 Z3057 121) 127)⟩⟩,⟨⟨Z632,Z4958,Z632,Z632⟩,⟨Z1375,Z5613,Z1375,Z1375⟩,⟨(R Z2213 u171 171),Z6807,(R Z2213 u171 171),(R Z2213 u171 171)⟩,⟨Z3519,(R Z7269 u111 111),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4214,(R Z7491 u28 28),(R u1 Z37 1)⟩,⟨Z882,(R Z5254 u100 100),Z882,Z882⟩,⟨(R u1 Z1672 1),Z5775,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2665,Z6911,Z2665,Z2665⟩⟩,⟨⟨(R u7 Z312 7),Z4440,(R Z7689 u28 28),(R u7 Z312 7)⟩,⟨Z1070,(R Z5382 u107 107),Z1070,Z1070⟩,⟨Z1879,Z6202,Z1879,Z1879⟩,⟨(R (R (R (R Z2899 u52 52) u54 54) u64 64) u184 184),(R Z7050 u111 111),(R (R (R (R Z2899 u52 52) u54 54) u64 64) u184 184),(R (R (R (R Z2899 u52 52) u54 54) u64 64) u184 184)⟩⟩,⟨⟨Z465,(R Z4615 u107 107),Z465,Z465⟩,⟨(R u84 Z1221 84),Z5506,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2033,Z6737,Z2033,Z2033⟩,⟨(R (R u127 (R (R Z3261 u111 111) u125 125) 127) u128 128),(R Z7178 u28 28),(R (R u127 (R (R Z3261 u111 111) u125 125) 127) u128 128),(R (R u127 (R (R Z3261 u111 111) u125 125) 127) u128 128)⟩⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),(R (R Z4993 u100 100) u107 107),(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,⟨Z1427,(R Z5653 u100 100),Z1427,Z1427⟩,⟨Z2313,Z6828,Z2313,Z2313⟩,⟨Z3644,(R Z7297 u28 28),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4260,Z7547,(R u65 Z71 65)⟩,⟨(R u84 Z906 84),Z5287,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1724,(R Z5807 u107 107),Z1724,Z1724⟩,⟨Z2748,(R Z6936 u28 28),Z2748,Z2748⟩⟩,⟨⟨(R u71 Z331 71),(R Z4494 u100 100),Z7723,(R u71 Z331 71)⟩,⟨Z1106,Z5413,Z1106,Z1106⟩,⟨Z1920,Z6426,Z1920,Z1920⟩,⟨(R u57 Z2940 57),Z7075,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u12 Z499 12),Z4695,(R u12 Z499 12),(R u12 Z499 12)⟩,⟨(R u121 Z1271 121),Z5547,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2079 u100 100),Z6756,(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨Z3376,Z7209,Z3376,Z3376⟩⟩,⟨⟨(R u7 Z714 7),Z5018,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1487,(R (R Z5674 u100 100) u107 107),Z1487,Z1487⟩,⟨(R (R u112 (R (R Z2501 u110 110) u111 111) 112) u128 128),(R Z6847 u28 28),(R (R u112 (R (R Z2501 u110 110) u111 111) 112) u128 128),(R (R u112 (R (R Z2501 u110 110) u111 111) 112) u128 128)⟩,⟨Z3750,Z7337,Z3750,Z3750⟩⟩⟩,⟨⟨⟨Z194,Z4308,(R Z7596 u28 28),Z194⟩,⟨(R u84 Z997 84),Z5334,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1763,Z5858,Z1763,Z1763⟩,⟨(R u126 Z2809 126),(R Z6982 u28 28),(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u71 Z363 71),Z4534,(R (R Z7760 u28 28) u111 111),(R u71 Z363 71)⟩,⟨(R u7 Z1141 7),(R Z5449 u100 100),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1956,(R Z6550 u28 28),Z1956,Z1956⟩,⟨(R (R u121 Z2964 121) u125 125),Z7111,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u12 Z561 12),Z4927,(R u12 Z561 12),(R u12 Z561 12)⟩,⟨(R Z1336 u94 94),(R Z5587 u100 100),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),Z6785,(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,⟨Z3446,Z7243,Z3446,Z3446⟩⟩,⟨⟨(R u12 Z764 12),Z5048,(R u12 Z764 12),(R u12 Z764 12)⟩,⟨Z1580,(R Z5702 u100 100),Z1580,Z1580⟩,⟨(R u121 Z2547 121),Z6870,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨(R Z3939 u107 107),Z7415,(R Z3939 u107 107),(R Z3939 u107 107)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4058,Z7436,(R u1 Z6 1)⟩,⟨(R u112 Z788 112),Z5197,(R u112 Z788 112),(R u112 Z788 112)⟩,⟨(R u127 Z1586 127),Z5711,(R u127 Z1586 127),(R u127 Z1586 127)⟩,⟨Z2560,Z6877,Z2560,Z2560⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4336 u107 107),Z7613,(R u71 (R u65 Z221 65) 71)⟩,⟨(R u116 (R u84 Z1005 84) 116),(R Z5343 u107 107),(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨Z1770,Z5954,Z1770,Z1770⟩,⟨(R u126 Z2818 126),(R Z6996 u28 28),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u71 Z368 71),Z4543,Z7769,(R u71 Z368 71)⟩,⟨(R u7 Z1149 7),Z5458,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z1966,Z6614,Z1966,Z1966⟩,⟨Z3018,Z7122,Z3018,Z3018⟩⟩,⟨⟨Z609,(R Z4940 u100 100),Z609,Z609⟩,⟨Z1341,(R Z5593 u100 100),Z1341,Z1341⟩,⟨Z2177,(R Z6790 u111 111),Z2177,Z2177⟩,⟨Z3472,(R Z7251 u28 28),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4108,Z7464,(R u65 Z26 65)⟩,⟨(R u65 Z847 65),(R Z5235 u100 100),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1638,(R Z5755 u107 107),Z1638,Z1638⟩,⟨(R u116 Z2640 116),(R Z6898 u111 111),(R u116 Z2640 116),(R u116 Z2640 116)⟩⟩,⟨⟨Z291,Z4403,Z7660,Z291⟩,⟨Z1041,Z5367,Z1041,Z1041⟩,⟨Z1823,Z6058,Z1823,Z1823⟩,⟨(R u127 Z2859 127),Z7039,(R u127 Z2859 127),(R u127 Z2859 127)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4590 u107 107),Z7818,(R u65 Z428 65)⟩,⟨Z1202,Z5484,Z1202,Z1202⟩,⟨(R u7 Z1996 7),(R Z6721 u28 28),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),Z7152,(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨Z646,(R Z4967 u100 100),Z646,Z646⟩,⟨Z1386,(R Z5622 u107 107),Z1386,Z1386⟩,⟨Z2250,Z6813,Z2250,Z2250⟩,⟨Z3546,(R Z7275 u111 111),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4222,Z7506,(R u1 Z42 1)⟩,⟨(R Z888 u20 20),(R Z5268 u107 107),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R u65 Z1698 65),Z5781,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u116 (R u84 Z2705 84) 116),Z6919,(R u116 (R u84 Z2705 84) 116),(R u116 (R u84 Z2705 84) 116)⟩⟩,⟨⟨(R u71 Z319 71),Z4464,Z7698,(R u71 Z319 71)⟩,⟨Z1076,Z5391,Z1076,Z1076⟩,⟨Z1897,Z6306,Z1897,Z1897⟩,⟨Z2907,Z7059,Z2907,Z2907⟩⟩,⟨⟨Z484,Z4638,Z484,Z484⟩,⟨(R u84 Z1226 84),(R Z5522 u100 100),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R Z2052 u48 48),Z6743,(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨Z3325,Z7190,Z3325,Z3325⟩⟩,⟨⟨Z683,(R Z4999 u100 100),Z683,Z683⟩,⟨(R u84 Z1438 84),(R Z5659 u100 100),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R (R (R Z2342 u110 110) u111 111) u125 125),Z6834,(R (R (R Z2342 u110 110) u111 111) u125 125),(R (R (R Z2342 u110 110) u111 111) u125 125)⟩,⟨Z3661,Z7303,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4274,(R Z7568 u28 28),(R u7 (R u1 Z100 1) 7)⟩,⟨Z935,Z5305,Z935,Z935⟩,⟨Z1734,(R Z5814 u107 107),Z1734,Z1734⟩,⟨Z2758,Z6942,Z2758,Z2758⟩⟩,⟨⟨(R u7 Z336 7),(R Z4504 u100 100),(R Z7743 u28 28),(R u7 Z336 7)⟩,⟨Z1121,(R Z5431 u100 100),Z1121,Z1121⟩,⟨Z1925,(R Z6494 u28 28),Z1925,Z1925⟩,⟨(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),Z7084,(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),Z4704,(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R u121 Z1280 121),(R Z5555 u107 107),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u121 Z2115 121),(R Z6761 u111 111),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3385,Z7221,Z3385,Z3385⟩⟩,⟨⟨(R u7 Z723 7),(R Z5026 u107 107),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z5681 u100 100),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨Z2507,Z6857,Z2507,Z2507⟩,⟨Z3757,(R Z7358 u28 28),Z3757,Z3757⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4072,Z7443,(R u1 Z14 1)⟩,⟨(R u112 Z800 112),Z5206,(R u112 Z800 112),(R u112 Z800 112)⟩,⟨(R u127 Z1594 127),Z5715,(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178),Z6886,(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178),(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178)⟩⟩,⟨⟨Z247,Z4354,(R Z7620 u111 111),Z247⟩,⟨(R u116 (R u84 Z1009 84) 116),Z5350,(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨Z1777,Z5978,Z1777,Z1777⟩,⟨Z2828,Z7004,Z2828,Z2828⟩⟩,⟨⟨Z387,(R Z4554 u107 107),Z7783,Z387⟩,⟨(R u71 Z1165 71),Z5468,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z1974 u110 110),Z6654,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u57 Z3032 57),(R Z7130 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z621,Z4946,Z621,Z621⟩,⟨(R (R Z1364 u28 28) u155 155),Z5598,(R (R Z1364 u28 28) u155 155),(R (R Z1364 u28 28) u155 155)⟩,⟨(R Z2187 u110 110),Z6795,(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨Z3498,(R Z7256 u28 28),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4192,Z7469,(R u65 Z30 65)⟩,⟨(R u65 Z854 65),Z5245,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R Z1654 u94 94) u128 128),(R Z5759 u107 107),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R u116 Z2646 116),Z6903,(R u116 Z2646 116),(R u116 Z2646 116)⟩⟩,⟨⟨Z295,(R Z4422 u100 100),Z7667,Z295⟩,⟨Z1049,(R Z5373 u107 107),Z1049,Z1049⟩,⟨Z1831,Z6086,Z1831,Z1831⟩,⟨(R u127 Z2865 127),(R Z7043 u28 28),(R u127 Z2865 127),(R u127 Z2865 127)⟩⟩,⟨⟨Z440,(R Z4602 u107 107),(R Z7824 u111 111),Z440⟩,⟨(R u84 Z1209 84),Z5495,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u71 Z2013 71),Z6726,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R Z3120 u128 128),Z7158,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨Z651,Z4976,Z651,Z651⟩,⟨Z1391,Z5629,Z1391,Z1391⟩,⟨(R u12 Z2257 12),Z6818,(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨Z3608,(R Z7280 u111 111),Z3608,Z3608⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4239,(R Z7523 u28 28),(R u65 Z64 65)⟩,⟨Z897,Z5273,Z897,Z897⟩,⟨(R u65 Z1704 65),(R Z5791 u107 107),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2719,Z6923,Z2719,Z2719⟩⟩,⟨⟨(R u71 Z324 71),(R Z4476 u100 100),Z7708,(R u71 Z324 71)⟩,⟨Z1088,Z5395,Z1088,Z1088⟩,⟨Z1903,(R Z6362 u28 28),Z1903,Z1903⟩,⟨Z2914,Z7068,Z2914,Z2914⟩⟩,⟨⟨(R Z488 u76 76),Z4675,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R u57 Z1239 57),(R Z5527 u100 100),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u112 Z2058 112),Z6748,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z3352,Z7196,Z3352,Z3352⟩⟩,⟨⟨(R (R Z702 u94 94) u110 110),Z5007,(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨Z1464,(R Z5664 u100 100),Z1464,Z1464⟩,⟨(R (R Z2347 u111 111) u125 125),(R Z6839 u28 28),(R (R Z2347 u111 111) u125 125),(R (R Z2347 u111 111) u125 125)⟩,⟨Z3670,Z7320,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4284,(R Z7588 u28 28),(R u71 (R u65 Z126 65) 71)⟩,⟨Z943,Z5317,Z943,Z943⟩,⟨Z1756,Z5826,Z1756,Z1756⟩,⟨(R Z2769 u125 125),(R Z6961 u28 28),(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4508 u100 100),(R Z7750 u28 28),(R u7 Z340 7)⟩,⟨(R Z1127 u94 94),Z5439,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R (R (R Z1945 u46 46) u54 54) u166 166),Z6510,(R (R (R Z1945 u46 46) u54 54) u166 166),(R (R (R Z1945 u46 46) u54 54) u166 166)⟩,⟨(R u121 Z2953 121),Z7095,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u12 Z547 12),Z4716,(R u12 Z547 12),(R u12 Z547 12)⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z5564,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u121 Z2128 121),Z6771,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3413,Z7231,Z3413,Z3413⟩⟩,⟨⟨(R u71 Z739 71),Z5032,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1555,(R Z5685 u100 100),Z1555,Z1555⟩,⟨(R u57 Z2518 57),Z6862,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3824,Z7377,Z3824,Z3824⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4076 u100 100),(R Z7447 u28 28),(R u1 Z18 1)⟩,⟨(R u1 Z814 1),Z5212,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1600,Z5730,Z1600,Z1600⟩,⟨(R u116 Z2599 116),Z6890,(R u116 Z2599 116),(R u116 Z2599 116)⟩⟩,⟨⟨Z268,Z4364,Z7637,Z268⟩,⟨(R u84 Z1013 84),(R Z5355 u100 100),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R (R Z1813 u100 100) u107 107),Z5998,(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨(R Z2847 u63 63),Z7017,(R Z2847 u63 63),(R Z2847 u63 63)⟩⟩,⟨⟨(R u1 Z401 1),Z4568,Z7798,(R u1 Z401 1)⟩,⟨(R u71 Z1172 71),(R Z5473 u107 107),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u7 Z1981 7),Z6713,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z3046 121),(R (R Z7134 u28 28) u111 111),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z628,(R Z4954 u100 100),Z628,Z628⟩,⟨Z1372,Z5609,Z1372,Z1372⟩,⟨Z2200,Z6800,Z2200,Z2200⟩,⟨Z3505,Z7266,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4206 u100 100),Z7474,(R u65 Z34 65)⟩,⟨Z871,(R Z5250 u100 100),Z871,Z871⟩,⟨Z1659,Z5765,Z1659,Z1659⟩,⟨Z2652,Z6908,Z2652,Z2652⟩⟩,⟨⟨(R u7 Z304 7),Z4430,Z7674,(R u7 Z304 7)⟩,⟨Z1060,Z5378,Z1060,Z1060⟩,⟨(R (R Z1844 u52 52) u164 164),Z6142,(R (R Z1844 u52 52) u164 164),(R (R Z1844 u52 52) u164 164)⟩,⟨Z2874,Z7047,Z2874,Z2874⟩⟩,⟨⟨(R u12 Z453 12),(R Z4612 u107 107),(R u12 Z453 12),(R u12 Z453 12)⟩,⟨Z1217,Z5501,Z1217,Z1217⟩,⟨(R Z2024 u111 111),Z6732,(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨(R (R u127 (R (R Z3258 u111 111) u125 125) 127) u128 128),(R Z7164 u111 111),(R (R u127 (R (R Z3258 u111 111) u125 125) 127) u128 128),(R (R u127 (R (R Z3258 u111 111) u125 125) 127) u128 128)⟩⟩,⟨⟨Z657,Z4989,Z657,Z657⟩,⟨(R u84 Z1422 84),Z5645,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R (R (R Z2292 u76 76) u100 100) u107 107),Z6823,(R (R (R Z2292 u76 76) u100 100) u107 107),(R (R (R Z2292 u76 76) u100 100) u107 107)⟩,⟨Z3613,Z7293,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4247,Z7539,(R u65 Z68 65)⟩,⟨(R u84 Z903 84),(R Z5279 u107 107),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1718,(R Z5802 u107 107),Z1718,Z1718⟩,⟨(R (R (R Z2743 u54 54) u61 61) u181 181),Z6928,(R (R (R Z2743 u54 54) u61 61) u181 181),(R (R (R Z2743 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4484 u100 100),Z7718,(R u71 Z328 71)⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),Z5408,(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨Z1911,Z6386,Z1911,Z1911⟩,⟨(R u116 Z2923 116),(R Z7072 u28 28),(R u116 Z2923 116),(R u116 Z2923 116)⟩⟩,⟨⟨(R Z492 u76 76),Z4683,(R Z492 u76 76),(R Z492 u76 76)⟩,⟨(R u121 Z1265 121),Z5540,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u112 Z2071 112),Z6752,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z3372,(R Z7205 u28 28),Z3372,Z3372⟩⟩,⟨⟨(R u7 Z707 7),Z5013,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),(R Z5669 u100 100),(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,⟨(R (R Z2426 u48 48) u63 63),(R Z6843 u28 28),(R (R Z2426 u48 48) u63 63),(R (R Z2426 u48 48) u63 63)⟩,⟨Z3692,(R Z7333 u28 28),Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u12 Z159 12),Z4300,(R Z7592 u28 28),(R u12 Z159 12)⟩,⟨(R u84 Z950 84),Z5323,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R Z1760 u100 100),Z5835,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u126 Z2803 126),Z6975,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u7 Z344 7),Z4524,(R Z7755 u28 28),(R u7 Z344 7)⟩,⟨(R u7 Z1135 7),(R (R Z5445 u100 100) u107 107),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1951,(R Z6538 u28 28),Z1951,Z1951⟩,⟨(R u121 Z2961 121),Z7102,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u12 Z553 12),Z4921,(R u12 Z553 12),(R u12 Z553 12)⟩,⟨Z1317,Z5579,Z1317,Z1317⟩,⟨(R (R (R Z2157 u46 46) u58 58) u170 170),Z6780,(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z2157 u46 46) u58 58) u170 170)⟩,⟨Z3441,Z7240,Z3441,Z3441⟩⟩,⟨⟨(R Z754 u111 111),Z5044,(R Z754 u111 111),(R Z754 u111 111)⟩,⟨(R Z1577 u63 63),(R Z5696 u100 100),(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨(R u121 Z2541 121),(R Z6866 u111 111),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3868,Z7391,Z3868,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4088 u107 107),Z7455,(R u65 Z22 65)⟩,⟨(R u1 Z827 1),Z5219,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z5745,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2629,Z6894,Z2629,Z2629⟩⟩,⟨⟨Z287,Z4384,(R Z7647 u28 28),Z287⟩,⟨(R u84 Z1017 84),(R Z5360 u100 100),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R Z1817 u107 107),Z6014,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R Z2851 u63 63),(R Z7024 u111 111),(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨(R u65 Z421 65),Z4578,Z7804,(R u65 Z421 65)⟩,⟨Z1184,(R Z5478 u107 107),Z1184,Z1184⟩,⟨(R u7 Z1990 7),Z6717,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z3059 121),Z7145,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z635,Z4960,Z635,Z635⟩,⟨Z1377,Z5615,Z1377,Z1377⟩,⟨Z2242,(R Z6808 u28 28),Z2242,Z2242⟩,⟨Z3521,Z7271,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4215,Z7495,(R u1 Z38 1)⟩,⟨Z883,(R Z5255 u100 100),Z883,Z883⟩,⟨(R u65 Z1689 65),Z5776,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u116 Z2693 116),Z6912,(R u116 Z2693 116),(R u116 Z2693 116)⟩⟩,⟨⟨(R u7 Z314 7),Z4447,(R Z7690 u28 28),(R u7 Z314 7)⟩,⟨Z1072,(R Z5384 u107 107),Z1072,Z1072⟩,⟨Z1885,Z6206,Z1885,Z1885⟩,⟨(R (R (R (R Z2900 u52 52) u54 54) u64 64) u184 184),Z7054,(R (R (R (R Z2900 u52 52) u54 54) u64 64) u184 184),(R (R (R (R Z2900 u52 52) u54 54) u64 64) u184 184)⟩⟩,⟨⟨Z472,(R Z4616 u107 107),Z472,Z472⟩,⟨Z1222,(R Z5509 u100 100),Z1222,Z1222⟩,⟨Z2036,(R Z6738 u28 28),Z2036,Z2036⟩,⟨(R u127 (R (R Z3263 u111 111) u125 125) 127),Z7180,(R u127 (R (R Z3263 u111 111) u125 125) 127),(R u127 (R (R Z3263 u111 111) u125 125) 127)⟩⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),(R Z4994 u100 100),(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨(R u84 Z1429 84),(R (R Z5654 u100 100) u107 107),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),(R Z6829 u28 28),(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,⟨Z3645,Z7298,Z3645,Z3645⟩⟩⟩,⟨⟨⟨Z87,(R Z4266 u100 100),Z7548,Z87⟩,⟨Z907,Z5288,Z907,Z907⟩,⟨Z1726,(R Z5808 u107 107),Z1726,Z1726⟩,⟨Z2749,Z6937,Z2749,Z2749⟩⟩,⟨⟨(R u71 Z332 71),(R Z4495 u100 100),Z7729,(R u71 Z332 71)⟩,⟨Z1108,Z5415,Z1108,Z1108⟩,⟨Z1921,Z6430,Z1921,Z1921⟩,⟨(R u57 Z2941 57),Z7076,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u12 Z500 12),Z4698,(R u12 Z500 12),(R u12 Z500 12)⟩,⟨(R u121 Z1274 121),Z5548,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2083,Z6757,Z2083,Z2083⟩,⟨Z3378,Z7210,Z3378,Z3378⟩⟩,⟨⟨(R u7 Z716 7),Z5019,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1490,(R (R Z5675 u100 100) u107 107),Z1490,Z1490⟩,⟨(R u112 (R (R Z2502 u110 110) u111 111) 112),Z6849,(R u112 (R (R Z2502 u110 110) u111 111) 112),(R u112 (R (R Z2502 u110 110) u111 111) 112)⟩,⟨Z3752,Z7347,Z3752,Z3752⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4316,Z7599,(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z998 84),Z5336,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R Z1764 u100 100),Z5860,(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R u126 Z2812 126),Z6986,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u71 Z364 71),Z4535,(R Z7762 u28 28),(R u71 Z364 71)⟩,⟨(R u7 Z1143 7),(R Z5450 u100 100),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1957,(R Z6554 u28 28),Z1957,Z1957⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7112,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u12 Z564 12),Z4931,(R u12 Z564 12),(R u12 Z564 12)⟩,⟨(R Z1337 u94 94),(R Z5588 u100 100),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R (R (R Z2162 u46 46) u58 58) u170 170),Z6786,(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R (R Z2162 u46 46) u58 58) u170 170)⟩,⟨Z3447,Z7244,Z3447,Z3447⟩⟩,⟨⟨(R u12 Z770 12),Z5049,(R u12 Z770 12),(R u12 Z770 12)⟩,⟨Z1581,(R Z5703 u100 100),Z1581,Z1581⟩,⟨(R u121 Z2548 121),(R Z6871 u111 111),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3955,Z7416,Z3955,Z3955⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37745 ok37745)
