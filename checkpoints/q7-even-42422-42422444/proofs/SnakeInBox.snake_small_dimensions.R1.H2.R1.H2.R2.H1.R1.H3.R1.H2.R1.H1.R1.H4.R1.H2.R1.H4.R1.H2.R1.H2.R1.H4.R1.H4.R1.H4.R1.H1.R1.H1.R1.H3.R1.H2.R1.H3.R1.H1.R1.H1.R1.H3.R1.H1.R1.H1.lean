import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s39982 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3424565) (lf 57349) (lf 57349)) (node (lf 11208532131) (lf 837753100688637976) (lf 11208532131) (lf 11208532131)) (node (lf 106115691405487) (lf 8412580088802280210486) (lf 106115691405487) (lf 106115691405487)) (node (lf 1144037465621446862) (lf 1130514566271811592) (lf 1144037465621446862) (lf 1144037465621446862))) (node (node (lf 110511187435657) (lf 3391845) (lf 110511187435657) (lf 110511187435657)) (node (lf 101166882259080) (lf 100062672109596) (lf 101166882259080) (lf 101166882259080)) (node (lf 125908377215173) (lf 954865382698156090) (lf 125908377215173) (lf 125908377215173)) (node (lf 630829) (lf 137999447359520) (lf 630829) (lf 630829))) (node (node (lf 10134659219) (lf 109963243479092) (lf 10134659219) (lf 10134659219)) (node (lf 1369129474381430800) (lf 7896026213243641315372) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 112713566560397) (lf 1117004871196672076) (lf 112713566560397) (lf 112713566560397)) (node (lf 16712130743) (lf 138003608305758) (lf 16712130743) (lf 16712130743))) (node (node (lf 101715631349909) (lf 1026940568519524363) (lf 101715631349909) (lf 101715631349909)) (node (lf 7010591510958326464662) (lf 819754095341912116) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 5839052823) (lf 1026943874570682452) (lf 5839052823) (lf 5839052823)) (node (lf 3383707) (lf 828747003898052630) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1597573) (lf 3309887) (lf 1597573) (lf 1597573)) (node (lf 11611185315) (lf 7822338305145354944536) (lf 11611185315) (lf 11611185315)) (node (lf 175926223028272) (lf 8412634131997808754742) (lf 175926223028272) (lf 175926223028272)) (node (lf 15504007363) (lf 1130488178797658132) (lf 15504007363) (lf 15504007363))) (node (node (lf 112711552868493) (lf 3359091) (lf 112711552868493) (lf 112711552868493)) (node (lf 102266259726498) (lf 112163608428572) (lf 102266259726498) (lf 102266259726498)) (node (lf 12027736550504384708614) (lf 1026922976736215098) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1144045712428351662) (lf 137999850012710) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 83418980840614172431630340) (lf 918836583665713163) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1466419) (lf 8486367059599694495788) (lf 1466419) (lf 1466419)) (node (lf 6375989319) (lf 1026940575230492762) (lf 6375989319) (lf 6375989319)) (node (lf 2089211) (lf 5903624713299868942348) (lf 2089211) (lf 2089211))) (node (node (lf 85232590831888008332066826) (lf 1117019159478976523) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12953526453) (lf 1026930678283665460) (lf 12953526453) (lf 12953526453)) (node (lf 8120885333) (lf 1035951073959657558) (lf 8120885333) (lf 8120885333)) (node (lf 3293455) (lf 8191210137324945391642) (lf 3293455) (lf 3293455)))) (node (node (node (lf 2483200005) (lf 3293511) (lf 2483200005) (lf 2483200005)) (node (lf 8412526040113556504708) (lf 963853890255241240) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 9445602264933595480224) (lf 9371927874227233570870) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 61029942616135) (lf 1130488178931875862) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 81605370723245044590002182) (lf 3408255) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 103915460010125) (lf 1117009263874179100) (lf 103915460010125) (lf 103915460010125)) (node (lf 110514274869385) (lf 1008918479602548800) (lf 110514274869385) (lf 110514274869385)) (node (lf 2056437) (lf 138001461477438) (lf 2056437) (lf 2056437))) (node (node (lf 84022336846697872777953286) (lf 112163608911948) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 169328347856916) (lf 8412634126500250615852) (lf 169328347856916) (lf 169328347856916)) (node (lf 1728595) (lf 1144050658216755320) (lf 1728595) (lf 1728595)) (node (lf 1720444884563640382) (lf 693631313797922828) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 1279039888305586188) (lf 900814493674995736) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 105016045559979) (lf 9150539922645040398388) (lf 105016045559979) (lf 105016045559979)) (node (lf 121510733439179) (lf 9371972930014716657754) (lf 121510733439179) (lf 121510733439179)) (node (lf 3293467) (lf 999900283486847014) (lf 3293467) (lf 3293467)))) (node (node (node (lf 581639) (lf 3227993) (lf 581639) (lf 581639)) (node (lf 8486322024707295297670) (lf 864785690750451740) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 15235375299) (lf 9150449853951027707962) (lf 15235375299) (lf 15235375299)) (node (lf 1071983720075411622) (lf 1130494776270176282) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 3288604689) (lf 1143997876691730443) (lf 3288604689) (lf 3288604689)) (node (lf 7449600047) (lf 1144039658134208540) (lf 7449600047) (lf 7449600047)) (node (lf 113813212455107) (lf 1035951072483262528) (lf 113813212455107) (lf 113813212455107)) (node (lf 2007269) (lf 138001460822078) (lf 2007269) (lf 2007269))) (node (node (lf 13745439023113) (lf 1026932871938015243) (lf 13745439023113) (lf 13745439023113)) (node (lf 105015777091763) (lf 8486484153190006341676) (lf 105015777091763) (lf 105015777091763)) (node (lf 8043744303020015894674) (lf 123158993387596) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 17249067201) (lf 828750302298767380) (lf 17249067201) (lf 17249067201))) (node (node (lf 10625473221738958618640) (lf 7084369463003828371480) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 12953559213) (lf 9150611980239078457396) (lf 12953559213) (lf 12953559213)) (node (lf 1826911) (lf 1144039658134257764) (lf 1826911) (lf 1826911)) (node (lf 3211559) (lf 7453376422963449479230) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 548869) (lf 3359031) (lf 548869) (lf 548869)) (node (lf 11476983971) (lf 1008911879848329240) (lf 11476983971) (lf 11476983971)) (node (lf 140200686117039) (lf 954873084379824182) (lf 140200686117039) (lf 140200686117039)) (node (lf 140752589668572) (lf 1103463281961631756) (lf 140752589668572) (lf 140752589668572))) (node (node (lf 106507) (lf 3228009) (lf 106507) (lf 106507)) (node (lf 58827831894059) (lf 123157785034780) (lf 58827831894059) (lf 58827831894059)) (node (lf 117111747289221) (lf 8412679170193105797178) (lf 117111747289221) (lf 117111747289221)) (node (lf 69826438291535) (lf 1130507971080994852) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 10403111059) (lf 1035926877187244043) (lf 10403111059) (lf 10403111059)) (node (lf 12953460911) (lf 9371765739143089799212) (lf 12953460911) (lf 12953460911)) (node (lf 112713499443340) (lf 1026937276695609428) (lf 112713499443340) (lf 112713499443340)) (node (lf 16577781975) (lf 5903624711100845686792) (lf 16577781975) (lf 16577781975))) (node (node (lf 828750302635278484) (lf 1144034161180262490) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 9076653869361651826838) (lf 900825490670485556) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 122609976631447) (lf 1144037464882528340) (lf 122609976631447) (lf 122609976631447)) (node (lf 3260681) (lf 855785094336987158) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1335443) (lf 3440961) (lf 1335443) (lf 1335443)) (node (lf 125905692565667) (lf 918817893981454360) (lf 125905692565667) (lf 125905692565667)) (node (lf 106115691421857) (lf 8412670160794827784246) (lf 106115691421857) (lf 106115691421857)) (node (lf 7047258211) (lf 1130494775867523092) (lf 7047258211) (lf 7047258211))) (node (node (lf 918828891648401540) (lf 3252619) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 3288703019) (lf 125357748158492) (lf 3288703019) (lf 3288703019)) (node (lf 127007083520195) (lf 1116994970223198266) (lf 127007083520195) (lf 127007083520195)) (node (lf 1949872) (lf 138001058709546) (lf 1949872) (lf 1949872))) (node (node (lf 99516071190661) (lf 1035930175722176523) (lf 99516071190661) (lf 99516071190661)) (node (lf 12282405043) (lf 954873083708735532) (lf 12282405043) (lf 12282405043)) (node (lf 14966972619) (lf 15034024042) (lf 14966972619) (lf 14966972619)) (node (lf 2056413) (lf 6493920523659648335884) (lf 2056413) (lf 2056413))) (node (node (lf 14631002258) (lf 774702701744455704) (lf 14631002258) (lf 14631002258)) (node (lf 136901614280857) (lf 7896125296833490157620) (lf 136901614280857) (lf 136901614280857)) (node (lf 189121772027928) (lf 8486529212276024311894) (lf 189121772027928) (lf 189121772027928)) (node (lf 3277077) (lf 8191210140623480274976) (lf 3277077) (lf 3277077)))) (node (node (node (lf 10000343173) (lf 3244363) (lf 10000343173) (lf 10000343173)) (node (lf 10847144907794593103878) (lf 981868288764755992) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 4765294659) (lf 1144037462869262390) (lf 4765294659) (lf 4765294659)) (node (lf 108203214782563847118798918) (lf 1130496975025029142) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 1433735) (lf 3539327) (lf 1433735) (lf 1433735)) (node (lf 846771849111306380) (lf 117654858416156) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 110514207752328) (lf 8412670166292385923136) (lf 110514207752328) (lf 110514207752328)) (node (lf 2056439) (lf 138002266783818) (lf 2056439) (lf 2056439))) (node (node (lf 84023517546408279781031942) (lf 15034023943) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 101716973625493) (lf 9371864818334892130348) (lf 101716973625493) (lf 101716973625493)) (node (lf 5839151171) (lf 954875278302806092) (lf 5839151171) (lf 5839151171)) (node (lf 140204310388959) (lf 828753600296828940) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 6375612447) (lf 1008900884731887640) (lf 6375612447) (lf 6375612447)) (node (lf 105015911276699) (lf 963869283418030132) (lf 105015911276699) (lf 105015911276699)) (node (lf 122610245001371) (lf 1144034160576118874) (lf 122610245001371) (lf 122610245001371)) (node (lf 3473693) (lf 101166479114282) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1630343) (lf 3391835) (lf 1630343) (lf 1630343)) (node (lf 12416589991) (lf 1026915279751708700) (lf 12416589991) (lf 12416589991)) (node (lf 11953940561512599404548) (lf 981894682412531770) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 66527500755045) (lf 1130507970409906202) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 10805715085) (lf 126450682527755) (lf 10805715085) (lf 10805715085)) (node (lf 16040468655) (lf 7084360466799689891884) (lf 16040468655) (lf 16040468655)) (node (lf 113263389532354) (lf 1026926275271098432) (lf 113263389532354) (lf 113263389532354)) (node (lf 8523817079) (lf 1130525565414785092) (lf 8523817079) (lf 8523817079))) (node (node (lf 1677910025) (lf 123159530078219) (lf 1677910025) (lf 1677910025)) (node (lf 105015777091735) (lf 1035951071141085228) (lf 105015777091735) (lf 105015777091735)) (node (lf 1531270608053633044) (lf 9150611993433217990732) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 2105569) (lf 855785094202769428) (lf 2105569) (lf 2105569))) (node (node (lf 123705863905425) (lf 7896026202248525037592) (lf 123705863905425) (lf 123705863905425)) (node (lf 35738356244535) (lf 1116991671688314932) (lf 35738356244535) (lf 35738356244535)) (node (lf 12913288357382577569822) (lf 1130480481410842632) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3326247) (lf 8781650082664010203198) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 548875) (lf 3359035) (lf 548875) (lf 548875)) (node (lf 15235113123) (lf 918844285347528728) (lf 15235113123) (lf 15235113123)) (node (lf 140200551833775) (lf 1026930678417883190) (lf 140200551833775) (lf 140200551833775)) (node (lf 140752589668512) (lf 1130493675819008012) (lf 140752589668512) (lf 140752589668512))) (node (node (lf 1155085) (lf 3506539) (lf 1155085) (lf 1155085)) (node (lf 90068884532267569981440010) (lf 109964048203804) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 7822338331541218279556) (lf 8486484160886587736122) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 13503584176538181550126) (lf 1130525563267301412) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 14161240211) (lf 837769590141796363) (lf 14161240211) (lf 14161240211)) (node (lf 11879686289) (lf 9371783753541599313964) (lf 11879686289) (lf 11879686289)) (node (lf 1695823) (lf 981902379933450326) (lf 1695823) (lf 1695823)) (node (lf 2039929) (lf 828744803935240200) (lf 2039929) (lf 2039929))) (node (node (lf 1269787) (lf 126458870415371) (lf 1269787) (lf 1269787)) (node (lf 101717107974297) (lf 8412580087702768582708) (lf 101717107974297) (lf 101717107974297)) (node (lf 135804653068439) (lf 9371972926716181774420) (lf 135804653068439) (lf 135804653068439)) (node (lf 3195149) (lf 855766399552307222) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1089541) (lf 3195205) (lf 1089541) (lf 1089541)) (node (lf 15369347237) (lf 1008922874964770840) (lf 15369347237) (lf 15369347237)) (node (lf 106115691323553) (lf 8043744286519220420662) (lf 106115691323553) (lf 106115691323553)) (node (lf 6778560549) (lf 1103486372243030036) (lf 6778560549) (lf 6778560549))) (node (node (lf 139271) (lf 3449251) (lf 139271) (lf 139271)) (node (lf 3020201997) (lf 954875276826345500) (lf 3020201997) (lf 3020201997)) (node (lf 118211393151171) (lf 954873085050912832) (lf 118211393151171) (lf 118211393151171)) (node (lf 974947) (lf 138000118448170) (lf 974947) (lf 974947))) (node (node (lf 810731505810817156) (lf 1144016568389681163) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 12550856883) (lf 1026930677746794540) (lf 12550856883) (lf 12550856883)) (node (lf 16040845519) (lf 125357748207716) (lf 16040845519) (lf 16040845519)) (node (lf 2105533) (lf 7305577262904345001996) (lf 2105533) (lf 2105533))) (node (node (lf 18143888236565) (lf 963853888912588824) (lf 18143888236565) (lf 18143888236565)) (node (lf 9150449853405433594008) (lf 8486421107193269551156) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 1794139) (lf 1026943874973335642) (lf 1794139) (lf 1794139)) (node (lf 3227927) (lf 101166076461092) (lf 3227927) (lf 3227927)))) (node (node (node (lf 11074117765) (lf 3244369) (lf 11074117765) (lf 11074117765)) (node (lf 12282290339) (lf 1117015863091724312) (lf 12282290339) (lf 12282290339)) (node (lf 13356277955) (lf 1116992771199942710) (lf 13356277955) (lf 13356277955)) (node (lf 131407143526567) (lf 1130512368188047382) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 1187857) (lf 9060565003) (lf 1187857) (lf 1187857)) (node (lf 3288719399) (lf 125359358771228) (lf 3288719399) (lf 3288719399)) (node (lf 50032947060803) (lf 1008923977160769600) (lf 50032947060803) (lf 50032947060803)) (node (lf 2056419) (lf 16443179112) (lf 2056419) (lf 2056419))) (node (node (lf 118209782145171) (lf 126457259802635) (lf 118209782145171) (lf 118209782145171)) (node (lf 9002839869819446395028) (lf 8486457131592242069548) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14698586323) (lf 8412679180088710447180) (lf 14698586323) (lf 14698586323)) (node (lf 9445881521099734106334) (lf 101164465651724) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 4228112407) (lf 900818891721572376) (lf 4228112407) (lf 4228112407)) (node (lf 9224227824150620029082) (lf 9371927873127721943092) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 9224362949183415074970) (lf 1144039664711090276) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3211553) (lf 891817192172601406) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1188959098322862084) (lf 3539291) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 11879620745) (lf 1026919677798285340) (lf 11879620745) (lf 11879620745)) (node (lf 117111478853827) (lf 109963645894714) (lf 117111478853827) (lf 117111478853827)) (node (lf 7181262891) (lf 137999044706330) (lf 7181262891) (lf 7181262891))) (node (node (lf 11879587985) (lf 109962706608172) (lf 11879587985) (lf 11879587985)) (node (lf 12819226791) (lf 1008905284120641580) (lf 12819226791) (lf 12819226791)) (node (lf 1679437) (lf 9372062987713613070400) (lf 1679437) (lf 1679437)) (node (lf 8523800679) (lf 1130525565549002822) (lf 8523800679) (lf 8523800679))) (node (node (lf 2214797321) (lf 116555346771979) (lf 2214797321) (lf 2214797321)) (node (lf 135802102669463) (lf 1026915280154820652) (lf 135802102669463) (lf 135802102669463)) (node (lf 1098999269653364884) (lf 8043744303011894837332) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 3187075) (lf 882786897804951572) (lf 3187075) (lf 3187075))) (node (node (lf 123156108083344) (lf 9150404799263056248856) (lf 123156108083344) (lf 123156108083344)) (node (lf 69823350956079) (lf 8043618185729653817398) (lf 69823350956079) (lf 69823350956079)) (node (lf 140202833862875) (lf 1130493675550572552) (lf 140202833862875) (lf 140202833862875)) (lf 3309867)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3506491) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 55528894341157) (lf 123158725328920) (lf 55528894341157) (lf 55528894341157)) (node (lf 1144019871287656622) (lf 7822338321638029361206) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 7181492323) (lf 1130514566540247052) (lf 7181492323) (lf 7181492323))) (node (node (lf 81000834017446539126980612) (lf 3285391) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 837765199746654370) (lf 1026926274868150300) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 8412670172896167501956) (lf 1035951072080609338) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 17114718415) (lf 138001058676774) (lf 17114718415) (lf 17114718415))) (node (node (lf 46731190542357) (lf 1035927978913873974) (lf 46731190542357) (lf 46731190542357)) (node (lf 12953460881) (lf 7896071249239915102252) (lf 12953460881) (lf 12953460881)) (node (lf 7449747535) (lf 117661166813270) (lf 7449747535) (lf 7449747535)) (node (lf 1153058410315284664) (lf 855785093397463048) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 50029859659795) (lf 139653010145291) (lf 50029859659795) (lf 50029859659795)) (node (lf 136902151184567) (lf 954873084245606452) (lf 136902151184567) (lf 136902151184567)) (node (lf 1108007568553951382) (lf 1008926177660452950) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3162383) (lf 828753601236353050) (lf 3162383) (lf 3162383)))) (node (node (node (lf 4630585349) (lf 3162439) (lf 4630585349) (lf 4630585349)) (node (lf 99517413499013) (lf 9371900836136794882072) (lf 99517413499013) (lf 99517413499013)) (node (lf 141300197630113) (lf 9150548930943806783542) (lf 141300197630113) (lf 141300197630113)) (node (lf 134155788370084) (lf 137998642053140) (lf 134155788370084) (lf 134155788370084))) (node (node (lf 647179) (lf 3219847) (lf 647179) (lf 647179)) (node (lf 103915460059301) (lf 963886874261880860) (lf 103915460059301) (lf 103915460059301)) (node (lf 7896134315035445444742) (lf 1026930679088971840) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 811059) (lf 1130512369932877872) (lf 811059) (lf 811059))) (node (node (lf 954862087250813060) (lf 123158187737099) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 12550824083) (lf 1144024268058640428) (lf 12550824083) (lf 12550824083)) (node (lf 1513254010252525584) (lf 1117019164847833190) (lf 1513254010252525584) (lf 1513254010252525584)) (node (lf 1153058959936684220) (lf 666609717644263436) (lf 1153058959936684220) (lf 1153058959936684220))) (node (node (lf 10477894764999764770828) (lf 83569997479960) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 1414164371814629402) (lf 7896161325630509187124) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 1558295504352788506) (lf 1144037465285181530) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3162395) (lf 882806693175001126) (lf 3162395) (lf 3162395)))) (node (node (node (lf 13221798021) (lf 3391829) (lf 13221798021) (lf 13221798021)) (node (lf 15503646887) (lf 9371972893730832941080) (lf 15503646887) (lf 15503646887)) (node (lf 13624729795) (lf 8043645209526441345082) (lf 13624729795) (lf 13624729795)) (node (lf 131407143297191) (lf 137998776467478) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 5435957261) (lf 109961364430872) (lf 5435957261) (lf 5435957261)) (node (lf 4228243499) (lf 139653010145308) (lf 4228243499) (lf 4228243499)) (node (lf 99739700883462732043010058) (lf 8486484164185122619456) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1859763) (lf 1130512370872401982) (lf 1859763) (lf 1859763))) (node (node (lf 963870386017198214) (lf 139651399606398) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 34638307581975) (lf 1008923975818592300) (lf 34638307581975) (lf 34638307581975)) (node (lf 14430134467) (lf 9150566957436944203852) (lf 14430134467) (lf 14430134467)) (node (lf 9408965512754617893054) (lf 828744804740546580) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 35736342749213) (lf 8412526029114077249560) (lf 35736342749213) (lf 35736342749213)) (node (lf 12953559227) (lf 1117015864970772532) (lf 12953559227) (lf 12953559227)) (node (lf 14832853197) (lf 1144050659827368056) (lf 14832853197) (lf 14832853197)) (node (lf 3178789) (lf 909834889216999492) (lf 3178789) (lf 3178789)))) (node (node (node (lf 10268778629) (lf 3277151) (lf 10268778629) (lf 10268778629)) (node (lf 101166882275492) (lf 864791188308672540) (lf 101166882275492) (lf 101166882275492)) (node (lf 125908377182403) (lf 918836585679126586) (lf 125908377182403) (lf 125908377182403)) (node (lf 876621) (lf 1130496975696117792) (lf 876621) (lf 876621))) (node (node (lf 1812111379) (lf 1035922479140667403) (lf 1812111379) (lf 1812111379)) (node (lf 35737416622125) (lf 7084369473998944649260) (lf 35737416622125) (lf 35737416622125)) (node (lf 44535388872717) (lf 123158994157644) (lf 44535388872717) (lf 44535388872717)) (node (lf 7986667575) (lf 1130534361910591562) (lf 7986667575) (lf 7986667575))) (node (node (lf 88520954929289) (lf 1026938369496236043) (lf 88520954929289) (lf 88520954929289)) (node (lf 105015642742935) (lf 1116987273641803820) (lf 105015642742935) (lf 105015642742935)) (node (lf 1761367) (lf 9371909876321398472788) (lf 1761367) (lf 1761367)) (node (lf 3260675) (lf 909808495569223700) (lf 3260675) (lf 3260675))) (node (node (lf 1335331) (lf 7822257240352062128152) (lf 1335331) (lf 1335331)) (node (lf 96111964126363120197550110) (lf 9150422830154240180278) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 140202699612375) (lf 134702523547656) (lf 140202699612375) (lf 140202699612375)) (lf 3309873))))) (node (node (node (node (node (lf 90117) (lf 3473717) (lf 90117) (lf 90117)) (node (lf 11476967587) (lf 9371783742546483036184) (lf 11476967587) (lf 11476967587)) (node (lf 140200686117051) (lf 864791191127326774) (lf 140200686117051) (lf 140200686117051)) (node (lf 1144036915530088654) (lf 137997836746760) (lf 1144036915530088654) (lf 1144036915530088654))) (node (node (lf 13490069641) (lf 3424615) (lf 13490069641) (lf 13490069641)) (node (lf 1400875) (lf 1144014369366392860) (lf 1400875) (lf 1400875)) (node (lf 117111478853765) (lf 9371900854828492554298) (lf 117111478853765) (lf 117111478853765)) (node (lf 1957999) (lf 1130525562998865952) (lf 1957999) (lf 1957999))) (node (node (lf 10403094675) (lf 981883680853491723) (lf 10403094675) (lf 10403094675)) (node (lf 1369129474381414416) (lf 1008906383632285740) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 121509793849485) (lf 1144026468960944204) (lf 121509793849485) (lf 121509793849485)) (node (lf 17114783975) (lf 1130534363252768862) (lf 17114783975) (lf 17114783975))) (node (node (lf 101715094446217) (lf 1035947770123173978) (lf 101715094446217) (lf 101715094446217)) (node (lf 9076653869361651925158) (lf 1008908583192444980) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 47834326425623) (lf 1035951073825439828) (lf 47834326425623) (lf 47834326425623)) (node (lf 3178761) (lf 828750302432985110) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1204359) (lf 3350935) (lf 1204359) (lf 1204359)) (node (lf 12148056227) (lf 7896125281440327368728) (lf 12148056227) (lf 12148056227)) (node (lf 175926223028256) (lf 918834386655871030) (lf 175926223028256) (lf 175926223028256)) (node (lf 15504007331) (lf 1103469879568367636) (lf 15504007331) (lf 15504007331))) (node (node (lf 112711552835717) (lf 3391859) (lf 112711552835717) (lf 112711552835717)) (node (lf 1417261) (lf 116561655005212) (lf 1417261) (lf 1417261)) (node (lf 12027736550504854511622) (lf 9371972912422530613306) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 17248936113) (lf 1130525563401519142) (lf 17248936113) (lf 17248936113))) (node (node (lf 99516071190675) (lf 981886982408585274) (lf 99516071190675) (lf 99516071190675)) (node (lf 3691421747) (lf 864785693569187884) (lf 3691421747) (lf 3691421747)) (node (lf 7449731143) (lf 1117012567778066522) (lf 7449731143) (lf 7449731143)) (node (lf 2056411) (lf 6051198665889813790732) (lf 2056411) (lf 2056411))) (node (node (lf 85232590957989897410068490) (lf 1144040757645852683) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 106115288703129) (lf 109963243241524) (lf 106115288703129) (lf 106115288703129)) (node (lf 5839167513) (lf 123159664476246) (lf 5839167513) (lf 5839167513)) (node (lf 3326223) (lf 828753601639006240) (lf 3326223) (lf 3326223)))) (node (node (node (lf 4630683653) (lf 3342663) (lf 4630683653) (lf 4630683653)) (node (lf 1368103) (lf 9150548914451132366872) (lf 1368103) (lf 1368103)) (node (lf 9445602264933327044768) (lf 1026943872557416502) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 61029942616103) (lf 1130491477466808342) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 1187975) (lf 3441023) (lf 1187975) (lf 1187975)) (node (lf 846773498580123812) (lf 1144030862041055260) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 13490503876) (lf 8412634137495366893632) (lf 13490503876) (lf 13490503876)) (node (lf 2007267) (lf 134703463465030) (lf 2007267) (lf 2007267))) (node (node (lf 84023517438318590189256710) (lf 112163608428555) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 169328347742228) (lf 8486421102795223040044) (lf 169328347742228) (lf 169328347742228)) (node (lf 5839167571) (lf 7896161338824648720460) (lf 5839167571) (lf 5839167571)) (node (lf 1720444884563509310) (lf 8191048000041778364428) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 2214846491) (lf 7527046284777389129752) (lf 2214846491) (lf 2214846491)) (node (lf 105016045559963) (lf 9371900851529957670964) (lf 105016045559963) (lf 105016045559963)) (node (lf 121510733373595) (lf 1035947768177016922) (lf 121510733373595) (lf 121510733373595)) (node (lf 3375389) (lf 101166210678822) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1122439) (lf 3277145) (lf 1122439) (lf 1122439)) (node (lf 11879637157) (lf 109962705862684) (lf 11879637157) (lf 11879637157)) (node (lf 1613893) (lf 918844287629230138) (lf 1613893) (lf 1613893)) (node (lf 1108012517094375590) (lf 1130496975293464602) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 5436088337) (lf 94560953008139) (lf 5436088337) (lf 5436088337)) (node (lf 11879702699) (lf 126450951569436) (lf 11879702699) (lf 11879702699)) (node (lf 120410416455883) (lf 123158188081216) (lf 120410416455883) (lf 120410416455883)) (node (lf 2007253) (lf 1130534361105285182) (lf 2007253) (lf 2007253))) (node (node (lf 1677910037) (lf 1035940071326973963) (lf 1677910037) (lf 1677910037)) (node (lf 101717107957927) (lf 981879283881033772) (lf 101717107957927) (lf 101717107957927)) (node (lf 1744981) (lf 1117015866581385292) (lf 1744981) (lf 1744981)) (node (lf 2105593) (lf 720657311219318804) (lf 2105593) (lf 2105593))) (node (node (lf 10625612834976808796176) (lf 900819991233216536) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 12685058221) (lf 9371972909123995729972) (lf 12685058221) (lf 12685058221)) (node (lf 69825364451415) (lf 1117019159479009382) (lf 69825364451415) (lf 69825364451415)) (node (lf 3227943) (lf 8191246185913173721150) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 155655) (lf 3408183) (lf 155655) (lf 155655)) (node (lf 12013854883) (lf 8412580072309605793816) (lf 12013854883) (lf 12013854883)) (node (lf 105015911309487) (lf 963880283634581558) (lf 105015911309487) (lf 105015911309487)) (node (lf 123709958095008) (lf 1130484879725854732) (lf 123709958095008) (lf 123709958095008))) (node (node (lf 221195) (lf 3342697) (lf 221195) (lf 221195)) (node (lf 90067113590792198824411146) (lf 1026922976333217820) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 125907840311429) (lf 963872581952913466) (lf 125907840311429) (lf 125907840311429)) (node (lf 69826438291503) (lf 1130512369127571492) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 12013723795) (lf 98965107064884) (lf 12013723795) (lf 12013723795)) (node (lf 1450159) (lf 7084387488397454164012) (lf 1450159) (lf 1450159)) (node (lf 120960038027404) (lf 116561655185492) (lf 120960038027404) (lf 120960038027404)) (node (lf 16577781943) (lf 828743704423596040) (lf 16577781943) (lf 16577781943))) (node (node (lf 828746454143238280) (lf 1144034160575987723) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 9076653868811560468630) (lf 7527136372163099492404) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 118211661586583) (lf 8486529211176512684116) (lf 118211661586583) (lf 118211661586583)) (node (lf 3293449) (lf 999900282413105174) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1597587) (lf 3522881) (lf 1597587) (lf 1597587)) (node (lf 125906229436579) (lf 9150503878454858579992) (lf 125906229436579) (lf 125906229436579)) (node (lf 106115691389105) (lf 954863183674900534) (lf 106115691389105) (lf 106115691389105)) (node (lf 6778806309) (lf 1130496974890811412) (lf 6778806309) (lf 6778806309))) (node (node (lf 112161729937549) (lf 3375481) (lf 112161729937549) (lf 112161729937549)) (node (lf 24741897609229) (lf 126457259802652) (lf 24741897609229) (lf 24741897609229)) (node (lf 118211393167559) (lf 1144016568390074426) (lf 118211393167559) (lf 118211393167559)) (node (lf 17181819056) (lf 1130507971483648042) (lf 17181819056) (lf 17181819056))) (node (node (lf 117108257235077) (lf 102261695397895) (lf 117108257235077) (lf 117108257235077)) (node (lf 12550840499) (lf 963880282963492908) (lf 12550840499) (lf 12550840499)) (node (lf 16040714443) (lf 136354475868280) (lf 16040714443) (lf 16040714443)) (node (lf 2056381) (lf 828743704692031500) (lf 2056381) (lf 2056381))) (node (node (lf 14631256219) (lf 864774695634042904) (lf 14631256219) (lf 14631256219)) (node (lf 12953526425) (lf 8043699249423435006004) (lf 12953526425) (lf 12953526425)) (node (lf 1549304248285167640) (lf 1026938369899003990) (lf 1549304248285167640) (lf 1549304248285167640)) (node (lf 3326229) (lf 8781505950983259668512) (lf 3326229) (lf 3326229)))) (node (node (node (lf 11074084997) (lf 3342667) (lf 11074084997) (lf 11074084997)) (node (lf 10847144912192639614982) (lf 1026943870544150552) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 5033730115) (lf 1026920777712959542) (lf 5033730115) (lf 5033730115)) (node (lf 108203214782563847118798886) (lf 1130500273559961622) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 1695879) (lf 15033491467) (lf 1695879) (lf 1695879)) (node (lf 846773498580074636) (lf 123159932780572) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 13490503816) (lf 954868681233039424) (lf 13490503816) (lf 13490503816)) (node (lf 2023651) (lf 16443179088) (lf 2023651) (lf 2023651))) (node (node (lf 100615582834835) (lf 15034024071) (lf 100615582834835) (lf 100615582834835)) (node (lf 103915996881045) (lf 7896161321232462676012) (lf 103915996881045) (lf 103915996881045)) (node (lf 6107586627) (lf 9150539935839179931724) (lf 6107586627) (lf 6107586627)) (node (lf 140204310388927) (lf 828755799320117260) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 2080595991) (lf 8412490000317058220056) (lf 2080595991) (lf 2080595991)) (node (lf 105015911211163) (lf 1008926175378751540) (lf 105015911211163) (lf 105015911211163)) (node (lf 120410684874907) (lf 1035953273654001764) (lf 120410684874907) (lf 120410684874907)) (node (lf 3490077) (lf 7305766430581369323562) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1122313) (lf 3440987) (lf 1122313) (lf 1122313)) (node (lf 11879637129) (lf 94565113888796) (lf 11879637129) (lf 11879637129)) (node (lf 11953940565910645915652) (lf 123158725607482) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 197919140266084) (lf 1130511268944838682) (lf 197919140266084) (lf 197919140266084))) (node (node (lf 11879456909) (lf 7113768971) (lf 11879456909) (lf 11879456909)) (node (lf 11745452199) (lf 900818893063749676) (lf 11745452199) (lf 11745452199)) (node (lf 119860593524939) (lf 9371972915721065496640) (lf 119860593524939) (lf 119860593524939)) (node (lf 8121147495) (lf 1130534361507938372) (lf 8121147495) (lf 8121147495))) (node (node (lf 18143619751945) (lf 1026937269984591883) (lf 18143619751945) (lf 18143619751945)) (node (lf 135802505339063) (lf 123156845903916) (lf 135802505339063) (lf 135802505339063)) (node (lf 117112149942421) (lf 9150621000632472748108) (lf 117112149942421) (lf 117112149942421)) (node (lf 2105537) (lf 101165002719252) (lf 2105537) (lf 2105537))) (node (node (lf 123708011454617) (lf 1008906382290108440) (lf 123708011454617) (lf 123708011454617)) (node (lf 69823350956091) (lf 1144013269855191092) (lf 69823350956091) (lf 69823350956091)) (node (lf 12913288357382309134366) (lf 1130485978969063432) (lf 12913288357382309134366) (lf 12913288357382309134366)) (lf 3162411)))) (node (node (node (node (lf 286739) (lf 3391803) (lf 286739) (lf 286739)) (node (lf 8338730055520019054755) (lf 954873082366558232) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 864796144299327662) (lf 109963377459254) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 140752589652128) (lf 1130494775330652172) (lf 140752589652128) (lf 140752589652128))) (node (node (lf 42334217805837) (lf 3539307) (lf 42334217805837) (lf 42334217805837)) (node (lf 102816082665643) (lf 954868679756480540) (lf 102816082665643) (lf 102816082665643)) (node (lf 8412634141899923931268) (lf 981886980462428218) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 17114718439) (lf 1130534359360454692) (lf 17114718439) (lf 17114718439))) (node (node (lf 7748434236364146507923) (lf 864791188308672523) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1450157) (lf 900825490133614636) (lf 1450157) (lf 1450157)) (node (lf 5436465227) (lf 123159665246294) (lf 5436465227) (lf 5436465227)) (node (lf 8121147497) (lf 6272586614173472079880) (lf 8121147497) (lf 8121147497))) (node (node (lf 32437539397651) (lf 15033491562) (lf 32437539397651) (lf 32437539397651)) (node (lf 136901614297269) (lf 864790091615698996) (lf 136901614297269) (lf 136901614297269)) (node (lf 135804116066455) (lf 1035944469642133588) (lf 135804116066455) (lf 135804116066455)) (node (lf 3244301) (lf 8781505945485701529622) (lf 3244301) (lf 3244301)))) (node (node (node (lf 872488965) (lf 3227973) (lf 872488965) (lf 872488965)) (node (lf 12148056197) (lf 8412670144302153367576) (lf 12148056197) (lf 12148056197)) (node (lf 141300197744801) (lf 1008923976489680950) (lf 141300197744801) (lf 141300197744801)) (node (lf 13134550210374361710628) (lf 1130512368053829652) (lf 13134550210374361710628) (lf 13134550210374361710628))) (node (node (lf 253969) (lf 3473785) (lf 253969) (lf 253969)) (node (lf 97318390292645) (lf 123158993141788) (lf 97318390292645) (lf 97318390292645)) (node (lf 127007486173379) (lf 963880284305670208) (lf 127007486173379) (lf 127007486173379)) (node (lf 974931) (lf 1130525563669954602) (lf 974931) (lf 974931))) (node (node (lf 954846693886673028) (lf 109964048203783) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 12282388643) (lf 1035937877001551916) (lf 12282388643) (lf 12282388643)) (node (lf 1071978770998051014) (lf 1117018065336205412) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 2007261) (lf 7453151215494289850380) (lf 2007261) (lf 2007261))) (node (node (lf 18143888236557) (lf 123155503087640) (lf 18143888236557) (lf 18143888236557)) (node (lf 1531963) (lf 918833287144243252) (lf 1531963) (lf 1531963)) (node (lf 52232909840411) (lf 1035951074228093018) (lf 52232909840411) (lf 52232909840411)) (node (lf 3277079) (lf 828755801064947750) (lf 3277079) (lf 3277079)))) (node (node (node (lf 13221601413) (lf 3260753) (lf 13221601413) (lf 13221601413)) (node (lf 15503515811) (lf 1144037460855996440) (lf 15503515811) (lf 15503515811)) (node (lf 13624713411) (lf 1144014369366818870) (lf 13624713411) (lf 13624713411)) (node (lf 127008828350631) (lf 1130514567211335702) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 1140957193) (lf 774702701744422923) (lf 1140957193) (lf 1140957193)) (node (lf 4228259887) (lf 126458870415388) (lf 4228259887) (lf 4228259887)) (node (lf 58829979623499) (lf 8412679173491640680512) (lf 58829979623499) (lf 58829979623499)) (node (lf 2056403) (lf 16845832296) (lf 2056403) (lf 2056403))) (node (node (lf 819738705199775878) (lf 13422641159) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 9002857884217955877012) (lf 954857686116761644) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14295916739) (lf 963882477557563468) (lf 14295916739) (lf 14295916739)) (node (lf 9445881521099734106302) (lf 101164465848332) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 6375596055) (lf 7527082313574408159256) (lf 6375596055) (lf 6375596055)) (node (lf 9224227824150619963546) (lf 1026943872423198772) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 9224371956382669815962) (lf 1117019166458445926) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3244321) (lf 104465953325118) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1188963496369373188) (lf 3162463) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 12416491657) (lf 98963160465436) (lf 12416491657) (lf 12416491657)) (node (lf 125907571876035) (lf 1117002671233892410) (lf 125907571876035) (lf 125907571876035)) (node (lf 61030076604459) (lf 1130525562596212762) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 792721505079361672) (lf 918828891043889196) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 16040452263) (lf 8412526040109193527340) (lf 16040452263) (lf 16040452263)) (node (lf 44535388921925) (lf 954875284611039308) (lf 44535388921925) (lf 44535388921925)) (node (lf 8523800663) (lf 1130534361642156102) (lf 8523800663) (lf 8523800663))) (node (node (lf 88520954929301) (lf 1144030862041055243) (lf 88520954929301) (lf 88520954929301)) (node (lf 105015642841255) (lf 9150611975841031946284) (lf 105015642841255) (lf 105015642841255)) (node (lf 1098995421161226388) (lf 1008923978502946900) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3195139) (lf 891794097059708948) (lf 3195139) (lf 3195139))) (node (node (lf 123158188531864) (lf 9371765728147973521432) (lf 123158188531864) (lf 123158188531864)) (node (lf 69823350956063) (lf 1008908583326662710) (lf 69823350956063) (lf 69823350956063)) (node (lf 123710025162959) (lf 1130494775062216712) (lf 123710025162959) (lf 123710025162959)) (lf 3178801)))) (node (node (node (node (lf 1106053) (lf 3522875) (lf 1106053) (lf 1106053)) (node (lf 55528894275589) (lf 1026930676404617240) (lf 55528894275589) (lf 55528894275589)) (node (lf 1144019321196298414) (lf 7896125297933001785398) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 15504023779) (lf 137998105182220) (lf 15504023779) (lf 15504023779))) (node (node (lf 81000834017453136398098442) (lf 3309935) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 95669055742114) (lf 1035933474257109020) (lf 95669055742114) (lf 95669055742114)) (node (lf 1630279) (lf 123157785428026) (lf 1630279) (lf 1630279)) (node (lf 17114718383) (lf 1130507971215212582) (lf 17114718383) (lf 17114718383))) (node (node (lf 46732801155093) (lf 1035927976698888203) (lf 46732801155093) (lf 46732801155093)) (node (lf 1581233) (lf 8043645201829859950636) (lf 1581233) (lf 1581233)) (node (lf 5302214727) (lf 1117010368754810966) (lf 5302214727) (lf 5302214727)) (node (lf 1153058410315284664) (lf 101164197412872) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 50031738740763) (lf 1035953265466703883) (lf 50031738740763) (lf 50031738740763)) (node (lf 12416639129) (lf 963880283500363828) (lf 12416639129) (lf 12416639129)) (node (lf 1108003719927611542) (lf 8486484176279750525014) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3211535) (lf 6494019610548032061466) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1409392645) (lf 3211591) (lf 1409392645) (lf 1409392645)) (node (lf 125906229502117) (lf 8043744270026546003992) (lf 125906229502117) (lf 125906229502117)) (node (lf 7121298999747529801888) (lf 1008926175512969270) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 1099004218327990436) (lf 1103503964429336596) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 385055) (lf 3416479) (lf 385055) (lf 385055)) (node (lf 95119232770189) (lf 123159530078236) (lf 95119232770189) (lf 95119232770189)) (node (lf 8486430125394151096454) (lf 109964048547904) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 679987) (lf 1130514568956166192) (lf 679987) (lf 679987))) (node (node (lf 1237015) (lf 105560230330379) (lf 1237015) (lf 1237015)) (node (lf 6863008549520194945170) (lf 7822338316140471222316) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1513254010252525584) (lf 1144040762612105318) (lf 1513254010252525584) (lf 1513254010252525584)) (node (lf 2089087) (lf 8781316788803793485836) (lf 2089087) (lf 2089087))) (node (node (lf 1279039888305635348) (lf 1116976278524887064) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 1414164371814563866) (lf 1008922876843819060) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 12765570287405265141786) (lf 8486529214475047567450) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3195163) (lf 891813892429758502) (lf 3195163) (lf 3195163)))) (node (node (node (lf 73735) (lf 3539285) (lf 73735) (lf 73735)) (node (lf 127005338427555) (lf 1116976278525526040) (lf 127005338427555) (lf 127005338427555)) (node (lf 14161600707) (lf 1008911882130030650) (lf 14161600707) (lf 14161600707)) (node (lf 135805189808295) (lf 1130534358420930582) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 2214731785) (lf 123155503054859) (lf 2214731785) (lf 2214731785)) (node (lf 7449468971) (lf 1035953265466703900) (lf 7449468971) (lf 7449468971)) (node (lf 99740291179273090748661770) (lf 981890278997311552) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1728691) (lf 1130514569895690302) (lf 1728691) (lf 1728691))) (node (node (lf 963870385950048390) (lf 139651399532555) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 11437512784544503578662) (lf 8412679162496524402732) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 14430134419) (lf 9371927886321861476428) (lf 14430134419) (lf 14430134419)) (node (lf 17249067257) (lf 8781325800401094754324) (lf 17249067257) (lf 17249067257))) (node (node (lf 35736342732825) (lf 810731502924365848) (lf 35736342732825) (lf 35736342732825)) (node (lf 12685107381) (lf 1144037462735044660) (lf 12685107381) (lf 12685107381)) (node (lf 15101305045) (lf 9150621013826612281444) (lf 15101305045) (lf 15101305045)) (node (lf 3195173) (lf 107764488208452) (lf 3195173) (lf 3195173)))) (node (node (node (lf 110511187370117) (lf 3318163) (lf 110511187370117) (lf 110511187370117)) (node (lf 96768164659336) (lf 109963377033244) (lf 96768164659336) (lf 96768164659336)) (node (lf 117111747322053) (lf 7896161328929044070458) (lf 117111747322053) (lf 117111747322053)) (node (lf 876589) (lf 138001058627616) (lf 876589) (lf 876589))) (node (node (lf 5570207763) (lf 94565113888779) (lf 5570207763) (lf 5570207763)) (node (lf 11215908654132681342992) (lf 900819992575393836) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 5436448781) (lf 1026932878649098316) (lf 5436448781) (lf 5436448781)) (node (lf 17114800375) (lf 138003608223824) (lf 17114800375) (lf 17114800375))) (node (node (lf 101715631349911) (lf 1035945568885194763) (lf 101715631349911) (lf 101715631349911)) (node (lf 135802505322663) (lf 1144008871808679980) (lf 135802505322663) (lf 135802505322663)) (node (lf 6376054855) (lf 1008926177526235220) (lf 6376054855) (lf 6376054855)) (node (lf 3318163) (lf 81370840432660) (lf 3318163) (lf 3318163))) (node (node (lf 2617548835) (lf 7896044216647034552344) (lf 2617548835) (lf 2617548835)) (node (lf 96114251527134608588390430) (lf 900825490804703286) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 140202699579599) (lf 138001058430984) (lf 140202699579599) (lf 140202699579599)) (lf 3326257))))) (node (node (node (node (node (lf 155653) (lf 3506485) (lf 155653) (lf 155653)) (node (lf 12013838499) (lf 900825488791437336) (lf 12013838499) (lf 12013838499)) (node (lf 106115691372719) (lf 9150449851752004452406) (lf 106115691372719) (lf 106115691372719)) (node (lf 123710025212065) (lf 1130525561388253192) (lf 123710025212065) (lf 123710025212065))) (node (node (lf 13490135177) (lf 3457383) (lf 13490135177) (lf 13490135177)) (node (lf 32438747504683) (lf 864793387331960860) (lf 32438747504683) (lf 32438747504683)) (node (lf 125907571875973) (lf 8043744288718243676218) (lf 125907571875973) (lf 125907571875973)) (node (lf 69826438324327) (lf 1130494776941264932) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 12013707411) (lf 123157382332427) (lf 12013707411) (lf 12013707411)) (node (lf 11879702701) (lf 8412535047308448284716) (lf 11879702701) (lf 11879702701)) (node (lf 121509793800333) (lf 963886881912307796) (lf 121509793800333) (lf 121509793800333)) (node (lf 17114783959) (lf 5460866824533992112136) (lf 17114783959) (lf 17114783959))) (node (node (lf 101715631349897) (lf 1035947767908483083) (lf 101715631349897) (lf 101715631349897)) (node (lf 9076653869361651925142) (lf 8412553066105004310580) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 52232641372183) (lf 123159530258516) (lf 52232641372183) (lf 52232641372183)) (node (lf 3211529) (lf 828753600967917590) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1335431) (lf 3375425) (lf 1335431) (lf 1335431)) (node (lf 15369281699) (lf 1008918476918194200) (lf 15369281699) (lf 15369281699)) (node (lf 175926222913568) (lf 7896161326730020814902) (lf 175926222913568) (lf 175926222913568)) (node (lf 1035953273856082082) (lf 1130493676355878932) (lf 1035953273856082082) (lf 1035953273856082082))) (node (node (lf 94567664820356) (lf 3424627) (lf 94567664820356) (lf 94567664820356)) (node (lf 26941055131685) (lf 117661166649372) (lf 26941055131685) (lf 26941055131685)) (node (lf 98531217821735768159698950) (lf 1035930175990972474) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 2097390) (lf 1130534359494672422) (lf 2097390) (lf 2097390))) (node (node (lf 117108257235091) (lf 123157785034763) (lf 117108257235091) (lf 117108257235091)) (node (lf 3959857203) (lf 9371810775139363586092) (lf 3959857203) (lf 3959857203)) (node (lf 7449862223) (lf 125359359590500) (lf 7449862223) (lf 7449862223)) (node (lf 2056379) (lf 6124985642184786214924) (lf 2056379) (lf 2056379))) (node (node (lf 120409073868947) (lf 139647037456490) (lf 120409073868947) (lf 120409073868947)) (node (lf 12416622745) (lf 1117002670831239220) (lf 12416622745) (lf 12416622745)) (node (lf 8120885273) (lf 1117015867252473942) (lf 8120885273) (lf 8120885273)) (node (lf 3195157) (lf 747685504442744864) (lf 3195157) (lf 3195157)))) (node (node (node (lf 4630814725) (lf 3162443) (lf 4630814725) (lf 4630814725)) (node (lf 56628540203047) (lf 9371909843336049639448) (lf 56628540203047) (lf 56628540203047)) (node (lf 9445602263833815416992) (lf 123157516992566) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 57731273252903) (lf 1130493676490096662) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 1433745) (lf 3473791) (lf 1433745) (lf 1433745)) (node (lf 792728653582860428) (lf 123159664312348) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 110514207752328) (lf 918839884214009920) (lf 110514207752328) (lf 110514207752328)) (node (lf 2007251) (lf 138001998348358) (lf 2007251) (lf 2007251))) (node (node (lf 84023517546404981246148614) (lf 116561655423060) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 103915996995733) (lf 918828889097732140) (lf 103915996995733) (lf 103915996995733)) (node (lf 6107603027) (lf 1008922878454431820) (lf 6107603027) (lf 6107603027)) (node (lf 141304358887615) (lf 828750301761896460) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 2214846487) (lf 7822194189957278826520) (lf 2214846487) (lf 2214846487)) (node (lf 103916399583387) (lf 1008923976355463220) (lf 103916399583387) (lf 103916399583387)) (node (lf 122610245066955) (lf 9371981937213971415130) (lf 122610245066955) (lf 122610245066955)) (node (lf 3391773) (lf 1071957877524906022) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1237127) (lf 3342681) (lf 1237127) (lf 1237127)) (node (lf 12416508069) (lf 954857684640038940) (lf 12416508069) (lf 12416508069)) (node (lf 55531042086981) (lf 954873084648259642) (lf 55531042086981) (lf 55531042086981)) (node (lf 1108016365720617126) (lf 1130500273828397082) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 5436219409) (lf 15032614919) (lf 5436219409) (lf 5436219409)) (node (lf 11879702695) (lf 136347495776284) (lf 11879702695) (lf 11879702695)) (node (lf 120410282221763) (lf 1117015865776078912) (lf 120410282221763) (lf 120410282221763)) (node (lf 2007221) (lf 1130512371275055172) (lf 2007221) (lf 2007221))) (node (node (lf 18143619768329) (lf 112157300195339) (lf 18143619768329) (lf 18143619768329)) (node (lf 101717107957911) (lf 9371927868729675431980) (lf 101717107957911) (lf 101717107957911)) (node (lf 5704933397) (lf 1144037464345657420) (lf 5704933397) (lf 5704933397)) (node (lf 17249018081) (lf 8781370836397368541204) (lf 17249018081) (lf 17249018081))) (node (node (lf 10625612834976808763408) (lf 7527091320773662916632) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 864795044787683500) (lf 1035926877456089140) (lf 864795044787683500) (lf 864795044787683500)) (node (lf 69825364451407) (lf 1144040757645885542) (lf 69825364451407) (lf 69825364451407)) (node (lf 3260711) (lf 999903577189777470) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 155659) (lf 3424567) (lf 155659) (lf 155659)) (node (lf 15235080355) (lf 864774698452910104) (lf 15235080355) (lf 15235080355)) (node (lf 140200551866551) (lf 981894682144096310) (lf 140200551866551) (lf 140200551866551)) (node (lf 1153045214564941984) (lf 1130485979237498892) (lf 1153045214564941984) (lf 1153045214564941984))) (node (node (lf 352267) (lf 3441003) (lf 352267) (lf 352267)) (node (lf 90068884478223274941366282) (lf 102261695397916) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 125908377182341) (lf 1008926175781404730) (lf 125908377182341) (lf 125908377182341)) (node (lf 13503516619794991923246) (lf 1130514568150859812) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 14161207443) (lf 98963160465419) (lf 14161207443) (lf 14161207443)) (node (lf 12953460911) (lf 1008908582655574060) (lf 12953460911) (lf 12953460911)) (node (lf 990904631520952460) (lf 1117009269243183188) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 16577650871) (lf 666607518621007880) (lf 16577650871) (lf 16577650871))) (node (node (lf 828750302635278472) (lf 125359359058020) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 106115288719541) (lf 7822284277342989189172) (lf 106115288719541) (lf 106115288719541)) (node (lf 135804653068487) (lf 1026937270387376212) (lf 135804653068487) (lf 135804653068487)) (node (lf 3326217) (lf 7305766419586253045782) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1597603) (lf 3547567) (lf 1597603) (lf 1597603)) (node (lf 12148121765) (lf 7896161310237346398232) (lf 12148121765) (lf 12148121765)) (node (lf 106115691389089) (lf 9150539923744552026166) (lf 106115691389089) (lf 106115691389089)) (node (lf 7047258149) (lf 1103478675661520916) (lf 7047258149) (lf 7047258149))) (node (node (lf 112161729912964) (lf 3408249) (lf 112161729912964) (lf 112161729912964)) (node (lf 26941055082509) (lf 13422641180) (lf 26941055082509) (lf 26941055082509)) (node (lf 127007486189767) (lf 9372062984415078187066) (lf 127007486189767) (lf 127007486189767)) (node (lf 17181819056) (lf 1130512369530224682) (lf 17181819056) (lf 17181819056))) (node (node (lf 117110136316053) (lf 102263641948218) (lf 117110136316053) (lf 117110136316053)) (node (lf 12148170915) (lf 981894681473007660) (lf 12148170915) (lf 12148170915)) (node (lf 14966972615) (lf 139653010751614) (lf 14966972615) (lf 14966972615)) (node (lf 2105589) (lf 7010429357724455305228) (lf 2105589) (lf 2105589))) (node (node (lf 119859250946194) (lf 109961363554328) (lf 119859250946194) (lf 119859250946194)) (node (lf 16711688377) (lf 1008918478797242420) (lf 16711688377) (lf 16711688377)) (node (lf 189124053745688) (lf 9371972927815693402198) (lf 189124053745688) (lf 189124053745688)) (node (lf 3162391) (lf 828753601907441700) (lf 3162391) (lf 3162391)))) (node (node (node (lf 13221568645) (lf 3178833) (lf 13221568645) (lf 13221568645)) (node (lf 10847144912193109417990) (lf 1035951069798907928) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 5033746499) (lf 9371972910223507357750) (lf 5033746499) (lf 5033746499)) (node (lf 108203214755541699262988326) (lf 138001058545686) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 1695919) (lf 125353386082315) (lf 1695919) (lf 1695919)) (node (lf 1433647) (lf 1026940568519524380) (lf 1433647) (lf 1433647)) (node (lf 13490487432) (lf 9150539929242110165056) (lf 13490487432) (lf 13490487432)) (node (lf 2023635) (lf 16845832272) (lf 2023635) (lf 2023635))) (node (node (lf 118207768879251) (lf 125357748445284) (lf 118207768879251) (lf 118207768879251)) (node (lf 9002857885867424759972) (lf 1008922876306948140) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 6107586579) (lf 8043744298613848326220) (lf 6107586579) (lf 6107586579)) (node (lf 140204310257855) (lf 882806691430170636) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 4228112411) (lf 9150359763266782461976) (lf 4228112411) (lf 4228112411)) (node (lf 102816351084699) (lf 8412697181293080428596) (lf 102816351084699) (lf 102816351084699)) (node (lf 9224371956933029675210) (lf 125359358820452) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3522845) (lf 909820590197129258) (lf 3522845) (lf 3522845)))) (node (node (node (lf 9739988966106397196292) (lf 3473755) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 12416508041) (lf 954862082686615580) (lf 12416508041) (lf 12416508041)) (node (lf 11953940565911115702276) (lf 1026930678686318650) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 197920146923620) (lf 1130512368456482842) (lf 197920146923620) (lf 197920146923620))) (node (node (lf 10805715081) (lf 139646432673803) (lf 10805715081) (lf 10805715081)) (node (lf 12819226795) (lf 7527082324569524437036) (lf 12819226795) (lf 12819226795)) (node (lf 119860459299010) (lf 1035933474525855808) (lf 119860459299010) (lf 119860459299010)) (node (lf 8121147479) (lf 1130514570432561222) (lf 8121147479) (lf 8121147479))) (node (node (lf 2214797333) (lf 1035944469373550603) (lf 2214797333) (lf 2214797333)) (node (lf 101717107859607) (lf 1117015864433901612) (lf 101717107859607) (lf 101717107859607)) (node (lf 121510330671253) (lf 1117004865827848268) (lf 121510330671253) (lf 121510330671253)) (node (lf 17248821441) (lf 7453367392674450538516) (lf 17248821441) (lf 17248821441))) (node (node (lf 123708011454609) (lf 8412535036313332006936) (lf 123708011454609) (lf 123708011454609)) (node (lf 35738356211759) (lf 900822192269770806) (lf 35738356211759) (lf 35738356211759)) (node (lf 105785658223678075989245982) (lf 1130488177992351752) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (lf 3195179)))) (node (node (node (node (lf 548883) (lf 3440955) (lf 548883) (lf 548883)) (node (lf 1351717) (lf 963880281621315608) (lf 1351717) (lf 1351717)) (node (lf 1144019871287689398) (lf 1117002670965456950) (lf 1144019871287689398) (lf 1144019871287689398)) (node (lf 1859683) (lf 1130507969470382092) (lf 1859683) (lf 1859683))) (node (node (lf 80999653353768227677749252) (lf 3162479) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 102815948431523) (lf 963875879145439260) (lf 102815948431523) (lf 102815948431523)) (node (lf 8412670170696942895236) (lf 9371927876426256826426) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16040911055) (lf 1130496976098770982) (lf 16040911055) (lf 16040911055))) (node (node (lf 1220629) (lf 109963377696822) (lf 1220629) (lf 1220629)) (node (lf 12953460909) (lf 7527136367765052981292) (lf 12953460909) (lf 12953460909)) (node (lf 5436465223) (lf 1026938376207237206) (lf 5436465223) (lf 5436465223)) (node (lf 206716307161192) (lf 828750301493461000) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 50029725442067) (lf 15033253899) (lf 50029725442067) (lf 50029725442067)) (node (lf 12953526455) (lf 9371810779537410097204) (lf 12953526455) (lf 12953526455)) (node (lf 1108007568553951430) (lf 1117009263874359380) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 3260685) (lf 6272613645666841002010) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1409359877) (lf 3260741) (lf 1409359877) (lf 1409359877)) (node (lf 15369412773) (lf 954846691000483864) (lf 15369412773) (lf 15369412773)) (node (lf 106115557105825) (lf 8412679167994082541622) (lf 106115557105825) (lf 106115557105825)) (node (lf 125909316706469) (lf 1130514567077117972) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 647185) (lf 3539321) (lf 647185) (lf 647185)) (node (lf 103915728511147) (lf 112157300195356) (lf 103915728511147) (lf 103915728511147)) (node (lf 127008023044291) (lf 981894682815184960) (lf 127008023044291) (lf 127008023044291)) (node (lf 974899) (lf 1130534359763107882) (lf 974899) (lf 974899))) (node (node (lf 954862087250813074) (lf 109964048785472) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 12282388627) (lf 109962706370604) (lf 12282388627) (lf 12282388627)) (node (lf 184723389923404) (lf 1144039663100477540) (lf 184723389923404) (lf 184723389923404)) (node (lf 2007229) (lf 666609716033650700) (lf 2007229) (lf 2007229))) (node (node (lf 15944730714125) (lf 1026904284635299864) (lf 15944730714125) (lf 15944730714125)) (node (lf 34638576050203) (lf 9150503893848021368884) (lf 34638576050203) (lf 34638576050203)) (node (lf 1558297154224275482) (lf 123159932911706) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3293463) (lf 828759099599880230) (lf 3293463) (lf 3293463)))) (node (node (node (lf 11074183301) (lf 3293521) (lf 11074183301) (lf 11074183301)) (node (lf 12282355879) (lf 1026904285038542872) (lf 12282355879) (lf 12282355879)) (node (lf 14161584323) (lf 9372062982216054931510) (lf 14161584323) (lf 14161584323)) (node (lf 135805726941383) (lf 137998776270870) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 2214731789) (lf 864774695634010119) (lf 2214731789) (lf 2214731789)) (node (lf 7449485359) (lf 15033253916) (lf 7449485359) (lf 7449485359)) (node (lf 58829979639883) (lf 963875880487796800) (lf 58829979639883) (lf 58829979639883)) (node (lf 2056371) (lf 134706147819630) (lf 2056371) (lf 2056371))) (node (node (lf 963853893275631750) (lf 13422878826) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 9002857885867424645268) (lf 9150539918246993887276) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 14295916691) (lf 1008926176989364300) (lf 14295916691) (lf 14295916691)) (node (lf 9445881521099733975230) (lf 909804097522712588) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 6375858207) (lf 7822230218754297856024) (lf 6375858207) (lf 6375858207)) (node (lf 9224218816401005428890) (lf 1035951071677956148) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 15101305051) (lf 1144040764222718054) (lf 15101305051) (lf 15101305051)) (node (lf 3277089) (lf 999903583229689918) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1188963496839159814) (lf 3211615) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 12416589961) (lf 1116991671687872540) (lf 12416589961) (lf 12416589961)) (node (lf 117111747289283) (lf 1144024268998164538) (lf 117111747289283) (lf 117111747289283)) (node (lf 13355938164155175485482) (lf 137999044902938) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 1204243) (lf 123156845395979) (lf 1204243) (lf 1204243)) (node (lf 16040583343) (lf 810742498040643628) (lf 16040583343) (lf 16040583343)) (node (lf 44535388921869) (lf 963882483865796684) (lf 44535388921869) (lf 44535388921869)) (node (lf 8523800631) (lf 138002265931850) (lf 8523800631) (lf 8523800631))) (node (node (lf 84122774184073) (lf 981902375571374166) (lf 84122774184073) (lf 84122774184073)) (node (lf 105015642841239) (lf 1035922479409578028) (lf 105015642841239) (lf 105015642841239)) (node (lf 9003002017000365523092) (lf 8412679184486756958292) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3227907) (lf 8781541973183208931348) (lf 3227907) (lf 3227907))) (node (node (lf 123158188531856) (lf 7084387477402337886232) (lf 123158188531856) (lf 123158188531856)) (node (lf 69823216705591) (lf 8412553067204515938358) (lf 69823216705591) (lf 69823216705591)) (node (lf 140202833862871) (lf 1130496974085505032) (lf 140202833862871) (lf 140202833862871)) (lf 3211569)))) (node (node (node (node (lf 1204357) (lf 3244351) (lf 1204357) (lf 1204357)) (node (lf 10773132750418740527108) (lf 109961364193304) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1581121) (lf 8043699250522946633782) (lf 1581121) (lf 1581121)) (node (lf 15369789635) (lf 1130525561656688652) (lf 15369789635) (lf 15369789635))) (node (node (lf 95117487743109) (lf 3342703) (lf 95117487743109) (lf 95117487743109)) (node (lf 102266259734699) (lf 105560230330396) (lf 102266259734699) (lf 102266259734699)) (node (lf 12027664488512300269574) (lf 1117015865373425722) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 140203773452495) (lf 1130512369261789222) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 46732801187861) (lf 100064618692662) (lf 46732801187861) (lf 46732801187861)) (node (lf 1450129) (lf 1008911881190506540) (lf 1450129) (lf 1450129)) (node (lf 6375989323) (lf 1144031966519083094) (lf 6375989323) (lf 6375989323)) (node (lf 136905708437688) (lf 5534689831825006821388) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 50031738707987) (lf 1144039658134208523) (lf 50031738707987) (lf 50031738707987)) (node (lf 16711622839) (lf 981894682009878580) (lf 16711622839) (lf 16711622839)) (node (lf 1108007568553853078) (lf 9371927891819419615318) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 3244303) (lf 828755800259641370) (lf 3244303) (lf 3244303)))) (node (node (node (lf 2483134469) (lf 3227975) (lf 2483134469) (lf 2483134469)) (node (lf 125905692565637) (lf 1008923974476415000) (lf 125905692565637) (lf 125905692565637)) (node (lf 9445602264933595545776) (lf 8412697182392592056374) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 134155788124324) (lf 1103512760522489876) (lf 134155788124324) (lf 134155788124324))) (node (node (lf 647199) (lf 3359103) (lf 647199) (lf 647199)) (node (lf 103915460059277) (lf 1026937269984591900) (lf 103915460059277) (lf 103915460059277)) (node (lf 8486466154191170060422) (lf 1117002671636545600) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1666396739890462770) (lf 138000521101360) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 30238650343447) (lf 1144019866924613643) (lf 30238650343447) (lf 30238650343447)) (node (lf 1482805) (lf 7896125292435443646508) (lf 1482805) (lf 1482805)) (node (lf 184723389923344) (lf 136352864600170) (lf 184723389923344) (lf 184723389923344)) (node (lf 69826438225983) (lf 6272586616372495335436) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 1279039888305635340) (lf 6641602569237720039448) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 1414162721943142426) (lf 8412670159695316156468) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 122610379350219) (lf 1026940568922259546) (lf 122610379350219) (lf 122610379350219)) (node (lf 3244315) (lf 909828290939273254) (lf 3244315) (lf 3244315)))) (node (node (node (lf 188423) (lf 3178841) (lf 188423) (lf 188423)) (node (lf 127005875298467) (lf 1143997876692402200) (lf 127005875298467) (lf 127005875298467)) (node (lf 15235342531) (lf 8412580091001303466042) (lf 15235342531) (lf 15235342531)) (node (lf 1108016365720846534) (lf 1130491477735243802) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 3288473609) (lf 1035911484024225803) (lf 3288473609) (lf 3288473609)) (node (lf 4228243495) (lf 125351439925276) (lf 4228243495) (lf 4228243495)) (node (lf 99740291233317385855918090) (lf 9371927879724791709760) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 9224480056518695862450) (lf 138001460625470) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1253401) (lf 954875280248963148) (lf 1253401) (lf 1253401)) (node (lf 11437512784544503578646) (lf 9371909854331165917228) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 14698569923) (lf 1026943874033811532) (lf 14698569923) (lf 14698569923)) (node (lf 2105599) (lf 8191048004439824875540) (lf 2105599) (lf 2105599))) (node (node (lf 35736342732817) (lf 9150395792063801491480) (lf 35736342732817) (lf 35736342732817)) (node (lf 12685107373) (lf 8486529193584326639668) (lf 12685107373) (lf 12685107373)) (node (lf 15101305037) (lf 9371981942711529554020) (lf 15101305037) (lf 15101305037)) (node (lf 3227941) (lf 1071965575314260038) (lf 3227941) (lf 3227941)))) (node (node (node (lf 13490004101) (lf 3342687) (lf 13490004101) (lf 13490004101)) (node (lf 101166211170440) (lf 123157516566556) (lf 101166211170440) (lf 101166211170440)) (node (lf 125907840344261) (lf 1008922877246472250) (lf 125907840344261) (lf 125907840344261)) (node (lf 827469) (lf 1130507970812559392) (lf 827469) (lf 827469))) (node (node (lf 1812127763) (lf 837768490630152203) (lf 1812127763) (lf 1812127763)) (node (lf 1369121227842879504) (lf 7527091331768779194412) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 5167947789) (lf 1035940077903855692) (lf 5167947789) (lf 5167947789)) (node (lf 16712130791) (lf 16845176912) (lf 16712130791) (lf 16712130791))) (node (node (lf 101715094462601) (lf 1144031961552699403) (lf 101715094462601) (lf 101715094462601)) (node (lf 135802505322647) (lf 1008906384169156660) (lf 135802505322647) (lf 135802505322647)) (node (lf 7986733143) (lf 8412697198885266473044) (lf 7986733143) (lf 7986733143)) (node (lf 3350935) (lf 8781650059574266019860) (lf 3350935) (lf 3350935))) (node (node (lf 2885984291) (lf 8043618169236979400728) (lf 2885984291) (lf 2885984291)) (node (lf 96114251522628260181950494) (lf 8043645207327418089526) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 1144037465621479638) (lf 1130507969201946632) (lf 1144037465621479638) (lf 1144037465621479638)) (lf 3375413))))) (node (node (node (node (node (lf 286725) (lf 3522869) (lf 286725) (lf 286725)) (node (lf 15235063971) (lf 7822284261949826400280) (lf 15235063971) (lf 15235063971)) (node (lf 140200686117047) (lf 918844287360794678) (lf 140200686117047) (lf 140200686117047)) (node (lf 141302345490593) (lf 137997836943368) (lf 141302345490593) (lf 141302345490593))) (node (node (lf 7379382255801213173892) (lf 3178857) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 58827831877675) (lf 109963645501468) (lf 58827831877675) (lf 58827831877675)) (node (lf 125908377247941) (lf 1008923976758116410) (lf 125908377247941) (lf 125908377247941)) (node (lf 69826438324303) (lf 134702523777060) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 14161191059) (lf 1026919677798285323) (lf 14161191059) (lf 14161191059)) (node (lf 11879702701) (lf 819749697295401004) (lf 11879702701) (lf 11879702701)) (node (lf 120960038027460) (lf 123159531028564) (lf 120960038027460) (lf 120960038027460)) (node (lf 17114783927) (lf 5534689829625983565832) (lf 17114783927) (lf 17114783927))) (node (node (lf 720660063086346376) (lf 119853881704459) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 9076626847213796245654) (lf 837768493851426868) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 122609976631495) (lf 1117015867118256212) (lf 122609976631495) (lf 122609976631495)) (node (lf 3227913) (lf 7010510428015306260502) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1597575) (lf 3408193) (lf 1597575) (lf 1597575)) (node (lf 99517413499043) (lf 8412634115505134338072) (lf 99517413499043) (lf 99517413499043)) (node (lf 106115691421881) (lf 1008922876978036790) (lf 106115691421881) (lf 106115691421881)) (node (lf 1876069) (lf 1103473178103300116) (lf 1876069) (lf 1876069))) (node (node (lf 112159850864772) (lf 3539315) (lf 112159850864772) (lf 112159850864772)) (node (lf 26941055131661) (lf 15034023964) (lf 26941055131661) (lf 26941055131661)) (node (lf 118210990497987) (lf 9371981919621785370682) (lf 118210990497987) (lf 118210990497987)) (node (lf 17181819056) (lf 1130500274902138922) (lf 17181819056) (lf 17181819056))) (node (node (lf 117110136283283) (lf 1026922976333217803) (lf 117110136283283) (lf 117110136283283)) (node (lf 3959873587) (lf 918844286689706028) (lf 3959873587) (lf 3959873587)) (node (lf 13893198023) (lf 126458871218278) (lf 13893198023) (lf 13893198023)) (node (lf 2105595) (lf 6272559594774731063308) (lf 2105595) (lf 2105595))) (node (node (lf 12483518610) (lf 139646433312779) (lf 12483518610) (lf 12483518610)) (node (lf 16711622837) (lf 7822338320538517733428) (lf 16711622837) (lf 16711622837)) (node (lf 8120868889) (lf 1144037465016746070) (lf 8120868889) (lf 8120868889)) (node (lf 3227925) (lf 855785095008075808) (lf 3227925) (lf 3227925)))) (node (node (node (lf 9463472261) (lf 3195211) (lf 9463472261) (lf 9463472261)) (node (lf 10846928735012479320070) (lf 1008926173499703320) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1597507) (lf 1117015865104990262) (lf 1597507) (lf 1597507)) (node (lf 61029808136231) (lf 1130494776001740822) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1695889) (lf 3506559) (lf 1695889) (lf 1695889)) (node (lf 846773498580123788) (lf 1026938369496236060) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 110514207752328) (lf 1008922877649125440) (lf 110514207752328) (lf 110514207752328)) (node (lf 2007219) (lf 134703731900490) (lf 2007219) (lf 2007219))) (node (node (lf 84023517546408279848181766) (lf 117661167050838) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 99517816152213) (lf 9150503889449974857772) (lf 99517816152213) (lf 99517816152213)) (node (lf 6107619411) (lf 8412670172889455689804) (lf 6107619411) (lf 6107619411)) (node (lf 141304358756543) (lf 7231862344203410636812) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 4228128799) (lf 7895981166252251250712) (lf 4228128799) (lf 4228128799)) (node (lf 105015911276715) (lf 8412679166894570913844) (lf 105015911276715) (lf 105015911276715)) (node (lf 122610245066907) (lf 1117012562409242714) (lf 122610245066907) (lf 122610245066907)) (node (lf 3440925) (lf 828759099868315690) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1368199) (lf 3359067) (lf 1368199) (lf 1368199)) (node (lf 11208532105) (lf 123156845395996) (lf 11208532105) (lf 11208532105)) (node (lf 11953868503918561476612) (lf 963880283903017018) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 9076870067985174806694) (lf 138001058578458) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 9731940489) (lf 15032614923) (lf 9731940489) (lf 9731940489)) (node (lf 12819243183) (lf 139646433312796) (lf 12819243183) (lf 12819243183)) (node (lf 981897982156300482) (lf 1144037463540351040) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 2023543) (lf 138001863278660) (lf 2023543) (lf 2023543))) (node (node (lf 2214797335) (lf 123159530078215) (lf 2214797335) (lf 2214797335)) (node (lf 105015777091751) (lf 1026943871886327852) (lf 105015777091751) (lf 105015777091751)) (node (lf 5704818709) (lf 1026932872340865100) (lf 5704818709) (lf 5704818709)) (node (lf 17249018049) (lf 828753600833699860) (lf 17249018049) (lf 17249018049))) (node (node (lf 106113677861009) (lf 7822239225953552613400) (lf 106113677861009) (lf 106113677861009)) (node (lf 1564735) (lf 9371981916323250487348) (lf 1564735) (lf 1564735)) (node (lf 12913148743045081579550) (lf 1144050653250650218) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3309863) (lf 1071961172301447230) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 286731) (lf 3473719) (lf 286731) (lf 286731)) (node (lf 12013887651) (lf 9371810764144247308312) (lf 12013887651) (lf 12013887651)) (node (lf 140200551866543) (lf 123158725574710) (lf 140200551866543) (lf 140200551866543)) (node (lf 1153045214564941984) (lf 1130488178260787212) (lf 1153045214564941984) (lf 1153045214564941984))) (node (node (lf 614411) (lf 3457387) (lf 614411) (lf 614411)) (node (lf 90068884532267570048622602) (lf 1144016568389681180) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 8412670172896167502018) (lf 8412697184591615311930) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 13503584176538449985582) (lf 137999715794980) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 12013756563) (lf 1144013269854748683) (lf 12013756563) (lf 12013756563)) (node (lf 12953460909) (lf 837764095804915756) (lf 12953460909) (lf 12953460909)) (node (lf 120960037978252) (lf 1144030867007455316) (lf 120960037978252) (lf 120960037978252)) (node (lf 9372063017957162926262) (lf 5903633718300100444168) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 828750302635262088) (lf 125359358771211) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 12416639157) (lf 1008911881727377460) (lf 12416639157) (lf 12416639157)) (node (lf 122609976533143) (lf 9150611997831264501844) (lf 122609976533143) (lf 122609976533143)) (node (lf 3178765) (lf 8191210135125922136086) (lf 3178765) (lf 3178765)))) (node (node (node (lf 873787397950718084) (lf 3178821) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 11611185285) (lf 8043735262827291246616) (lf 11611185285) (lf 11611185285)) (node (lf 141300197744825) (lf 9371900852629469298742) (lf 141300197744825) (lf 141300197744825)) (node (lf 57731139018789) (lf 1130500273425743892) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 139275) (lf 3424633) (lf 139275) (lf 139275)) (node (lf 3288703013) (lf 136352864600092) (lf 3288703013) (lf 3288703013)) (node (lf 127008023060679) (lf 918844288031883328) (lf 127008023060679) (lf 127008023060679)) (node (lf 2097328) (lf 1130514568553513002) (lf 2097328) (lf 2097328))) (node (node (lf 117110136283269) (lf 102261695397899) (lf 117110136283269) (lf 117110136283269)) (node (lf 12148170899) (lf 123158725492780) (lf 12148170899) (lf 12148170899)) (node (lf 16040714439) (lf 1035953272043389028) (lf 16040714439) (lf 16040714439)) (node (lf 2105565) (lf 7231790286609372577804) (lf 2105565) (lf 2105565))) (node (node (lf 119859250946194) (lf 954846689523630104) (lf 119859250946194) (lf 119859250946194)) (node (lf 16711622809) (lf 8412634130898297126964) (lf 16711622809) (lf 16711622809)) (node (lf 189124053729304) (lf 1144031961552863318) (lf 189124053729304) (lf 189124053729304)) (node (lf 3211543) (lf 828755800930730020) (lf 3211543) (lf 3211543)))) (node (node (node (lf 10000375941) (lf 3211601) (lf 10000375941) (lf 10000375941)) (node (lf 88859811120685952352403462) (lf 123155503726616) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 5570617411) (lf 1035927976967716918) (lf 5570617411) (lf 5570617411)) (node (lf 131407143526599) (lf 1130507970141470742) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 113261375783046) (lf 126452897726475) (lf 113261375783046) (lf 113261375783046)) (node (lf 3288719403) (lf 119853881704476) (lf 3288719403) (lf 3288719403)) (node (lf 1663051) (lf 9371900858127027437632) (lf 1663051) (lf 1663051)) (node (lf 2023603) (lf 138003608961118) (lf 2023603) (lf 2023603))) (node (node (lf 118209782161559) (lf 126457260073062) (lf 118209782161559) (lf 118209782161559)) (node (lf 9002857885867424759956) (lf 8412670155297269645356) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14430150867) (lf 1008923977966075980) (lf 14430150867) (lf 14430150867)) (node (lf 140203773386943) (lf 909828289194442764) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 6375596059) (lf 7084360455804573614104) (lf 6375596059) (lf 6375596059)) (node (lf 9224227824150620029098) (lf 981883681927544884) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 9224371956933029675162) (lf 1117018066946818148) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3178785) (lf 8781505959779352690736) (lf 3178785) (lf 3178785)))) (node (node (node (lf 9739988966106397196292) (lf 3490139) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 12416589989) (lf 123157382332444) (lf 12416589989) (lf 12416589989)) (node (lf 112713432342723) (lf 1035937877941076026) (lf 112713432342723) (lf 112713432342723)) (node (lf 7449960491) (lf 1130514567479771162) (lf 7449960491) (lf 7449960491))) (node (node (lf 11879456905) (lf 810742494416699403) (lf 11879456905) (lf 11879456905)) (node (lf 16040452267) (lf 7822230229749414133804) (lf 16040452267) (lf 16040452267)) (node (lf 119860593516738) (lf 1144019866924957760) (lf 119860593516738) (lf 119860593516738)) (node (lf 8121147447) (lf 138001997496390) (lf 8121147447) (lf 8121147447))) (node (node (lf 1677893641) (lf 116557293109332) (lf 1677893641) (lf 1677893641)) (node (lf 135802102669479) (lf 1144037462198173740) (lf 135802102669479) (lf 135802102669479)) (node (lf 1098999269653364932) (lf 1144026463994724428) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 3162371) (lf 882786896194338836) (lf 3162371) (lf 3162371))) (node (node (lf 105563922038928) (lf 819738702179123224) (lf 105563922038928) (lf 105563922038928)) (node (lf 69823350956087) (lf 7896044233139708969014) (lf 69823350956087) (lf 69823350956087)) (node (lf 123710025195735) (lf 1130491476527284232) (lf 123710025195735) (lf 123710025195735)) (lf 3244331)))) (node (node (node (node (lf 548899) (lf 3473723) (lf 548899) (lf 548899)) (node (lf 55528894275619) (lf 981894680130830360) (lf 55528894275619) (lf 55528894275619)) (node (lf 1144019871287689390) (lf 1144024268729729078) (lf 1144019871287689390) (lf 1144019871287689390)) (node (lf 6913040483) (lf 1130512367516958732) (lf 6913040483) (lf 6913040483))) (node (node (lf 81000833945388945089052676) (lf 3244399) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 102816082649251) (lf 123158187737116) (lf 102816082649251) (lf 102816082649251)) (node (lf 8412670172895966150788) (lf 1026943872825851962) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16040911023) (lf 134702523793446) (lf 16040911023) (lf 16040911023))) (node (node (lf 29139004497941) (lf 123157516566539) (lf 29139004497941) (lf 29139004497941)) (node (lf 11879686289) (lf 7822284272944942678060) (lf 11879686289) (lf 11879686289)) (node (lf 6376005711) (lf 1035945575461994582) (lf 6376005711) (lf 6376005711)) (node (lf 140754200477940) (lf 828753600028393480) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 50031738724379) (lf 136354475212811) (lf 50031738724379) (lf 50031738724379)) (node (lf 106115288719513) (lf 918844287226576948) (lf 106115288719513) (lf 106115288719513)) (node (lf 999917328870719638) (lf 1144030862041235540) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 3326221) (lf 6272640667264605274138) (lf 3326221) (lf 3326221)))) (node (node (node (lf 2483101701) (lf 3342661) (lf 2483101701) (lf 2483101701)) (node (lf 15369281669) (lf 9150539907251877609496) (lf 15369281669) (lf 15369281669)) (node (lf 106115288670369) (lf 963870382929657910) (lf 106115288670369) (lf 106115288670369)) (node (lf 134155788370116) (lf 134700107169812) (lf 134155788370116) (lf 134155788370116))) (node (node (lf 253963) (lf 3187075) (lf 253963) (lf 253963)) (node (lf 97318390292621) (lf 1117004865827602460) (lf 97318390292621) (lf 97318390292621)) (node (lf 127008023109831) (lf 123158725656640) (lf 127008023109831) (lf 127008023109831)) (node (lf 811091) (lf 1130507971886301232) (lf 811091) (lf 811091))) (node (node (lf 954862087049461892) (lf 123158187737095) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 12550824099) (lf 1117002670294368300) (lf 12550824099) (lf 12550824099)) (node (lf 1513254010252525584) (lf 126457259835494) (lf 1513254010252525584) (lf 1513254010252525584)) (node (lf 1810621) (lf 8191020978444014092300) (lf 1810621) (lf 1810621))) (node (node (lf 18143888187405) (lf 1035911484024258584) (lf 18143888187405) (lf 18143888187405)) (node (lf 1414164371814629418) (lf 9371864822732938641460) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 1558297154224209946) (lf 1117015867520909402) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3326231) (lf 855785095410728998) (lf 3326231) (lf 3326231)))) (node (node (node (lf 13221666949) (lf 3342673) (lf 13221666949) (lf 13221666949)) (node (lf 15503581351) (lf 9150611964845915668504) (lf 15503581351) (lf 15503581351)) (node (lf 15235326147) (lf 900825491073138746) (lf 15235326147) (lf 15235326147)) (node (lf 135805726941351) (lf 1130525562327777302) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 3288473613) (lf 864774695634010123) (lf 3288473613) (lf 3288473613)) (node (lf 3154468903) (lf 136354475212828) (lf 3154468903) (lf 3154468903)) (node (lf 58829979607107) (lf 1008926176184057920) (lf 58829979607107) (lf 58829979607107)) (node (lf 1859795) (lf 138004682702958) (lf 1859795) (lf 1859795))) (node (node (lf 7896026202252887867526) (lf 136352864723064) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1499191) (lf 9371900847131911159852) (lf 1499191) (lf 1499191)) (node (lf 14698602707) (lf 981896876067078220) (lf 14698602707) (lf 14698602707)) (node (lf 9445881521099197104318) (lf 5903633724897170210836) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 1318945) (lf 1008905282778464280) (lf 1318945) (lf 1318945)) (node (lf 9224227823600260169882) (lf 123157382774836) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 14832853205) (lf 136354475212906) (lf 14832853205) (lf 14832853205)) (node (lf 3326241) (lf 104465953521726) (lf 3326241) (lf 3326241)))) (node (node (node (lf 9731907717) (lf 3244383) (lf 9731907717) (lf 9731907717)) (node (lf 828759099600830600) (lf 837769590141796380) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 125907840311491) (lf 8043699252721969889338) (lf 125907840311491) (lf 125907840311491)) (node (lf 876645) (lf 1130534358689366042) (lf 876645) (lf 876645))) (node (node (lf 1543675923) (lf 1026915279751708683) (lf 1543675923) (lf 1543675923)) (node (lf 1450033) (lf 6863008545114027376684) (lf 1450033) (lf 1450033)) (node (lf 42336231399437) (lf 981896882375311436) (lf 42336231399437) (lf 42336231399437)) (node (lf 7986798679) (lf 1130525565817438282) (lf 7986798679) (lf 7986798679))) (node (node (lf 101715094462613) (lf 123159664312331) (lf 101715094462613) (lf 101715094462613)) (node (lf 100617327796375) (lf 9150620983040286703660) (lf 100617327796375) (lf 100617327796375)) (node (lf 1098999269653250196) (lf 963886875604074580) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 3252619) (lf 909808493958610964) (lf 3252619) (lf 3252619))) (node (node (lf 1008911880453030032) (lf 900822190256504856) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 69823216705583) (lf 837769593363054646) (lf 69823216705583) (lf 69823216705583)) (node (lf 140202833862863) (lf 1130500272620437512) (lf 140202833862863) (lf 140202833862863)) (lf 3244337)))) (node (node (node (node (lf 1335429) (lf 3277119) (lf 1335429) (lf 1335429)) (node (lf 10773348923200854310916) (lf 1117002668952191000) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 35738356162593) (lf 1008918478931460150) (lf 35738356162593) (lf 35738356162593)) (node (lf 15369789603) (lf 1130534357749841932) (lf 15369789603) (lf 15369789603))) (node (node (lf 112709673787525) (lf 3482023) (lf 112709673787525) (lf 112709673787525)) (node (lf 102266125508770) (lf 1144019866924613660) (lf 102266125508770) (lf 102266125508770)) (node (lf 12027736546106338197510) (lf 1144037463137697850) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 140203773452463) (lf 1130514568285077542) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 83418980732527781374738436) (lf 864793387331960843) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12953460881) (lf 8412580083304722071596) (lf 12953460881) (lf 12953460881)) (node (lf 7449731147) (lf 123159933681754) (lf 7449731147) (lf 7449731147)) (node (lf 140754200461496) (lf 5682263784414951669772) (lf 140754200461496) (lf 140754200461496))) (node (node (lf 85231410240267290920763402) (lf 126450951569419) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 136901614297241) (lf 123158725558324) (lf 136901614297241) (lf 136901614297241)) (node (lf 9076798001593970114710) (lf 1026943874704900182) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3260687) (lf 999900282681540634) (lf 3260687) (lf 3260687)))) (node (node (node (lf 4630618117) (lf 3260743) (lf 4630618117) (lf 4630618117)) (node (lf 125906229436549) (lf 8412679151501408124952) (lf 125906229436549) (lf 125906229436549)) (node (lf 9445602264933595545760) (lf 981884781439172662) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1892455) (lf 1130534358286712852) (lf 1892455) (lf 1892455))) (node (node (lf 647215) (lf 3383707) (lf 647215) (lf 647215)) (node (lf 97318390243469) (lf 116555346771996) (lf 97318390243469) (lf 97318390243469)) (node (lf 8486466157489704943750) (lf 1144024269400817728) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 2023669) (lf 1130525564072607792) (lf 2023669) (lf 2023669))) (node (node (lf 47832447000599) (lf 112163608428551) (lf 47832447000599) (lf 47832447000599)) (node (lf 169328347856932) (lf 1008918478260371500) (lf 169328347856932) (lf 169328347856932)) (node (lf 184723389906960) (lf 139651399532650) (lf 184723389906960) (lf 184723389906960)) (node (lf 1720444884563640414) (lf 7305604284502109274124) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 1279038238836817932) (lf 7084324427007554584600) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 105016045559987) (lf 954862084163272756) (lf 105016045559987) (lf 105016045559987)) (node (lf 122610379350171) (lf 9150612001129799385178) (lf 122610379350171) (lf 122610379350171)) (node (lf 3277083) (lf 101166210482214) (lf 3277083) (lf 3277083)))) (node (node (node (lf 319495) (lf 3211609) (lf 319495) (lf 319495)) (node (lf 127005875364007) (lf 810742494416699420) (lf 127005875364007) (lf 127005875364007)) (node (lf 14161633475) (lf 864793390150582330) (lf 14161633475) (lf 14161633475)) (node (lf 1108016365720846502) (lf 1130493676758532122) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 5435957257) (lf 83569997447179) (lf 5435957257) (lf 5435957257)) (node (lf 7449468967) (lf 1117018059967332380) (lf 7449468967) (lf 7449468967)) (node (lf 99740291233317385788735498) (lf 1026943873228505152) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 2040053) (lf 1130525565012131902) (lf 2040053) (lf 2040053))) (node (node (lf 18143619768341) (lf 123158993141771) (lf 18143619768341) (lf 18143619768341)) (node (lf 11437512780695877238806) (lf 1008926174841880620) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 14698569875) (lf 1035951073288568908) (lf 14698569875) (lf 14698569875)) (node (lf 17249067233) (lf 8781343814799604269076) (lf 17249067233) (lf 17249067233))) (node (node (lf 87045020344130017658339344) (lf 6863008534118911098904) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 12953559221) (lf 1026919678201331764) (lf 12953559221) (lf 12953559221)) (node (lf 14832804045) (lf 1117018059967381604) (lf 14832804045) (lf 14832804045)) (node (lf 3162407) (lf 111063023091786) (lf 3162407) (lf 3162407)))) (node (node (node (lf 10268844169) (lf 3514795) (lf 10268844169) (lf 10268844169)) (node (lf 101166882275464) (lf 1026920777309929500) (lf 101166882275464) (lf 101166882275464)) (node (lf 112713432342661) (lf 8412670162993851039802) (lf 112713432342661) (lf 112713432342661)) (node (lf 827437) (lf 1130514567882424352) (lf 827437) (lf 827437))) (node (node (lf 5570224147) (lf 864790088797028363) (lf 5570224147) (lf 5570224147)) (node (lf 11215908654132681342992) (lf 7822239236948668891180) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 121509793849541) (lf 112163608674380) (lf 121509793849541) (lf 121509793849541)) (node (lf 16712130775) (lf 138004682096720) (lf 16712130775) (lf 16712130775))) (node (node (lf 88520954912905) (lf 123159932780555) (lf 88520954912905) (lf 88520954912905)) (node (lf 135801968320663) (lf 8412535051706494795828) (lf 135801968320663) (lf 135801968320663)) (node (lf 6376054807) (lf 981901274113589332) (lf 6376054807) (lf 6376054807)) (node (lf 3449251) (lf 6272586621870053474326) (lf 3449251) (lf 3449251))) (node (node (lf 2886000675) (lf 1008908581313396760) (lf 2886000675) (lf 2886000675)) (node (lf 106115691405495) (lf 1008911881861595190) (lf 106115691405495) (lf 106115691405495)) (node (lf 1144037465621479630) (lf 1130512367248523272) (lf 1144037465621479630) (lf 1144037465621479630)) (lf 3391797))))))
set_option maxRecDepth 524288 in
private def p39982 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x467e36886c90e42467633186a0a3370bdc13f51998a6217fa860d125218243128cbc44d00314656390872506d2106a8adc0e722b545d60329174a3031c843929180a2eb0da40a9508b864a422a721d1751c82070c72151078182441c3f65193916e1faa8c8c7231d5e4144756511d85da1c9414e82a1054607e488e518f818244cc872518d91521f8a8c5c7d3231322a43c351878e46147c2918e9f20a23a728c2c05d018244d40a447718ee21fcc180508b867e422c1dc5183917e20428c0c417072a106a8bfc4530a1d45f639190511ddd45ee07080dd1bdd45e6392872107560e6c20a5177a1561c528bac1c5039639728b9c7ed22720bf281ec049207942b68568714a2e31c9439086d50d9243fc1c3841aa2df3a7c3238eec8f2322e43c8516d86ae43928b5ceef22823bea8b4c2d5227d459e046805f03fe45248b2c28d0fc2458e45c87eca26744cc3f1516180be45228a0c52d2281457e3cc88b70f1d457602980a8a2b7011c052512d8a3e148c776477d908603043be87a28ef71f7c3f387710ef61e0c420912ca2b31e74060477781821e643ce87710eee1e0c41e912da25a01c28abc0c1093e1e748aac8a91079454e15d829ca2a31f9c43d8840a29f1fe417e514d80be018474e514b83f20a828a4c1ff0491451e21681eea28b11342c284a4a2831c8c3909140a28700a415051418b1e180a89fc0c10f321dc43f982fca27b4144778513b80da00140a0513991721fd2898d131018144de45487b0a26b1ec4899c8a90f3944c63cf903702811fe63bd87f8a25f072c0e78e56a25b002424f512b8116023473147ad916e1eb2894c05d006e036c0b2912780da437606090dd0f051efe44c87bea24b1c9c35350cf8e561c9c392872101d2433a891c72504120a82890c7250e4210ac88fc3670829445e1ab841d222d4476168805f0e4a1c8406090df0f3a10743bb84150fc60d5c12350f3a1e61f7a88dc1cb028144661788386a22f0bec8248246a22b22dc3ef511391721eea888c2ed221f080c150510d916e20e2885c51500c2073c854c0c121521e62884c0c10f76441e45c879aa20b1c9439082e70862105a881c7cf03c1434639587270e4a1c848685101a1ba1f3a86ac6d50d920194033838721a943fe3928721085a105a87ec051014943ee0808152a1f31ecc44c87e4a1ef050403690f58f5a43ce45b8782a1e31f443d2c8b90f4943be18d8444a1cf1c9487350ed8ef61f9a875c7e701821dec3d050e98e4a1c8c87050e785da0a72872c1ff048d438e39287230355438608481aea1bf0bec06087f321bb22dc3cc50db809e029286cc7230a42147486bcef320a23be286ac7250e42032420d50d3818a106a868c0c501de433e2228416a19b1ca436986c1090215ba865c7250e4606ba864c52d0c053fd63748ff4a18f1c9c35250c58e4a1c84861c2f5082d4306393831b0d5d42fe3ae86930ea542f6371847b0bbe15ba845d08b10210836371871a8417082c10686dca1770c6c85cc76b0d5d42de03f818ca16b0ee435d85b4a167053c1c350b1832e06ea857c6e90e8541ee83d8810a15b0d04855c8ad0fff22ec3ff50a58dca42923bfc8af0efe20a421050a98ee2429e4268538a14b0ca41a750a3882e033430050a18ec6427e38090788ecf1c0436f876707321c6a38cc6df0ec61c6284ec6df0ec61c5a84dc6bb06814266103802e8f031e0441250978dea1d0a84ac781104a108a849c42306ba42464128809917e2022847c6df06560ea41a748019002108c3bf8828a11b22f4845c8bf0ff942261918340a10f021426550858ece1b7c1d6871a914b229435e486790ce22fc3e150838222043c36e508190de21fc40c507f917e219a83ec86720f722fc45550798dbe1c5a83bc77f101a0d7283ac72507a20f4c19b829aa0e741b436e50718f8e41be4588800861b0c7c18680cea0db00a40158624a0d70844177829aa0d30bb414c506785d60a6a832c5df090e141a2a6c5450a9a119c00c882f116e1dba831c6e10c6d418637a83ef06b5417e00e802b092141761e8904520b7080c82cc2ed0535415e10182b9053141562c785870225414e1a381050261401622c9004a0a3149c22c84eea09f1b941d083df0699413608081308e3f1d9438f504b85fa41263ef9047916e1fca1eac72507ba0f52822c72507a9410e1f08738a083031c0f8503f80d212ec38484b8a07b018c076817f010d40ee0048005000214542c0849d028640e641f903791321eca81ac3db06560d32819c0cb005d081e10282070db9165e384859700d2149c25d503180d2149c25c502f9c0a40b629484eea05703b40bc81eea0531a9435782e9204f14c406750258bba142a811c6cb0dae1662810c7670e3d1c7637e871c8a77144c29d501f81da05e40f8501d83020d2409c4873916e21ca80dc1732033040409950178bba143a80ac0c303e9404e36f871ea0231b7c37d871aa01f1c843928caaa01b14dc805c839201322dc42650078246089c01750058a4e139a2cec59d0d9a165a801c7270e52184a800ce010b6638127ffc6e5046a18f211fc6050e7108ae11f822b005d220645d88809ffb1b4c3628ffb8bba1ce27fcc6db0d9a0e6c12c83869fef19647f54ff58e2a1d044558ff3917e22f27f8c11103513fbe2a98555005d3fb619383e9076d3fae10482eb04c1) (ReplayFast.packedGroup 6 0x431a891c7251d1143f60e981d1215e0ee4860c8c1102722ec409509580b6036c0e281df028244dc3e9504f90ae411e4118796857f03ac15f90fca01f22bc4144e8984120bac15049b99372276c5df811914e526e64dc811702362afa4dcca35023a26e26f3ce570e7a396a677c6e90e2921a645d88689023425440848af916222ba4d2c7a1018124ee8748e6690b322ec42c478182be0d02360c325068106b687181ac8bcb107439285e4835b413c3928e6919de06b420e85e58f0246c480741ad835a413c7348cef12761b0473282d30e561c9c4d2843d0bca398c8958de70586398413981ff1bda0a3406e87eb208e0bea2f2c6c1235a17924d2c725134933be2f286c11cca413c73482d3035a0d5c12a8e61235a017c731912b03fe459487245e5a09e1b040d68cef0bca3982677ce690e561c8439387252246379c6778b0f16f60fac5918395087933be3958cee9bcf39a4395893b19df0b0c1328e66934b1e0462f493b8e421c947448b0e8bcb1b04827872b0e4e090c2f2841d087a0e541d683ab0d8239948278e6905a606b449d86890fbe22dc3f982fb01ca39c249dc93b0d8239948278e6905a606b439587210e4a0fd41ac8b7b134a379c720815300520a8473182c322ce08c473a86691bc124ee3608e65209e39a416981ad0e561c94587892d17ee32a41ac8e4102a600a41508e630586459c1188e750cd232822f2ce610d8239948278e6905a606b439587250bca397449d900f161e24bc62f83ef17ee1a2473387e3073622a43f7828f1cc60a8410182cb01d207ba49dc5e51cba413c73086c11cca39a40d686d50d921e041c1839b127603440f7493b8f020d5c169904b0d13017c39290e5048e452c73145e5a09e4304730805f0d82399473482d3035a1c8c3908725038e107c0708c5f1276336c67782fb21be0fd43fb85110bca22a473987e3228209348cf86891ced43067308e690daa1b243928e4107160d643c08bf6a09f1b048604e5f8856399a360c31b035a1b04495d1a90e421c9420b46c186261b04734892b0e422dec1f5831b16451b0649586d50d921c848748e5f04d20e2c3608781061e3a265bd83f5160d1e06390878107d20fd467747818e42314c1f58c028d831b443608e5f04de18e487486d50d9209a41c58e891dc2413c3c0862d18951e0649582f7064e1e041dc504f86360c4c591478188421e044084e5fa1d224ac36a86c90e420e1472f830f16f6413c5834e5f8daa1b241c2892b0e42397c6018cef209f0fd47604e5f8daa1b241c2892b0e423b041f583e918a524ae3928313161d06b63908725125606b48d49180835b24ac0d6900f0d821b54368872521c639a4733826f1cbe18e46508219170e413c1c78c5f23630fbc5fb492ba1c624aa8bcd0ab067d24ae7338e65035a45e473491b11256397c1528e63235b0bbc892492b835a45e47328725054609941398ded01ba46d47308e691cca0b4c392892f1256403c8d68e62a3630b4c39281ad125e24ac80782a3053a398c15291b11cbe37b413280dd1cc246b60ff82910fde1fb445488b90fc61fd487283ef060145e6151872521ce46a48718e631cce45e487f91952362280472e8e4102ca37b20d6d0e3035946ae39091818636105a0d6ce67035a46a48c041ada35606b48d98811117e20948d68eb7237a09bc7448421237d46f60d68ec0a35b46ac0d68e6905460c2475591b3102222fc3fe82a5235a46de192833ea357438c8d543098e4a0c228dac203053d0a163908725050946ae1ab81ad0e421c947348285a352106a0d6c2a30e561c84393872507ce0a140d6835707ea0fa44d28cef21c6398c14f829d005208241718e61087a0d641d581531c810c2614f8029219506b614283e72366204445f87fd05461cac36a86c90e4e1c940d691b507d646ac8e090e9070a300c21e8309053a3aa28dac28507ce46d487491c0a3571b0436891ab072a0e3c5c9833f042a18e48de51ab8d821b4460191ab067e08548db41ad850a0f9c36a86c9035946ce36a86c923660f9c14283bd064e06b619291c121d246d41f591c3035a09948d5838b180506b6874872b0d821c8c36a86c90e4a0e145c081ad069d470e36a86c9238646ac82783851701470e39586c10daa2e4c601838f0699470615187270e4a398c14e91bb85c618de17786aa850b0a14871863723760fac8e08e67236209941378ded1cc2399402d80dd0ee343943b887dea383397c73391bf8d821b4431c91bd1806312c10c91aaa37b0e541c78b93043233a28ddc6c10da21c8462991bd1cbe46fc1c791baa37f1cac36086d50da21c841a691baa37b399c3938e2184de1aba31bd0e307ce0a8c39586c10da21c84393835707ea0fa44d28cef237a399c132826f07420eac7308e6508822fac52e8359054e3904707815301d201448d2802901523884120811b0c6e121c6cb51bd8d821b5436887211cbe413c8ddcbeb043218e46f051b9863610f28dbc2190c72312a8dac6c10daa1b44364872118a60e141c582650c7219fc6f051b387720c9c19291aca36309d41398e65054a397a8d6d1ad235f438c73441ad820606b28d6c7210e4a46a487184171cce46ae1ca83a1170146a617a82e72249469e19383f50771469607490da917b22fc45e90aea347398c3398e6ea1a303b48685001a00237b28d0c7270d5d)) (q (ReplayFast.packedGroup 6 0x3a9c77b80df063e022c02d9095059e3afc2158ecea12b144c84a518f86ae3bdc28980df0116016c41e883f115222643ce87b301820b3c16b8ebf1d4644141bc8e832352482a0ccc7210e4a106c1ab84171df6037c045805b22460a8475181f904063a4401b80710f0622dc3b780190332463a8aecea7018e144c06f831f0116016c0e68ebb1d660b6484ac0c10f321e6c45b88b9109a1fb429c84f109a613cc27a828f1dd23874151915c9d77016c392912305423a8c10182dd23fe3a42753d09505ea0b3406685b30e463a9c9038edb1dba13ac27892169d4f425417982e9059a03342d981cf063e022c02d87231d4e3aec82884eb09de13c422991ef1d7a3bbc77380dd0a4247ca8f7c1cf0116016c06f851721513aee02d8ef51d763a7c06f851703fe03043cc879b116e22e43f987ed05fa433e33d82909d4f425417780c90b66073c75350958e521c8c8f790cf0e4247bc84a85b30e4a3b6c20b91a121ab0c3421590d4a3df0c7c84a91ef0b66073c04587290d921c8439387250da61444297852b1dda3b6c90a8ef50836167c90580df06ae03f42c29185190e0b3c30791051d7547be2d981cf01161c8c39087270e4a48148f7921f09de3aac0138417061a1aba8f7c7210e4a3b6c77a8eaf082e037c28b91eea40b022c39087250a2214ac76d8ef51d5e105c06f91efa2460a7474f911d061e3aea84ac7290e46425429590cfa40a13aa84ad09505b247ba84ac5b3039e022c3919095219e14ac01384eea3df16cc0e7808b00b63bd406f851701821e6445b884d23c7145c8cbc0df0a79442e2bc815d02a943fe02d91e2a19f16cc0e7808b212a487c753cea72321425677a851724250c7e0cd8197033a0c7c885909505ea433c76f50959cae1c8439290cf1dbe106c20b8357083a425474190ff1d9d442e8cb808b0e4647bc29584eb09e2488416682f51dba442c9035221a3de1c8c29584eb0e52481627784530a1e009c91051efa32e16cc18f819d032e1c84392920b1db60bd420d841706ae107484a8e7f21fe3b228cbc5b30e461c941da9205004a009c06480cb054247ba18fc19d03360c7c8678edf05ea46568ca8ecea31f3bec0458513232e3acc16b918ea32f3bec289808b0e4a0a7488e830f1d7d433e0458725076a3acc89182ef243e0a847518ef703f2080c16e8e91006e3bec02d872101be144c87580c10c7e1e6c35088b90a5e1dcc8cb8ef0863f1c9403292052446481c17a8721082e46542d987290e46485429584eb09de033c229831f219e143a912c3790cc5488e2d98065240a1c8c90a852b09d613c491182cd05ea485c76e52238b664854391852b09d61ca427784530a1e0194910c727019e487607586aea42b3b6c17a91951d9148162d9819b01161c941da9215240a448c17782a103f2487490fc72505de0a8401687230a5613ba90ec05b0e423bb477a8e9f0a5e037c28b82dd24371a8431f90eaa42b0ed40cd8ea7a42a14842d9808b0e521c8c909852b09d613bc278802d08a6143c75380e9242e033c1778eb0a427016c3928eaf1dea448c17780df2425485629085b301161ca43918725242a14ac27584ef09e200b4229850f1d4e485c758921985de0a8290bc08b2217037c8854ea78e4a0b3416980cf054203ac753521580b61c9473f8eaf01b6448c177921385423a7c10182dd1d1a47fe060803723fd48468e58eeea41f3c0c2c28e5aa41b393c72984d723e91e8e3d180c0a3d719cc26b91eaa417395c2d98e52a393396c28f8e529dc7472416c82db1db2472c77151c9a2463aac75691cb239148264548774a38747248e150d78e46435a903c7231db23b7c82885b31db548168c885b31d65470e75582db1dc5379e89587230e421c948e18c95034603f46f351c3a3860ed47248eb30e7a16142f652038e7a0ff2900c0c123ff1e6445b878300e139e673c81b11c5547f62788536a3f705840a151f980b605940a151f780b600c403851a3835a468c73b51f58ce6137a8e4c2d9239147ce0608799116e1e0c02d91f1807201c28f7c4ef1d5d47b68c48850a3d70a3c34084daa3971c848e544d785b20ed400a80170346135c148477780b61dda8f4d0511ded479e2c29184a12b059484a51a982ca46a2896d12d1de6146c77c51e58f3203028f1c00700e147868958e6323bf07fc87551dd876a32328edd1db05be0b8474d51db9d4a0b74771513da27a3bda8ecc2a305f9471e3398c92a1d743ac12448a39176228c35e4cdd83fe0ed4151828a98b31c8c3908725238e0fa41f78c9497fb1c8c390872517fa33741fa8c58a3a3016c8e851d7a3121fda8eac0db23a7016c03a51d1806e01b28e7c16501b60b4487b51cd9d6a38bc74951cb8cb21a828e4c2e11d6944ee20f8300a1ef016c89d887b0fce091c009800721ed44ee02d878b0f6a44ea86cc52521b144ce899824ca38f1c8c390872518820fac5f8481f9132207a880c0c12202079275bceb706b2392a3f8c87b0fe1471617486a0a387470c73b4e2f840638ba8e1c3b51d6920ce4548832a383208c42151bf8e4a0adc14e47c190f61f028afd15f018146f63cd80c0a3670304804c53d20121e628d8c2e90d49447e3908725223d38be39282b3053d389601980351c4a382c15f8e2ea35b46243c951a981fa05028cfc3b5051546061738416a2cb0234145514b8d2a) (q (ReplayFast.packedGroup 6 0x45041c585e518be11040f58a0102d2463a775c6d10d921c8417486a10ee6198a03ac0751c8b462c0f2428f832a0b640e681990116016c391872101821e6c3ce88b911521eec3f688470f620a3c7758e1f1dda45042968e451ca53bae147819505b2022c0e6805b01821e7445487b10f3222dc42681990e461c8477586030af247ac8ec8e4b233a43fc77691411ca547668ec91a0a3d71c8c3908eeb0c0615e402d91531c2303f470851d985ca14f4908519d8e4606643908eeb0c0615e40ca82d90116073402d80c10f3a22a43d8879b11721fb43cc88b7109a0ed42f08e4b03fe0a4426990ff0a76463e8b58e54a2a73bcc8a08e5aa1ff07340459206a12b016c390921a9dd714b42988ef2851f065416c808b039a016c060879b11721eec3f68847051e387c3cc88b7109a1e0c1da8ef521fe42541484eb980b63a1600480709c3f0ed416c81cd011647aa147c19505b2022c0e6805b01821e6445b884d051e14f477a428f832a0b6404581cd00b603043ce88a9107a1e6c45c87ed0f761e6445b884d0f060ed40cc87230e42135c7428537093a13c426984f50af247dc14786030546031c29880a91c3d3ade174919c9d0b016c39187211d0a13462988efe832b07340cc808b032a133c2688eb7243e3ae486b851922f93ae629185151dfd3ade26791910a2a3ac2745c41f1521134639187210a52180c2bc84ef08a6111c013802d20a20f9c02d872509a2448c90f82a123b60b8c06087990f3a22dc4548783107a3bac7498e8b1d393a4e02d849c89a31c8c29484ef088e13ac27884cf23220a7c41c88b7109a14dc75841959d26065428c851f1de9065674982e1039a022c02d80c10f3222dc4268195224648b214fc05b0e461c8474241959d260b840e681991d6a06542688199039a0b84045805b01821e7445487b1053e392e02d87230e423a748a0852d1c8e391630180fd0af238460b48142853f0b8402d80c10f3a22a43d88799116e1fcc1f387230e421c9470880c9019a180c2bc8e8b2282392c72291d9053d39163ce88a90fc61e6445b878300b607e4101824706b2463c7224e4b80b63adc7258169028d3a2e3ce88a90fc61e6445b87f30f060b8402d87251d72454c151829f005207e410182471d160d5c1ac91d11ca205740a9515385c20bf2708c72b0e521c8c39087270e4a0a7415082a3004a080c1658e110a5a17fc06780e90c2538463cc88b70fe60b8417e8eb889a30b8404581cd00b603043ce88a90fc620f43cc88b70f061c9424d84d11d3e45bc124824d03f2005c003835706b20a84252806d1ca603242bc91fe89a3022c02d80c10f3a22a441e87230e4211342688e11019a3a163018579093938463cc88b70f06016c39282a10406463c74244d1889a016c060879d115220f439187210e4a191c25285790c06033415081f921d50656045805b0182066439282e31c5e46fc14e82a1054600940fc81950ee6134477647738e521c8c39087270a5a485c2ff44d18f3622e43b98799116e1e3c045805b1d16385c01b84d0832b022c02d80c10f3622e43b98799116e1e3c70880371d1a3a7c709844d03293a3602d92049c231e6c45c87730f3222dc3c7808b00b63a34708844d006606560ca80949d6b0b8404581cd00b603043ce88a9107a1c8c3908eaf1d2a3ad475691410a5a454c7244eb58c8e47bc7584e938332488477c8e930a263bfa749ceb522463a941f391db039a022c02d87230e4203043cc879d116e22a43c1883d1d263bcc8a0852d1cb6454e30180fd06b215e48c24e93889a016c39187210e4a12740388579006600dc3018e1f1d2603348a951cd8f3a22a43f18799116e1e0c75a91231d4a0f9c8ed805b0e4a473417181fb23a20a84123815d004a00a41ab835902a6396a910c1cd011614c4910912305e6472c7569229244620e445b884d245b14f4758522b86b243da914d2271dda144c77752278a36145477a5221a4424682911c7230e4214c4301857900b6484c226849ca4431c8c39085310bfe1ca436886c90e4e0ba4350866300d2485e309921581e2033a903c0fd06b24612902c64721d547fe0ae8158a3fb199c3238ca4a37f0b8c8df44d1a01602542688195832a00628f9cedd23e3448476651df8c823bf28cad1fd09d9463e01b8070a25f036c06e80df1dba3af48828e80a19f10ac76241998332431a775c05b23e23baa84ac6790a71402e01980989dd3191c3bb47a181821e8443d889b0d213a9e867828a83331c8c753819920a214ac27584ef1de213c422384531dd200e477d808b00b6037c28a900b059a0bd476f81cd2401402e28a80df0e421a8431f85392016457275fc0dd0a361dda0cccea71dee022c02d8efb01be144c0cc82cd05d20bd41778ebf1dbe3acc0e682a9227d06667538efb01be016c390872503324254759918f0176073489781c31dbe3a0c20d8417220a0d5c1bc841d1d7e1dc4751518f8e421a8431f8ea71dee144c06f808b00b61c948ca8edf0836463c8f78ef123963a8c16b91dea3df144c02d844d093d465639086a10c7e144c06f808b00b60b64060879b0f3a22e445487bb0fda20f43f184d722ba3bc48e591491d45457602d849ea12b1c9c392829d05420094067831f862e1aba0cccea71dee3bec063852f1de211348ae8edf03323acc18f9195225d0c7e3928721082e) (ReplayFast.packedGroup 6 0x211c41e87b119ba379c8f58e4b00d241448a090ff241a184c75a80f11c270b8c0674de78e461c84301857922fa022c0e6805b01821e74454883d19ba1e6c45c88470f3222dc42687831de614dc2788de709d63bb26f3c19501163ae427a91f51c2e46fc7564cdd80b6210a26bc1cd03320654045805b0a5a14c429491db01821e643cd88b71172213442384d71d3a3a7c752844d1c2614da26bc08b039a016c060879b1172211c3f68799116e1e0c36485310da214b433385290196065426b8eed19ba3ae426c44d78116073402d80c10f3a22a441e879b11721eec3cc88b70f060654391872509ae0ed40d18c9101ea005400280fd0c8e1274037910b1cb5135e04581cd00b6030477491cc8333022c0cc84d71c52379c76f8e9b1db2073c03490c70e420ba43508e930c7e3aac16b8ea69c531c8c28b85132279379e26b8199032a3aec8ed8ee10116073402d80c10e4641443cd88b9108e1eec3cc88b70f0607340ca808b00b61c843928e291c8e0ed464a81a3000a01bc0ae8de723ea39e26f3cde71c4a3b5a723c72320a21e7c44c88790f3622e442381cd032a022c8e68e470bd31cf42f44e2581e23892770c7230e421c947788ef30e7a32544c483b51d5a0b8c7494ebb839a022c02d87210fd60ba435080690c7e3a4c75d8e9505b246ca75dc1cd01160b74753c05b01821e6445b878300e2001c8754e938e4a0a74746c317019d135e0cc84d71db214bc8634e798e7a3bda723cef71d6613648df84f51c39135e0cc805b032a135c8634e3f8e7a17b2714c799116e1e0c75c4e25886e07ba26bc1cd0a22033404587250a5614bc7768e9d05ba03043cc879b116e22e43c787bb0fda211c66e84d90012135c75691bf053a385c151809899bb0b74063808b09e213cc27a8ee51c2e46fc0298ead19ba02a20ccc49b03323a4a709d1f509ea3a548df8e129bcf1c9c394860f032a1c8c39291dd2399210e24d849d0946111c2268ee722de3be20ccc1991dbe3a6c0e790c70a2a0654045805b0a563b6c226884323de31be3228ee0908720ec41e88b91152211c3ce84d9018213d416b85339c2a46fc75541998a2a126c17b808b00b607340cc91db0a6603043cc879b0f3a22dc45c88a90f0621343dd883d108615e46f38c6f1c4a05740b9806f001200d48ae8e3f0c8e38a2712c0cb0e460554015919498df032c0ca805b0daa1b24637815b02aa0e0c0ae817700de00dc7124de78116073402d80c10f3e226443c879b11721eec066819503221c946f3920f1d760a842c281f91d1a391a421c79d115220f43cc88b7109a145402d8723093a111c8ca4199839a1454045805b0332210c06082dd0af63a8a421c5152011066629581cd019a1454045805b0e4a066406082d905ba484c74a844d237e0a7424e8e130546210c27a90472015066602d879b0f3a22e445487bb107a066424e4e599cb2191475185851c8d396678085851cb131be0e680cd01161c9401480f502020a840d181a1076a39e20ccc1cd032a022c00a844d03460ed49094195832a44bc0ca8c6f1d4e066486387210e4e1c941798a011db2105c86786ae83330664863518b9db2450472780fd039605a489ac0c1226a050a0ccc19918de46848bec7eb05d201a43b94ea79d4e46828a9c447089a3b9c77a4e8581821e643ce88b711521e0c41e8e8509393ade1798eb69d4f0654753915323e5390e0c887210e4a070c7218e7d22d70de420d51539d4e0b9439181990e4231bc301857900b6431c75bc5150e421a8431f8eb6a25b441476e429f8a46126c39187210c0615e402d829f088e1134773916f09453b9e39184ee853f148c14f4eb79072128a753c49b18de3a4e3f590c6907320e445b8e1b909a14f2637c199051f14c486341958332065406880dd01a6037c75e8c5f076a0a3c2f28e1f22fa17941f385e10daa1b243928eef1dea45ac8c78ea100d20e2c1ac8eeb17ee19cc77f45e58a5a3bba147c19501a6037c70d80dd1d7a317c1da80d100d61c8c36886c90e4a126c2f28e1f0fd60a3c77f866709d63a842808647098a31ba70fc06705ca033a2f2c1990a521792147c49b0fd63bd477f8673051d317e70d91bf1d611fae36886c90e423ada2f2c19501be034c06e80b50332016c2688ef51d7a386c22691bf1d62179445c883b23be127a2f2c7bb0fda211c70f428f89361b44364872523fa3a820cac1990e461c840ca82d9076a0a3c29485ff0bca1fac49691a08fd71c8c0cc852909de114c8288ee501163a740ff803900b601c43c188b70fd63a9a3b7c67b051517962f2872303321c8414785290bfe065439385150ede24b4357476f8e4614a42778453088e00ac01382d90116016c7508ee703fe00e40388783116e1dbc3ef801921ca03e407e83571c7239540a981771d9924b639184ef08a6009c27582e5019e03ac80b45e5851e1c8c0cc852909de1c8427584f1088e180c2bc819505b2022c0e6805b01821e6445b884d0f3a22a441e8e930a6e45f2147c195039a06641478511244e179477691411ca605a44968a011df2146477a4a0185e6472a496ce5305b248ac74f45e58332065414792270a220ed428f851309aa179477f82f324211796392892d0e461c8428885ff07ce1b5436485e51dd644b48a98ea522820d641c58bf68bcb0f9c2f0872b0daa1b2439387251dde)))) (q (q (ReplayFast.packedGroup 6 0x22a441e8e5909391ec60ca85310bd2144471a8e6105ba06643bec6451ce90a3e0ca91af032a38cc71a87b1032a1df41478a0121c639b2147c7231c6a1ec43f5905100d21df439082e90d4218fc14782d9011a065402d8eeb0bd238a40608799116e213466c8ea71d3d336671a8195035a134c29c477d9c6a1ec414782d9011a065402d8723093614543f58cd90bd203043be8799116e21348f185391dee13c42754e35832a037c719d0e31ce11ec60ca85310bd214bc2958511051e0b64046805b0e461c9406087990f3a22dc45487830f6201b471a8e710ede43a40d78e5501ea040c2c291fb1c7101b60ca805b0e461c9473690e9035e39440818e33006a05840364e35832a016c39187250efa39bc77b90e9035e394c07a81030b0a47ec71a4e11a1d206bc72980f51bcf0d648f3428f832a0a3c89190e31cc5317e8868782851f317c17481950e420a3c3f586a100d2126c31f8e9323223ac474a808f0a260b743b985e91d4d0a3e62f82e9032a14ac298852f1bce20e464885e905ba0a3a62fc0d301be317a147c08f0a22065402d80c10f3a22a441e877d1ce21dbc14790e9228a395241cc1950e461c9473688391d59379e0ca87230e4a398441c8e949923065439187251cde3abc41cd143035d1df60ca81ad09a613422f4c1d103aa395c8748e7289a3023c02d90a88333016c047877d23dd06560cc80dd01be3af40ca819901b613420cac1950332037406980df107217a262cc30b019d17a639186d10d921c843928ebd1dba3bfc62f83b51c96324c64a8efb0ce61a1477a8c9120a214a42f4866697fb444c41d492382f607ba41cc19901be034c06e80d1032a1c8c3928ebd1dba317c17483b51246033c41c82691d9920e629788390e461b4436487251d420a3c3318c90925b31645fe477187360e0a2f2c2f508360d5c20b841d00b61dc2144c3b506b22fc20ccd1a103320b9414485110bca38442f285110a3614842f4c7230e423bec77a892d0bfd179628887230e42145428c85131c52435c2ff8a01125a3bb2144c19905ca0a242f281cd225a390a2f2c28903320b9489187210e4a17a42f2910508360d5c1bc8de71c2348448634de78116016c7588e4705b603043ce88a90f62016c74091a91ca917962f4828903320b9489181950116016c2f292111dc603043ce88a90f623b747088eb11c963bfa2f2c5e510723ac47238edd1bce392e39187210e4a0ed439e8c949c8f3bfc41cc52f1ddd17a6144819923e20a240cc82e52246022c2f490c700b61c843508eb10c7e3b748a982d922ad1dbe2988efa8bd30a240cc9123032a17a48e18edd0116016c060879b11721fb43dd81950e461c9441c83b51926068c009876e90730a240cc91231d6117a639187250a563bd476e88391d610a260cc82e500ce0a242f481cd242a390a2f4c5e903321c841728725082e0a2486a4e1185ca448c03381950e461c843928de70c0617fc8f5892d1c220ed464986730ee63bb2708c57900b63ab42c78e111c91379e39187251de23acc7819051076a471c77b4cd980b61c8c39086030af23ada3ecc46f098d0a260cc87d922420a24863852f1d890a2614490c6908711348fa42898fb2066489085311d9e1f640cc872105ca1c9420d83790a62441439387290c1e0f9c7219123032a022c02d8723108633640608cdd051236d266ec7230e4a323266cc52b0fb2066439082e50e4a106c1bc83e7220a390c02d879d11521ec466c8e7f1ca6059407e8585028533663ce88a9107a1e6c45c88470f3222dc3c187d903321c84172872508360de420b80c7032a022c02d844d093a13642c284f109ea47dc70683150151210e36986c90936167c39387290c1e1c8c72485851b311f6686385310bd21a1e0e681cf1dbd17a6045805b201203042f4868705b23b02343c19922463aa42f4c2690333066426bc72505ce46aa268c72105ce1c9420b842b220a39ea14fd1330181087616b90e48333066476e8199032a1c8c36a86c90e420874288829f22fa1344777905122820e2c8e48eff230e0d646208687187d13462918efe853f1444391829f21b23c0c291851f23d23b8214fc5110e461fac8288efb0a3a3bd210ec1cd0332022c02d821d09a245f48ed80c10f3a22a441e87b109ae0a7c725821d033213440e6808b00b645f48ed80c10f3a22a441e87b109ae0a7c39187210c0615e42f090ff231d135e39187210c0615e402d884323d513460ca87230da21b243908725019a14b4298852909a217947508ef50cce191c6e18c911b8a19cc1f58eb519b20c5414e421d839a022c02d8199043a135c8ed80c10f3e226443c8eff1df607340ca85e889af1fac17480691d263a8475882dd03fe425210ec1cd03320654045805b0e461c8439280cd09ae476c0608799116e1e3c3c187d91df63bfc39e8c95076a3ac462f8e2f05420a740198e8f003e00a40fc82a323a2087404a815d067a045c0988e3890730ed43388c9289af07340cc808b00b614ac2978ef51d423bbc22682dd01821e74454883d093e0a3e3228efc833306646f384d70332022c02d87230e420a3c301917d0af2476c8c5883919b9385e45c884689af066426b8de78a22145428c851322fa435a26bc1cd03320654045805b0e521c8c390872709ae180c2ff857922fa476c060879b0f3a22e445487bb0fda) (q (ReplayFast.packedGroup 6 0x3020cad1a1218e1c940ca82e3054246fc03687290daa1b24369850b09a214c4297828b1ce639b47348e6f1bda39847388e0f0bca13d41c58e410b3e0d642c28c1a85170654268852f0a621ca48df850b0e4a0b8c150828300da1c8c36486d3051637f476d8edd0a663b7c76c85e509ea16cc727859f0b0a3532268c72505c60a840128e928517022c145819505c61c9414e82a3054246fc717914d0fbe48a426885e50bd23a7c7298eed1dea386477b82dd06b203f42c280d9230917a63ef86c90daa0e2c8a6808b237e1c9417182a103f20a741518e2f0bd203f434385b3061e24b2343cefb1de23a4470e844d007a13d406c8099003248243c945e98e52142c39187210e4a482c72a8e0d09ea31dc6ad83f51839134603684d11c01179601480250daa1b243698275070616540ad44d180da37cc7018df11bd20b7401e84f501b2457c04c4195832a431c145c4d11cd207442f4828b1c8113460e681cb0d0e393c145d1410fbd06560ca90c6851329dc1f78a84832b06542688e6e832b0ba40ca828b0bca01a4297877305d21df414445e58daa1b241c585e522561f7c144876f04ea3b023b7c6d30d921f7c2cf87eb0e4a0ed43b7879b24161e6474f8eed1dee0d642c28bee8f371c8c392892d17e2321466e843703d627f409f8e4c8f331b4c364859f0e4a482c2d98ea31de20d642c08bee8edf144439487270c1e3374905876f01fa3a7c7768ef70f36379a3b7c7250b66482c751835917e50a2636a86c9071601b439187251be637ac6fe900105110a2e17486d50d920e2c0368df51d563abc74a8e4900c603bc1ac828b0d1314bc067428b9c921c8c36486d30fbe3ab42cf8eb30b0a16cc6184195a18e0194174819501e2033c0ca806d0d921b4c298852f05161a246f6428b8a5e14c40ca806d0d921b4c3b7828b0d1238123b7c06d0d921b4c70086898b2a1e62145c511032a1a242f2912b0b660a2c45c88750ede1e642bc85e68f3305e403286d50d92056413a83828edf16cc298806d0e521c8c39387251bfa0ed43048c8c851716cc29785310a2203c43948727108e1dbc0bc828b1dba3b6422684d909e213d470a804701520c3c30481f6851714c43f687bb0b661c8c39283b5051619ec649476f8fda01b46f98dfd03fe0ed43388290832b0ba403285e500da1dbc6f68e711cba03bc0718195019d1dbe344876f0fd64504174806500da1e643be90008f331c9c39491410c1e0ba4032806d19ba0ed46fe877d81de033a3b7c6890bca14c40ca877d0f361e6474180e30edd1e6e77a80e31cfd1e661da87270e52183c2d98cdc8efb3b740718e7c8d1301b46fa82751d5117962f282d905ae3a6a2f2ca011d550656297914d0a621444895806d0182065418d85e50d1237b413a8e668d131444297914d01821e7445487e30a621a2474d8ed918de4522344c35700da24b480082751d9216cc76745e58a2214bc8a680c10f3a22a43f182e90bca1a2473045e58a2214bc8a680c10f3a22a43f185310daa1b242f2838321ca3a6c74f8ea30b6624b2145c77d05151796288852f229a03043ce88a90fc61e6c45c87bb0a6201b42f283b50efa09d41238df28efb004c0ff81a31d3e16cc75145e580da09d46fe41958f3e226443c85111d5e398c7568eb30b6615ec2f3406da1c601b43d990e30efa438c0ca43f791321ea20cac7990f6202cc05d806d032a016c39087251cc239941fb90e705da0a841518417083607e488b43f7832a1ec405980bb00da1c8439283f70bca398a3efc5310fd51ec6871806d0f66438c3d8877d8f3206547308e6505a21df489247b1a1c601b43d887b38e421c94178841b06ce065473347b19c6a1ec4871872500da1c841668417032a39841688e5f1cc91ec68718799032a39947378e610f62144c73847b1832a39bc047806d00b61c8439280c1223a1e741fb8e6311520bd43f1916d08351e6603681950daa1b24390872505ce105c20d842b12760e1a3bec72320a2065402d852b243e3b9c0158453219639ac7328e6d1cc2398c01c80dd00e21e0c45b87df0efa4522036c06d23411346731867103590fde0ca91a2851f02348c2406da18e06548d781951c6601b417483f703321fac14780690ee638a2147c72105d201b4350863f051e38d40ca805b0daa1b243f580690ee63a4c18685e9125a0e2c8748e6105ba47821fbc49b0fd6066618e8e1e80db0a3c71a81950e461b2439087250da6144429585310a5e17a403681991ce21dbc77a90e9035e023c72a859f01ea16146ce8c8507ee1342036c1950a6217a429785111c6a0ba402d8839011a0b640608799116e1e0c0364199832a14c42f4852f0a5614441478e3505d21c8c36487210e4a1b4c0cc8c911cde3bdc04682d921d206bc729859f01ea16146ce8c8509a30fd48c241998f62448c0ca85310bd214440658e3505d2016c391872509a243a40d7802901ea040c41e863f23de066441f82d911323acc7248e2b0f6616148fd483d8daa1b241308269070913463d89123032a14c42f48511018e38d473182d909a213c427984f51cd6383c029831301511ec60ca85310bd214ac2888e3505d21c8c39287b11d3e32447378ef705ba023470847b1832a14c42f4851105d21c8c39287b121d206bc01482a1107a0b64500c2dd1d2920f6226808f1c6a016c0cc80c10f3a) (ReplayFast.packedGroup 6 0xfe6169841f07f13bf601c8efb81ba01c277ccc5f00dd3bde2ea85dd035200740534ef5808e029a3e0c1090f813bce08481a69de3171c7f846118c821a32305c6110e5e182a739c0951ce60782777c10f0656069a776cc1b0e3e07d2775c1770fcd3ba62ab85d50bde1732772c18f0fcd3b8e08181a69cb311442c78e589dc3036401f84f901313b7e8a787b49dbb0d5c3f34e9d9d3a40aa76dc02b020a041c25f8ed98c9e195436e4ed78c4a1b72767c0f103dd3b36080858f02a93b2638387509d8b117422d86dc9d83470424e45e9811a0b641da85e89d7f17742834439a1e6092221ac439086a1ce275ec54f0add3aee2fb875f1d731a643a84eb783f6474487982469d6b1b2c38d4eb386520d32758c52d097d3abe28b887e9d5b1c143af85f50ea93aae01984f900de3aa68d680969d4b1e34751c8570a793a8635187389d3f1eb48814e9d861e456a74dc065019d3a56069803300dd3a4e2d881a29d23146443f4e8f8bbe1ce2741c419066241121c4c1fd051a0e2410f4e81826604e4082834c9cff153c85e4e7d8892127273dc10102b539e602c84909ceb18fc25d4e738f221f42738cdfd092939ae1248017093d39a61be83750db9399e16886430d19399617a90269cbf1e9c3c94e5da1f2093272dd1d323da14da72cc52d0971395e19283b69cab13e404b4e538bbe15c200cc143206e0062160c2c10e7110be21787389ca311442484e4f805a124a726c7310d5d392e168864320960922724c58502911af640d86bc9c8f159c08f4e4386560ce40984e1d9c3a104a720c451097d38fe1ab91849c7315e471ac63f097d38ce3a78602833f0ecc0cf4e2f840e0902715d18900e138a629784510975387617a87509c330bd4344474585ea1d1420b4e15a31a2142708c74f05ea1062707c02902160d3c1204e0d85ea033a703c3b3083a104a702d18923a5380e22884949c03453c3c54dff9056108a6fec45708aa1b726fdc1cf10fd37de28c85389beb0bd43a284189be71d6c8084df18ebe1c142fa87509bdf20243fe4ded859e0a940fe917305191f763b1901287131f743f7438187021b3c1c44deba2a2127a03ac05b00e9153602f90ea853f017c14f454b8a9615326f4c08f1d7d379e0e590fc8ef701843bd4d5b838a44a22cbc5970b313536094900687fb017c1fe4cdd811a467a66cc0df0a6d324628b853c917f0b4c89d4843811e210a45dc5251c7d22e628e9144916f1c9482e48b1838a47e2454c1c5239d229e28a915c914b022480548a185ae459a44fc06d20012276391902e9137015480e407180b601c2039c05b00e501be02d806e833f022c0cf424780be091a04cc08901310a36046828c8343022c0d041a38116068a250c0610941127e030849e812b022404a44db811e136a24ec0610939129603084a489470184251424b80be092a127c05f049d093602f824c829301740a4414380ba050a0a2c05d0289051e02e8146828301740a044d9811e136226ec08f09b9025e04480968137022404d4291811a0a4226fc08f09bd1c5e36f8716913305ec3b9489591622292441c8b111052036458880c8f8b22ec3e2477591521dd2444c8a91111218645488608fbb22a43ee47a791521e9a43fc8b723c9211645b8894905b22dc422482b905a20aa40dc82d1035201e41688068f9b20b43e6486f90fe21ba3e5c87f0f95223e44f888e910b227c4424779917e1de2411c8231139222e411888a90fb208c43e48659046219242bc82310ad20de411883690f721ec44d4879913221e2431c89910c51f5644c87d4906322e441847db91721f6a35ec8a70d791de645086bc80331de400c47758eea006210ec05f0439323607e805d2235321637e9078841b1bfc1064c7787b6423a637c721217d1c7e36f871e8e3b1b7c38e4c1d80aa414a60dc6df204118e6370863886a31b941a843538dca0d4a5f8c0671fed098603382608eb31c843ac47578e421d5a3a9c7210ea50f4639283d08ea31c843a847558e421d522b8c6e30ae1173e39185ce8ba31c8c2e845cd8e46173225dc06909750566032815882b701940ad408780c6021a0abc06502ad055603281548c7b1b8431e463b8dc218ea2bbc6e30aed15ce37185728adf1b8c2b745758dc615d21a7c6e5069d0d563728354869b1b941a6471b8dbe1c6a1ebc72507ad0f4e39283d2879f1c941e745d38e46174a25ec069097912e603484b889af133c26b4bef8dfa4272542c6e5206929de22c90309403019c7f549fd80da381249dc06d1c0124b60368dfe90eb01b46fb484b80da37ca423c06d1bdd20f60368dea907301b46f6482180da381a40ec17103c1054e032817b02a51fb6032817321f51fae08087e780ca054a3c3c78711521fdc18047e38ed21aba3efc7690c111f06032817902a51eee1f182c28e2f1bfc38b42ff85a6038417f47b9a2721fb217fc41f05fd12fe03484be8f6721ec41047b18f821f9a221c72f0e6e10f21fec2dd039a0ed487283fd0fc622a440e443b88861cc421d47a99046212a26bc4d703291e7e45b87b88f3b00ac24b4195a1c606523cdc06d1bf506560ca91a08ee7019c1b68152832b065413587728f3300b424b477380da09a46fd476f8296044a343c4af0b3517a688382908bcb0a9489f453385de1a82268c0e5227d092602f82488517107c86f40c18f3e))) (q (ReplayFast.packedGroup 6 0x25a949d1d10f06091443f5291875e1f72947c06900ca4a362a7859aa5171bec3ad90789e23059c7884f5982be3c420b0c16102ca05ac7ac41619ec205847c15289849e43e40a4528787de425c942c421250720ac464528187b61ce293fc61b0cc549f63c4883f24f71274004806e87f3071c1fc52798e1a3b1293bc2d10a991dee3bd8248a127072c0e69092a4eb1b5c36d8212a4e70a8414d9271866249be1ee83d087930f240d3526d83f649ae16f8248a4d314dc715ce2b10a1499e02380e7010d49960108027005a3fbc2b948498a2613cc26c846710662122931d0330975498629784ba9d731d7475c516b85e245aa92fc0c7018a1d3c350525d8a02496e22984e6a4b31c1c3a945c78b8e06ba201c4030bf206ba92bc5b30345480e0ea82e12405495607480a4a4a71564928c4610db9493e061845300ae00ba926c17302a9492e2e49004a4930b5c127524780ae132c2495245821a162c0ad5243a47a1b72920c1ed0c1d48fe8058ff6a47b14ac23084e8a47717d48d4486790ce48ec4da811b157948ee08b811d1465219e4ec8a7102322ef20dec867037948e639283d90e7148de34992358e061d42919c54f24631c3436e50438eda410a917c70d0b3148163838407240948b630d9062a2bf18e4831805922bd48a63868594a44f0cbc093835288e711cc242802ea4470e94042818a8f3b00743ce522187de108a90dc0530159485e7d98fbd0ce63f12909c22d058948461168354887310e40384c6f8e0631ba7a5c2ad1e95483e042818ca41b12bc264520b846a18e2904c323022e0d02343c7090d0d1e8628f87a0a40f22b43ff91b6a40b1d843aa51ff8ec647c28fec88f102d47ee18982c69fd7146c7f551f983d6433a8fbd077118544863729120a3eb00cc03791ad114947ce377832707d2424a8f8c6ff0e3547ae44a88c2a3d317d430551e7a1ea05028f2c20f04221b728f1c6dd042241128f0c08d059e26928efc6470945477607e9134a3b713a427785d902714766047851d10fd473e16e81d522b147360948354a39705a40a351c98796069a8e3c6f10e81470e17182b304060a628dfc04b010d46be3b486a6a3571c24310865e917b22f445551a98ebe18228d1c4a7005d46560329194a33f13d42798f2ea33b05a478e519580d216728c8c0e91e693c0628a8f01094537b63398deca31f00cc27a8096a31716cc26c51878bea07ca11fc65904c107de1ab842d0d9e08fc0fb833902a6461a85fc7650e7107de20990bf018a07da8c3c6cf0db610b40f9842d0b3217d420c80c503dd391e0218e468d1f19cc347474785da033a356c10f079206bc2fc8414877f03dc07e8f1e847f0d5c36786ad085a08fc85f81f4847f0efc36786db02f6166421686c70daa07d4303823e8d5b1b6c367817b0b3210b41ab80c501e210643a3874f0d5944d602e9134a273016401750bf8826105417a85f520bb1d7c3a84c1b8c42268e38586dc8f730b3c17d87b922c926862918641093d2646084815a8933149c24c497b87960bb4209496d879641a2414d06f105125461d4834e9253176c309491b861e1112484c3ad183523e6116834c91d3176c39c48dd8bb615ba09cc5570b9d04d609c801d0269231e46387cb011223a404581bd03ae21bc4c890bf219d231e4a8896d118e2642467c47d20c5231e40c88e9118e268447c89a3011602243b288cf10e21f340df8115023a046448488dd075231dc38d89290e02469c48d48cf919e42fc89c90ce92a325ec82e8951090245f62b791738dae418a8b7c551217945b61768418a2cf1b7c8b3449988b212ea247c48f004212628b3c7630e71457e2298490a2bb41e48abc6cb0c7125ee2ef897aa2a7175c2a885708b77178c2dd51518aa215d28a7c3eb077545360a791498e1a167a8a2c70d0709231e4638990a28712048a0c54f0ae544f62408576918f231c86788c7119e44e289dc76d0c1144e63b486af01e240a430450cf8ed2184a463c72f217e23a4438886f0f9a231c86788f913461ba4352860b0d06178439f5133864644be1f7835ca19f022c04490ce88ab1b5c31c906300b21154248512d8bb644a62a78570a2430f7c39c511d86520d4288dc4870c75445e40a906f0d81442e386814f0709441e1f383d0a2071c340a78598a1ff120483150fd8c3e00ba87dc7310d4943be3b586a4a1d7021426650e98ed643ba873c47d0a1d4396418884e9d1b1dac39c48f98eba23e24cfc61f0c3a00ba4c2c5510b99258e370873891f326443528985133e258c2ee88f893370c1c746497b930a258a47cc97b10da223c438881b0e42022c047808d0d0619d433d86770d7223e44cd83bd0dc224a486fc3dd0e71436634d80cea1af403c211497b932242fc4bd8608930b19e44cf497b8116023c2f085f10bea26144bd85470b75435608e81bea19f075c0de43c387861ce2863c235069942fe045808f0baa176c4c2902f12d9417682e899aa12b0ef4847d1830f85417633b899ea0a70c54355504b864a0ef2823c2ef206b080c14d5031861e10f2817c5450b71409e17683cb083540863828758a03b017c420915521da45640078248a023023c28f887ea01703a406750098e6e141a803c5d90ba1400602980a69fef13ac2778453202d3fc63c8883a9fd71134781c49f1e03317c0384eff80ba161445c90390291) (q (ReplayFast.packedGroup 6 0xa0c14588e50e621f2477990e726521dac3b1875d267249f45448ad921162a5a99ccc7d1b12331c845d04b07d6204c8458827042a108417b82caa4fb047493e8c9d0b42321c6359023119d4ca614190e70ed62e3c5eb8b8305061d743b18bdb17b20fac37483bb103623243a0868517aa186c35150e7a5d24ca433b8c971b02439c56853299b0a2b5464d90e7823a49f23e4c5d909ca1f2499490e712954ca614a81a50bb200bc245850e8f930a540d287310bb2138c27292b50f914bce10a8342a59708c431d527d864a445c1de51fd846218f2351c6a30d52470c31c46a38e621a8c177910f0595425611886389fd30d0c8db811d15193f9e6648fcf8cee332a7d5cd151f2719dc68c4e3d810a061a71dc0c5054200a40d34e2d8e720ad43574a7d8df61d524b3c103026d239618986ae8f934b543acc02f09a3143c02c82bd86220b2a145c5cb0322176427187230506133c151809105760adc28082bd01424b2c145872d1c5a4b547798e310c76185436c86cb0c364bc416682ef05d61d641c58e3b1c7a13443e4896718fa1dac6c18d89184e331c0fa868507ea3eac7f38fcf1fd207640718517227d134654488e515b22b4c53e868507ea3f9c7c98fcf1fd2145c0e984d08f9343543e487c3111e460c33a904b19321a1464f4e3da12a361271dcb8317ae2f545ed8b7d0d0a469c71bd1fd0ce938c69748e27212a388c86a87c30cee460c8258c969c5b264c33b863d13190a2e39182a30e721b8495a92d525d20a2c713cd810cee3612145c1910dc24ad4141909524fa0a2c08e8e238cee2b42145d2cb019e0b3417782eb1dc607d471e8e271c7638dc7188e2d1c46149402f81d501ca0a2a93ed2cb24f9425656a909519354ba65e9867717ad4b5614980cea18343043a052cb85da472401180cea5932ef433b8bbea51f2e1c5f591a71701425608e8325212a06fa93ec441087a0eac0f8526992aa19dc4a6525785420bbc3545233970e453c5f551df972619dc5c851db81be49a2739c0d51ce517a60e685e880eb037c03a4e0f8202383a090c0430241473e29591daa2f7037c93e4849889621228b8c05f239d207606d881ca257145c2f54f0181be3c0277fc1d31dfd184629186109db714bc76d5123807a4b22865c05f25953aae0e792569cef1b8c9194e6f8a46477a72ac0d91ca939b617392148b77151c2dd4e6381b23aaa66ec2d919b939860718c90917f038445f48438a36210a45dc1d5117522e603088b89c7f144c97948a581d64ba244fd12d251d227601d92d4847f0bcc11f487587de425a425c0d3114901b6036889c8d93022c391808f1cde4144736808d1cc6448c730921f1cee1b44364932890731c9401280c90542008c865912b00ca018c41e883901fa01a449680270e46032c277893b0a3621d4033884b05a21c8444f89fd0c0615e40e5819522e245ec71f841aa63b0cac98e43c185da0f0291bc75d246d4546053805322a14cde0288240a66b09d435453338c8e1dea998c5cf0db64112997c08b011a412a8a8c021009e4544276532d8a624cae17780cea653191c33388c6a64f022c04785410aa216e44bf532586620e0a991d2290fd9421637e9084a6431b3483c531f87ce496298ec3db079d04862b381209e073c0c125531b8db2198a98cc0dd0ef54c5e36d8386a62b056473d818ea6270a9417f477b9e061dea924c1ff24914c4638285570bf21652987c5f902714c363af8754a617015409b53098bb615c2983c0f10c154c1682282b3116d43262c390c88b8f04442e3530380c6039c7325301a1f2051a97fc1fb05ba091a77ac0e71de94bf6024810102ea04ca97dc5510b9d4be636e8dfd25ef188c01752f58ed61aaa979c44b09e61362833c20920cd4bc68f282a088070f2c17683690212056c2099027035e155c20187050b2911a6022862f08d13b2620b8ec908254bbe29485c90bfd3bae08083651dd54bb61008260a5d71a0429c52e9856e4b9e02980a4a1cb13e406c8515089243948068e7ca1cb13e401f80d90b46119c8728536a5cb168c2d28d86a08707c482181eea56f4adc38a526b8c8e49aa971c5df0ae9415e2e481a887830f0482b51e1a2ca1fc48f052e186ae25ea947c06500d216740659153251e17fa96fc0c303dd4b7689b8142a5b7074c2c28142a5b3454c24852d78bb2142a96ac1b701aa025a969c70d0715397e01d80d51cbd4b4683192cf8dae15d2966c64505a2038480e84a50022005c93b52cb81120b4406b87a2913f1784065806900ca018c01380230da61b24391883d1dce432c2cf8585113e25d2964c2ad01314b1e3b4860ea58b179c43e87b6a5870a1c7f6485b90b6201c1a152c18dae18ea8b0c1ff0a9922f616b91608feb22f467747db8fb61fd295ed18d049121d603192bd10e94afe0b381c503c94af60658063004e3b9c26bc4d712754aee37f92b98eca41e295bc77911554ad64c6867713254ace30d8638a5631b5c365859aa55f0b7491552398ed648e2332c7ff0685198633286cb0cc14ab62ef9128a55700442524e5f836e397a954c75d0e714a9e374873ea54b07ec93b52a387d642ba950c44d09b147760e591dca51f1c14947529f8ffe0cfa72fc0971cbe047a781c017000e3c0a94ec74f07154a6e01c806f08d24a664188784a52f176489052958f06443424e4ff19fe2) (ReplayFast.packedGroup 6 0x177414992c7269a48fa268c7c90e5e232c3e484ff09a229c43ac47c98eb213449a684ef08c2114c64747598eb21344828828b119a4d343e484ef014245fa466c0af002202e4045808909e2140c79f8f411e8614e442891550af612723e4c4d110060a4c9a680ce8eb313443ac872f0f9200ac27788cb8a564d523e4c4d103511d66268828b01160224267934d09de114c28782b71b523a344ca44d1852a0f74392828b09ca17643ac81a509a21b8439c87c90146232c01747c98f921d62268c759034a176427184e5052a0f7414588cd005e4b5405184d0919b233433b88d0987f1c9486f4b85a6461672436cc3f192621b42ef8b850a1e0adc3544b85987e324c5c28ca510063fbc101886d0a0235f25c2cc3f19262e144368ca50bbe15bc22985012682080c6bec6a50e622a2a655c1971551324e61f8c93052a200c6528fef17cb177c5f24c938bbe1b8c39283dd0e721da414a8c3f100632947f78cab1925336e092876e995742f4654c6771a4932962ef84890146143a649d0bd1a51323e31d82bb0a1d31fe2b7845318fe00ba61fc5510bbe173c61f8c7f820615c261fc5df0aa2173c0d384e309ca2e1c2a890bd0bbe49a45f2c4870add2e1e0d282950bbe4b5401780a10912143a5c2c02900560a8406684ee95cf0f9c1ad4803804e200a570c6df217d2b6e2ac802e95b30bdc2124acd8cee3702545c313059529c62778461259521be37a83ef0e81200e06584ee88831d843a8428b85162b6415c84408733186437592b6857321b414184cf0d7a29c41cc867710060ae463f8d91157a065c82588171032204c447886f104e16dc2dc8d810d6e17749638675152e075c39e84231fcd0ae635e8a710732133c1418677100621b474490510a8a2b345708a8b064a0ae43308ada8573186437882b8959b133c1418677170a2b8c64b480390da3a248288283099e35f45668c8f1b8204743608803111e19849a48dba87330e646c28ae38bba1f7a1ccc6bd14e20e644368e8920a20a0c8dd8b8715ba2b945738a8d17ca19a43308ae297cb2a5c54e8be187d633bc83d8e56970f133c08e8b85170d2f36840902e970f15148288cab195232845c388ad19de19a43308ca4970f1ffc42c933d1fd12e160cb902f2102412a1ccc86d1d1241441418c93159e35fc6de8dc9023a0e646e38a730cd219846e14a738d8242ac6774399864a1d8c1a087fd2306395c1f383eb07ea336c61f83e1062a0e6421e4a7190da1d7415a82ed20a63b22436c52b05de4d8a220cad90516110435ec6bd05420334277886b88c2114c83146bd84221af2220ce890506133c96491bb10d6110433b8b85179a29c45f18197205e21b4438888f10364d241dd83bd234e2f741f383eb0d720c845bf870b172219d41c1838b0e7a0e5c779813510ce3d72220cb87179e29cc5f0819710e21f3440d9233251e0eec8ef83e707c21dac18a8441087a075c1cb81bb0232276a5f0cb87179e4da4539486b8eba48dc5f28677170a2f845e68a7117ba065c2a286190dd640bc435886d10e22254447881b064e19d41dd8b7f0d064c7a5f2cb8717be2fa45e78a7317ca065c33486eb1c6d4da60cb902ea3771d8c8dd8763054200b49b3c4ef26cb14ac3525363854200b427750e7a1ce230a9b0c55b005d4d5e0a7859ca67342343a048918de21a149a48891111e0f9c99c48918a8a18643789349111a224444a886f06424d5c817535f88fa48b29aec109035120064009088a6b716842ca8daaa6b3494c2775357832249ba56cd34d15b14d5618986aaa6a7178c9435351805e0ce49a7c55b0db94d36295934b86261aa242dc85b0ad145262ad8151229126ae08e811b13552b661898ad8a5eb4224414842495b30a2c56c82bb09de114c97a4ad987ba0a2c277802705262b64165534381ca42a299fc67719914c563b186aea5eb143c83ec72f0d5d3a3633b8d811d1a43545684e8d8f8641fc8178db09c6f40bc83e87149b531abc3b492e89b2719dc5e94d8b8ed60c543574ad98142033a37bc52b25e91a8e98a818c856b1d743ab428b8bb20a2c2e781390a821b1436686d70abe1d6435182b485732b649a442b58bb2139439184cf05721bdc15a93430ed2362c9948e372681362e33b8d80856b1c8c2ec8e8d050632046cb8d7719960fac72b86f3103623243a08d850d061da435582b50e711bde964932926821af6101863885730a0c3ae92370e721d543a882b907ce1a0c37b8d930cee18e463f8da90d7a362a6c9c63925911bde5df8c811aee364c1928e570dee205444a86170c723632351c28b0eb217642e7855f0dae1b1409c86a3267d4d2630c86850ce91a8e2ec84e50e464d249949341040618ec28086a31c594d269a187690ec619dc9a3cd9f0b42373a9a2c2030c7538de101863b0a021a8a6d4cc891b52395c30c8e368d7b0c9472b86190dee1af299fc28b0bb2173c09c93450ed21d8c99f8da2a68b1b149a1c5d90e4638b29a0c2a1019200ba99fc5a11bad4cf631885689d1b0f8474647598bb2173c2af86c50e460f7439c8769052a0a4c3ac533b88fe143a3acc4e309ca17641ee8759019e01a403192b524fb49f44a55339918a1d02994c48b047a18ea93ec47d098d0a2e845828aa1cf22bc677508b8ed2422a3acc0c301421d62845c5d90c112b6644a888c952f0c5497a428b8322))))) (q (q (q (ReplayFast.packedGroup 6 0x19dc9c4886b09de0334063936525aa1cc43b493710cf607d408e905116d21a146e3829b120a0ce482283cf020604245628f751efa3d6c2c28b589b8f007c0148137014a06a46e35389a7122edc5ef53898ed22f7a920c02724814d9e33c8d00a48313ac29584ed08a6118492093238ed21a92920d0631ec935f627780210bba3fdc92080a4991f1afc361865c95e746c46474891804e22445d5828b15e52ede2ee860895e71dac5798bb190d64d9a5d5c76b264613aa482c1a9120922460138891051619ec579886b09de4d943b48af09123414426784eb09da0334295802b035219e46be928f176e2eac96a83dd176222441418905920a0f4a9c3c31d0d5d4e1673686aaa707332c9c0c67b162d4dfe594867b1a1543f631e8639091643f256ccad90d554df617b86aea4874df4921867f1b194df65a792b78cee2d4a8d8d1b10d5d47168e286ae804f4adc2ec87df004d4dee19893798e160e1a9b1c6ff2139009e9b192b70bb2009c9b993779a524dd633d8b2ea6e711f4287915b09994dc633d8b6ea6df155c9144a6994d24db633b936c94d329a456e536d8cfe29aa9b5c31d019d29a633d8a68a6d303ac3545363a56e009c9b185d926d21f7c8bf53698bb21f7c6e65363804e4adc9b186770bb218245ef53638ed24d6e33b8bdf8cf62d9a57acaf315ea19fc5ef4c59863a31629a3c1db13ad2bce33b867b15e536ee3758dbaa6830144056533d84324cc6191833ea56f009c95b933110d613a499e93650ed21a046b0533da6ca1da45b55331804e4adc5a2525188be4942964c72f0d494ade01392b710d64b24274531f8cf24c7a991c31b20f54c7e33d8b46a5e71d8c35252c98cf64b2296ad2b30cc2098c35452c98cf24d943b48b3ea56f009c8ef52b58b42367a947c67b0cf22bb293ec1d7258d2af633b8abca48719dc33d8b4ea47f14ac0675233a3be2d126b3c3d906620ffc1e84b459ace19fc33e8b449acf2dc43408d669adb2de43408d6ca3bf19e433b867b168146ee6e6917f8cfe2daa5d9caf50d022eca86fc051014d42ae33c90aaa17f149489f50ab8cee351a84dc3130585422e17b82c29c6f19f46744cc18cf23302013ce3707ba009c845831586260c52400c3ef1001423e342886ea1170a2c7ae50819e8637327b2c6790cee357279fcec91bbd3a367468adc99873cfc67449938cf219dc6b445c18cf219dc66142b388c21892013c28b0b820acc189875d052a41ec274802712df00ac230895d9326457a159c8e505160a542e0889305661cbc718895d12de264c685495d8cf225744c98cf291271d8c47242b38b821b8482988931bae239414585c111260aca4c9c47320c618f4230823d005d0ace14a872f1c621b848298dff13260acc31c86d708c213a4065908093271b848298e311bfe3d942e58993210316846948da308e6165436590629ecb173c22f8f5f89d23a0e29586a89acb0a04462cef50595224e2e086e120a60a2c7418893187e170c33c82950526133c84082b325662acc6b18d5f023a0a0c3758d650d0a4d24446888f20de2314844874107ce49cc60f4dc79ebe3d940d98f3a912719e414a872f1c62371c37090530506133c6b183131125371e30d863920c608f4229903309d1224e5598d5f023a0f743758d650d0a4d244468893111e41bc3e688c50e820f9c6e3819121aa024497982caa10341ec43584e8a0a71da42ea8c3e9d071704370828b20a630fc2ea8e82a0f714ac35550538ed23a0e33c8bac9c63157c0d285ce8b83362c2e04dbb8cd21c522e0c28b1bfe0f7474185c11c6219dc82586770cfa35b49888dba9c63414c6c68ddf1c62155c382935aa0a7414c33c8d46a0a719e46b485a1262235422e0c75d0e4a1b7c37d8a7d22ce1d441e385c124853fa65d7867917bd3a0e741855705260a2c6ff8fe90cee165491486cf0d7e106493785c3187e1da47a14569a13615a27f4ce830aae0a4c1458dff0b2a48a436786bf083249bc2e18c3f0ed23d02741c28b1d063fa433b904b8cfa35227f4cd470cf23632741c28b07ba1c9474191670baa3d767a086771e8719f46b04f419aba19e46e64f3f8cfa3312741c28b1d0619dc7648dbb9c6e36ea764c67d1ad93a3633e8ab49d074d1c71bc7690baa1822718cddf0b4236aa716c7090cb937fe22c852709d1371e2e786db24dd36ee2d08da99b4635fe33b8d9e9afb19e433b8bae991f14ac3504ac5a0a200ac8a484ef14e3033420c49699bfe232218ac23105850a2e14583dd062a140c8fd490583523a0a3e4c5a115890c561ee828b0f920c5448283d3208a1b1c1988c3f1bea1d7420c83070d5124962a28398920b1f2448281a8921b19dc6e749078b42368a482c02b269a13ba18ac3dd0e4a1dac18a82c3058e1bdc28182c109de1b1c01588d183520f523e4c3dd0516139427185d9266206943e486e1187e1da435e806300d249f235ec99b0d7a08a416147c98bb21f7c95a828b09c617641ee9331034a139415c475985ea1aaa35ec99b005e134605182c68573266c16182c701460884017428b8f92134435e87c90516134446882b90eb11f263e485d90e460a2c26889050dc21da47164905920a25a4045808911ce233449248d18116022448688eb12e224bc466d0d5211e4cba3e4d08b05161344141808b011238c23acc677120d1346268908b1006) (q (ReplayFast.packedGroup 6 0x1c2436e92f78c424bda9ffc47b0a0d4ece31193b2a7fb4e5c01753fb8bc641ea9fcc4750ae94fde2a2907b915a22ac4348ff320f616d29fac39523731dac8dc53f3844608cc01753f18e16096431084a90cc54fbe20c82f505e219829f6c3230dea22529f5c4af09854ec638693b0a7d3156460d53e78cf633a29f2cb730cf6377a9f1d04f0a6d4f863ae86930d492de633f867716f1478616791e0a2d303948b453df8cee368a9eec31d0d514ade33f92b6a7b7169c2d08a3c8df31bd437c8da69bdf37bc1a04bdf97be37329ecc0c110f2179a8fdc33123f64c929ebc5e310e94f5619c8baaa7a70e9c38c53d190ea423499851e38e4a478c5d5482990520d029e7c5fb095616729e6c0690d114f2e1d38df2a7933b1425f53c78b32166c29685fea2a31c948a84f018b0a3c029e2cd130b4628629e1c0c70c014f062ac86dca77f19ec6c253bd88e6418a8b6d04522da0f429ddc6f11a2d4ee629484e89c5b186c71653b78d321a929d5c70927554ed625784caa767094c33153b1873642ca9d7c397221538b62578e2ca75b1c2c9d5c4af0cc54ea633d8afca51f4a3c340867916a54a3e6a4867b16752ece9478bb2a5a7053c96953a7803e00b42484b45809a09ea4d1c6e10c36268a35ecb450d794e9611b863ca74711dc31d4be78dd62f9a9d0c5290c014e7e94283cea737341c69585a11a254d3625c8660a63f275c2d28bc4a5f34a141e852c7943216946895285866e0ce4017526385c60a6a8a8c3cf20d61b72840c4871b8f114c2744d6d9ada19e433d8b489adb2dec3408d6e994b4c7c6b64c938e16096430d865e97634a143a04b878c3e186c9314b458cf619e459f48d18cc6197c401c52f097113ae240922c8787456c26342b98e4a00bc19b92f88197114c2764027804e4e3c1e182b901964d3427547df989619f461142b981960f0c27682b910d62d121e1c0270196324c1e182b923750f0e0658bb10eba032c01385df090e0f0c652856f1006234414a8fee87874e546e340cb804e175c3ef82b9004e0f0c2eb8e312102175c0658453090212342748955005e031c8a88b8707ba4b1a5c3c0cb090233fc3408b3496d733143408b228d7b35843408b6a819721ac27480cb27361bdc31e43c3804e175c2a885cf05721b8c35e875d078630fc8dd86cb090e418a35ec2b9004e15442eb85cf217a255427184e51c621af49cf8501170e34c433f8b34970f0f744cd8b87058d4e7e9a280268d7b15442eb90bd12aa121c35e922d0aea143c02780a5018a03ac35086a8a73b19fc59153918e4a4e429cdc02f0c3e418a9ccc5db0c11200608b81db1001416613586609927324c2ef88d120b14e5e38586230db94e262f18da4a3f7419c1e75059a3f615ba5d5d04520b20f4215cc2b9004e4e245d593958dc6177c91c539384d61aa2468c6db0aaa23429c8c3311ced4e2633b9388a71706a41eb53898572009c9c484eb271613b29c7c5db0fbd4e2e229845f0a564b242b75389a0a2009c37185df271230fc3b48c93271647ec2618d24a71b178c6cf51fb87ba14048fd538b87ba0c529c4c02727124e2c3ae8bb117bd4e2e01393891b8e2f7a9c4c5df0fbd371e2ef8bb1090e21ac398850f09de03340638dc7014a007448253738bae15442b7915308a6015c2495371822a42228efc61f044a18e235ec3dd170e1af215cc2b9004e477c24393458aa2175c2b743c38e4a1d741e18754a3bf477c15c52c784520a5416451df804e175c3ef8679004e175c2a8856f090233e2829c61f045218e2436c7090db90ae615c802710da154485e8677112319ec598486da3be0ae6448802710da0ae24c6c33108160f3a15cc5d70dc6138c27290531c6219dc1ee898d057122464488026a20f04548a94c218cf23082448c6e320a63d9237bc5d70aa20a2e02c80550ae9009e37b8891004e0a2c5d887691b0941ee8578191220d0a2e37b88911b1a0a2c33f8b5285170a2c01386f711223524276845308c219f48318d8c9b8f371c14d477f8efe1c52448c027112241ec3b48bb0a0f7009c448907b0dee0a2c920c67b169941ee43584ec9efb10641e74bb78d06299e17b86aa912319dc44848cb86620f5a448c6f7215619ec1458b4e8def009c37b875d17621bdc3ae88cb176e2244465828b2375257610c8b069197224401386f70eba232c5a248918dee1d740138bb111221bdc4ae85dd2351224653388909eeb14ac2754a67804e1bdc3ae8bb092bb009c37b875d09d641ec18991de8def009c37b87691762257437b8a670ed22edc5a24a6794ce1bde4ae86f715a9371e30f934492bb009c4ae8769176225746e38769176e477a7adc6791769371e4ae8a67804e0a2c5334d7d86261f8a533c7691197232c275495d8dee257433d8a6692df1a14378873e92bb22440138803051613b4016896e91234d6c1458f648def009c37b889112ba21ac27684ef26ca1cbc3b493731a51257637b889112b92da633f8dde92bb2d144ae8ae322fd25765718dcc9123009c401828b09da00b4015846112ba009c37b828b09d614ac99190808def009c920828b11221bdc3b58bb126b51bde1ec876b0bba35f491c92c7019a1bdc363843120ea0f3c0d4802905352b1614d83ce9123490414580270cee224429584ef004221ac5ef85dd1fee49549634891804e414444892410516) (ReplayFast.packedGroup 6 0x2149da5507829a166a1c9c70107255416905923287270e4c38c55038c4212d43315501846a477c7ff863906a2115c02b8123005d118636b85cf0ba211849dc51eba3d61d0aa7fc52909cd53f636d86cf0b3153ee4e485a716993ec63728fb0a9f31cdc2b854f387be53caa7bc3e106361dac1d0822d0f7610f47598a8505da106aa7ac55b0b350e361c690a4a9e70e3475952978e464a5aa78c05928dd53be03292f9021200ba98cc2d1263147de37a91f7212d3cfe4c98f3e886b07c40f785dd086953b60728538a403016c90054eb83a615fca3554e98a4239f2a73c5150b0239f2a72c2eb019d538e28d844d093953860e4881ca9bf042482b4429886610a439c4e4983a63922a6ec44929b7159c23352fb8bae4beaa6cc21504f9535e84686c0a9ab532c4ab54d389e213a2a68c11d2111533e19283b8a99b177c2b7494b9296532e0348063099553260338065298f1b643658386a98b175c39c52598eba4962a61c32707d20d6a91cce112472106aa60c2ef23ca49caa5cc3e306520e441a7517b8a2a45ea9ffc15f2971103e3ae840ea2430f7c89051238bbe4ffa06bc0d722453c2e2ea8f0aa8e70f6ca39524d82024932a5fc5db247552f68288194a527017c94947a1811e1e82898c05d2261424e0e190929bd7191c6f5926aa9730714a3554b7807201ba8eec08b23b94e160259098a0e30c4c116828098a31d7c2ea94b8989f012404348f987c623e234fc7030d3e1d4a5fbd06323be11ca53ec11d0d8125761f18738923b015c24846fb8df61d7c35246fb8df64a2c62846fb923a3ab437d875f0c26176ca5b491d8df61d3c305474ba0e21b0237dc74b0ebe182437d875f297e17dc37d875f123a25749c2875292bb1d2c91d8c37123a1d5c0f48a7c8df71bec628870512ba52da540c1e90ead25764ae8b810d9a1bec6288705186e4c240968a7c92bb1bec628874b0d9a1afc3828703189e2a04a6088ad0ffe1b2c4ae8115261125761a1895d042a18e46254a818ebe1c8461f8bf70e720f8c5c08a81297a1b0440394b7116a53062b78c131b76120462554bd822a04749848c2aa1af435c38a50d98ebe1c8439c4a7d8b4a27ba3abc69921b11d2e302875f0eae530475c874b0d491d5e30285db185652f43af891d0eae29f462885a713de07a434c80cea98318142ed8c2b297a247406781e913de530461b85a726c63142a60c5a3185552fe83c8c50a97b1d7ca5e875985ce1d62a5ec75f0d361d5aa5dc2e9242952e62f8860e905320a4a2e51c5a38a1a92a5bcc2b0b4230da905c61b241552d6042814f031552ce0a892b0a96305442cd94610b3152be18e8278a95b05441c354ab870a09941c554a9a8825122a4ac26f2929529e0a58386a94b099c1c354a386161a5c35454a189164e92a4fc70b04b22342054c0e70151527630e847920c5395e1438e56a93718f431c861d0921526624693a4a20b44140ca54978cf62552a4ac38104c618e4a49c6d90d960e12a48c387070a095420b548f8b423472a13c67b284d523632b86dca917178430649df87d6277aa44c70d029e166a728d2b30c360964a4382371ca1521e3858662a90b3a2432f93898d2e0a82678d3891b6d315662a8cf0a907470c92b53c18c3e18e299cc33121653f2638693c0860f0b24165830705413ec61948c1a9eb30fac99c91b6996332c42d08cb29e1717bc09c42ab9f623d4c1558fc882c3058478a8f591e155206878811ea8ff19e458a547d854a10829a7c6810cf631e27e3c6810cf633127d7c709269d3d2e7e38f4b1f5d51eea2186a8a8f31c8ca3c4af787de0fac57b5479a88248c2a3bc661284629da918c55724614d36a11934ca8eb01648314e55807e3952a39c32b069d51c608487e6a8df114c017546d8286003443f546b81ee050aa34cee70329519e22f84e6a8cb05541c353a1a7421742a31c2f50d41518629684baa8bf1bd48994cad8b0a477262accad07d23152a2ec3eb0845516e1949230a8b313942835457a4c21aa2a2ad3b90ba14d9e9b38d3c980b1c2ca2086dc97f32fe4602545387d62fb2a28c387289f043436e544d818a105aa25d44107055126386934ea88f18e436c834ca88b0cb4197802ea8830ccca205443818a031c3505441866a00ba630cd070b4e2862602cc6107ea3012a1fd22706a60cb4017543d8e1a156c19a86dc9ba7471c6e950b38e1a42caa1dc14f070150e61f583b694070fa450154379ae6178c6bd5435948e178c51e4bf987de0fac5fc5433901a230aa18c105020e1b72a17c3350705481e192832317e5439e9038cee97cf1c546778be69477439c95344018802033a517ca2f0b42169c51d54298a5a132a6b8d4290b42169c5204a2f945e16946b84a1f9a1a287c2d18d1a89c340947fb84e1205950b659485a7138150aea1585a10b4e271aa15cb4b0b4a2712a14cd770b4a28d2a13cb290b422caaa12cd0b0b423462a11c7090cbd508625384caa83f1f9c2cd541d99662fec09f8a0492bb0d041a1832312b9506e0628418a83309441c3541788a212f2a0ac27f237e09e2890c3a121d11db63b69120a8274fcc1a6541187de1082232c4651a01503e461886ea81b4a0c3a0496987de25a4437540b9c2e213a95cc6fd257150260638602a4fb178493e440f881e1a6c3a95407949650162d28d9ea8071dac1868444a803))) (q (ReplayFast.packedGroup 6 0xa941d991649bd726442c784031e4e3cc4a38817d1e0a15e40ae8deb1e76384420e842b1cdf0c047944deb9bd639bc0048ef8abcf49ac79855dba22e533aaccc75d0eae1aaa8fdc707081a0f6c8fd54fb98c234aa7c1c47f1e2b01f42664dd3869a4294651c055026531763a086e91ba5316e4e58681144d31562d38d8096230c4cacc4af9941e2be433f8b09989a33ac1f48ca295f319fc57bcaf718020fd462e4af787de0fac5fa4a0f941e2be458583f51649283e57b8b0907d22c42501c5870b1a082a4f9c9df1406283a4efc9df13e52ffe78a81691f052fe65fc8c5497e72fcc5ff83f518b53d5e0b4816f02e23d5a5a3c67d168d2bbea7d8b6c94cb51048a24a5fabb62bbc532811b14bd2bbe08b811915dd576e4e289a9023a26f27b7d19f1edd3ddeaed8f7709ee3cd2aedc4f909e63cca715c0df1c56576aaf2c165028d578e28a853ca3eb034c8fa55e1809e04daaefc4f32bb619cc4278e1709b5577602b8136abb713cc29d55d985be3a9aaebc14d0b3d575606f853d23da01baae9c45309291a3e16d868ea8a7005424e49e18b7e06aa4efc9df13c12fce1f583ef17e5333e08781a699070fbca294c2f985e320c1f48cceaba31a0459c55cf973e1b0463553bb8de64eeaae6c67f0cfa2c9a8ebd3f306a1457e8af848e89ff13fc2de91d6ab97153c43655c986360a02ae3c25904fd57161c8911cab87024c08e81c0ab8312048b988dcab7f120475e55bd8bb644f2a94d52910e956ee3ae86a4ab730c6c3f155b7874e1c7272bd1831cad20a61928828ab6b1d7435755b384f64acc130531b8d9e4c6aad8cf230c5e3cbaad7c6012b5b17542e855ab83660782ad4d1c12a5d40c61f0903097fb096433186d9070522e645c8bfd1d55569e39888e4867700b4015833aab4b393416555a3824a05340c552cf8bbe121c967911aab4300ac2ae81a7200d567e1ee959d052a4e7aacec02f034a4be2164c2c901d6029aacdc61f0452446aaccc3e3045a0b0aa06c3eb281a5172acbc0ed237d4a7e39686ae910343d40a2463391024a7c35c8632ab2b12ac2cd5593885a3842ac8c0f70289092e0fd824aab1f1bbc8bb933098bf317ca71558d8cfa33caac5c67d1759562633f8d74ab0f02841654b9d832e2e72ac2d10d105d403628a900d29c53fc606c94e309ea3fc2ac1c1d128d552de06f94b6ab0313d48ed557f8e661cb42f98608aafb19dc556557b87363b42abcc7571be13ae637790d68bf717ec75c55778cee34a2ab3c72d0d4a46c4ab386bf0d8a40a4067852f0b2955d637086e31c0555ce08e8aaeaae314bc352556f8b4e293253acac1023629d2ab6c67d1abd2ed633e8bb4aad71a6c35354b5873652d2ab4c72d270d559e35f86c500ca01a42cd55658e5a4872ab1c30b04aa09faab0d4bb0d49557e2d38a3eaabb07a430954dd80865372a1ad43514a5556e25b859ca2a30f347789150a117040c82b428387d23fb421082832115117e22f85c509dd5566a18802e87ab0a541ea4e4f803e393aaabc04f015955569ee80ceaaa703b40f8475b8eb63212aa8c115225152a6a54802ea97714c4a5d554f84f209ec04283b0a8cf155ca33554d80b6037416780c085f70bec8e84cdb8aa20cc40d28cdaaa97153ca4454c58dc61c8ca6255498baa06a2054c0470151551ea348453032955162a79102aa8744b42ed954180ae15baa9fc3f5064e0edaa9ec7f705f954ee08181070b9d3ace1c78eb2aa733f443228fb6aa6f0b7412655358c8a37baa99c7092766540c01753338a464cca634c28718c6134c634553181a601c2a97c1c701c61e8aa96c39504b209e2a95c5df0aed54a694192209bd707fc2918dea9e2305c4788409580660252a93c0fd028554968f28298aa4714a42e4925aa3af14a492d42fba3ae0bea9b9d3730ba154862c085a8aa3f04340ad5519803a5462a8ec3270771546e3fc88be9e7b02340458f3c8f7307f415287b8aa3300ac249551781de1abaa8ac15f1e55542e41b8796aa0f1d94309550581c607829b5c10902a94136024904ca267149c22c84be9c03190c93687e9111619aa6f7d01d093e2d260088b43802e15325a0c67b0d191dd622993b886bf017402f835e8a9344dc3ba854928d52cfe2ea85f10b9d2bb60a7818c91e704b41aa479981ba3804038468980b21e6412043ad8d122cf41d68b470b422cec59f85db0b4a270c59388f3010a1da486784cd0c12132c0f4852d019e528c7204689875a2d1c4798aed0d961c245a1866916822c9c83184811676169c59f89c30ed21f8c04291b10d4a0c7434484ca95db2c9c4798aed09562cfc3b487e323624daa576c3ad168e2bb45a186691682477ca8288f31692270c6f78b3b0a9e1204a4c859b209a15ca6f7c3ad0b4e2d1a5a4c085099211cc2ad950695db2bb49194b158106132a57ec05904812bb61d68b47245a1204a858b3a875b0eb459e92bb167d0eb63ee83ad16760ebc2d189c2875b1f74a828aed167e1d9483c928b0d9a1b9c3808b4926122bf408a8323075e0eb44e18b15027e37bc89955138d2a197aa82d505168e1d8ca828b47074e404a75ac3a7046a54441a687311d6a18e2a88c6d90c7154164799505168619a45a08b27046a3ffc31c84810db22cec2d389c32a030e94a80550fa88a00bc091834eaa1b0f6c1a9550b8b42169c59e89c32a13) (q (ReplayFast.packedGroup 6 0x14448cb8f349e07037c9004e018a5e12fa3edc6451e050a960788e9a843f09acafe8f28808b01140c2c26d1e55011679a81851c023ce407680632c063cc429792891e4e033c7008f251e720ba479480e5245607fc16b8f2f1e4656c402282a52bf61f6c10f4e019c0206160c2804d1e7203b404384c11e6a580c7984e019e723c9479d922b1e4656c47004e5d9cba051a944c52f01da018c9954e198c8a190c7988e191e750efe1758f27011a0b9479482f31e76017416680cd01ca14643d191bd1046444c34686910ce61cec39e8f331e6e180c2d885c91e3e0efc1da81a28027074402e8359248a45648c2918d0026093a922c00d001e4a22824c0e5059a0bc41768f251e4e491479188bd209257eab18d16503c958be78e83791e5958b616795faa89f042ca27514781de3c1401b8f3501a2382c70480bf0a26145428b85191e663cc479b8f3b0b1e44cc8a3865906ae3c9412390f3a1e601c2501ce0b1c12144c28a85171e663cc479b8a032265583e2158e10a2cb05740b28e078fce3c7217dc2cf054a0bec70391648f83074c0e781c91e3a3c7c79087c12c1e3c12b15c2f11c163824014810f2c561b74a24870904c158ae01482f10ca257cc1305629a21a57cc5f88a011e6218fc25156278b1e3cdab12c517236556bead78602ac470f2c7444e3b80d238eab10cf2b04ca3c8a71dc52d0e8e0f2c71d561f8c863ce2b0ed22b1e4551b6428884d226e51b2b0dd6111e051df6031877cac33023416c9158a89701ecb0d817b82f63caa0fbc0b5017a145428985170a323cc47998f371e7644cca5d81f71e5101ee79a817d029e019428a85130a323cc47998f3b08b244cc53b96190e16196403d944aac37063c1b68f251e0a053c0ae8357016a14447058e09031e0dc41b283691e5a3cd428a8f3123a64f243c1863f222a54dab0cc5110a2a145c28c8f311e6e3cec22c84b901023992b0bcf2b06da3c9289ccdfd22715856795836d1e39584e24f96118c8a3ce2b07cf2901ca00dc0388783221a184479d85310a563cdc799857b29c5583607691911e0a582e01b9606ac1300dc7f5560781be01c2b02c2d31e5906160c28f2aac0703b403196050022005c2268f332c0e580c29596090c8a3c9417980ceac1303b40318515094615e42c0857b1e3a3cdc0bc936b1d3652ec7328f1f05e63ca479681cd1e4a039493b5605ac0a581e79d8b412c01581607685152c06127c24e86450b0215ec7928f1d1e6e0bcc2988e9aac07455442885152bfe580679482751e5557fe072853cabfb2d0479c55fb854a0bf2afcc36d1e5557de9e48f30abeb14a422f55f386ce3caaaf8c3c707824c128b0c08d22c157be79395ed92f63c7a922d5d9248957ae323852322aa463424f95e9802e49aaaecc0e505be4ccaa69c5c920a1399e0598643117a1fa44118e670ce6171479951698c860b4402f81f9001e005c00381ff1e4e0bb414d82a105460f2c17e8f1f0fee45548c489a100e23cc478291691e6e14940e7896ca2d301a429687471e6a03b428c916903863c82733ce6720d3146479a4e4b82e2474a14ec64312da0234045800f1e4e3c7c72583cb05da0a8c14e496d85a2017c2a692a5227e07e40ff8f2305463c9c1e0896d20d20f1c5d5527b8c8610e4aec52459e0a48ae1398f2a8b8b190c05e8f3516823cc4034852708b241449158f2d0b8a1d1c79388bd0fd2215ca6994eca45707540e68f370b923c7a751c87b10a9171679a8b411e62116403482f70c8602f416882431c1638247518f1f0386072c0e78f211e3a3cdc2c785c50b7a44cc915815502b200741ab8c05049a1fa4230885709e253b2915c0ed02f609fa751c643017a172479b81d31e3a04248e48f27117a11fe75187e88873000c007843883ef18fc29680690cb23c941688697019e3cd40768f05230e3ccc23f81f6a30f023c2898ea688ff03b478286591e4a18fc7058e09230e3cb49158f1d08fe0d64797953721e63bf2915c4a9095e193c31f8069228e0d5ca9b91150f06474c038815d006205540868c04a30f12bc076852d1c1638243a794090c0213342e281e908fe3b641ba815883ef14b40348697019e03b478286591e4a0b447058e0914ee163c2c38f1d1df2467476c90f71e5a07dc795447f9e3a13fc32c8f2500d252ec79482d10c9e195431f8e0b1c123cd407291871e5a074423f518785ea1d3c2148419082e0cc436e85c5219111fe229852908fe3c7c2b0c5c909dd11fe79686591e4a114c2948e0b1c12158423f93b88ac33c7477c80fd06b23c14a9b804d01da13043f284b9010e40dc2bc815d028511fe72c864f00d2114c23f847b095e451c602810d0b8a15828a3c15b248a042c76c4ef99e3a46749154deb9bd63cb40e681d11e3e537c78e4deb8a521d3ca314b4185aa03946f582fd0c82145477c889716813be616a80e51bd60bf432088890cfe19aa6f5c0e50a2a3a8c3fd46119e520b5407293331e4a18444c8c2651e5518467948f3905aa14540728f23006e01c43c1878d108a215c308867929d9100e28a8f3482a7100c790815302f604240ac8f1f039e073479b8f2d085a451c8c3941a8807070c0e481c71e3e3cdc7969471132205740be85790b1e3c14798840322aa462493d44039322163c2018f2728e21fbc3fb8deb1e4a0bc4132826907563c8c794841303fa) (ReplayFast.packedGroup 6 0x16f4798867102a2415420d8f370766073c8848eaa8ce316f479884df1e76147c267802302a6033c06885e91e5a416479281091e3e04341bf80f5005612fc31f86712b5e3cda2dec4df1e76416479286470fe5137e26f802302a6033c06885e91e5a4164792810d021604241bf802b1c163824a31863f1db23cc43f98f332cbe13bc27485bd09e248e479a83570a2a14e470a824c8fe7008c0a980cf01a2416479281091e3e0dfc28d8def03863c84022877b1e0919c602f808b039e0a7c06083570f7e106c1d98eaa89bf008c0a980cf01a217a479690591e4a017c0848f1f011604341bf80f5005600a43a78f37039e597c799851d23b203044d287f30f7e43b475583b305423c9c10e8357082610741868e6e893f0da47954153a0b23c94b0281531e4e07fc28881091e3e022c1bf849f1e6214b42978f371e76073cb0f854c893f4164792960502a63c9c288805f02123c7c045837f093e3cec298852b1e6e3ccc0e785b3089a1e8c3d4867109bd127e0ff851102123c7c1bf926b0c8e1fa48b091c1039e127c79b844d0a523cca0a9c5110bd23cb41bf94c11e560da40a954c18a224164792805f02123c7c045837f018226948ac87bf21da4554a608f3b2c92149c79886472bd2127e288849eac93042478f808b06fe144482c8f2500be03043df94c11e7645648aa80f500523ccc15083b31d563cdc2968f310c8e113424f54c181ea00a4298852b1e6e530479945e982123c7c08580f500520f9cb2496570f7e17a4298852b2cc23cda2f4d6570f7e5924b0281091e3e0f9c82c8f25021a042c0148e0b1c1217a431f8ed91e62594cb2ec1cd06fe03d401583b522c2584e0d1851b19bb16c43f8c4ef1e6517a601596492c0a042478f808b06fe073482c8f2500be042cb2e89a50fe20f9c01496131e4e07fc66e867b0bd159867998eab076a594ab2fc4ef09d217642e7565dacba3cdc290851d1e623ccc8e7d1cf1c015976b2c965b88063cc2b2cc58f1c01595eb24960502123c7c0e690591e4a017c045810d02160dfc7058e090182595479b8f350a2a144c7988f330b1e3b6489956558a2e3cd2b24d6052c91594eb098f26ac93592479d4b4396861292b24d0591e4a587cb2456518216042429285230a3e3cdc7988f3320aa44cab24c1091e3e07341f390591e4a042c1bf80292c263c9c8349160ac270a84937829aa0b357e482c56098a46087ca46cf050eee190479c5059821a042c0148e0b1c12098482c8f3124e7194c32d86dca0b33824705810d021600a413088cb1e76042478f837f093649cc0c28f052c0a52340e78f370a523ccc79a90590c215816afd8f34a9833aac1d982a0a91b382470588cb030a3c1479d85230c7e022c3bb52739c12382c086810b005209844658f3b24e63c1410f8f34a4e7008c06780d11c12382c086810b005209844658f3b0a4618fc0848f1f01160dfc3bb8023019e070c7909191242a184282ccf3104c2098c31f90591e465824782516b87963c7a1bfd61306fe3cec16a922a9c673cdc7558f32917345ac0a4437fac260b3407a8029117214bc298852b1e623cdc7998e3304c20d5c1bf8f1d0b0a39248b5d03929c50dfe0149613059a38cc1308e0b1c120424086837f06f23cb4a6096489c6722e42978f310a563ccc22685311e6e584c05f80f5005600740118e0b1c1218fc24f883b222638cc1d992851d56232c0888f1e9c6722e434e863f0a563ccc2988f370a5e3cc4b0982cd01ea00a41508f2705b23cb420d916b06ae3bfc78e48b9859a008c01480cf11720a8479382cf063a3ca245cc2cd0046033cb09802b003a00a47058e09250a22e446582610d420c7420696051e51232e328948c917300ac011801d250a0eccb0982cd01ea00a4086855f0222156c78e84ef1e3e3ccc465863f0cb23cc493988b91c663cda939d26f20ce0f5a465c2610d42103493988caac270b3401180291e4a0b4416b8f291e4e584c4cd829aac273c9416b8f27059a00a415082df1e7614ac799852f1e6211342988f3705ae3c9c16e8f2d017e03d41d983cb1e3e3aac3de91552c25593e8f695feac9b145caea564b839258928cbc64305be09243f48857232d592616c8f26914f18fc32c88a71e61591e28c82e122b15916afd96412bc63cc2b21ce611e6d5906afd853f09e237fab1fd5fb2a6f3ccc7bb853aa603036c71dc17100dd179604685e488d33ce471d84591e66114479784471e6a14247bb85131e6a57ec67c853710a220cc2348f231cbb09c43f14e3b8a5a01147909461097215e42c78f1d1c763c9432c8f3b26023cd428c8e5ca6030b3416a93009cbb071402e95fb28da14f271dce5d1e6a14b40228f211c760b3416893018efa3ca271dd4610c7e14b425c85790b1e3c740e293011e5a57ec8b091dd1e4e38ec78f4e5d9e6a0114790852d0972163c78e81c50b0e15e4a30863f00c6382c70480bf0a323cec76c93011e5a39943a782f51cba0d5c20d807725094c061ac93012a6d58f6022963b82ce3c82b1cc78d2c6f215c73055fb81be038cafd5635a1ea474a93dc2df24f53a4e15084ef07663a4ab19d19d1e09580e07080dd2bf73c840228f04ab630b54180532b8a2e4802944c585094549de0c28f04a4573ca4733c2691e55386603480cf0e8e0bc41738f271e4a3ca404681ff1c3203747339276a32f)))) (q (q (ReplayFast.packedGroup 6 0x382c7048f2b04ea09cc7948f231e724a9414e808b1e763c7c32a864f210502d605a8f05028a030478e81f705fa10e67968359030b061479242fd816a3c14288802305fa033c17a90691e750bf60418469047f3cd428b8f3683ef02d478280451e4203040b38f1c816b03048ce81f7016a474a0fbc06b017a14440a2835701823c7407a80230f061eb488a81430af23cd428985190a2e07dc7998f3b1e6e08fc792835905fa3cb4795960f01e50bf60a4863f028a030478e802306b222f479687471e4d052679a814901823c741bf802308723c148ce85c5017a07140e88f211e5a39b417e8f288a7300e4afd8e2b0a723ccc278924a85fb3c14afd91d30f161e343fc885725d60bf22e2c02b029212fc06084391e0a4674afd85791e3a03d422fd635028510e60158149097e12ec2bc80c11e3a03d402284c12c7a3c8479781c502861edc42b96412c7d093e1e58f2683330dfc5008f27011a48020a4c0c11e3a0dfc07a85110a5a149c79b8f331e6a074c04795fb029244d40a9c4391e3905260608f1d0a5a15fc79b414581823c741bf80f5028a144429685271e6e3ccc79a81d3011e57ec2bf9184828b3cd40158149097618fc25c80c11e3a0dfcafd81531e6e16f4782845f028a467479487b5206e066487687891e4a01bc003824e8b7b0114b1d846888bf00ac0a484b90182051481b919d0f1209320a9d5fb0056052425d863f0972156c2bc80c11e3a0dfc07a8e0b1c12074c28b91850116491478f8f25021e49ca0a4c0c102a640dc3c485bd1e0a052479281991e524674126d60323a508fe06080290a32145c79d8f37047e0cd4a69845f022505262de8f0502a640dc3c487b521da0dfc23f824d1e5202d40a445bd82a61edc42b84c11e6a3cbcb22963e849b0dfc126807088ff3bec126c007048d054e0608f1d0056382c70485e91e5a171405980bd038a072c7908f1f008a043c0888f050b7a3c940a284bf049a3b648c881531e7505160608f1d01ea15e48ce8144849b0dfc01584bf0c7e11fc12645bd816616f22e2c0c11e3a03d42e245e981823c7407a81d10b8b050421cd63d2c650b8e21c829e8293030478e805d06fe03d401585c505ca0b9c1718f251e5a3c9c0e8808d029258148ac45c581823c741bf80f50046033c3be80d101e23c147908165038a0504898903700061e2403745bd81823c7407a802b1c1638240e981c503963cdc7908f1f008a3bc40878f0524e612fc2bc919d1102474a26fce671e49052689b918d029238e492443d78a5a149c79b85b31e650a463de918d03fe04361ac824681830dfc07a802b02123c7c04580c109be0a4479d82e905ea0bbc1798f291e5a3c9c7929603076a017c08683d71e62596479b91cf1e663aac28e910887af03041488f3b05e63c941778f2703fe0dfc1eb961104910f5e06082911e760bcc792805f02123c7c17a8f2d05de3c9c1da82e91e52580c26f80cd01160dfc07a802b0fc24634889961322b1043606082911e760bcc79282ef1e4e07fc1748f292c060bd479680cd02123c7c086810b06fe382c704863f1db23cc4b2e87b104910a4606085bd1e520b8c1728f271e4a0a443f083d70c7e22f21ebc2910fc203042de8f2905ca3c941718f2703fe579c06085bd1e520b9479281091e3e0b9c79682e31e4e0ed408583d70d06033401584bf20aa408479b8f390e7a190c653429182123c7c06085bd1e520b9c79682e31e4e0ed41728f2503fe137c066837f01ea00ac8b191130522068c3398cdc8b7b1ee479885bd1e4a1714782805b02123c7c060960309be0334062808b06fe00ac12b9651097e26948ac814d0ff246248e985e902e210740f78f208f7316f479285c51e0a016c0848f1f01820bc4796960309be0314045837f0a4626943fc85e9083a107c79089231e5517a6b0195b08b8b042478f80c10b7a3c941788f2d05d63c9c1da8f2d008a3c8420f96030f72099c79145bdac06137c0848f1f011616f479b85250b8a3c14b0f96030bd11e86b0186470bd34a94b0e45c589be49ec79c45bda0d2017cb0184df02123c7c045837f134a1fe42de8f2d0b8a3c1402288bf1e41171626f805f02123c7c045837f22b20304066802b0b8a57ac79845c58b1e12fc31f8ea68b7b580c14e8f3889bf030406680c502123c7c1bf8023016602f40e781c3039a3cdc7908f2d1cca01141788f3b1e0a3c940a993331e61054e70c8f388183008c82c8f2502a6033c06884df1e7616f479980c11e420a9479485e90b8a3ce22f4c02302a6033c0608f212322137c79d82a51e52146406885e91e5a416479281091e3e022c3d0896c8183137c79d906902123c7c0e187a10b7a3ccc0118153019e034482c8f2500be022c1bf80f5005600a406087bf22c23a4c79347a189be3cec82c961f1e4916f626f8f3b0046054c06780d120b23c940848f1f06fe147c2de8f310c8e1e8479081c31bdd1e860688671808a4ccc78245bd8b7a1cec26f8f3b0a3e008c0a980cf01a217a479690591e4a017c0848f1f06fe00ac33884bf0c7e3ce43d086910386225c790918d054a09248b48f288ce316f439d84df1e76147c0118153019e034482c8f2500be042478f808b02160dfc2bc90551e6e073c2d980c110f217b22dec4df1e76147c0118153019e03442f48f2d20b23c9402f81091e3e022c085837f01ea) (q (ReplayFast.packedGroup 6 0x3cc40888f250c8e581414880c11e3a0dfc0a281c50ce23c82009c29102223c940598f3101823c741bf960502923cec32380131e5a0b9c79490491e69052614881111e4a030478e837f01ea0bd41778f2d1e4e07441ac828e8223066479b811105d63c9c1798f3b011a0dfc1728f292c06030478e805d05e23cb40e887a30f5207b443f87cf134a1ecc8ac9137019a03d40a48f21083e087c89a88b12a2a09b4782421f83a215e4301873b03ca04fc1fd41ed816a3c7c0598f310b6217244218f328293030478e80b31e6216040228f0502220b94794960301823c741788f2d03a20bac793808d06fe0522088c1991e6e02d478f8111021e030478e837f01ea008c0148e0b1c125814148821f1e76232c14f853104c2033c1ab9185038a07447908f2d0e9e58aca048601034a07b420b421f9e6a087c78280b31e62399c308429181663cc406085811e39087e059821f1e6106661488f250332580c9154199816a3c7c2f0819906020d5c01482911e4a0bc41308e091c16044408788cb076a3c9c0468f3b01823c740e980b31e620dfcb048f34876b25ec813876124690c061488f250332030478e81d301663cc42c280b51e3e0dfc07a9605230a0234b118f2683335814796830101663cc407a80c11e3a066472487b7238244dc1488f2503a6161405a8f1f021e01741bf8029230a58640088f27094a0bac31f829f04c23cec1c291450e0e1cf44be4301833202cc79880f501823c7472487b723820a4479281d30b0a0dfc1348f29093a580c008918483330a4479280c11e3a074c0598f310b0a0dfc1ab8e671e523cacb01826d04ca3c14791803700e21e340cc9201238218fc9554291ac0a02cc79882911e76191c0608f1d03a616141bf814485230a4479480c11e3a074c0598f310b0a0dfc07a82e92c0a0a7c89a9185060205741ac8f211e5a10c4767429f816a3c7c0158029011a023c793829f1e650c061488f292c0a030478e81d301663cc42c2837f01ea44d40b2951504ea3c12148c0c11e3a074c0598f310b0a0a4478280451e424b3479c4291ac06030478e81d301663cc42c280b51e3e0dfc0158029028a191c79d8291011a023c7938f3305de0a7e29582a1034a13ba148c0c11e3a0dfc0e980b31e6216140a4c0f5233a44d20a2d01d1692129205ac0b31e62030478e805d06fe022c0e580b51e4a0f5c79481492c0618fc0a28f370b0a14843d191c1168505160598f310806051479d83011e5a1d3c1eb8f290522008cb0183b5019e030478e81cb0116064402e837f01ea00ac00e91bd22260a7c1ab841b07664a140d181130b62156ca04429f811602d479280c11e3a072c1eb8f292c06052431f837f053d0c061eb8f29016a3c940608f1d06b20c021ebc1451e7602d479280c11e3a072c04580b31e620dfc07a802305d258141da80cf0efa03c47828f211e6a059428a8f2b195a44c479b835706b2583c79643b5828a3cec0608f1d0396022c0598f3100ba0dfc288852b0a621e8c7998f3723820f5a0a4c1451e76030478e81cb011602cc798805d06fe3ca4b0183b50f4647040a4852b0a623ccc79b83d7889a161424e414981663cc40608f1d028a3cec7948291029202d479283591e5a0f5c79b85850046033cb0181cb06fe022c02e83b50f4621f401594430e7617b42d885b30fe10f5e011925f019d0ed60608f1d016a3c940a483591e5a3ca414881451e7602cc79880230a221484067925f1e6d05260598f3108063ca4b0181488603580c18081488523580c0a28f3b016a3c940608f1d039602cc798837f01ea00ac06682f505de3cb47938359076a0a44b098148828b58140598f310a4602d4792864701823c740e5808b00ba0dfc4d287a321da47040a283d71e521e849358f05002e001c252813f224d0f5e0608f1d016a3c9479580b31e62148c0e5837f011601744d290ed0c8e09bc9368f22828b02cc798852301823c740e5837f011602d47928647053d02d6b02830101823c740e5808b01663cc41bf80b51e763cac136948c816b022c0608f1d03960dfc05a830101663cc407a802905e609841ab8144860302ccb2d429d8e9e50220fbc41d1c2105260598f3101823c7404581cb01ea0dfc0a2c581230902d60598f310806581431f80c11e3a072c04580b31e620dfc795826d0eee3c12059c0c11e3a01741bf8e0b1c1205140a4863f016a02cc79286591e7607dc78f808b039658144d287f910f60a747968e671e5256c41f78690853b030478e805d016a3824705814901663c940fb8f1f03960dfc0459605134a21ec8de91130cb23cec12b865b0ca618fc0a2835701ea00ac00e802300520a741d9928526a249cc2af81a30d220f5c828873b0c0638ca14ec41308361cec22086910a5a208c06780d10f4507de087811124e502ce0fb8f05029218fc0a2835701823c741ac829d1e5a3cac05981c5039604f47908f1f085a25ec79388bd222a0bf63c191d2853b030478e814506b23cb41bf81490c7e02d414e83571e560bf4794842b08263cd4afd91611e4e25ec78f808b0a9a07ecaf88f2285fb0dfcb0180b5029218fc8b08f2701823c740a283591e5a0d5c4b682fd01161074af642fdac0625b4180800f257a1fda14ec2e705da3ca4793960322c107de0a280c11e3a10e40c28149016a030478e80451e42071479a95fb0c7e) (ReplayFast.packedGroup 6 0x51616880451e0a02d4290814503923c848c8960708fe002476087e8828b02d4068814482f702d402280131e56226407940c18026056cb0b80c11e6258440bd8f2905a2011478280c11e62004c0ad8155289602d4068877a82f7004c0ad817b093e3cb20bdc0c11e62004c0ad815528960d5c0bd8f252c2202d406880451e0a0b740788f21038e0b8a0bdc0132bf2056a060c01302b60554a258357016a034406380451e0a382c70480c11e5203c4790818f04d20da41b883651e4a3cb49e482dd038e18fc17140c1808a004c0aa80b505ee05ec07940b59e6a08fc05a8f250182011478281ed10a206ba17ac0392c0d0bae0e28f20849b004c0ae87e706ca3caa11fcf352caa3cdc06080b51e4a0b44b0180451e0a08fc0cc8f2d049a3cc403485191cca3cea11fc24d1e62004c175823f02a90bae1268f310026512c0ad823f8b1e08fa09ec3570026057409e8e06849b3cd406080b51e4a0b440228f052c061454b08877a830b16fc0d440b581820bdc0228f05049a0bcc79d8f35016a184479840b5830a093406082eb1e4e580c0228f051e720bd412b8f23093202d20c2c24d05e63cec0608f350a320bac793808d05e23cb416680672c060114782801305ea3c8c10095fd1e62061479b81490c7e12bc12f815b1e3a07441df4185808a3c1402d801303aa4cac43f8031109a061217ac03700e21e2c3fc962c816b080406080451e0a09341758f2705e63cec16680cd00ce004c7998673016a3bf47978059005e1144798864104ae34da126cf3500ce030417b80451e0a3ce4067824d06fe3cc45a08f3b076a14c429582611e6e3ccc1ab83012c2a161445c94e3000a47043c69606849b01147828f390182580c00983c11e6219642968527096e3cec79b8f3304b2094c0ad82f504990f0631f8511008a3c140608b411e7614ac79991ef22aa2144aff42f583a63c72060cf2901823ce2177d1651e41087e03480ce8183137c06086430c8a3cec79882e9279903060228f050182019403380691e3a58147928f3105de0bd448c83591e5a3cac1378f2303f600dc0388783221a445410f82491e7602fcb0792891e6d0bd606080451e0a019c792960506ae0bd4791826f1e550bbe0228f05018201a40338f2500ca581498d82ef06ae1c2c1c3826f1e460bd6125803721e50bbe79580c105de01a403386610192583c215923708310bbe0228f0500ce3c9403296051e5a0b740cc40c189be0bbc79d80451e0a0b7c17a8e13019e3c9cb0282e7117a3cb43f29115103e21e43c180c11e62148c3bd40c1808a3c148e9815d0182467217ac2df008a3c1428896050ef63cc429685271e6a3cdc7999187232e073c0ea81ff1e3e3cb479383cb238607ec79142ef808a3c141748f35019e57ec288852f0a5614c47988f331e6e47bc047884122aa43b47f580371e46098c7929171117a3cb479391c307820f2c1e39304830b00bc22884592a6e3cba022d601008a3cd205cc2f5034d01ee1778660808b061479c80451e42004c05c8f1d07e63cc41fc87fb10ae57fc7308f370b1e056c03d815487f301147908013117e3cb4795817d22e90fce16885150c8a57fc4289155231a39aa05cc2d12c063ce40228f21038a02e479885152a6902e605c80451e420714168805f2c06018cb128f370b7a020c1f985190a263cec7998e652c823cb4a8d885487e70b4402f91b28173011479081c505a2017cb01808f0172003c79984590a4e059caff885128da46342bc8e3504910f5e29582e90ef90ed617b8f3b0a623cdc03095fb0a2208041048f231e4e0b3c2f283010f810dfe79496030a5e149c79d8f3306fe08041048f231bda3c9a1bfc5271e6614b479b852f1e76580c00982610602093493b430183a60754b17424d80b6023c16a8511268648048cf803108a240ca0a4ce670a5a019c02d8f29060212fc2c78f1d233a09348c4837f0292033a1bfd5fb05e20bac1798f2d1e4e3cec0e8808d2c8d0c062288f2f007211647158f3285eb0ecc1fc414985ea004c7948f2b029205743b9919c82930994791878b0ff21e0c8c9801306023cb41bf8f1d06da22640a481c71e410dfe3c1919306023cb41328f230f161fe43d680c71c1638240e8814906ae0dbc1b181470af21604afb414981a203140a482611402280c793919126263c82180c0c504ca3c8c068836704c228040fc82fb1e4d0bd6b10829f806e0a460688070851f004c2bc85811e3a0de40ad421fa22a44349358017134107b61689603002646248c691d308fe057476e919c835f580c29e41999e3a074477c40c1802605543f385790b1e0d5c79b873d240622ec1fe83b30b6203020a4c05b14024bb47938f23011a0b6401b91268223472478f40c1835e3c7a05ac06729ca3c9c3c587f90f06211402d80cf1c3e0bcc1788f291e763cb4b01851f202256c41f9868e81674abc7924013805602cc79880b51e3e004c28885210a363cdc2b08f328027581414881111e4a02cc79880c11e3a0dfc0098f21038a0516b0881448027004c0a48f3b053e066479b96050522044479280b31e62030478e805d06fe008c02294bb1e0a3ca474281ed10824704876878d08fe04f48e941ed81663cc40888f250046052479d81991e6e52ec79480451e0a4c6431f80c11e3a0dfc02e82910026581414f8e8529c637ac79941498166))) (q (ReplayFast.packedGroup 6 0x57da009c00d05a209bc7944011801a02d40788f2905a63cb41678f2705aa3cec1688f25017e004479880130f060a3cb144013816a03c4794800d05a23c94b069620802300341698f2d059e3c9c16a8f3b05a23c94af98bf0801b005c05a80d1008a3c1400680130062464428b851900223cdc79d8f2503323cacac98f2c8063011401880b381e602d2018c013001a02f400b8f1d016a03440228f0501e241a479a8f211e76145c00881651e6e3c94795960f255e3cb2009c00d06ae004c79280bd002e3c7405a80d1008a3c148ce90f680273cd4008c4031e62011478285170a323cdc79d86590291003e195950c801b030400b8f1d00620bac018810d0f161fe43c1910d002e3c740e58f1f001a003c79280b300223ca400980b706e60dec05c8f3102223c8c09e91c91e4d04f605a80d12c59044605a9191002e3c7406180131c1638240a994e71e5d02e605a9191002e3c740e98f3703963c7c0228f051c1638240a48ef124e502de05a8031021a1e0c8c980171e3a072c78f800d001e3c9405980111e52034406280451e0a004c8e48f272c4207f417d4031801a003c79280b300223ca400b8f1d016a03440228f0500b6449c0188005007200dc8988f2f1e460d5c0a040b38026023404581111e4d003e00680171e3a02d406880c5008a3c1400980b91e4607ec0a287832326445412383571e56003c0598f2905f63c9c05b842d1e42356c0458110816f011478280b91e4607ec05a80d1018a00340a28783222a091c1ab800f232602cc79482fb1e4e092400b8f1d016e25ec94981cb1e3d003e00b8f1d01723c8c0fd81450f0644541238f2b001a02d406880451e0a016c0b2813d1e4221fc216800e828b02e479180451e0a00dc0d740b9802e0114782919d0171003e046808b001e3c9c78f92e1048d02e605a80d101663ca405c841d0f0e043205cc0b31e52003400b8f1d016a03140228f05016e02e40e581d3038a3c7c79b8f21232204343c1878d222a215c0a28f312bb23cec708874f06ae105c10e824e828b02d400b8f1d038a3c848c881d31e6e072c78f80c70186011478280131c16382477881450a723cba0a2c05908a200bc0fc82070492163431f8e40821b02d4068804523a63c1205cc0b501a20114782805b10fe0bf205bc0171e3a02d406880451e0a023404580b71e4e3c7c97090f68167003400b8f1d016a03440228f0501e23c840e290f71e560d5c2158011011a022caf74011802e3c7405a80f11e42071406880451e0a016c43f87831c95003600b8f1d016a03440228f051e5a07440068f2901e23c840b280b32456003605a80d1008a3c1402d80171e3a3cb40e8801122b2463443f8783001a3c941ac847e801b003400b8f1d1e5a07440228f0500b602d4068801110fe1e0c05c8f2f021a00c401b8f230283080405a80c501860114782801304c218fc017946f08a23ccc6f48f30821b005c78e8f2d03a20114782805b016a0344008887f0f0607b205cc0451e0a00e405c4011801a3cb400b8f1d016a030c009808d011e000c0078f271e660044791820329e23cbc05c8783222a04344c88f24817302d406880451e0a004c17a806f23220bba008c0171e5a02d406880451e0a00440cc8f24802302d4796800d01723c848c880451e0a0234793801100060bdc0688a0100e21e0c88688a70d5102e60228f05002e3c740e880b501a2004c0b2841f23a21e243ea9630801b3cb40a28f2502f602e47978013011a3c9c104808f1e6602d406194f11e4600341ab80171e3a074406880451e0a46740a041ed808a3c140d7c291016905060a090f523a102e60bd800d00060d5c00b8f1d03a202d406880451e0a02e479480f11e4205948f3806e817305ec0458f1f001a0d5c00b8f1d03a202d40228f05002606bc8c88f2102ca05043da87b3017106beb27804505ea3c120bdc0171e3a074405a80d1008a3c1402d887f0f063cd40bd82f51e5d05ee00b8f1d03a2011478280b501a2030c0098e0b1c123cac1b1836f02a63c8c01b920082a7080489c4145802e3c7479681d1016a03440228f05255e03060a98017816a0114782801701e23c840b8823f028a445405a8017018203440228f051c1638240bd83570e1a06bc7928319062208740f68f270662093416f8f3b20d61b74b0d858b1e6109360d78f25028a44540bd8357043a3c9c05a8017063207b4060870d047e03c479080d1008a3c1402d8eb7048e3c8c007826f10fe4c940e1916a847f3cd406085150a2e589c79841ed835e3c940a2911502f60d5c10e8f2710e602d400b80c10af203440228f0523863c8c0fd8eb725fe451c05d82df1e5a3ceca26874f0e7617ac79b41afabf205ee00b84df00261f9c0a28873016a005c0788f211e6a03042bc80d1018a0114782817b1e62163c0c78f37039244ac39d83ab04de106403a8f231e5a0fc41f78eb682f705148868f35018215e428a9611094505163c180b5002e03c479080d1008a392c78240178182005c798858f1e6e01147828f2902f63c9405a80d103da21446488f34802f3ca40bd8f2505a203042bc81450f06443488a96110492005c2504145808a3c1405a80d1002605143f3815d23a505160228f051e5205ec79280c10af202d406880c30026382c70483570e1a051479b8589053e01c48e98f230072093410391391e5d) (q (ReplayFast.packedGroup 6 0x14c2b884b90e6e0334063815b0352062c0c381f5086e10b4165907497e319dc6d84beb824a04ac01749238386248a325c6f10c950d6619a835888570eac2154be98a424a225ebc1c52bc92f4607195e2979f1b8cae54bc989ca56825dfc08d2a992e8e28c94ec9727146c95043c18ed60f025c3c5151cf90b7e38482de816f0f8c05b4b818bbe4fe25b2c17520992d86019953096bf1c24a814b4982c653aa5a1c57b29d1191e3af8646930b175c4c245fb8e0a17ea5a0c0891e792b6e2a79542959b018c9c24a1f8406520a50ac33528a10f2608783c880eb05c403a4a13803a383a501c5d928b127d6372945a93e71c8c91847a78f4e287a4efc5dd0c25276e30e8b8693231d749db498986664e5a4c1c09f267525d6962946a92db03a4800495d80aa4262491c0d52b55246e098813500ae4d1248cc1cb2a4d02561538094830b040c0c2490b8b9240b245fc6cd262d22ee34a84ad25a922e62ee847d0a0d229e0969128841b19a469b417782ee083244cd0bd0d9a427244bc80d06b510f63b0843c89a30f3426892848f731ee45eb48818e424aa2422c4cd1c82132a421c12b090615ca420c47d21d5208e9418742903f547c73d85708ff70a5482247f788e215ba3f9c5dd21b11fc623e91fc8fd30ebc38f47518c1e1da40f487570ea20ad435586bf0e0e0b9c209860f0bba1da461f80271d7e142c02992548fcb394491647b997461fa43b487b90c12176c5df860b0fc61a948d880f117d2182c48585a713b6033c29784cb02f216743f247e98f721da49b1909d0e3e4a2c3f18bc90e0218243058beb05ee2e042ea8437179e4d4c5c9436f8dc60dba307c7690bba183a3f2c5a117911f8677185d08fb7065c1f585ec8f731da435287b90a6217743b4890b0fb61aba3dcc76912161ee23edc99b17651f06243922c8f7f028427047b98f42184a3bdc77b14020f3a3dac11d03751ece384859a8f6319dc9ce464b8c321a1432547a985960b141ee92188f4f1e9c2d285a71a091e9e50985a114291e86ab086ae8f0f4f14683477d8b360404a0f41659f463e140b28f168ef70bc413047558cee2cd221ec43d0ea905de2a791290ade015c249802b08ae114c228859b02ee45d43f38eeb032a39da3bbd09106b51dce31588a28e7b00fc233950b012d1b9e1cf91f08d3b07140f0468f82da5412339c6d9066a0ccc9de4671848e1894836801f026119563b19354886b03c421a46478e0617dc34e87508c2311f431e443fa45e48a40a891a2887b1d8421f843d29761d4a2f6d0af1182204c43490b4849f14a4127409181220a9c7a545e99d8a12e22f2c01f005204ca2e2c029005a4e9c87e84948b7f015c73845bdaa2e021a2b0c0e9015515360298e708a73143c2ec84ef0a11147e70e875489bf0fa41fa8cbe88d718bc039929908d512960b6950521e2391a24fc51d231511feb038515252911a612890b28873041c56d442b83ce42da201c39b04aa1014a1d43fd8ed20f8c1d181eb12350fee1d285db025a15c436d85530aaa475a1fcc53328c60f3a1f9c3291f624ff21f8c67d0cf237821e0c3e129890efe4cf823b0c750ed61f1823b287d0e3602780a686ff157c2ae822a86f733c46ec43738796171a1b8c7691ff50dbe3b488e886d719f433b8d5686c308bc545435987fe359c084839507090c7e2a78553293d0c663ae830b2ad50c465fb91df133e11cc9d24301a662423443742fb87c651141a942f389124b8a177c329072204a41a842eb86520e44885429f873650ea124c2eb0dd636cc12486ef1876324c6d882eb053e1bb46cc894b04921b9c33f8b5f0eba17ec4cd86aa85d70a7c1248df10dda1bbc61886e70ebe1d4c3a889750bee1044aaa429f84920a7a171c4af04b2198214fc6e9053e370433b8dc885bf188425a865c853f1ba43778c410dd6324c6e2428f86520e4485942498dda1bac37786e90d6a1b9c12489891b3a31046e2828f17a2372414f86e10c364acc916821500b2096405982252a062d94017944102a2512419f94ab0e4a1ff41f38e5719290a7e3748acc852312bc93f428f8dde1ba4620838f0dd21bac6e286950d2e1bbc62086ed1b3a2624373832904b20e1ca8181511d364fcca57428787c608b475942498d260922127c45309dd09360f4860a84931bac6d982491b85092e06385f5240a182c9e7814f03dd092637586ed1b361d7c4c195790cf60c7c5b0424780560084098423f8232046c5374201a5ca08042d38d728473019c179923e843b55bc6c142098a52033a100d2e51b4907ee52893db146107e636686db070907b63af8ebb2aba033a0d7cf1117fd06662a78be482f71c8c2ec81538dca25720a4c47b2a55051e8b98572828b0e9483841418d9643fa09ec54727f504463d3811e821b19ec5ac40c186ba15fc84b40bb8cee326a05cc2872a7d02de11c812f06a502d63978506816708c495940458a2e075443f4031820606a200bc9df13e60fbc1fa89f48027038c757401187be0e32006c00d1e4a399c022801101650036795800d05ba3cb416f8f3b016a3cd41688f29002e3c740228f0500223c840b280d100263c8c8e8878d10ae00c4b0796428063003479c80171e3a011478280111e42059405a80d100263c8c8e88783222a1eb416e8f2d017e02ec0638e0b1c120d5c1b58361028e092c3ed85790c7e) (ReplayFast.packedGroup 6 0x245403380630046006c13f895711e22364098889e922b00940338063074209fa46cc8d90b4a251a478c025128a0eac2d388d89073045c85640c98db64c22034c0fd00d1030e28a849c80d316c40d0406586461bd41f7886f1182230c4b487ff101a1e041ae4025804a030c5f794cb129d0096061928b004a532c4ac40258192030c945876320f21c0420c86ff004a24d4034806700ca532c46c8915128e0fbc09f8f871f1a19147c840c3a9aa532c061802511b2252c2d285a7128e20e453a8944907320e44a68945090e25044a5836f2b4e1a04478495587d251f47f640c38cee01a403184cb12a90096061839b29960324031802524d237bc11883132b6537bea65949711e127d67838f8e8187018c0618069099524060e481e0835f1b6c1a740c3926a019c03280c3070222fc1f381af1bde27d44a581d700ce018c9848115025a240421188270ffe53641a149f59bde3cc4061806513ea255a6f7d2df035d27d64a289f51bdd06be0328063035d27d6a64806500ce22fc41c89f50b42251a061c06500c6030c0d7c18d035e2362061c0c303de24540eb806500c6062c79a8f3112ae24d480a8f33232a17842fa8e2a9e6b045449a806700c604b4480919b25e93cce4a385a112893cc638f894a9e5f421c1d84f2d87b60dc2795c5db219d24d603189349e531b741e69524912322446984f2785da31025bec327064a2df2791c4870bbe4b42790c1db1ec53a3e24090790e5e45f25e5c76322b927a619a8e3890972d642d08b4c8cb713d442546538cb24e4a2e2cebf1de9111674482c288833a3c5e5442d8e5a1cd4222428581260032136c26d050a10b412c8267009a13042288285085a3c94aba844102b205d40ad810b2a3e110e2b8872924e51106260826b050a10b4228804d04ce018c25b89e90fd63c8a216c4c1009a55d4228826700c6505c25d85930b160334063808702ea053c13085c504161ca489442858982114413594570ca61304790826b009a55d4228826700c6196432d8f2513d2033406385270a5a12dc1298fef085a49cc1428194885b3fbc5f5842d261206242b88441088607d24f4c4511e4a196c32c95750972153c7918125224a082c0174653898209ac026957508a2099c04380c7207e12ec25c86590ca6094c89289e91e473c949568f229e4b4acc24a44418826110420d4f23a566124a790c4c108a2096413594569d473bec01846919dbe3a8c34845238a46128a348c51905aa1a4278fc3dd079d3c76386859b25621b4c36d82009e27144c27a8537209e0262788cfef0ae908067e494a883f708040fd4f078afe16047f14f0597d615ca77dc7231df53bf63af869e9df71b74775c55f1dd53be6343855926c13bae2ae802e9bd31b5c6f44edf8a3214f276ed30b2bba18ea760c50520010b5e0f480f2851b094413b41ff83fe0b5c146445f82d2117a75bc3e324213abe29584e89bf7408ca114a8f811637ea541c57f12310a261448a83151d3a3e5ed85e31789382e9c68dd098731b8c7474c2d804e26124f8ce0b204527a603180492ab1279e4f38c2d13e216844f44c2d8b46169c61c49e793ce30942d28c2c9d5714649a14ea7882a4a148b64e9384e21aba501c46f14053a1681c89189cfb4b1c6954e7b8ed21774704c6af0a1603ac5b949e19c12414c23945c78b8e3b8c4f085709ce315ec2bf8f8c9ad31b3c36c865e96e7142c9738506968f2d1c6b4868116e52d1e33f8b4696f32de49f24e6f8cfe19f41d64e6b8a56496a733c48723f9395e5f286d72235394619a876e8eef1ddc2114e4b832e3762408c3e91022376271ac54f0ade552c71a95449c9302145764e39829e0e6c8a240bb8176325a71ac45128c138ce2a791292a962fac228856e98eb320c63a4baf8cf22eba6abc3e9064e1bbc405882706b60d742118d57084138ae48a952912b1387e0b38f068eb31d6420b4e1d8846403c6774e099c12418a70cc02b004204da089c1510225385608094909bdf006c01180631bdd383e65c86771975382ea3092b09c13267c11e863c926b01a426589348bdb065c2f64e07829e2b6c8968a752a9606042288dea85e307e417888be9bd751046f5428995060a226f7c13703152f06110822f005d2a0e5418bc1153d37b682f95dc9bd71c3488c8a6497830fd453c4a758a9e23723a5c197022e06ee3a581ba93bb075ca45411993ba29d408c81171781277651b89bb023a277264acc95225937a608992f69bb30fa4a8e4a8387d60fa454141398aae04e26e4c5a71a8922a67cd8f951f2e3dfc4548f129b8b373c6e1c6771a7937065258677149d367633b8d0a946b28cc33b8a349b370e748f84d998e6e17e26adc6830ca92a3654687b8827304e42e64c818bde2b8a546ca8d023a3202653c7410d061a922fcc5570bf2329c9874d57a7fe03841688ede99e3028c0984cdd8cee31e216ec6770f710b6616e82d91f65165e6718ad503b6293a09cc55702723bcc2cb4cbfa9ae4a8a1c4c2cf071132b691e85cc961306c4a2e4af795ee2c22653c7051de6166264acee31e1532461f594ce98831b3c36386d50db64bc2618d51d076e246487c88bc97ff042c0ad4bf78db21b3c36a86db23ca5212216c6db00d20cdc2168beb261110b619b86db00d22fac942857322a610b221bc1a70ba110b619c83310db6015c2418059009a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x137c5f68c0911160764658867d195e2b8c64085e10bda32d20ecc95703ae3034ac6895703ae30340ee81d90dde168433e867f128624fc67a8c17234e205440d8813101a232441394c310de4a8c21082d1217d305e0c881971e1633da4abc3270dde108c70e9529281a47cc4088777104e19a4292857f1bce065c40985e72a7e21dc45ed18d1179222e60486ef0376342465c85a11a2a305c0eb81d9181a33ec3408c31234e205440c881b102622bc40687cb1192209c6ab8957298621bc9518421037e190c33585251116432a618c1911e16277260bc3270dde3874a94940d23e61ddc32185e10d0604ec1218dfb1a5d30265518aa91522169c2d08c0903ae2a86606867d154130363b489de98130c9c37784231c3a47cc3bb88270cd2204c6184bed8ed231b462b8bed03ae19f44ef8c6297db54a42f0867d15c6318a53dc1bb1a6904e60dd84df182e30445f68a7b1812303c2d08139181a17b42f08ae30cfa301a69acfd31a69348e6918c109fd7347c2f18d1292d30c9c377880b115a2304a61835d1b761d04121813b12d2349a7e9c6771a7d348e33b8c1299570fd47f99183212e1784655951c997b54a440885e11957064497d4c838bae47e263ac11d215904e66078c0b0baa3c2c2f78ee902723bcc22c859c98e717740a94bfb9812169c4f149dd995634824b4c6831bf5255e38a8cef0dde305a26fc95717f6255c26f8c5692af31d41f48c83182d22469ae838a83774a2c44887550376224439089690eba0f84691489191221c844b4875d03760f8463945b58bb64c2436685b4837706ec4ab83dd0eaa06ec4ab83dd1121255e3ae89690e4230e44ab8cbc8b6b103c0f641bb83761d744b487210b6a3f4c4ee95cc9fa71c843ae89572b4e30e23dfc5f70f7d16d60dd872112d21d745d085b516621a0467d89dd87ca30e22dacd2512d21d745548c6d0bb652fc68a8fd31a42065c2a38feb022a1b043fe880520fe1f2c2da89dd21613fae4b493090d9a3aec698867919f61efc57141bb83763fac4b487550eba1c840a985df1f0d3fae69281bb8eba1c844b485db02a60fec0dd87551435348e33b867d187233fa65ec75d12d21c84639cc3912992e766e18d32837706ec4b48b9d0eba1c843aa95a718723e1a5cecd25037725a42ed875d0dc63fac0dd8c3f0ea906ee84c8b9d12d242bc65e8ba518e6076c08b8d23037542be7f58969297e19dc2d28d18a13325a42ed875d0e42054c84c41bd837a16e284cc7551fd725a4a5f815d21193f463ab8a66973b55f455443b9864e1ffc4099209173a0ee2691c191032e3f446914fdf8a9e41727eacf8d0ae13f4e2a891531dc62cfa7e8c551167d3da6043827a9e033e2478c8fd51fa63da47e880351e013f6e06281f49fb3037c7f54f4f818e07ba7a6cfdb1e9e13d42798f4c9e9f3f6427c8f4e9fb73d447ef84f71fb542465d289d10b4a2e6a846cd332107286c2d28d149dfb104477e49c18cf6270283ac25324e90c7e36b831e9e2317941a9401b80363c42835c01b26593c7600d8f1c9d47006c7514efb80363bea775c01b1dd537a600d8de88403006c1004f0580363c1277cc01b1df138ce00d8e329c0f006c703495d803625725e0c01b17812fae00d8bea93c3006c4f04deb803637aa753c01b1d4d10f600d843c8ea3006c3a847a180361e82268c01b09a1316600d8c5887f7006c1fd43b580360ed2339c01b0ce50bee00d82fa86ff006c1bf43bf80360efa104c01b041110e600d8438a0d3006c97b505d8036500221fc01b087d0fce00d83f283db006c0f65059803644e282ac01b29e1383600d8e0c94cb006c532504f80365662826c01b2b3d301600d8c04a093006cace499f8036267a81cc01b26a140a600d9532a043006c9cf501d8036540280ac01b2a1d1d5e00d8756a023006ca5d431180360c42807c01b28dd402e00d94788803006c2004ffb803651127f7c01b28813f8e00d94029f93006c9f94fb180364a127cdc01b25f10ae600d82b898ff006c63f4473803611ca709c01b1c253e5e00d92148e8f006c3a34e6d803639b24cdc01b13353e5600d900a9ccb006c732430d80360c327c8c01b2051353600d8d4c8457006c11540cf8036033a017c01b005d3e3600d8fee9f0f19f467c4f2d8dca3cb27bfc1d703813d2e00d8f4a881b10347564f4b8bea37c412687569e7b006c38285fb0bea103c12680ce9e770cac1d288f89e730f6c86c4f37a142302a79ac6811661255e33e8956929b253467d4a7d9e6a29f45534f35965e05ec5cf4f338cfa32ba798c67d18c51efe00d875d13361aac3df875692d34a2c4b44f078cf634f24b4c9691c551d4e150921905da1d4a715d5771a4925a64b48def8eaa2242540cb7315020292686c5dd15c6184c27080e924aa2dcc540c02120591d5633f875492d3253c00d85dd0eba2b8c309923b0bee266c3d38a810d552566636867718e1253e4a78cfb12af19dc67f4895864e1bbc44a494f8cfa253633c8d3092970e9454244659a1a119469949478be246a24a2d153196125060918914926b17c482e49158036504a478cb9719e6047455048d9825a454a44fc01b2bc200bc7f7859388ea53321d5c3cb0355019e2c9870b097d018e0808154804b513c0aa401b804a242400d40238892119a00dc0250636006c012806700c60eac13f401ba996) (ReplayFast.packedGroup 6 0x165450b864f1db201dc60243658e5e1a9a03bc36500ed246e62c86a691171a54408cc590fc51c4e56d849314e9162e36b858b290d1bde37b934518b22d12259c95d0ae910d602c8b4480ef1a5c34a80cf18b201dcae342e385a2096425782e3173a1a5c58a80ce863f09640a7839b276250ec5c4937b1ad21a4c34b841685a31c445988b2d11160c7c168909104b21c2c58f42d1863e222c5988b2d05a220445cd85a112362e6218fc88b16622cb4168831f19661694658891b14090c7e19e888b16622cb416887690e2212cc3d386e30bb60c7c984856f048e015ca4f84930da210d2259cb31165a0b44445871304b21c2c1cd894315420f9c48d8a1b146a2324415842105ee571c03c807f20d2527ca43865f09661a5c0674a358ed2329a50dd48f1a1d246e1cd82590e16250c50d488b96622cb41688b391afa1c2c4458259173a246ca158a352b12169c53d4a358e162cc459682d111162ce412c8b9d123616842d28a34886b1abc21a8c0c92371da49cc891b0c052e7634a84ad0cc12ce6a51839b1542021484395c7095a0c747368e9b03192cb612c870b072a0c6c6c5952d2b8e012c59c8b89165a565c890824097130e5418d95c72a5a012c12c870b12862a8403f9069080a544c0674b3980960e5412c870b27e202143068b2d04812cc612c8693246e31bc20886610a5a4f7406742d196620b449634b1f86520e3c58f42d196620b444088b9e96630b44598931f111709643858329071e222c554838296634fc4168870b04b20e6c4a180852b8e09f41898fc915e90b461688da894f7290433b8a3e85a30b442d28dc0912b0c9410a917885a30b4465b839b010a571c18987b18f622252450c55111410b46550839b04b21c2c4a1871114f64e6c371831f1a5a0b441c3892b131239a460d8f0520d2416403c827c85a32a9c19883c9214631ac97d82d11fd63e7a53dcaa107ce0e6c12c80852b8e09f417b831d042a108441387ff0686045453d4b2d80520ccca324b1f91160e0ca26918128292aa6a51841695430e6c12c870b0ee22ff46b4852f0d2e033c62c807f2b8d20461cd82590e16250c4084a7da85e05541c04a7b83ea063a50ac14f142a3ab42fa8df1279e093470648438a9e0e6c042954b2b46210c57684ab094e00bc7ed8f9704a209fa519c471005d2046372832905de1dc4834881094370c7c98488dd025641a4a4f8451290d285e495946890471c340148151087e0e142f083e71046108a50ac14f0736021457681eb03d2285412a83812672460413f4a15819e12ac84349f783d238324eec1511e3925a62f7936e8feb0e6c042862905de1fd44b4802e935b02141cd894304fa41640178ec5099125a6091922292b3049c01749478baa251a4abc5a50b4228ca4a2c70b04b20e6c4a186e505de0fca48dc5d50e461b8c8b791531236040c230943092870cd4a53493fa6d60e2a45ec25d290d228637187230dee38ba44ad3e7163d222e5428233050e0f6c37283310e4a1c2c12c8387142624548348ec5290d1fd604282ef0fe9183619480110c1a21b60808386902324aca438ec5293d1fd6314814b005d1dde50a94648edb09649d6442b8856033a314c251044609f2177c23305dd18367e494f287230f8c19494b9072235341a645ed90de2edca0845c7887221b21fec233078322dca39810302650ee6200902087430cac1d088f8835b06b469e41d982722e720d6c67b166d04e609c876b1a4629ec0ec83fd077231ac69283c11a3e1dac0cb867d0cee19fc67c81ad165e0f8461c43b987fa04e46918a7b03b21dac0dd89590bda1dac1dc83c1878232ac8a987fd022a19fcae69089252e2baa1dcc76b0b8e0fd437793990bc21d0c460867f0c1a2cb4a7b83b88b8f0fd42e345ed87ea17b46418c95210517b669085c78bda17849cc43fd82722aa433f8d8b14c5076653d8d2302721dac2e381d907fa34949cd8d9d064e0fd437786291a3e1db440588ad11820d741ad8dbb212e1d0409d82431a4e178434190232ab646ac9a6476d8ffe19fc53e8f868c5315140cb91a7102a22bc44a862919dd0ff62e381d907fa36742d387770ffe1834a6886770e4617543b687b88eef0fd437788ad118233bc84b87410bc21a0c5718a971cdd183640991a70cfa065c67b8a1703d630321fecd090b4e168450d8d1503d630c460691a719f6205483794d10d022e841fe8b3083b331b46328c6b0b4e27dc0f581d88b8f2a8c5548aa70b4e26b40f58aa083bb19fc59c41398376137c09c8d2314f607746358e0f0dde3494553895703b628642e385e10bda1d0c68f88c122a61ffc08a812d2b9d171e19386ef05a2469c40a881b1026203446489690182344a168c191032e4bec68f41dd9a461bbc0dd84df17da0c9c0ee8cb915220b442f085ed0e8647dc65a88c1192a25143ff941d022a04b48448b8885a32b8c79941dd864e176c3b486ef03ba0b444ab81d70c1a17843fa87430cd223044618813101a54fc1ad867f0cee2282168c3270dde0b440eb860d0bc21fd43a1928723ee19a446088c301c2379c0b38813101a0784a9f835b117a1f4a168c3270dde3874a94940d23e61ddc33485e10d0604ec2bf8243155637ec55241dd8bb61da455481dd03ae183460685e10b8e17b4690855126e507764088cbd13b907666068f30827304e453d8e2b0376)) (q (ReplayFast.packedGroup 6 0x197603f876911ca01dc03f865d0eda210c339476d80ee01fc3b491b10d4a197442184550d4214bc29892288ce7509433c867b07591976385922d0c3609643f2847711a24acc3b486af057e48b402c870d0c3619743708cfd20163fdc73d407f8eda01fc03b8311003a477c7c684810ce6052c7ff8cfb0ae519ce3b6807f00ee19cc2408d209a1f02141cd82808edb1db403b807f1a1e35348fe83132b4e08c469182ca9a9b01fc03b8d0f0d7934d68ab8e149a4318f4266827320c618f426686cb294926b62d08d4e8edb01fc03b8311003a477c3888d0f0ce61b84916870b2566186c45d82590eda3bec690925b09ae26b40fd44e789ce33824fec48113f9348e80080eb28f5135e39384d70d5d097e385869704be197a690c4c104ce49fa68fccd10b42331a3e4c7c91575343e23e935f119e184430e91fd1a13528406585098a1214e4287852b2591032e05282bf28f501fe065807f00ee477c38894fb258e5274a4c8f8d005e2b4e38694b089cf2b4c0ed8a4c80ff01dc8ef839b2176139ca4e949917d600bc0a5807e9a07574468144e780ee1c4406584e708aa4e6c0a7910329120de4a30845120c533f68318e790c7133ee080813100aa1dba65fd3b9004d32f6a2181f497fb437c1634b4f8e1a153c60b49fda93a418c36b861f1e091dbe31e8639091a267a273c76f09ce4b1a4a6ca5f0cf626e249dc6e1133e4164831492d890e45cc5f244e7819601dc8ef94a109ce054441ec02f133e20a623b906280ff062c0c4807f03e91dbe03b876f0e224e6c3d9d49d090e3c8c831861f17d51dbe03b80cb029e139e370837920c611dc24591df063e3c721bcc61d13e10c7e24c945724c21a9418e83130e5e2dca065c71100ee48b495980cb258e016430d870b273652744688fef04ba2ff40178f8d17d6438c3b742df818e07d2065c71100ee032c91692b300b2186c38586e10cba0de418f82df293a153c9c8900b09ce30143939547289a1abc04384d686f348b4243831f29f5032e91692b300b2186c385863f06ae1ecc414894d293a23447f7825d04ce30245fe802f0bfa032c8a59547127603d44fe84b906f224b477f883c929b1f94414d22d0c3611dca4f47b38ed6186c385865d061a1aba16fc70b0dc2124422a8b5f05be12d43d98594815b41b4a18407780ee02b441490bb169d01de41480ad00ee25345798cb585a2253a658cf3519f5316e9cc87a11e552d3e7958f4f102125362ed8a151c6920a64a680ad105201dc5a78af312af255caaf8d74969f25340568d7d05a2316c2d38b4f0d02351a62dc0ad105235f44a68a1505a2316a4dac9b5144e024c4e540a9a43602a42664b758e4a3cb2579c769210e43acab88e40929b02b46be82d11cdd20a641480ad05a22532421c76926462bcc73d482980ee19a405682d10cfa33f2056c0ad105201dc0dd8dcd16ea1d744218f650bbe448c23d88e5195f44cc1e1850e994f39fc7b24c7f8cf2289a5bac8291b024ad4421c43f015920a605686690eba01dc47287da904741b4a1e47db8cfe19dc5ba443f8eba17ec37b40ad8fb631fc69290bb19be210c3758077194e292c0f9940515a2292c0ed854f1cfe357421f8bd3071e0a1c5b38093015a3d1221fc54f15a2292c0ed8dd10dc60cf408b8829192e208c657912922a645043978483087e4664352443f86621c94386922f087e05441b491e5271532be9c8833d0ce132ae62c827a90470cc42a78f61173a208c0984ca78fb634944218c951e81210e3ed88431933367c2d08d8099074f0c5b948438fb601dc4218d251b02320c2d38a4a90871f6c85d8c551a4a292c1cd80852ac6210a63fc7db00ee372a3edc7db18fe19a403b8a4d043a16946d08e7f2ad902b65ce80ac8fb701dc63f87db190619a46d085a11b0619f46af8c9588f643aa641c3310736442c84384ab08161fd6a2193dc8fb719a403b8dd5217631fc1cd80852ac6210c334807719c236842d08d830fea2f5464c8ad319061f6c65f91071b65320e2f085e3190636ca3fac12d0fea11c49324c83a2a64bec2eb953b034d210e42194b5082e0bac4f495dd21d531fe03b86691a4d31b64cd86ae87ff0f641ff93f498cb153c2cf4c63a5f614a43f04c57ab162f4a3f0c5510bae1f8232ec695096e1972618c0c70bfd305e37186dd0e5215c2604c6e30e46154436e4b9d89062e742664bfd8dc63e346024bed890613340248576973b01242b94b9996721aa25c4c2950585102e20580ce968b0e0c1c3840b1d352ce68d0929f11952cc6194836902aa04041a74b2d8c1a31fa58fc5a518cd25660978958962b177c55085710ade11d45f54aa18bbe154c7c68beb091215da53dc6230dae18845f585708a9b141c2a6850a946b1b5c2c3865c8f67196432887b306ee27cc8cc460daa8215c22c5c76926fa1082216c769260e1aba168c769111501de385825905a22d7c18f8077072a0c6c3068d8b04f2571c0258fef04820e0c1c38623276610142c5876d096e033cacb90d1085a38ba48dc5a713a1222e57187a1181901de168825900ee1da44458661096e246a445c88b00ed281634a86f798b21aba03bc2d104b201dc33084b705c73164354407785a20b8c18f8c610d2601dc8cc86950a9e1b8c12c8b5f0e461bdc8a989891fde171c82e8ed9296501de34a854f0dc609645af870b0b32) (q (ReplayFast.packedGroup 6 0xb2c14a802f1dea12a423884c698db0a4418986a90d2a1abc39794a30272569c6c5809d00ee1c44636822f04423e343fb83b11bba0ce45cc827f0106033a6eecf8d0fee04c4017847100351fde3fb857098db553c6b286591e5d1fde3fb8bea9307242c8b646a1862602cc1188d8b07a7553c50082c2813b0a4409c807707a60314063831718da362c72686a90e5e1d7420c809d1306028416582c70a1e142c101921908de4134277409d87a6031c0628291027231b43ae83170d521a847268de50106027426584cd0952125a04ec09d06c10f4e1e9829102720c4c6be8de50d521a54297908704390f4e14881391bca37741e94c5d86260f8c62e8b109bcb02cc3f88b2087a70a446be83d31bf60872222c4452a9d3176500822d1189134683586a887a70a441898c5d07ba0f4c6f28bfc87a70a4462e83dd062604e43548dfb28c614cc6f383d31e3e06a450184d098bb317409c8085108a37eea5180ce9a47111413d4cbd86260b2c1638221271131761488d8b052204e404281452b4e542403b8d7d0e220c4c35494210d0632f429982c3042a2f040a68e3d022a348c5f98c5d11821ffc1a192e89bcf0f74015801d2042379614980ce9aeb27841f18d749bbb1d744cd87570d4d35d611d847302460d4a148c29119db26443ae8319142914e6308847d119e1abc15f861d0a71316e4c88c588fcb27ac2d38c2688e71b64196832f08e6418a334c76918b5087610e866918a90a4609c829119da1da43579323238a14bc84394430a620c6c3f24d319bba19dc6f24d2fa10e2bcc25591c4995f39fc2ef847b195e448a1e1d133078533b667686bc9a4737543348dd099db0a4467647db8fb63772684c1a527a933b609c8ced1a1219a45ef4d098fb6372a676c3110c2211f40158d08819701440654c5598aa292a603c48308e23fea3bec709095e153c3be9128972f1b6c197941e875b11bc25484c685230eb49058290960b1c946ba469181ca1a4249ac935160a19dc58349358cf619fc625482788320cac1ed8a85206a0f3a34cc055005d109e1968f10875b04e4148935f1766109c09c8291256608549f0935f09d61a6499887ff104e1ff47f986bd1ada0eb437bc7690bd91a6609c80770d7a1f8c13893b5251e168461b867b1601109e148813926be0c6c3f186bc87730f641dc4291a46604e40be9243027216842d382d11b8202149da93df256909e6384829082fb11ec891916f084d04e609c817d04f22c9c09c817d04f224d43b4884326461a6437b493582fa04e49bb827980ee08361f18b11045a0c4c50082cb04f609e41d2926682fb05f409c8c07172e301c09c8d7d126a04e41068d30926b24d43348d24980f2c9c6f7892d02f92e5e7338b218626569c8fe823111ca0b2c3ae8d2295f705341bc49358cee34ba0beca7b1afa05f218ac5d5126905f653d813900ee1c4469386690626349484a95a704620c54500827904f642e41d8817d06f24e6a53dd37705a22c9a49ac6cb12692416609867b15f52346676867b16410cee33c8b968273379c0598138857303a4163425b8cf2301a09cc94f00ee0cec6f38dfb0e2204e41ee872506de06ec2ef82b91cfa29ec70686cd0aa615542a88aa111a20a5412d89049c1b177c1ee856f0ae2183423a8beb1f620a541e7841927de033425c42b98676177c03b8de71bf61c4409c83dd03761b8c384854f0ade15c4306847505723ec44434dfb80ee1c4419d8139272a253a6f3cdef06761f045934b358fc2454a593cdbb164e19e459a4dbb8cf61a0467f4db3a25a091c3894d698be20f249864d4d88f20cb44ac415382a62c4490f819498d31b8c7ef4c09a4ce09ea443c10322d919ae2a785d70ba2333c60444a1823a003219dcd6901660cea22ac7fd1012418219dd37f1ad2482c19d4437a7de4c7219dcd69067616849bb8437284a19ec59544378ed2477c39292b3245a016430d86e10e1240e46a68b5e867735a495991b500ee4f8485d8415245a016430d86e10c4e18fc26f866b110e44342d0937705a2124482f915f08aa111c19d8451032a417421b84a11f9650945958c691fc1367633d87b8886f175421b4bfd97fa0b0a5fbc3e317ed35d6796923297ef1b941168f3b074a2c445fb834c9ad335a465accb51a4935a665a95769abf031412b94148837105420d869721dd171e1d286e50e4a0cac5429473044608cc0918401a0d2171a1d1c3df074610040f38fe2995b1a5425b866083db1a6c38385db03d924d636b85f1195a24d2462c8c504f5355ead383149a9f0ba413f4d4d84c61aba03bc0771a4356ec34c869b0eba285267ed43102652c8e30d927f08a223421d6cfc7075a19e45914cfb85020d9c13d4b338eba17ec34d8a15a70e033a4b4c55b15a51a6e208869b24b122ee11a8eb28edf3ba46ff89688edb4acc32ed1df046e00ba259cf8d0cb910be23e88b9084f414426143778c3a187c4ac4363884e10ba03fc36306ee062a03bc07700fe12cc3f1831d26461da48d8876d0ede56e43b491c50a621f960f7860a8edf2854579476d863a22ec06743b592b20ed232ecbeb261112ce32e807700fe1da435284b30bb614c430444b38ed21a948e285db0966477c7c695b9293a1a543b644b3803a1234259876e8edb1b8430d8a17180919ce69b867b166512cea4e86e120c61b5c36886cb0965) (ReplayFast.packedGroup 6 0x1c5445687ff158e44b408a867721122e841d88bae958f1bbc38a88ad0ffe19dc5634ab38b4e1bbc00b8ab3157620e45dd4ab38dde005c38a88ad0ffe3aac77485df0cf22eb49048ab29d573aac2ef8f6490730c8c41c4f278cee255a63dc67718a92b9e7c686db18f60a541218ae71e3d3c46788931f0a9e27442b784810cee2762788c6ef0e2a22b43ff9089022a15dc89492c70cee1204a034f018dde1c544558809064e0fa41ae81671d713bfe2d38e269dd316947748b9f1a2655448444ee9ab7e44f49b8931e9d571bbc38a88ad0ffe3aac8948edf822a42246c94eab8b4a35fa751d04b1b1939ee8168026862f031418b8c41058511fe3b48e7b0fc64c8c8d8831d0a56033a224c44908fd188651486211add02b605681329d3719eca3f4e839bca0832307c1d70c1d39e63678b97094e3fea608c677182139be11a86109ccf0b941304e0d8cee282a644c8dd0e624024afa939896b72d6c9618c889beb19f45144dd38cfa354a6b4d34714dd2c6658c867f19a52b1e5e38ac7241228fa63dcf8d052a49d2631c6770cf62d6a61fc5410ae12ffe33c93a8960f1a045834377a2360ddc9674bf78cee27b20a9c31307c61b8c3b485db187e436420a81530d552e661f19227077e18ec36c80b6876b5274829863d091a0ed251ac6db1c192506195894086f3186c1bc4629871e18a23dfc709146917c62f887be9703039476f409581a602522f5c5170bd5231607188c483c7038c0f1441b8d9e106a414c61d10510f1e1e38f26967f0dd45ff4b398aa62e02060c6f3018115261e5915081ff03fc2a44b318a26577a502c725207105de37f817688d700dc23543f38dca0fca4fdc3291ba5251616a8eaa81230bdc04840138392004a2f5c1c90bd5231628a853683c707240f14887809e143a333c769187d131e1ee8f7c8747015c74043a1874216842d389fa874327e42d28c7a80f701ec5fb807b098e08b41d1800f07420cac14383e30cce0c4c9f082cb01461c0a15ec0a105791f8605180570a1d1c0e44381328ccf01ec263822d0746003c19583e3244e04bc09c90690426164c4ac4621956a308c2e3c1db2441131e263807b045a0e8c007832b0e4a0f8c05986e50c420c4c165804f1dea04cc13d81070f3a171a310c07b0626131c03d822d0746003c19583e30596499c027827b02661aa40838b38898f01ec189807b045a0e8c39286e50656003c09783e3244e41a409c86dd0e06199c310829512b211c425482cb1dea131a333c07b06260e8c03d822d001e04bc09c832b07c60b2c9338b9904f518861d0832b050e0f8c1e792132836029a1efc7e109d23b8c63143a380f60f7c1d18709095e4ecc58894a30541171e93984c688371b6c6b48b3e874701ec1d187111afa07ea1efc07b07c608b41ef43a380f60f8c11683a307bf0c4c691926705950e8e0be807b045a0f8c58883131d12231203dd20b217601ec1d193e10ccd0e8e194870b071e09641c1838712560e8c5988aa887471c2c12c83870d2648dc34d86610a5a4f7474d407b928a0e9403d83df063646e420d83a30d2a1aa220dc31b074a0f7c8dc8a05083501ee4a283a51cce0f6c19585c7128251cc542802d0056008431088b700f637d441380cd0d2e0c2c12b81a906ca51dc13f8eeb0b9a05fc3008c0d246537d63108021005600b46fa4e67928a0e949f08e669cd31b6c2aa85531f920d42733c415002e2be47eb4a058d261aa24a2c9450ed228149914945928a1c4462a867f15dd2516919817d1bdd0d26111823306923f52333c3290e160e3c12c8383070e199c54295c5230205d413b466785de0e3c385825912860ca41c1906912561b947e489451d8a0f6c3334945871e429411183290e1609641c1892b12860bbc37289451f9241a4751845b1756199e86186669c7b1c8c2ab905c96630f6c5428b3106521c2c1c78259070e1b940a893e91f9138560ca824fa0a2093c2cf4e0f92b23f241aa4e0d865a25641798ffa9bf7184c0fd407b86560e944a0802d0056008431084a900f637d61ed832b150a22dc37287031df606a21fec3fd150937761d28ffb1bb910de2a9891480f7209c21b825700f5084e12982128efb176c3be4d43944216946a14ddda02a00a448a4cf18e620b0a239c23508e60e941a88123062125061d283db128251ca109c295042504e609c8f8c997b16845634bc58b422f12636cc350b4a27b20a6c14d1df11a8661485a11869196624091fc8a67063c080818c888b0f748b643b188f6177c85e81490aaa33c4287429194b227b41f78a0a82730a5483a409d9f1205a478c401785220ec41f18017013a01dc09c87210eba30e462e413980ee04e4148809d002e0ec41898b1118ba448c3548e830a650f4e240863c876304e414880170e2201dc04e83131b16569c35786a90d421d741e9822f04423e34a21872f0e4e3774836844517fa48646fa83b0888b1b8c73f847b0e1e50c400d43b180561b8c19c8f9b0dba040c894870e802f027409c817d05220c4cad386a918da32f400b822d1dea348a00bc2910272569c18986a918da32f4357872f0e4e362c6be809d27c201dc3888445045e08847c687f707623e343fb877d082a18fc37190df1dea37740f993c304fe056432c86510cae50c40b080171e0131b609c82912b4e0c4c04e8c6d045a2c4419580b7244e)))) (q (q (ReplayFast.packedGroup 6 0x405a4d5c0df00dd26a60598b2091174c2436b86388b83155408680170b82222c33b8bc70b422ef24abcbc51775222e3778715115a1ffc33b8c991116534465e488b8dde1c5445a882b11563fcc33c8d470c4317743b490cf0bda075c0f48d910eae2b622b2c3dd0aca2faa2e0c5c10c421da444592328c4335f42e0cca902fa3d9220dc41b0db915deacd8aa117c9155608685770fca1552259d1df2932527425945558c421bbc00b8715115a1ffc6be85550cf6170241cd3230fc614ac62c45c195d22984a688b168aab005c31085770dde1c5445685c10dae154c2aa865d0c7117063ff867926122f9408a908917150c5e37283e31d6e3cec116831311f20dc409482cb062e029a2bbc67719a615dc2d08cc88aef20e4310810d025a176c2b885770aa604b42e0848915421ec411382fa907320e43a8c01712ad17c62f8875092af1bbc38a88ad0ffe19dc5c88a9929a2332248dc5db219e05fc2664839907219dc65c4839802e0e640a485c087331bbc38a88ad0ffe0e623f2d01d046a544237bc12d074a3ada0a2c0850289188665b810d0b8e27f468f45c78cee337a2b2c337052a00c4822442f805a0c4c5e083dd1711096e2a8945525f50436086825b13de16942d38c37182630ac6228e7f0bb6308cadf867d1895096e08680170dde096c5068715115622d47f9882b085e293c2b286f714b9159600b85f51d5a0f9c75c81d70c1510be377810d002e096c506871511563fcc5208d71143a293c2178df52b822952217d16f076229249eb8a5c87631d7c390847b191230e212dc10d002e169c12d83b119962afc6c281db1d720f9c1f78ead1b2d0ec612d810d0dde005c1d88715116a20ac21794bf0aca2ab42e38d3e8acb52fc2ed86ef002e1c5445a882b1cfe56fc310867d15ba171c6f0442f8dde005c38a88ad0ffe2b5469492091cfe1ee46b086bd0cfa15946e643b1821a32ec6718e7f0bb63314adf8e3684b7169c2d2810d0dde005c66a8da31aee3c042ed86e30e2a322c45688b50ffe20ac56481db241248843dc8f391b5d0436086825b085e19dc4f689e30fca1c444f3867907622792217c10d085e096c4f195c113d510be0868bf704b7043438885a704b6279c3f28bfb0cee19e46148c1907633204217425b821a0ec441c81991236176cadf825a9237066433c8c1e9073169460595c118650ec608683b1182239fc3bec67718410ec633b8c6c82a719dc621410d82a604343be83b10cf61bbc00b8715115a1ffca1689a9138a19e4a6889c31cde26f23bec10d02a61bbc00b85a70efa1c544558ff3123626ac41c867b12ae19e42ee8b3a9357169c920491b8b4e246a4abd42d24762d5c43786850d0638b45a8491b8b4a19ec5a5483982a604342d392428efb169c0868153270104360a9810d0efa270486684810cf61b8c33c89c3139232241b8477d82a604341d8c67b0cee272a086c1530b4a0ec408685db0efa0664adf8b268efb054c2d283b10efa005c780810d0dde1c5445687ff0e2220e458f8aa50cf2482467a8b75212120e60a985a507625704086c10d03321af23bec3b10b4a054c3be85db107256fc0cc8dbb162520e6ae08cb28efb19ec58e43b182a60ec448d877d0dde005c41c8715115a16940a9867710262d6c33c8b751aa1246e2d2815312360ec61d88dee92372d6433f94068efb1bbc00b88390e2a22ac7f988ad0ffe246c4ab94bf225a045433b908917422f8c3be886f0d0a2f724abc0170b4a2b1a48dc0171d5520e62d28153163219dc65c83b19cfe48ca1ccc1150cee42245c841538732054c11d92b31d05054e1d8815307320f8c37286ef002e31ec41c8715115622d47f9882b0cee29b43f987690bda29621dac9af0b4226c21d8c399076208ec1da43b18762176c0a986ef002e20e438a88ab116a3fcc415891b297e19dc52c887524fa488248dc711123619dc846491b8762054c1cc83e30cf219dc51390bd0ed23ff241cc1531c190ec61cc83b11b82054e1cc8153076301ec7414153802e20e43778715116a20ac0a983b10b4e2af40ed8eb924420f9c33b89571d5a364241cc1530b4e4cfa0a9c3b102a60e621d8c3990762318433c8dc91cde3bfa1d8c5a50732005c1d8883904760ddc2b2867919f120e63778715116a20ac41c8aa70376076c9108d2c9073329c6bf43b18b4a33441d88cb68acb08ec2408b98876339fc6604399802e20e44d983b113560e644ea86790cee246c4e987f113b10e663778715116a20ac45688130ffe0c8cac79089042a19dc43386e1073219e4a688a210bba569c141866713f10e664d792b30aca0e644db49ab8dde273c5038323135642b21d8ca110cf2274c1d889d094231bbc00b85db064642b408a912d0aee19dc55895bd090e19e45084ab18e2219e484683b1144d26ce41c86ef002e1c5445687ff156226cc51894d113ad2ac67888a938e5e2392536c67718fd20e637780170b4e2acc5d78a930e2a22b43ff88390bba19e45589209174d20e62d285a710721bbc38a88b510562ae453681db247648845e14ab98b4a169c41c86ef0e2a22ac40488ad0ffe0c8c856920902c6517c91d8ac290731bbc5dc883915712a4e2d386ef171a20e45494baf9566169437780170e22176c38a88ad0ffe2ebc774912d2b7e066408a908906753ba632c909124122a925d7c6ef002e) (q (ReplayFast.packedGroup 6 0x361464d832707d237647f694c306ba424c0c981ff0fde168496e431f8512338a141c33b047708ec15182890dde043400b87b906460a0c31386e10aee0c7c85683bf0bba0e243338a8c87131bbc38a88b5105622b4409958f064642b402083e91fda0e2421043bf8dde0a2400b87b9064642b4086823b050615dc1e1828915a90c7e086828904761ee4141857706461bbc00b831f15390a0e14487b9064608ec377810d002e0a0c38a90ad115622d47f9882b077e103c222811d0be21da42f68d96888b0efc56e8abf0dde005c38a88ad0f72563c191862b114616842a28ac919022b3a207c7b906461bbc00b90ad15aa0f0e08e8d84877f1bbc00b8715115620243dc8323215a0454ac782150e2205241df93092a56122457381d8877f1ee469280172b1e177c19186ef215a045438a88ad0c5630fc45142838f720c8c3778017153a33a4141831f98ea332a141c28306461bbc00b8715215a22b408a87ff26124cc417dc5410ee50a0e19186ef002e42b408a8149196d08ee08682890dde0bec00b8715115a0c7c1df881307c622d4415823b05060f0c6ba8c708787043479d831e877f0a2418f810d077e0c5c6b043bf85120c7c086867d062e373218fc289063e26a437780170e2a22b43ff87b91d1a5344751431f863e1bbc17d80170e2a22b43ff82890f72422408a958f042a0c8c37185db22a64c242a0888b0dde005c38a88ad10263a3445186670c5632847258dbc863f26a418f43b7956a53446a4431f85123584144867d1b990bee4d482891985006e96784872b3608f400d42d18bba48ea144c10d05a20f0c2228555081e04341e184450dde0c7c00b8715116a20ac45688132b4e0a246ba82fb047604a40918283077e11dc7fd834d030230346354289821a0f0c18f86ef002e1c544568445081e0b442e3851f11563fcc40987ff051253446be8b83076e2f6a144d5a705123ae40eb8c0d0dde1c5445a882b115a204c53785c11511171e3f281992b4e1bbc38a88b51056147c2e381d7181a1bbc38a88b5105622b44098bbb18fa17062e0958e8b8f108c9108c2e881f11141e182d1021a103c2aac4e110824dd2207c10d05a20f0c22287250dc21bbc18f80170e2a22ac7f995a71e760dc4207851f0aaa2f6c437868517aa1c2491692b30c3611dc2458229140915563778715115a1ffcac794d1042a1844553440f8dc21c94ad383711e760664377871511563fcc5dd958f042a4acc6c1840f211e3622207d5a70e0a17ec207899b2b0e033a222c3c305a2043422284e126b511161e186ef063e005c38a88b510560b4408684450aaa3d2c60681d7084619dc57b4555888a005c1e1831f0dde1c544558ff3115a204c2aa85c70cee325c6e883b7876e3fb22e3c6ef0e2a22b4409875d02f619dc7118c971c9636c22aad5a70dde1c5445a882b115a204c33b8c970b8e0a0a222c10d05a20f0c2aa85dd0cce3d2c606876919022b8c36383132afe07a43558e11088a379c0d44555821a3cec00b82d107861bbc38a88ad0ffe1554713867717a6534456845c7842a563c5e945558dde1c5445687ff0a9e177c76f8570876f19bc437431f802e1bbc08682d107860c7c31085c70ea24e0438a88ad0cf6204c5858327076e4f843698554876f19ec5858a0f164a3fd433783b68ea31d4408688b9063d1d463d885c7821a0f0c18f95a70b8e0bec0948123077e11dc6ee42fb84760d4c17d86d927450bee11d835305f61b6499445c7821a171c18b831e8da717642fc46218bbe229a1ccc54f29990c7e1e1810d063e0e64420847f196d155600b867b11a2249458d44e18bba30346408ae303d22a04270431f9afa0e6408682d10786066437780170a3e339c38a88ad11561ffc7f98cc70aaa4a9c2f0831f26be32da18fc7f1294247f484a8477063e1b5c36595d7133d15563428b8f2662534410a92b31535147e3ae88e487331d4400b82d10786177c2a783990ae10f0e1e182d1021a155428f86210dde005c38a88b5105622ac7f987690bda35b2310ce9b0aab35f41e1451f8ed21c142fa8f3d0a3d0f0e35e86770cf226a46ae42d18dde043400b85550e2a22ac45a8ff310560b4448d894b0c4226c436983c3284d1b4e11d89b28c4304342aa82d11236252c00b86d30c421fcc2d08c628fe7155400b810d05a2246c4a586d32486188637286ef0e2a22d441588ab1fe60f8c3f986770c4216843b485ed1b591b4e4a5812d22a61b4c4abc7691a191b4e98486d30dca0f8c1b8494b8e22255c4a589b1825a3c8a4abc9570cee32624abc12d029232a248dc2d1021a246c4ab89b1137a19ec33c928f0b422cf24dec12d2b7a2c9a4d8c91b0d79255e919891b821a0b443f2891a929711cc9cd491b85a204347b28317874a0c5c36a88f8917308d44a545c1842a0a0a19dcf3b02190b462e088b906760b444968956867722e42e0810d13620cec33c8ba70b422ea219dc33b0902246cade49b192ae27f45cf48b98b821bbc2aa80170e2a22d441588ab1fe60434ac78215136222e44d9ce570ed2303430881d703d217b42128fd1143522e6ac78215117126c600b810d0b8226c44d989b793522c9a4d9d58f042a4acc57949b18dde1c5445687ff21120454ac7821513621f2433c94d11a8926c633c8cf909024b042b948b99cae1c44308939a87874d7c23e88b90786) (ReplayFast.packedGroup 6 0x1bba17dd473005a10e419587250dca49446fe8595016a45b40c2873885a3098c353414580fa4a4403e80c912820cac3728145010a0b44253845b08b90b460a2908700f9051603e80c911723cec0a242c9819a209a0a2d5cd1961032606488f90d9e1c6406488f90daa1b940a2837105a1065616482c2828b032475b807d045a23cc47c832d0d9e1b6c13082d1032a0c4c0a28b111d124e6c13b8175278d0b46064822d086d0326168871f01910b460648eb517be19dc8bf4261846647320d7c2811cce09f2064d0bb019208d404e419597924052064c07d06aa0d34094832d01920214140827d061609840ca83ad2029065685d834d021a1b6431c8b4681930d3436c863903b102760868b7880fb032403e832b11f20ff203ec07d0e3e35f404e8235288d027604e81af02af42ec086409d819206541688235032a032403e82d1046642ec20a8157021a2fe472e809c85a30b4478a840e843b174c9b2965e80fb1f7403e8233045a032410e832b0781087617d807d045a42ec20a823501922be47eb8aef043a19ec5b442fb80fa08b41198235019206540ab82fb03f50b960ed8ce482af0c5c5098e7902ad01f60648195069a109c168840f00fa1b3c140827d05ca098490693d303f506be52b867f139903260ca832f044608cc0d780c921760c9c041837a864f1c7c1a384c8835f0cbc1198223032a42ec3ee81af04e217c41a78127064e256423893450ddd0c9e0ca832f2176088c11987dd035e09c42f8834f0c563e34193462b865e065411182330fba06bc13885f1069e049c7078471094e130a2f8c6db068e41f42b841af835e0d3c264c6e512b23e34238862b08ba1322193c12702ae10544ac8471268a15bc3979013021a2fe419341af868e301c0d7432f832a0d3436d90bd065e10de1898d6486f707bc795432f832a0d3436d86d921fe42f491943278bfa36941bd83271f1d065619781950be203bc3f14195832a2a14111832b11f242ec413830b04fe357c3bd435d8eca1c6a0cac19506ba08d4168863c86bb1f740ec4195865e0654064c0c9069d065619785db21761054093812f086e15bc1ae863b0926114c0ca8ae103b118ee6a690c6886f1b6c21b435d88ea0d72197c6fb065e1f74a7d432f8fba18ec1aa834f035e08cc36d86cf065e3fec228941f1cf918ee09781270c76088c11a8fc91f1a1c1231dc12f069a1b6c7fd863b0e0b164c91943b7821a0eda31dc6d91a9a18ea37dc22d20e217c493386f781de0b2a377c1a922d90ede1db8a5a8da7296c33c8a2a8d43098c1c0468183a63e7a320c5a71a8518ae23884a7099118862d38a5289af19ec6f144a9a742173a22ec4a92266117438784d70db917c68df808700920d522f6cec50b3517464868dd68b8f187493045c19eee3dbc7b645b5805612522bbc18924cd15ce0dd94088aab3e34a66433b9ff60cea0d7c1af0ae505a60b48f848a833c0c90080d31ea112ce25986430c8a3f72259cfbb0c823f1223fc0570929111606a9100884300ac0108132881f3a041aa43c3818a07c21dfc0a7018a4bc21dbc67b13990e8e7f58d2c8713036c0f2435d946a245219dc959069d0c9e528813f188d0c7e08a8c76862f0d341a7805520310bee2578709172e166c1a6834f0ab6328a168c3a306a90aa637e83a70e350a2676790ce84b7267c7f78e76847723749c790c9098507fe2a8825b08a617420c9cc1b20d230120a9c31304b23024165410d8326054c11d810d03fe2104609428399222c24360423b8326054c625823b180619f461186fb18a6005c67788b510561da46068ae303ae17842128bb7147508ee0c98153188907fe0a9819318462c1c4d4815303261f7a0a9c10d02a607fc0c9828309c22ffa0ffc19303fe19ec11d82839afa054a0ffc10d02a612cc0ff81530326043418b893483ff005c0c9815303fe1df414182890cee24d45bf8a7f18523134ad38c8115c604743748a7319de30f42f090ad17ea0c849fb428985a2054a141c19303fe19dc35041ff821a07fc0c986f7126907fe0c981530efa19dc49a810d181a075c0c98c010bb61b8c00b86670be2313457b8e1c82a7054c0ff8193050619ec58142838fe2303a11dcaff0b422c020a9c19302a507fe0c98bff13521df40c9c1ff021a1f94141819308fe08ea141c2890f720c8c11d81ff0c4e1bbc08680170552563c1418715215a22b445a81150ffe20ac17d82af0d0250441db8d6f0b6a4d3a17dc2890f720c8c00b86ef032642b408a958f042a08ec0ff8a6b023a222c5a9423b83fe08ec3f2810c8553064c1448b6a85071bbc38a88ad0ffe4cc445a882b102625541c4423b8512064c0ff87b90dde005c38a8323215a045445687ff2662085435e92cf15aa53446c241ff83260a24377801703fe1c5445688b5102620ac141823b05f62dc458282a919410bee0c9828904760a0c0ff8b050dde005c38a88b5105622ac7f988ad102619fc5348b0f0ed20fa46ec85ed0846065c5bd81d718a22d8a154c3e91fda0aa421042838dde005c38a88ad0ffe064c14487b90646563c856811504760a0c56e94d11b1a454c4ab923285070c8c00b86ef215a045438a88ad0ffe19fc53594d116a60bec984423b8512064c8dd41ff8f62064e086823b062e08ec1518289021a057418f82830dee2b5437780170e2a22ac40488ad1026))) (q (ReplayFast.packedGroup 6 0xbaa04fc07b013e08d40ab838f223a015c10683771cde22ec3988a85217604cc080863906f6524cab18416841b055c03d809f0e221f94096c38f06520edc45d8731025a17ec50a412d846a04a61bb8e6f0f4d027e03d8fff00f608d40ab838f223a027c096847300ae526a04fc07b046a055c1c7911d00ae027c1948a85217604a469a8132825301ec11a8157071e447402b8127133e18e204fc07b1ffe055c383807b046a0e3c88e88bb0e560ca437280571bfa027c09684730921027e0ab832900f622ec39586e50e0e37f411a838f223a015c04f8491026604041c3812904d6020c827412998b60a0204fc6e500ae049c2b5899f0db901ee03d82e30dca055c194809f0e4a0f6c5429473116e088c1198103005e04a4386925320b2095c91985d90a0d048e64185cc813f055c17192330252048c1068127025e027c2ef870d06520944016847505de143c0658eb2851b51341c142518e1a0ca485d802f122a094439887590705083659c8304813f177c38683290dca1c8434d875d0bf608344118c3926b2033c62c850b2012456c04f8475005e3f24146412385c6055c919812905f638ac3868f8306920a3c875812304a211bc01742fb8bba138417d8349065242ec1a8842107fa0d54287804f02650d4638683290dca4294182872b24a615321a4c2fb0e1a1fd47c183490dca0fa21a4cb730e1a0ca437280a50a1e11bc18285e5087204cc1a48101049d0c1637290a5223a1cac4118fc885f71c3419486e50e421d742fd882313f61cdc6cc93591c1104a6919815705c642ec09485df195e0bec963812d06090bee3b483fb05f61c1c75d8810860b39a41a842ef8dca04bc0938304825348cc0ab82e30e220c2c2ee8c0d077e07a41778af3014a04a2185d0bb03f64e6c177808521d618a4422846f05be14cc81942fb85f60c7418543e98e521cdc05690a487830a3c12a82ea877f3c9c6b842eba176105c1754351a9f242921a2c329070642ec88e8a8523020d121a4cbc90c4a27ca091c32902460d241a843b78e0e104412a838286ab00740a891451bd6105a1a4c14b1286099c0c54345870e4bf413b43058e5600bc23a925120110b9663e85a1190d0b8e85d838f021908362eb85f882730b9417182350c721b449058139076e0832172d0bb00fa0e9c171810d24160b944218ca485cb01f41d390bb021a329403e83a705c608d41d28e6f06ee53ea171c2e51afa0b8a172d0bb00fa0e9c08685d0828b2fcc0a242a985ca2b5a09cc13905523a0c182430ba88646ba182d0bb021a01f41d383050616264c764430b821a264c6ef430585520c14116800f068a256409c832b0e4a01f41d386e5069239fc185912286930aa409c820c868b0aa4116800f07b60c4c165804f065601f41d290bb0e050c2e3879250855304e403e83a521760d2419583db07f20334154852b0a620d14014830b084d0d2609c832b07b601f485d933505c608d48ef877b055232aa12bc031175504e685d807d06560f6c39283a50dca095c1a4822d0626003c165804f0d521c0c09c88cb04f605f477a4349a4160b8e85d810d00fa0e9c5bc425786561c9403e83a50dca095c171822d06260c143d4800f24ce013c13d86571196194409c8cfc85c742ec1ed832b04ae1a5c7be810d00fa0e9c81a92b316f1095e9a5807d074e42ec086825716ea329212bd0bb06560f6c12b807d077e0b8c137836506910b8e1aa866121760cac1ed92270dde261429682e2877f01f41d283a729f50d5633090bb00fa0e941ed832b06aa51dc22c8a771306408a1dbc2350c221b941f191fd212a414c24286d70d960c1c1df8194860b0a54116832b2176131c18287ba86ab51c48b64345a06a3df2185c9850ddd095e12b90671ef90aa60668a71158906be8288ebe80fb0aa403e8085061608d495981ae80fb0aa43f2807c8253405cae98b7280fb42ec03e83e302521c7c04e41298fba01f41f190bb02520cbc04e412986aa0aa403e834b024604a41a2817507d218e44ed92b127350d1603e834b068a0fa40d7d1df035d0d1603e835506960aa40948123068a1cac372827d04a610049cd43ad8cfe2d721aac2a9025a01f439b835485530aa4185832f846a18e436c835086171f741f442a9855242ec03e87370e620d2c1e0805708b60c2c1d683d30c72477c09981af0202130419792b103f50eb603e83c107c61cc422d82a921760f6c20a8737075a2be41db84c10d5e09ac7eb81f32a72139c7d343b7a17601f41ed83e306161cdc1d68af903e610541db8f1902e23e9a22dc7dd00fa1cc4154834b0782015c1f4840fa3be4e1c04381ae87fb108423f43e9a17601f41f1809c878301f41a5863d07c642ec3ee809c855301f439882a921760f8c905809c875b0a243f1437b809a16f21aace690ae10cbe04182fa86171cc480942fb83de184a164c4d716ed098633b8de2806f00dc7ec4145993e339c1f48c4881931bd43a08897118501f6064814516ea032419587250dca01f44a082611d8a116c185814500563cec85d86ef059217642c685cc84c303241308b75028909861858145019201f44a08f3b21760984164c02b06561bbc2ec855d0b9a0b243004261828a032403e894104c202143ec4261819201f41308941028a22e485d82fb0dfe0c9e0868dc486170514064807d128200ac19590bb09ca) (q (ReplayFast.packedGroup 6 0xcd4a564427a4a213b2210c6d70db61dda207c3350202103a20dd2750add104e8f28194882310bc017440f84b24de2204c9ad1a8909760a786871df2097445f4407866611a2200c5310d51044e2ad811287fb1564017412f825e141a1fdce7f0bbe38d20fcc41703f10fc68f691d287d33c6c8fa8f5284a7094c99b43db8c4236221b5c36b0d023e021b5c1cb039e3e2a106c20d18f90d3e41690a6847711ec11d424d801e005c16e867d03da085433b958f184507b61a4824d03da0f6c6ae424b8f0a01ca0f6c00f069209347a08679049607b4392824d069236ac91985a107ba0dbc6c641ed8692093433c83e9069e328412580771fd236ac1f88add064a1bb42d090ad1b1a045c0f68a54869f1ba433c83e9069e01dc12683490e2a3fa456e834d19410d3e126834f069233a2060cff3101203021a6c8ad116a1ffc409882b0505092e007834d049609341a486791b9a005c37194bf225a176c6f0811506d629cc650434d849a0d247f4424b849609341a48f4084970d3c086824d06923fa433c834d24662b746c6876f2b4e36f44a783fd1bc23ab46f8824b07f50ff62a2811d0cf2005c3748cef14e642b44568ca106421f143ff885920f615a42f084fd1efe182a1fdc9f723d10c56ad383e485d70bac183424d801e19dc7a1824d0bb61b8c1a4831506d7199c919431587f6093433e83e9069e19dc3dc8cc5156a35bc63c81ed0e421c1c18a8a2906d6076c3a543fb849a176c371867d07d201dc1a7834919de22b445a87ff102620ac33b92330f72331455a8667050631e2126c00f0cfa093433b8d60849b0fa433e83fb0cee35bc6a4869b0e0e169c2d08ebb1452354c06785f504990fee33e83e900ee33bc45688590ffe19dc3dc8d4907f32ad41f9c11d068618c42b443158dc6154418a841a87d30d3c086427d810a09f21efc21901263d1a1a7cd8b069d0f6e6be834e87a70e6c72443c1890e1552109c62304250efe01589688773154c2c9414182823a3a1dbc72320a24414390852d200617fa1d3c3c50a910e96007954e81ff017407f438f801e38ba1c1c04f113d0dee371844286130c24794437781c6592a1aac44b1661084e19b821286a3186c57d434f869248ca1a6c34d2156169c536434d94aa169c6c6434bab52127211dd34504750b5e04082d686934acc05443458e1a05442ad93c686330cc449f83d08617036478942eb809e0baa054c0a907a626da0ffc5d7034a07fa155c54f1e0909a62ed8e35063102a64d480a904d20c2c33c8d7081531af400790bb0ed24f041348017164e1f8c0549263068a4e1c13a81ef0996182c25585f5238909a61a48b2704d22bcc0ab869b27820a6c31e921b002e212c1cd82aa84d32c9c1a48157029e1c1c31c863d0eba1b6430e9023090a1abc352834b04d24a721a5c6cb0dae053c72495951bd63e5c68743498d7a2c9c3b48d2e868b04d41558a5f1ed509e612c827884b7123423c825a86772cd48a9934508a60f7a197c54f0e1a053c9e343178a9e44a43068316863344b456d854f062f091c56981308617350c32085a114450c16203870708790bee0078bb285df0fe44cd86a885d706541c680c505410b46448926e852f0a5c1dc42b39a96024c5aa428f83a625d2143cdfd0459095e3978460846b40947ca89de825304a45b642338b1e1312116c2071dad089e39091e50ea5088e3b084090d3d08362d389fe82731b646f440b7816e0f8c1a68227067504be89984c2825b241c6c24129939216945ac41238eba264429c407b9b461694527400f801e01ec39283db0656048c143838f04b24de48528eb30202088c11983f31dd6095a091c13927c2003a03ec12f18d101ee00795b700f601f4007920b050e2de203ed0bb001e01f409c40ad80a60c1a03ecc6f2946104a007c00f2142003c9e58138801f01f41ed800f1d6608cc11186e506561c940568201071e429438688bb050e08b44118257056641642ec80b50e7102b6007838f00fa0a1c8fd822d16ea0f6c7598233044642941958257116e17647758103122a1394091400f82721d74472822d00fa0f6c37281390eba1c9439c85d918720cac0078257051e00b44a0400f8eba51cc710800e80fb08b4372812902720ca409682ef041a08d4111823305d60f0409c8329071e0d3c119870d21761b94056831700fa1c9c8a290c505a10bae395882305f508d609c870d071e08b4372911d1d660d14395873704aa0bac18280ac841b04e4194838f045a42ec11a863929420cbc30e820d06aa04ca177c129027204b4116838f050e210c185412d825204e4116812d050e0bba182c057110d0bae1758138825b08d41bb412982521d7409688f916221b3c1968752825b01ec5bc83050fca04b4116430580f60c143f28b78860b04a43ae807b16f208b411a8e6f2942103a17dc737040200bc15984570a0d04a628f812904de56d2094c12905df01ec5bc4129825208b473783a5071e1d7431c8fff0bf60c6430f837b18b256ca094c22d074a04a2146c267051a021a171d42910890946133838080fb01f41948345070e0d2c18b422d84a20b8c03e90a104590b8e9e5822d84a201ec652822d07c610da147c5e504ad0946128838f18b909461d3807b1949027e01784390202166203dc07b21760a1c086407b80f63ffc03d87e5013d08361c7814f1bd6) (ReplayFast.packedGroup 6 0x29dc2608f17006638ea242cfc1039202247df851701a2134c43f93d9109a16c429b84f109ea1212269c1d700b63c5c04184a18c162522247cf67091b10e47de4485a00a3ef2232c1b71d3e4ffa21cc1b321163e62216d0571f3110968fa80d705460a9c7d690471f650fd604c82a723923eca1f2c0631ecd0f7e44e8f66879f3e8c78b816502d61fac7b342c998b23932130cde30cf235ac16482610462184469c4353866238e2130c2611bb50ace007800d8ed218242ea8ae31eea0acc1a9801700190d4e1ef83e506a648b42e3906286a72b8c4a7400d8c162b8c3b493990c1217541f282b303da3a4c2c9835307be10b43578737001a04d4985889b02e600c40f58105260a04343ab87590d4100360068f710b823de47bd8f0d079e3dcc67b8cff09aa4394aea43df86a6182c57187690c120acc0f6859307ca3a4c2ea93991bda01647358491001a114400b8f731ef23dec78683cf0a2a13d4aea85a719e50d4e571876927320f94478867907e90ace1ef835305650fd63dc8d0b023a2ab21a9c7690d5e09bc38f42b387be08541f287690c1217549cc8ae30566189c2328353084a2adc6ac83f51a95109633e82b286a70acc5718bb485670acc571835285671da49cc83df042a0f9430485d515c61094159957308710ace1ef82150ed24e64571860b03ae0acc57183e507be085430581d71a022abc1a188050f96570c1188b368873352c33c843885672b041a188050f96070411882b2884b119456f8dbf1b1e0fd62a2811d10b50f7e1f2876915c60f7c8ae936687bf182c3f1930706360f7c94881ee87bf1da4571860b0fc60c4c2b083e52732123c31e8ba51a6634045578b3708ca0f7a1f2c60b0fc64c1c1f295b903dd0f963f1930705d24f3484343cf806600ec786435b8b9253fa1a9cf5b0f710b7600782dc863316c42fe42b5805e3fbca0c42afa5ae40946184283992604320ffc6f506b650cc84b40b990b21ffc1f940938172024c0ff8b2a8127024c6c58cb2812707fc59580930a3e34720ffc67b1a31024e0498d17050607fc1808c0b01264eec7c98d15055e346c03b8aa50e2a22b43ff8343022a047468282b51e4633d215ac6791a310abe0ff83011e6d07fe0ff8c6701264eec7c98d150dc20ad45d882af0e4a0f7468c8679063233d215ac1ff18ce0f9c1f78c0b056a107c8508331042a1cec7c98d150126346c03b8349147608f455288ad0f8a0d4c1ee82af855e2caa1a9c5e10e4a3e4c68a86e1067a0f441b8819107461ed46168d04856b0fbc605821503fe319c3928f931a2a1b8415a8b2b07ba428468d834906330dc468942b586a60fbc60583e7042a07fc6338f931a2a0a8c15a83310c72419c365877106310ad6049873b1f260ad468a435383fe319c1f78c0b06620f9c10a80930e763e4c68a83cf056b1cc484f8d1b00ee0d2451d823d0bc2344c45a882b0c1e10920ffc09327760fac15a81ff0e810ad60498d1705071a1468c41ff9192095c55240b9801e2e6a049cfab0886186c84a8c0b05061a4c68e86f51a321a0c595809318ce02e41fa90c081274acc10a8c0b01261f0414186931a3a1a0c0078b9b060232cc842831b0fc64e6a049cb2b154a4acc9168cf52682024c0ff8d05001e2e6c6f684a083ff4acc9168059293a3ec41418695210233d43928d190c361b848ef876d1f1a07fc36e8d110dfa134c68d80171ea90a0e0078b9b0506346c00b82b51f263454649958f18150ad668c821525660ad2141cd1905060ad633b8d1485071d6c68e908519661bf40078b9b0c3602cc649865f1656302c121832320c2202c3ff9331042a08649598d1484af20ac403881b050508f638a8cef0dd634ea055c86b09da21ac7af831b0155058611e8229005d02ae189848506a6095c2e18723056a12347798ee310721b8400783e522ce3a849ee827104de07d40c48161021a02aa246cef329290ad61a982570b8620e415a92ef10d638c432e448586a6089412b85c30b962cb21a9c86b0c7218f41a4861f247a13a497990fb018e0d4c24685b486a718e491e886b09d243ec979861f0db218f412b8839056a4bbc242905f123a069c1a98026890b0d24063863d090a16d68249001060e329212bc2570b6a18e22dec7c915ad095e43586d72772095c10e45b58b6a21ac75745b590d61a94274872f0a52173c2af865c8b431b74103810f20a90ad643584e9277214ac15a459381d2437a2c6cd391a821a1469e40ad80b202b221ac259290e114462c8a17086a30122aad2630c6d1536101800f0481152629c940b1c7d14e628984f319b11486956900089fb1eb488685850a42514c96d44e7807201bca5b80db1f49058e7ab84e702c605b478744e79eae387c78444e19ce227d226bc76518e5132600e85b4848f091c0988fef10d9131e19a90728153184405444a7a2ee0d0a210c6cd084111fe0f68b4688e700a400e824088df3eec2908fc088d301dc7fa44319fde00bc10090e302250f861f0843105730ae45fe4461aa96129c5f542f1878e0b1a0fcc2f103f110be386842e88bb26d40064113866a044a22dd13313090a16380835c815727345158135023202ac14289ba88af477ca50883c88871c2c9168259164510f6831863900b20802093c47709163fba03ec12700f910e6572811d1b290c161f08304886f153c4c48e32885f))))) (q (q (q (ReplayFast.packedGroup 6 0x3c5a048cfbf00ea14547dd858f1f0a14647e28fc30af203440488f1702d20a940028fa30f6e44dc43287d30b5a4afc03b81f680eb01d400180911e2e0b5c0b8816902de3e8c1ba87ed1ecd024600186cf0db63efc077804d1f6a02442cd845109823ec47f7946121a618fc39d874f0d223f12048c0ed1f46039c7a480ef1f6a01342bc80030d9e1b6c7df8e971d320dd4085858f283e3eec04081751ece06dc01d8ff11f7a114c8078acd041e02441628a6285af01d42bc80031f7e3c5c15282d71f0a0dd4085858f1dca3eec02b917b10c616a42b182f5801e04da16bc2a51f46001481b878923a900161528fa3038a15e400180d117ae22c448c8357000a3e64356841d05e90a962bc8003018e03147ca8f491d2a1e0c88687ad054a3e1448c83c91f310a962bc80031f7e031c1ba810b0b1e1f9c7dd81e70186538ca0d84471f7a4c4427740758af2000c36c86cf0db63efc06380c51d2e3a647db80751e920b5c7d180ed1f2e3c5c7da82d3069607340e88f991f0a163c7dd83e51d2a1e0c88680c329c6111c7de835b0b4213c415243e582ba05bca388f6706623b8a1a5cf1700660224068920085af3edc0eb83e51e2e03bc026843b07ca3c5c0778fb5083e0b4c0e380751e9202242bc80031f7e0b5c0ae816d02ce3d9c7c2858f0fd63eec7f78061088e0d2a16bc089088a24dc49982d711a90f960e380751e9202242bc800301a2016c019817105ea4c043c187890f5a21fc3ea82d907da248c8e58f991f0a0f3477940759f7e039c07580e91e2e3ed47d1841f038e01d217ac1711c8a4c02001c00300130bd47a4400380123c5c0018fbf091e3ee41f2815d02d205bc8728f671d9a3eea1f2c48d018e03141f28fa31f2e3ed400484d51e2d123e24680c7018a0f947d18f971f6a002478b848f09ab13548fa44fb8a263ef2247c48d018e000c06283e51f463e5c0048f171f7e3a5c74c815d02d205bc7b38063020216442c48dfd12ba0a92246c4fb1f7d0f960048f170066000c7df930102e21e143c4878d0f221f5442b89231f32123c7dc848d09e213d41f2448d9f7e034444e80970a6e3d9c289848c891f002478b803326021e3442b87850f223efc00184f91caa14e444e848e869f10e47b3400980063efc06880e701da3d247d180091f7213e429f81b703663d9c7cc843900623ef42d88513069e38fa29fc0e71e923efc0048fb909f2034472a879710ae14fa004c0091f7603bc00180c71d2e3a6422884c128c212e42c384859db21aa2004c0e71e92000c7df84851f720024291c4f109ea13b63ba8fbc80133efc28a80ed1f46039c7a48003118a214442791551c2e1e4444e8f670756002424e857909d316047c2817500c50eae0738f4901da3e8c44e8f6701a2025c1d581b309a716c424fc0311f3112160768fa301ce3d247df84f9007e231442891551066539c01194dd1f0a158c97e8f66854b3ed47d682a5235a035a1facf9907cb548c7de43ab81a2227404b8b93091d0df62bc94e2810703ac13f40039f82000c7dd82f51e92020c7d180ed06ef0ddc2428fbc86ef03b478b80331f7e145c8ed8fbf018e13c427c8dc71f71020e04480611f7e0ddc1be8fbf0a2e0f9478b80ef1f6a0b4c1678fb71f66020c428884f22aa385c3c883ab1f7a113427a94e3093e13642c28f990b623e141e590e087573efc06880c507ea035c7d68203206a486415183cb0756026a1fac4f109f23abc2298fb887cb3efc28b80d107be214427d853687bf00cc8c4930086fb3f141be8fb501de3c5c0788fa300c23efc1ef8e6110a221348c483f510e63a5434585eb02ba05940b5857907c90fd68aa91890a462fa474a85791f0a05740b583e487bf3e8c04483771f7d0df604480611f7e145c06880c71d2e3a6416a8b8106ee2144427884d1f4646243c8887f008a2a3c07682a503a63edc7cc8f17090a3e140198e951f7a04241fa815d09e213e43f3936b1f720df4a33820720a90bd607580e704fd0a9678b960b1f59000e7df8fc10a2e000c17a8fbd08b20f7c7a480e701d63c5c7da82d501063f144288eaf2312140415243df9f823efc28b83df0f2e215c04143df9f82000c17a8fbd08b20f7c78b80ef01da3ed47d182d5059e3f147d98eaf09e2414406b889d0bb23eb47b3953b04061a621efcfbf0a2e020c428918916c10eae0d98f9885eb3efc28b807110a2213c8c48e170f220bd47da80eb01e203bc7a48fa31e2e00cc98042f59f7e3a5c74c82d305aa0b3c7db8fc51f660bd47a484f501ae3eb410183ab1f7201645b08f1701da134c1ef8fa2875738fc2d885b307563e62269c0c708a2130401784bb207e193ca1842f59f663efc0738f172c163eb415d905a854b0bd47dc40719f7e034429b84f51e9203acaff8fb480073efc7e0851700e23d2407380e901063c5c7d18fbf01a205c402d8851109a4624009800300dd020e7df80d10a7901c67df8fc10a2e034404480711f0a01740e9887f0f46213443e853709e213d47de90050b6215fc2f340719f7e3f0428b80d1018e03140418fa301da0a9478b8fb50066593c03844859e2e00cc7df85172b01020e0448fbf1f82145c06284850af2134c009805b00023c5c0778fb501063ef418584d585460ab41538fad206a3eca041c05b1e2e020c53b44d39f7e03443c1884d0a6e13e427a8fb91f7a) (q (ReplayFast.packedGroup 6 0x4d2001c4f50a6d000600186cf00123e8c0008f4901ce3c5c002815d02d60f3c7b38329009e091a002c0011e92039c78b80051f8200247d18fbf2c724752000c0051f8200247d18fbf0a2e0344044848d0a6e213c42688530f221f5400381e3012e000401e803300263eb478b82711f6a0be404d4007804a3d9c0048fa3000e01160d9849e804b3efc0028fc100123e8c28b80d1007606dc0348fb9004a00fe9f18096804b001c7df80c709e213d492d8fbc801300147e08003018e03147ca80f11e923ed40048f67004a1ef402282a3054e00fc7d98f99039e083c14c81b501f2067a022c0250f2603140638f951e9203b478b8033000e3efc0688ee10cb602647dc8fbd09e2496a012c0091ece03140638f951e9203b478b918902de3a52004c007000a3f040188f99039e000c06280c71f2a3d2404480ed1e2e00cc0788fb51f7e00147e085170a820b4c1678fb7078e3eca003c5b1000e00247cc80251e9206cc0da8fa31ece03b4078804500aa09da022c0030b62001c0048f99004a3d240da8f67020a001497d82f4804b001400186db0b6200242e785d90e6e4bec7cc800701d23e8c0d88f67020a555caf0834706560cb417540099f7e00147e085170006043c1e481a71f6e0f3419881d51f6600247a480e701d603a478b8fb51f462efc20f87d5071205741e7400980060f247db810f034e0f347d980051f8207547df851701a200247da80f101de3e8c78b805b07be5862004c003000e043c0d383cd1f6602341e48fb705b200147e081d501a2002478b80ed1f46009420f81b703ca3d9c0ae80491c8500267df80051f82145c0198f02800f00247d180ed000e3d2400283771f8100267df80051f82145c00180d1039201147db80091f0a01c42f3887d0fae059c0f04071800a15fc7e0406989f24f8c72a4045800a3f047df802503c6107c7da80ef29c23c5a012c0051f823efcb1b87d6800f3efc0028fc10a2e000c06880e701d603a478b8fb51f46016c00380091f6e10ec20f82d303c61f3c022860b1271002608581c9167e0dd42bc87e70bce057443e87d703c1001e0748fa301ce03447c281650d3a1f4c8c481f6800b000c068800500ea3e8c0ad80071f72009478b80fd09ce1e243ea81e10012001c7dc8075004a03f478b84e70f0620b47d180031f7e06cc06b8f991f7a043c0d485b11c7d009600380751f46000c0738f49004a06cc0db8f991ece043c77781a900924d1409b4025800e3ee47df80e71e9213e40778fb50006001403a8fa302b639543c787970f3e215c5d18fc5004a2cfc1e4829d1f0a01a47cc40259f7e039c7a480071f7239543ca87d501de3ed4001800500ea3e8c0ad86d90d9e034474b8e991f6e10ec038841f01022a540ef802514fa3e1409f8a7880e33ed47d18fb708763a2a003c0711e2e039c7a480ef1f6a000c00280751f46056c7df80d1010606cc06b8f991f7a00fc667851306160ecc1e68001000e47847d94083810601c478b80e71e92000c00280751f46056c7df95050fae215c0b4809108a2114c7dd8fbd09ea23120b4cfbf010601d47d18003000a056ca8287d10f2201c478b80e71e9203bc7da80d11ce6025c0b484f508a63ef20adc1c7038a3edc59f8f848123039c7a480030d9e1b6c74b8e99007a00ec7d68f67020a2b32041c0751f46001400186d90d9e3a5c74c815d02ce00947c2407180ea3e8c03580fd01223e140e281f70f121e343ea8857103a01c47de80d701063d2206bc1b7069d01c67df851300e102460358075000a000c0858155031e000c002810b02b60ca4199833100ae493c7f795dd08e211e459a857280eb001400186d90d9e3a5c74c80ed1e2e024403a8fb9018e03147cb8fb51f2a3d240768f171f7e148c06b41698006031415182ad054e3eb47d9820500b23ec414c40d79d2a1e143c8803300061b3c36d80d1018a3a5c74c91f501ae025c15182a7007e3eb47d98f99040a01641c78299036a3ec423c832b1c323d9a03ac0c7018a3e5c7da8f951e9203b478b80030d9e1b6c7df80d11d2e3a6427c80751f3205a473191f5036a0a8c1568f671f5a041402a895d071e111c313929a82d303b407ecf17000a000c36c86cf1d2e3a64048c15d004a05a203ac0c5018e3e547a48fbf09f23e5c7da80ed1e2e000c01f91f507ca05a201fc0030db21b3c36d80c51d2e0a8c15382c4800b3efc2bc80751f72024401f8f17296e1e0c88687ad105a2e1c7dd858f1f0a001448c8fb71f32560c7b380bf806216c42e48e3f1f7900fe04880751f7215e40018fbf01a203bc07380ed007e3ed47a48fa31f76022427c858f1f0a01740e28465128a3d9c7e28049017e1e4c89b8861123216a47cc85631dde259a05fc0030d9e3efc74b8e551dc206cc15182a71f323ecc1d38ee2812302440768fa3007e3eec2c780bd82ce3e1201fc0751f72039c7a4803f1f7e13e42bc8b871076385c3c883aa812315e403a8fb91f7e3c5c0488fbb00721122048c58f02d101d62bc8fbf00ea02fc05e85150a263eec7de858f1f0a02441c082a51e2e05a407e42a59f6e114400180ef01da0134260843b1f62518463784de81fb000c36c86cf0db6034406380c51d2e3c5c1528fa31f2a3e5c7a48fb50066117c3cc80fd05460a9c7cc82c586123eca152cf1703ee1e0c3d688b1123203d421641f7a3aa) (ReplayFast.packedGroup 6 0x15c07a802f00020e3486d80031d2e3a642608087207a042c5e0860b2a0e1ecc2b5946120d2301410981d881eb114402b80030012000401480f50202040c7c28f99039605ac7a490db071a3efc04b80ef02861edc42b816f1e2e021c81e8b150c161254059946082df3efc000838d01be056a04bc00909823c5c06f809682d704047c281031f32072c045805d08a200240008e971d3205a42608f171f7e034c74a87830f5a2a0c48c8fc10af214b476d80cf1f8a0b34748416982023e140818f99039603d400480ef028644dc81b87d30f12248c7d1903d1d2a3c5a0b3c61b1f5d037606e885081fb002407e415b89e21404082c4fb0a6d00ce06980091d2a00cc3c48fc10faa240204acfb3012a3ed205fc1c50d3a160409f87ce81073a540698ea880eb040400795e080e713c427b8ef51e91018e29880ce8007020c7dc8fbf00e6018c00180bf1f0a01d428a8fbb0982009413f40bf80ae406a03ac0bf1f82000c0418fb9000204142bc85811f76114429680751d61041600180bf1f82000474b8e9902b63eec08281d103963edc7cc81f5030a10a20b2c4f51e91056e05f8fc101063ee402b8fbf00e600240008451098214b478b80df019e0b348ee8f9902063b8c0fa8297005d04167df8009207604fc3c1810513563c5a082c003000205fc0f8400380e60414001413fa21a1eb424e80150285000e7df8fa301c602fc7e080831f72002478b80d71e923a54019878d10ae10e47de85130005035e071800900020e3404bc4f10a023ef42898e5a8067038c00480331d2a1e143c487910faa025c8c7892309e20fd205fcfbf0a2e17840418fb900ae01cc0318009017e3e8c80d8f850afe04fc06b8f17098205fc2ce8a3c81af002406b413f8afe074c00487ad10e62a0c26985e6821f16c401840d781be0bf205fc07300c602fc00281d7241d02fe0418fb900c6040408540839f7e018c00480831f82145c05f8fa301ae3e1497e8f1701fb52dc3c688570102336206bc1c901c6145c004857f01fa179c2d880311f322a0c3db885701ad03f6071887910a6035e0408536817f3efc0418fc10a2e002400080bf1f0a15fc06b81d31f3200c42d881f10bce05fc43b8f17231252da06bc0831f823efc05f8f850afe145c00481cf150603343db8fbb10fa179c2d885b320a23ef205fc00101ad020e07e8fa3010605fcaa940838002018c039846301fa3e8c0878f851f7e002478b84c5296e14b40f887830f5a20b405f8f99123232342bc8357001e38640418eb0821f493497e823281fb118c039806301fa3e1497e84cc81fb01cc07e8f17020b0214031800481fb04ec0eb806300d6063400240dd9e2e002470240cd9d0a2e1a040c00109e213e404d407380c603f40668fb9020a3c5c08781bb1a5a349401c94fb27360454004800f00e62e7c3c1878b0f5a1fe40408c0f027e0372040c5790012053c99c8ee30101037665b831b1f6a19fc06e8302827f0c8c22a9088821f018c06680fd29f64e6c74c863d20c64e948ef86d90d960d4449d410580c603f4a7d939b019a05d4082837920c5041603180fd29f605d481e810f0bc2003c5cf939b037634b408290b3181e076419181ff07de32dc1ec90e8820b018c024800f020a04da087d4fb273653f485981571a5503f68ff806325221e1a066c0cd00ae018c17a40cd819a3eec03180090202040c82f8f851f3213c407e857912321edc81b8857021e3c5c81e8fa3118a3efa087c00922f63efa07ec1011f0a03347dd85810125033602b80631d2e3a647018451092213c407e8f99021600a407a810502023e14066861b1f5e50c437e939a819b072c2288009093212f425d94611c523ef42bc80cd0a223f0448c85b30f5e444c70b81a309ba0ecc15092168217003caee40fd80c6015c7018103133e015c701800f1db903be2bc857f097214b47e04091801252dc3c688570f12218c2d485390af20242031c0631f861f7400b8d2a81af05cc0f840d19232127a05ec6851a51026e1c68f488133002474a87890f1a1f5442b80990af616047e08f85249a3e8c49188c51f3213d41ad8fbc8133002474a809b0f1102060408f8480c7158c00480011f86018c04c8e7f23fe0e347a4908701a2218c3c48e951e2e13049a289fd017903462bc80090b510266031908700c6026487540bd9dea40147a68d6301a2357204cc0631f7e0024000847b0ad615b4238900109823d2478b80d91d2a1e3442b8099226638047de8fc509ea37da04ccf17001200cc3fb80011d2e3a642568989010659347e040838d4601d630080cf044607d2031cfc3001201d404c8481017a018c260808314962944068c0770499020e6f9871d01060b8c22d40639f8600247dd80630fba005c52140638b02018c7c240bd80ea02647e185630af203447dd84cb001e2d942ce80bd09d9034600090011e9215e400484c11e2e3a543c48863002e16aa05ec00929c620fc04dc8630b5102667df80091f724d1426190051f7a13cc51240758bbe11ec5f68074812329dc7de4083801217f4a1a8fc0810324647cc4075801e04d409881070add01c6821915a80d342ec815400982ba00247d18001007f42ec0f7403d81b200fa012c5190a2e3f148088fc08013002405e401389f21cf2004c00902da3d9a004c1711e2e05740248101000f003c0984005801e))) (q (ReplayFast.packedGroup 6 0x2067e085c920ae00ac81640758a2a13f470d4069a9be40ac80f81092a9244ea01ec0031ece00ee0db80128067000c7b38f17006a0024b268fbe802b317c03740139f7e03640018f67007600240198fb90ace39540098793002a0442019cfbf00063d9c01d80331f7a13d4289803c806701d42288fbf00063d9c01d800900663f0428b803d2baa13c478b9005009a130496c403380ea3efc001800101023e8c0198f17009a130404380690311020603a84510002082402b8f170982528c24c405780063d9c01d80091d2a020c278900506b616c402b8f9880eb3efc06c80031ece00ec7dd8515007a13c427a8fbd08a601d47d193b91f7e3eec28a80091f8215ecaea853d1e2e2144426915509fa3f0c2518f8509660acc80f40758a2a000c7b3803b007a13d47de84f101b200245e888530faa078449181c91f320d6c7e0406b8112000c7b38009000203dc0e99135059a033a034c58f14ed015e0018f67036a03e43c187850f3e1e440d080031ece06d400081cf039a3f047db85290e8e39b404a40459f8601347df84950922189c278853510a2222400b866c800b001422880450982200c991404989e213d424880531e9101167df8f1701be000c7b3803500120004037878d10ae14f42888519019e353c7e2402581be3a92011d4b723da14e2002c0031ece3ee40218fbf0002159c0028f8501ee00947d1860b038a14b425281b703623d247cc8ef70c261d7c0114025804a00147c28fb91f7e000c7b3856714ee34147de857f09e63f0467986050a0d00968758fb900063d9c2b380091f861c7c00b8a36800b00140348fb91f7e000c7b385671e2e133404840238c0616c42e488491f7900163058fa31f72000c7b38567000a063c01190eb1545008e0018f67000206dc0d88f491f32011c0538ef729be141a002c0031ece00249b589af03623e62001c001000601147dc80231f7600147c281011f7e020402492fd1e2e009407e8f490a2e144c02790db2bc23f047de901b0266163c22c83910d4501262ed8a750ade4d14926860b0c261d7c86440318d9e0d72002cfbf000a3c5c01881031f32008c7dd80451f72002474b8e9901fa52dc28c87831f8a1eb476d8579123100160188003008a041c46e8005010a008c7dd80010006011408388dd000a05fc305852d020600ac0b484b91e923c2c0d7838c806304ec0118fbb008a000c74b8e9900623e6402b806b1e2e01240078131026e176c53a856f0d9a1b6c305852d010a17a2035cfa3008a3ee4004800100d600e40c687890faa248c7a4804f21b60e340998131077228d405b4057808a3ee400180011d2e3a6402b8fc10c0e18147df808100ea3c5c01280fd1e92146486d838d1f8a31cc160906b2bc2106c1c14075809205fc003405780623e64004857f15061edc81b88650f1216a42b180571e2e05fc0024057808a3ee400494b71f7d00c60228fb900ea3f0404c80311dc64d1402b817f1e2e3efc28b80fc813301d4305800280eb04ec022800320ae3bc477180311f7a23742d8805700ea063402482f480eb01147dc817f1f7e152478b4057826a04cc02a8a84807300e49804023808a000c00480570ac6176c2b7810700463e142c0952110ba44343d684fd29c624647e0842d1f79008e00180570bb601142b78107268a29d42b18fb900120004926935d1f463e640aa81751e2e00e406d806f0f0a1e2441887d50046248c278809a80af015c7a4809900ea3e1204cc099000617740228fb9093600242c080bf01263efc28384c5019a00147cc817f0206415c30540bf8b0204ec24d80451f72000c004859d0bde00c47cc80cd1f7d0266000838d1e92015e7df80451f72145404080d901fa14dc78b885125fa4554a738f84808b000c004800100ae0264760856d0baa3d2405f8fbb008a3ef427f8fbf1f82182c23780d90af600c480d836b1f0a04fc70d40bf800602642ee856d0e6e015c22880f5092e57740689446808b000404c8ec11e92000c2ea856d0012146c06b8f1725fa00147c2817f1f46035402280be81af146c00080991d823d240048e950f1a215c06e8fbe813302647df40d1845604da04cc0d11f76002400085150132042c428884d2312035c7de81431e923a5478b92fd000a05fc7c28fa30b02071409f41438a020e32085c0d11f760264085851502863c5c06f853709e2132c48e414381a23eec04c810b000a05fc7d188c509e2021448e410b801e386206ec0df02de059429b40d7801245548c494e30af216042748f851e2e493474a8fa301ae3d2204ccfbb0a2a000404c802b08a60ee47de90011e92036427a80250a6e3c5c428814322aa0df204cc5631f76042c0a18f1701be037406f851502de14dc7a484f10131050e2b18fbb0a2a002427485a910ba21847e1910d10a257fca7184a31f6a3ef41eb84b2821715ac2b18fbb0a2a000c00485790b522174430910d10a2538c7de81430bde042a0a1cb850c15042e29494ff24ba13c47a480d90a6d034602b80030012000422880f502863c5c2608087207a042c0ba85631f0a03bc30585a9012621742f787ad01a1050e7df81431e9203d401284f109ea37fc7de402580123a543c688570f121f543c2879101a614dc28b85190a263f047e28fbd20ae10947cc8fb5124600947d1414380123efc0a18f1701be0fc40b7414388a2) (q (ReplayFast.packedGroup 6 0x3d22011c013002a1304228800b1f460004026808702f23e1407780051f7a3efc28980030126008c89680448047004c00a84c108a2002c7d18001009a021c0bc8f8501de024c00780031ece2e7c67c92ad1a0e047455340159f7e00147de80031ece00247dc8043089613cc2b38467106a218c7e180170b5d004e01980131f76002c7d180051f7a000c7b380091f7e008c80f8f17006a037c00a40239f7e00cc0058fa300263eec0028fbd00023a5c74c802302f200ec7a480d909ea403201dcef500e214142e240239f7e00147de8fbb0a36008c78b40339f7e3eec009800b1f4600cc80f8f17000a3ef428d802280673eec2bc800b1f46004c0028fbd0a363a5c74c8fbf00463c5c0bc8159084200ca011c00b1f4600147de80031ece002401a80df004601bc7dc878d10ae14dc01cc4f109ea25b47a4403380064c240058fa3000a3d9c004800103de05649b58d670ece00447cc95ad02320ed451781970741004e7dd8f850b02004c7c280051f7a3eeca7180031ece03dc0028fbd089a146c0058fa30012000474b883b107e385c81b84db2b224b6c48c958306ae3f047cc8fb71cca485c1b9897b204e0f2c219874d044d004e7df84f1000a3ef40058fa309ea13cc7a4896d1f71002e000803d1e9200e47dc800b09e24002005c033001617840eb84a100163efc07180051f7a14740e4808f215200f47a480391f720004166803b00264f347e282d505b63ed44528fb280273eec0028fbd089a45547df8013018500ee7df80e3000a3ef4428853a807300cc01e8f4900163efc0028fbd0a3a07240018f670012112c27980231e2e003c021846301c614dc428885310661f5423381e1023a17145cf403380163efc07180051f7a14740018f6700663ee4021844b09e614dc428883329b500ce0198fbb007a3d247df8001012e4002019c03d1e92002c7df80e3000a3ef4000844d00663ee42bd80c322aa214401d4033800a3ef4226800b1f7e038c28e84f30a6e214400991550185004e2bd800b800a3ef400585131f7d002e0198fc500263edc0e38fc1000a3ef404780031ece00040058f17006a036c01c8056801700cc7e280131f6e3f0400080510016011c01cd06b05b1002e7e081d7000a3ef40018f6700ba002c0308f851f763efc01e8f4900723ee42b384f300cd011e7e080331f8a14c40098fb7038e00147de808f000226943fc803d1e92011c05282a3019e0ba417f8fb4806700cc01e8f4880af016c02b403380263edc17081c7000a3ef404780031ece00cc78b805b006a036c02bd0dd260100ce0198fb900263edc1708fc103ae000c01c8fbb00c23efc0028fbd011e0004071952f10ae00ee0ad90008073130472c85768067004c7db82e1038e00147de808f00063d9c004856700723c5c01d805d00163e1402b8f490066019e0028fbd0896000c7b380430012119c4178835105a0fdc26c811f0b6206c49ae8f9880af13dc72f403b80263edc01d805181c63efa01dc0051f7a023c0e382e100723c5c22580031ece159c0219159106601cc233403980b6036c86e8038806713c477a401380063d9c0048fbf00263c5c01a95d480273efc0008fc1007a3d247328fc501c6004c7dd80051f7a11347e189a122aa21445e84013800239947e280051f7a14b400980cf0e8e0b341738fb31f6a2e0442a835510f63ee43468451098239d2009c00500024c0c3a39216800b015c0098f490066011c0288fc100763e640018f670012000405385012a563efc7dc856700ce16a42d785790afe1c440028f850b7a407c0d88fa280cf145c0238001014e13c40018f6701f2002442f885d10c21e943d688511c8e2d2429b81b11f0a03947d18e9d1f69015e0098f490066011c0288fc100063d9c0008fbb0af6029c27885011f7e3ee45c3958529b900ce02880331f81014603380131e92000c7b385011f72159c02184f100763e6407c800900a23eb402b8e470f5620dc7e1862f08d9015e0018f6703623e8c7d68fb90ace54ac0008fc30c7a3bb431780171b1d014603380131e9201440018f670a0600ec7cc80011d2e3a6415f82c100ae06c47d182090c0e362c7ed405780263d2403380510a023ee400080571f461f8c6c58fdb041101460018f6700263d2403385011f723efca9584f100763e6407c8001014a000c7b385670086002402380511e2e3eb4a5b878510621e9423681210432271413e8b2880cf019c01093b880cf004c7a48001014d015e0018f6700763e6407c81c3094a3efa01dc0810076004c7a4803300063d9c0048ef50a023ee4a958567154602144d7403b80263d247df8033008e145c0018f670012000477a84f10a023ee40218567007614dc4289155226e20cc4308b431692119c2d78fbb1f0a111c0ab85271de6019c7f78b4480773efc0098f49099e00cc77a85011f72000c7b3804309e2456c28b8191001202c405780e301ca3e8c7da8069056e0afc7c28fb31f5a15fc0fe828f0a9606f2009c0031ece004c01d8fa28027000c7b380571f3206d4009405780d600cc7e08f1700ae3eec0698fbf29be01d202bc06b00663f0478b805729a63e6202bc45900063d9c0da805680d7020c29380031ece3efc00981b51f3201a47c2806b29a63f02035c0d90a2e15fc03540839f76000c7b38fbf002603640da8f9900d201d67c2800900ea) (ReplayFast.packedGroup 6 0x346968b2f00ae005c873867b18e1015e8508f0680a34284023800d256642ec5938d2d00a20bdca5086390d961b6485d92b3008e1abc354872f28862dcc3a282390ee23da2028c05115562a445578a870de20fac00b877e80a332dc63586730de20fac1a68bb100721632023d1df1aae0c4c92b4045996a241401a8d8b021a305201cc07719dd008e0118d8b0089008e3dc8d9300462f5405980448047008c022801711262f6201ac2311795008e01c8bd9021a18fc01c804717b22f9c4558ff3116622145ed8b8f008a1ee4342864b12de19e40118ff504862eb402183e7002600d4386844080732e7c94880390282226462b4039971e00e46b481f3001204d411f8f62808f147c022cd9d15e1010e05d8c6b008e32740218044808f31ac02880a90462011a028cc6b062200748ef84eb041a053417240498dd6129a023cb0d0cf6326a00dc5df0035011694889fe808705049b180090b46321a01ec5d515c100ee0098e7a807300344eb402787fe055a006c0270baa00348674033a8ea18e2013c0270ed21abc01985f718b100ce3b480330ed21abc2f98c58806b0cc41684033a8123e42016c7a1004f1da415986a4801b003c3b4800d0d4900563788bb0801b00343b487a0802700540168731001e00cc01a801f06622eac00985c9004d004e2ec80130a0d00d601680150e6200ec22b87630ed60272019c00f002600b401a80b48027005401687310bb21da43ae801308ea00ec2448fb10e46003c6168035006631a4641403380261544244800f006a00e2009c5d90066004c029850a802700f42ec802d0e6200cc00780150ed200ec3ae84570ed61d8c39692d716e603ac06286a92886004c02183371efa38f41cd81fa80870054019802d0bb22dcc96b80eb0eba1cc401d84570d52510c83480c70ec61dac3968eeb086a027201ec02d0e6200cc00a803b08ae419c01e854d0bb24b5c5b9915b01d609ea01ed067003e0164026926304f500ce0078015005a1cc401d84570ec61dac2728035004e007c4858033175500e600a802d0bb21d745b985cd288600e201dc0291a1100d601687690eba1dac398872d002a009c27180350c0100e69b482ae806b155c272890b1f62478c386916c80670cc404e402d808600b401a80150e46176401d803d0016242c271803300720b2439c4033840600ca021c0150e46176401d80271c1100f601a8225046e3bac2ec872312c6115c0d2803d200d00d601685d9006a1c8c01d80270b9200e439c803d89c60b2201cc7350d8e411201ac5d9005a00e401a403b8dca4a0201cc723078a172439c86e5004d00d600a802d0066084410784e509c6176401a95f50076204401c403b8e461a943a7874907a21cd436e4039802a00b42ec84e5006a57d4019821120ce138c35791c500724eac25440398422083c00f85d90e46384c30080eb179e3c9428740358e46087401386c5250100ce2aa829a805b4b5c00a85d9243a2dca00ac3dd002a00cc189802d05960b0c050906b0d5500b601685d907ba1c8c0198739002a00d415d92d6806b0c4c36383dd058e3c7c0508e650d4d00ce1ee802d25ae028c01981a5006a00e44cd82c3007620a40b0403b87ba00d401685d925ae00e44cd82c3014600cc0d2872322ce2f0450183dd0ed602843b480cf131a0c9a01cc3130802005201ac02d25ae005405082b709a100ce1ee90070db61fec775402d802a0f742ec87230b92138c019802d006a1ce2016c3dd0d8e0c4c93790450e8e02840164035862600cc2728bc107ba0b2c67880a3052a00ba019c0152bea139427185c90e4617641ee8029003a0ce482490450e8e266c05082cb0a1e1abc396876b0eba1da475380330c02402c386815101e618d4116827304ce4dea019c75d003a00a4824876b1d4e1da40f98e510672007401490490e461cb43b5875d1d4e07cc3008cdb20161c340c08635045a09742df4015802a176471885cd0aba4b5c0518410805b0f7416382cb0a1e0a5482a4015801e009a009d15b04fe094c140400b805a008412040098016004c019801500160ebc9df8b4d00121c6a00acabb083a00540078bbb146207cc09a81171e4100ce3b1800a802b00cc00a8cc7001600d48508c26806b00d40078bbb00160c0410a862d1796360201ac00b277e356c5a6400b9b0e055c019800b18fa4efc5a68d851b0e01dc3748cef116622ac7138679110a3fcc6a280351b061864342896f08d219242f083e7093649c401c914908ad00e69df8b4d286e06944f08d06806b1b8403b8cef06624efc5a683dd0e4a1c2c959922d0c36268c1149059087a157c6b9813d1af5002e0058015198e36146c38077006a36245f0866f004500d601a8015198e361c03b93e10eba49646c183e70dd6299c3bf4035802a331c6c38683004600ce6c48d851c4e19e46a281231a0d008e1f58468802b1dac9df88e51699004e4848cc68017003c5dd40098d96425471340058bba07b2001c02913b900060028fbd00163e8c0008fb91f7e00e400480131e2e000c7b380351f7e037c037878d10ae0014082400180063d9c0098f17006a002412580031ece159c00480131e2e00147de844b006a3f0c2358fad000220c423384f109ee437c7a440138026002c7d180051f7a000c0008fbf002a013422884c1010e05e47c280ef0126008c27a80490a42)))) (q (q (ReplayFast.packedGroup 6 0x26e04d8021010e39dc052862313e1029e0a98624814b0084043809b0e1a1b8c02b40878136569c043806d0a9e1ca42b7406dab4e00a4010870d0a9e166c91784510bc214b4a30849300de1c9c3908723076e51a403682c305da08d42ff406f8a9e1b8c0378192813b1c94053409b8052007402880a50bbe1f82028c151000d00a602882310052054412d863c805300840288e770cb20de200ec0210e1a153c371801d0052053c373839f070e1c9c1058e3280530074894854f0c1a00a404cc00f010701bc098401f8c4a08b400f841280431b6404c92cb0042026401440218132008419983312b4e027404d814f07320e6c576808305d6024c13882f0814f0c4c0438d2281370274194833506660cc40988c1d013602960f68f3e813b450404cc33501320ccc80783310db21c3433580a501320ccc19a809d005e11c422884750daa096c2a780a70e1a16540dd8c30814b02641998335005e11c4228954b08ea1b5412d83291b65027619983312b4e0c1c1898a1f058d026619983312b4e02b2010c33106660264010809bab4e153c05182f300aa0c1a010c0212b4e02b41559141183a0baa04cc6d52b4e1b8c04c88e901361b54ad3809918720cc47ed82df18823e5c15c409b8daa569c04c8c3906620e5418294c5065e0f0c62083e12061026619a8329013244b43039545026102663b5872f066638cc0f9409384e60942027c04f2b4e0d82043d2670dee021a039c471228101ae0a883350a9e1c34a7a856f0e5239dc03583bf0c9e0d92035c54f0ade1ca40a886e30d0e208a014cebd003b1cbc6cd40118e1a0544008855b0b3201bc089802b003a1b8c399879d1216142c014956516e500a6189929e803b05442ad8687002201bc08990e3104500460a8801d00521b8400884c11e390046037806b296a054423e81ed0022428400681f302c61b4a035c06f0056007401486e101250046039806f0022044c386855b02a21664871801d005253d403584c106b206ac2e4809b080a033c04c809d0c6a1b84a1e409d80521e7457e80a125ad026e0a88335072a4512049c635086101ce03781130ab605448718335228639dc343906c80df024c039806f001e04d423d95c1257600a46be8afd08fd024e049807300de003c09a848100522bf46c5806f0e1a0cd40a8855b00e61a1c049800f026a1b8c00e802900d600ac50b822c8127003c049807302a21c34a7a84c1003a00a4035806f026a11ec0f6809b214201ea04dc39502a20cd48a28099861a33ea049c07302a21c34a7a84c100de003c09a848101260e54ae440938dc607cc423870d02a2156c34384c680f70aa4528407380f6054400e870d29ea0efcaba809304e209bc0394093877e024c1ca840e81271c34015801d0052027c0a894f50a5a0efc19a801d2aea156c0158a17090901ee037855b02a20cd4015801d00521c3400781350dc615b4a7a809f062e14b42078395142e3b6499a800f026a0c5c0a8870d29ea00ac00e8029013e14b412c8caa80e7156c19a842f0f3649ca037c02900562fac039905f099201bc95983be80df0cd400e802900de0e6c9d882670f3501ce19a93b10ab605443869595066a01cc9d78405085501ce03d81510e1a53d426080930dc218d4a1e80730f35024e0a88029003a3be403d870d29ea13042ad959504ca09543cd80cf2ad2131a03dc39b02a210bc015801d1bd600a438694f5013e14b41368533019e03c4140406f8dc2049c31a820080d712aca7a83fd0b3501260068049025a01ac64c8711273619e4204847d26be233c261861d025e3804964406b809219dc0964049801e01ac00b807b022a012404c87b901361bb404990ad042a0c9403781ed008637341dc916f0aca45fa04dc06b024a026c1888daa813701ac33e8c951aa5026633b8099009201ec08a800f002e19e404d86ed00463d7485683b922460c9401d8042813705f46a84099809227f403540938dda129c011404980f6045400780171a522e7c33b8cb500de08541a18807116a33bc69681bb00de4f8410a80491a4d01ee03d8f5d029238aa03dc06f00f608c435e407b82923c8c715406b80f601ac049800d280e4b1c24087110cf647f4094407b801a01ea035c0930cee01ec03580990136169433e823b1aa5026e33e823b1451026633b806b00f6024c1d880990b4a37d204cc67700d601ec04983b11ba5024e388800d03f501ae03585a50125025e3608042812b003c0114091a36e010a041cb151de902063f193230e3e4ae413a82e3056501d603b871480e71c8c88f94bc80e319dc65a406f9cae0d22035c00d143100ee01d8cbe8007007400140698c4622f2033d2b30151016e1cd84068097012c14640578ab217b2028c72711c901160228cb500a2428402b805b00bb0034695405b936e016c059823107ba0af423b8077047a22ac7f9800d212a004c6ab83131a5a1b5ca2b86a90d0641ac95392290745016e23189b7090e122c23b81ad06621c94370800d0026115c696805d00b6059c221405b80b6052ca7d405d807222b442c87ff022a15a4683405b8dc201dc11e88ab1fe619cc00686eb1a5a02f4014873f0bc20e8c811843080af32d44db8cb5008a0144198833d00ae1874009863d007647f402d826f04c60afca63850d26ba1cdc45b405b816a1aba02bd063196901460288215008e) (q (ReplayFast.packedGroup 6 0x16439283310066109c7e68f55057640d202cc01b002e008420e808f011a443c7e68417015500ce391861b006648b495986e10036008420e810d0e16005c047808d0662268c6fe8efb06fe32fc1018fcc80ab006c010841d021a00f402888c70116023c04680550c2a1ac435b86b900ea22b43ff881310d201ac37092b300b2085401988290b7230141de833f00da004c1bf88fc80db003c481406b8042022c047808d133a50e44938013130240bc2dd896b272225e202ac01b00421074086803d00a2231c047808d0cea19ec3418055133a23dc03588ad007101ae02c80210116023c046881310d2453c49383dd00262604817896b06de263a02ac01b004210741414051811e02349a4800d1331013e21f8048807b006c010841d021a2ccc02440058036008420e810d00ea1bac4638049128e3ab491d840d1dfa191c0d58005222201b2010d0bb004100ee33c8960806321ac01d402d8f724cbc4974021801a24e200dc01b009e00f446b800f11fe008403d802d0f8e41bc90490a1122500b600d804f007a235c00788ff0112008408b808b037d006e00d8031005a003c477402d8062006c47a8031003601ec01687e911a500f6948807a806301ec94880310cf6237a018c00d001e008c016c02103b6003403d808b0112045c0dc87c720de482485089168043006c02888e2803701bc016807b009e022c04780890036262c476893d133200844b9902f0a8a21c40de87cd03b643540df88e1121e04541f183a900622542010c07b003626643b288ed005a262c02c808b011e02242ed802112fa151c0de81d71251006e016807b009e022c047803d001a24e44bf80550012006c3e387c3101a41fc2dd85b70b724c9c4bb85e10d661aec37f80070b32245c09d912e8037003401e808b011200b40df811500aa002400d898f0cee265200dc01b12be19e44ca405592fe013c49c807b0116023c0448563205e15140358871037a1f340ed90d5037e236c18f8022807b0034473402d805a01bc4cc8055005a24c41ee807b00b200f2037d28b00f50156016805511da251c4734055805a0ecc03d805900de01f44cc9153022a015448784d7067501f600789470046441c02a406f81160224037800f128e008c466800880df00b4045808912e601f440c87cb21aa01ba03ec02d265e01be007890e805b01ec03789950baa00b2037c07d00f6013c045808d0106021c3b18097123e23fc1dd953f072601ba04bc08b011a453c47e867902f62482043c07d01064cbc0068042810701ec047808d102e223c9a48bef118d01f603e83dd00f6016404191670baa2652041c07b0cf219dc01a896080fb0f7403d80590bb2459a03dc00d132d01ce08d800880df244c1f5891080db033c1ab808b011a2d047ce8f9501ce03ac1b48367115101ae045808f011a24e44bf804300122f348a7402d8eca00b48674059a1c61b22027c00d009d015688b932e80a319ec475404f9212265a025c405019d00a604b80228043569c61c801d12c605da00ecd8b26c6001c01084811cfe0072010ca931d79007e003801d821a3cfa008c02f1f620f52003c54f0e1a0084014801f0022001c00e805900961b4404c8c168097007c371802100520044003801d0e1a153c10382870d0e054482c401d9d7a450439480551cee01cc2a780510d0d001e0038011003e00a400e80210e1a153c37190bb009639dc143800f0ce22a4c2ba404b8e1a003c13481f3009609cc423804d00ee01ea025c7210e4a012c3cd404d9da609cc4104007803e08bc010804d000e013c0378398809f00840268e770dc61c342a780072b4e013c12c81510716177c21783630aea04e403581a511022aa2035c1510e1a093c0d5850b014232b4205404f809a008463440078a9e0084371804d183600a42498011003e013c003840f04de01aa027c54f00421b8c0268c1b0052124c8a0404d803e00442a7872905160134027802b00da1e6c132801f002201345af804e80db099c814404f8a9e1b44386804f00da51a4912928c80db1c8c368870d018e46fc3cd866306ce0db470a404f8e521b44386854f14ea15d402780c7189e1e6c1328662809f1c8c36887210e1a51a42ff922518c90136394854f096a12dc2b7800f0e461c8402685ff0a9e007c394828b0da200843868c170442027a026c54f003e1ca41458011010644b2008c0290042552caa2852d0022013425a804f0e4e1c8439185ff1dce1c4c11a8e0713bd013eaa5854f0dc649cc9d8404daa8a552c29686e31c6a12ec3949278803f007c027804d0023004402d8460809f013c00f814f00421c34ad3854f0dc645042b7812b0e52065402b91e517d50136027801f2a8a552c296814f00520084ad3854f1c9e54642288beb005e51841bd8053009a4b4c1658e6d030d013e00f954b029e0084386854f1cfe0e6472983fb091201b40c18653070d007e02780110a9e007c2b7860d0131007e027801100520084394856d1cee007c039c00f0ce1007e2a78687095e01f45b284c4802339fc01480210e1a569c2a786e3225201cc8a08b4f0e52120c0088c69003d013e02795a702a5013e04395a70a9e1b8c386809b009e2ce401480211cee18948f2909a8137013c2a7808705e6569c04e4087805200740548cb4809f013c0528021010e39dcad380290136029a054c1ed1b85) (ReplayFast.packedGroup 6 0xd0a000c00100ce0012000d243004e0014007800103da1a248754001800a009c00387110056009400083d3006e310a015cc0d004e00040244027800e003c09a88670b4e315401385dd0fc642ec1444027800e07b49a0845c803f003c00bc00d0045004e08e802880230f7400b80051eba0cc467788b3110a1ba4003801302fa006c00493f70b4e17847058a4b029e167424d84af1b961a1402840078cfa00440038677198a009c00f801119b9007e16e801102ae07b444a8002800f004401586270e22001c20e801f009100ae0ab800f0022000c456802b0cfa19dc42c87ff07f21ee2015c67720960046002802b02ae001c00882150626343a008c007005e028c015817d009e0b7419e8157000622b43ff8677236e1994546872507ba0cc4009806900921c340a78057068a06a4008402f805e2a4c003402f800e569c0ab8077000622b416e850f08c618cc10a8a8b000d00ae0038d7d217605f416e833d026a055c03b81f30cee26e42cb8f628043173400d400ba5f6006a003c627246601d495b8157000622b442c87ff000e0fcc9b64007801e189c57a400182ae00041cd804f000e0cc488583e7001601dc7fa86832645002e0ab839b009e0004003833122160f9c00781eb000622d441581d708462e54002804f000207ac0ab839b000e0cc488583e7000622b43ff807703ae52d408a834106861ad410a90d703da33ac54f817d01720062003c1eb073607a40a7870d03f2166c917852d000e50ec12a821e800f053c1cd81eb03f248bc3028607001e0c5449580328003055c0a780011ff21a1c002400182ae001c00582df005600043928331004203a4076806b2b4e0a8c386807702ba0e6c0178bc1007201b47a683e8805f0af40f6400180163f6c017804f082e001cad38157001e000402581ed057a07d2025c9e90e1a053c1cd83852616024c03f402f809e002c7ed8417053e055a015c05b02ad002e0ab805b000e002c117830f03da028cad2400b83ce055c1cb814f0e1a002c015855b14ca012caca83be8017055c003802f0ab2079c20180cf096245340318a96800f003c00384f103ae055c0028003115a1ffc3e2815d073652d40428115234a002c5b3802315a20d0c15881c0801701dc33f83e8800f00040ab814f0e1a07b41cd847300164c2c15a8079031500060278157029e1c34003854f278e236400088a107f607b203dd4b50009000639185d7000101d60be800480e300346e7406f801a3342000c001086d015e000805680db0004928406b8002208a034c00106e100e600090588067000439c4031abb6010a010c40b06a5006e006800f0046006c850801b00662b2c61d8069217600e4010803100362004a949363286901a6948801a806342ec66b401ba176335c85d800f00462b2c6db810d1b6a005c00186791aaa013c010834d008600c40048677003600146d882150c2100c66da800f0cf235545f8803120c90176308935f08fa20a406585088077072401d4001a53e0004002403786ae055a012cc991b9d0006000806900ba1ccc39686df0dc637ea000c6c30d7e01ac62c80010c7e12b47618663191e098c135852b1d0e37e476580371d8d000603586df1da2005c62c851104c201b4000826304d63a1c6fc8ecb004a582a036c6450c863b0c2978ed480d73894034c31b00d2043400b957a80d31b7c370831316f1017618e9566800b00145f7805c800b01ac65a80050cee34da002ca7b1b1601740238cb505ba01b40348a7b00ba011c32a8cb50d0619dc6098953000a32ea034c0691a7e01ac038406da1420172002c3ef06461bc430b91c70602230446188c90436085c31687ff11462034441882b0c92422407d945f0846113c0af8583038a0012035c04700b901a6945805d80d60116034805d06ae003c690806d0cf60114575406d808a1ee202ec15700b901ae0348035196901a602e8157001e000c45687550cee1ee455680b91a160156003804880a7013c9458d8e808f4c543b1915d04de404a01ac04700a6147c01a80b3062610041ee82ee80a71b6484a403580aa00d4370905306621c9421e861d0dae0f748fe831304620b2c029841102a248ba01ac0550a3e414c6c580b3006a47f46ab8313212a08c450086d70d9618741d283dd05860b2ca2b829300a6167c20c94ee80ab3794829800d006a26a4a50805480b30244011405587824e6a028c6190c9100b60068da080334e0c00c8ccd001a32dc0168fe680333f3c6648ccb006a4e02001c00d009210fc03a86eb00ee33bc6ea8077087e00640018199000e33bc13c8d0280070064003807700ea1bac677805100061f6a028c1dd1969000e37184af00d2000c2a78b9d14664faa00cc07700ea1bac6778d2d07b637540a784af0d0e4d5c2ab91990f7d00160028018807b001407f403b800a44fa01cca4703b6335a019c73b25160082016c23100cd00860068db8803704741a1824922ed00160198005003619f44b2401b8cee00ca002c0330cee265400d8021083a043401688ad007200144d3402d801e21a440985dd0066022c047802d0cfe004c47d89870cce40bc3718970806700cc0068994806700f400d8021083a043401d888d115e00e403a899d0dd6231c019935f12b500ee01e8051118e015401d80338036008420e810d0e16005c0478089011a1b8430d92b304be))) (q (ReplayFast.packedGroup 5 0x41dc624400380223cac025819100060454038857080173cac005802b03220454001402f803a0c642f0833d006e1bcc3a188c10ffe00bc01440458d0601b2000c001002215c401fc6cd00d10006238801d009a011400084bf1d624e3c8204001808a0004076803e809309d4024404583020122000c00502fa11c40009246804f012402280270c4e24d201ec24505aa032201dc6170106085c10d80e1007a086419186f50076017c030835f101e2214316864c8077038401d8082807b072419186f50a4a21bc46088c30ffe228c406908928be057c01e87d30d39020e30b83ef06461bd49e8887503fe47dc8f59529042e086410d88c1048a071407087ff21121e0401e953c8103012c47289c680ff004400e881e80fb14b403dc011003a12fc72085530add01e685d829080ef42ec0a24075a1760b7a000c141000101ce38b800080e34c84000406fa17645b2036d2f3000101ae642800080d342740004067a0f20002031c76500010176380800080b742ec6704057a17601ba00cd0bb0031015685d841480a742ec5054051a1762822027d0bb137d01365f78000801300244d7404b8ec60002024c7dd0001011e9488000806f00040238dd10cfe224c5b74009801200dc2bc8005007302040004037801e000400492bb21760004004928b00322ee46bc8039006e01161ce80008073000400482852176000400c928b1af22ee401bcc2510021fa45164035a1420002019c073004500c62d180088023009c2ef80110001009e44980008043011c000401b8de61d0c2f085e30015003600f801a800f150c37987788003000400680068003000401a802700890076002936302fa0074003401b80360082017c1150057007c2b8801b8bae006a013cced00b900960298d908027130c0024011808e48ca001c031004500060008002801b000c01a80018cee0004038400780023292001c001001a375a000c001004e07b2000c0030cd20002001c003002600040be8003000e32d2001c0010056051c0ab8003115a1ffc03b821500021c44240863500220cfc1908025009a39dc73e40258002055c31a8215000622b43ff8011067e0c8403b839b1da639dc0244011804a0042015c02502ae000c45687ff042a04541a1801180220bea013c075000100964968000803f154400d4013a46600460ab80550003000401a8027004a000400380111afa3732008c0110002013c0038d7d1ba1004608680011afa000c45687ff0002007c027800f000e2b440088012804f362c0004025800235f40044001803e055c00188ad0ffe000410a80250686045403d8048804b000c45687ff0002085400f800f129a) (q (ReplayFast.packedGroup 4 0xc2d185430032001c00d87fd00a24cf46be804e8033012c0398ced008e00e452940038002012c039801319da011c00b8003147200e40184003800200640088002803701149f6940e802b012c0398ced008e291402b80450602086404040098026012c0108035008e005c039832319da002452c805300f228fc0608a4b104a162a004c0010012004401285a31b59004e0138001006a0084614804713da012c03985a3186900460228064801b018c0398038801742243fe8ff3008a21ba004c0010032168c02b400380120006025806b00060014005803f0002012c00e801100ce33b42b7857100ba1b3c23884cb1c02043c87d806e80170074005800d2266132c002400b800a007417140038096000a000cced006a0002001c0490d5d000600180771e56000c000807680070074001800b009a00b40008021001e015c0218c331b4e008c5be8d9f0df2011400a91c7281a3d6401e88c904ae00ea005c01d00063cac0108da88007000c0058001809a176c025860900fa0004009400b8006015403f800b00030004002400b8022013400e856f003e01d418c807b09c1000e79580951e56010c02a8563067a481c017800b000600ac0cb819b033a00dc2f1801b1f523f9446087ff00b200a4020816d29021a3a015cfa1299e178c2be857f102a) (ReplayFast.packedGroup 2 0x9a000c0078005001a33b400380010011001e0108d308003008402d8dcb002e00040034009808e2932003c00b004d000e0078002800300040194003800a00240098ced0096005c039800300ae00540088da71afa0eb2001c0090c2e005c0098323008e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39982 : (runProg 6 (evenMask 217) (s39982,get4 s39982 0) p39982).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1.H1 := by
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
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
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
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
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
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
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
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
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
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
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
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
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
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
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
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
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
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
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
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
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
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3951 := (m.poolC true [49] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3959 := (m.poolC true [52] [2, 4] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4093 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4497 := (m.poolC true [35, 52] [2] 0 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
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
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  intro h28 h30 h36 h44 h46 h48 h54 h64 h69 h78 h79 h84 h104 h108 h116 h117 h120
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u118 := (R u54 Z2772 54)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have good : Claims4 f s39982 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3566,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u65 Z840 65),(R Z4822 u117 117),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1581,Z5437,Z1581,Z1581⟩,⟨(R Z2452 u79 79),Z6008,(R Z2452 u79 79),(R Z2452 u79 79)⟩⟩,⟨⟨Z185,Z3776,Z185,Z185⟩,⟨(R (R u84 Z1022 84) u116 116),(R (R Z4962 u78 78) u117 117),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨Z1752,(R Z5547 u117 117),Z1752,Z1752⟩,⟨(R u62 (R u54 Z2792 54) 62),(R Z6332 u104 104),(R u62 (R u54 Z2792 54) 62),(R u62 (R u54 Z2792 54) 62)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4266 u36 36),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1207 u20 20) u56 56),Z5213,(R (R Z1207 u20 20) u56 56),(R (R Z1207 u20 20) u56 56)⟩,⟨Z1957,(R Z5661 u36 36),Z1957,Z1957⟩,⟨(R u121 Z3048 121),(R Z6704 u116 116),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z584,Z4627,Z584,Z584⟩,⟨Z1388,(R Z5323 u117 117),Z1388,Z1388⟩,⟨(R u44 Z2198 44),(R Z5768 u48 48),(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨Z3341,(R Z7178 u28 28),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3611,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z891 84),Z4849,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5458,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2547 121),Z6108,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨Z289,Z3833,Z289,Z289⟩,⟨(R (R Z1075 u69 69) u117 117),(R (R Z4991 u36 36) u78 78),(R (R Z1075 u69 69) u117 117),(R (R Z1075 u69 69) u117 117)⟩,⟨(R Z1789 u36 36),(R Z5573 u117 117),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R Z2877 u117 117),(R Z6432 u104 104),(R Z2877 u117 117),(R Z2877 u117 117)⟩⟩,⟨⟨Z464,Z4379,Z464,Z464⟩,⟨Z1235,Z5242,Z1235,Z1235⟩,⟨(R u7 Z1995 7),(R Z5681 u36 36),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 (R u121 Z3151 121) 126),Z6886,(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨Z621,Z4703,Z621,Z621⟩,⟨(R u84 Z1431 84),(R Z5357 u36 36),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R u44 Z2245 44),(R Z5797 u48 48),(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨Z3388,Z7367,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3649,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z915,(R Z4872 u117 117),Z915,Z915⟩,⟨Z1656,Z5487,Z1656,Z1656⟩,⟨Z2619,Z6172,Z2619,Z2619⟩⟩,⟨⟨(R u7 Z317 7),Z3882,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1119,(R Z5019 u78 78),Z1119,Z1119⟩,⟨Z1848,(R Z5601 u48 48),Z1848,Z1848⟩,⟨(R u121 Z2950 121),(R Z6536 u28 28),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨Z514,(R Z4470 u36 36),Z514,Z514⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z5262,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2083,(R Z5707 u36 36),Z2083,Z2083⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z6927 u104 104),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z4772 u36 36),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1475,Z5380,Z1475,Z1475⟩,⟨Z2326,Z5827,Z2326,Z2326⟩,⟨Z3447,(R Z7594 u28 28),Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3727,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z969,(R Z4924 u78 78),Z969,Z969⟩,⟨(R u65 Z1704 65),Z5519,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2662 u116 116),Z6244,(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨(R u7 Z342 7),Z4047,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u7 Z1149 7),(R Z5046 u78 78),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z1898,(R Z5633 u48 48),Z1898,Z1898⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6596 u116 116),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z548,Z4531,Z548,Z548⟩,⟨Z1368,Z5287,Z1368,Z1368⟩,⟨Z2131,(R (R Z5734 u48 48) u117 117),Z2131,Z2131⟩,⟨(R u126 Z3294 126),(R Z7072 u28 28),(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨(R Z780 u48 48),Z4800,(R Z780 u48 48),(R Z780 u48 48)⟩,⟨(R u126 Z1541 126),Z5406,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2401,(R Z5859 u117 117),Z2401,Z2401⟩,⟨Z3500,Z7776,Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3572,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u65 Z849 65),(R Z4831 u48 48),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1588,(R Z5444 u36 36),Z1588,Z1588⟩,⟨(R (R Z2501 u104 104) u108 108),Z6030,(R (R Z2501 u104 104) u108 108),(R (R Z2501 u104 104) u108 108)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3795,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1038,(R (R Z4972 u48 48) u78 78),Z1038,Z1038⟩,⟨Z1756,Z5553,Z1756,Z1756⟩,⟨Z2842,Z6368,Z2842,Z2842⟩⟩,⟨⟨(R u65 Z424 65),Z4295,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u84 Z1213 84),Z5221,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R (R Z1973 u104 104) u118 118),(R Z5666 u36 36),(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩,⟨(R u121 Z3058 121),Z6733,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R Z595 u108 108),Z4646,(R Z595 u108 108),(R Z595 u108 108)⟩,⟨Z1392,(R Z5340 u36 36),Z1392,Z1392⟩,⟨Z2228,(R Z5773 u48 48),Z2228,Z2228⟩,⟨Z3355,(R Z7248 u28 28),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3616,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z897,(R Z4855 u117 117),Z897,Z897⟩,⟨Z1635,Z5467,Z1635,Z1635⟩,⟨(R u54 Z2561 54),Z6120,(R u54 Z2561 54),(R u54 Z2561 54)⟩⟩,⟨⟨(R Z296 u69 69),Z3854,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u54 Z1080 54),(R (R Z4996 u36 36) u78 78),(R u54 Z1080 54),(R u54 Z1080 54)⟩,⟨Z1794,(R Z5582 u117 117),Z1794,Z1794⟩,⟨(R u120 (R (R (R Z2927 u104 104) u116 116) u118 118) 120),(R Z6456 u28 28),(R u120 (R (R (R Z2927 u104 104) u116 116) u118 118) 120),(R u120 (R (R (R Z2927 u104 104) u116 116) u118 118) 120)⟩⟩,⟨⟨Z480,Z4403,Z480,Z480⟩,⟨(R u121 Z1265 121),(R Z5248 u36 36),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u71 Z2018 71),(R (R (R Z5689 u36 36) u48 48) u117 117),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 Z3198 126),Z6890,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R (R (R Z647 u69 69) u78 78) u79 79),(R Z4734 u78 78),(R (R (R Z647 u69 69) u78 78) u79 79),(R (R (R Z647 u69 69) u78 78) u79 79)⟩,⟨Z1436,Z5364,Z1436,Z1436⟩,⟨(R (R u44 (R Z2264 u36 36) 44) u48 48),Z5802,(R (R u44 (R Z2264 u36 36) 44) u48 48),(R (R u44 (R Z2264 u36 36) 44) u48 48)⟩,⟨Z3417,Z7458,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3665,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z940 u20 20),(R Z4879 u117 117),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u1 Z1663 1),(R Z5493 u48 48),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2634,Z6188,Z2634,Z2634⟩⟩,⟨⟨(R u71 Z328 71),Z3886,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R Z1127 u118 118),(R (R Z5025 u78 78) u117 117),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R (R Z1868 u108 108) u116 116),Z5611,(R (R Z1868 u108 108) u116 116),(R (R Z1868 u108 108) u116 116)⟩,⟨(R u121 Z2954 121),(R Z6548 u28 28),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z519,(R (R Z4485 u36 36) u48 48),Z519,Z519⟩,⟨Z1328,Z5267,Z1328,Z1328⟩,⟨(R u57 Z2097 57),(R Z5713 u117 117),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3254,(R Z6961 u28 28),Z3254,Z3254⟩⟩,⟨⟨(R u7 Z714 7),(R Z4777 u48 48),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1485,(R Z5386 u117 117),Z1485,Z1485⟩,⟨Z2336,(R Z5834 u117 117),Z2336,Z2336⟩,⟨Z3455,(R (R Z7650 u28 28) u116 116),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3735,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z1001 84),(R Z4931 u78 78),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R Z1735 u36 36),(R Z5524 u36 36),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2668,Z6260,Z2668,Z2668⟩⟩,⟨⟨(R u71 Z362 71),(R Z4103 u78 78),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u71 Z1165 71),Z5195,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R Z1920 u69 69) u117 117),(R Z5639 u117 117),(R (R Z1920 u69 69) u117 117),(R (R Z1920 u69 69) u117 117)⟩,⟨(R u57 Z3019 57),Z6620,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u44 Z555 44),(R Z4563 u48 48),(R u44 Z555 44),(R u44 Z555 44)⟩,⟨Z1373,(R Z5293 u48 48),Z1373,Z1373⟩,⟨(R (R Z2161 u46 46) u58 58),Z5741,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u126 (R u120 Z3304 120) 126),(R Z7128 u28 28),(R u126 (R u120 Z3304 120) 126),(R u126 (R u120 Z3304 120) 126)⟩⟩,⟨⟨Z802,Z4804,Z802,Z802⟩,⟨Z1554,(R Z5413 u117 117),Z1554,Z1554⟩,⟨(R Z2425 u48 48),Z5956,(R Z2425 u48 48),(R Z2425 u48 48)⟩,⟨Z3506,Z7795,Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3589,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u65 Z856 65),(R Z4838 u36 36),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1597,(R Z5448 u36 36),Z1597,Z1597⟩,⟨(R (R Z2505 u104 104) u108 108),Z6048,(R (R Z2505 u104 104) u108 108),(R (R Z2505 u104 104) u108 108)⟩⟩,⟨⟨Z247,Z3808,Z247,Z247⟩,⟨Z1049,(R (R Z4979 u36 36) u78 78),Z1049,Z1049⟩,⟨Z1760,Z5561,Z1760,Z1760⟩,⟨(R Z2850 u56 56),Z6392,(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨(R u65 Z431 65),Z4315,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u84 Z1220 84),Z5234,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z1977,(R Z5672 u36 36),Z1977,Z1977⟩,⟨Z3071,(R Z6754 u28 28),Z3071,Z3071⟩⟩,⟨⟨Z599,(R Z4655 u48 48),Z599,Z599⟩,⟨Z1423,Z5346,Z1423,Z1423⟩,⟨Z2234,Z5778,Z2234,Z2234⟩,⟨Z3373,(R Z7263 u116 116),Z3373,Z3373⟩⟩⟩,⟨⟨⟨Z35,Z3633,Z35,Z35⟩,⟨(R u84 Z903 84),(R Z4861 u48 48),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1640,Z5473,Z1640,Z1640⟩,⟨(R u54 Z2579 54),Z6134,(R u54 Z2579 54),(R u54 Z2579 54)⟩⟩,⟨⟨(R u7 Z303 7),Z3861,(R u7 Z303 7),(R u7 Z303 7)⟩,⟨(R u54 Z1095 54),(R Z5002 u78 78),(R u54 Z1095 54),(R u54 Z1095 54)⟩,⟨Z1802,(R Z5588 u36 36),Z1802,Z1802⟩,⟨(R u57 Z2939 57),(R Z6476 u104 104),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R Z487 u78 78),Z4419,(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R u121 Z1274 121),(R Z5252 u36 36),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u71 Z2023 71),(R (R Z5694 u36 36) u117 117),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u126 Z3203 126),Z6894,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z653,(R Z4742 u78 78),Z653,Z653⟩,⟨Z1443,Z5368,Z1443,Z1443⟩,⟨Z2295,(R Z5817 u48 48),Z2295,Z2295⟩,⟨Z3425,(R (R Z7529 u28 28) u116 116),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3691,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z945 84),(R Z4887 u48 48),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u65 Z1689 65),(R Z5504 u117 117),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2652,Z6208,Z2652,Z2652⟩⟩,⟨⟨Z334,(R Z3959 u117 117),Z334,Z334⟩,⟨(R u7 Z1135 7),(R (R Z5036 u48 48) u78 78),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1876,(R Z5618 u48 48),Z1876,Z1876⟩,⟨(R u121 Z2958 121),(R (R Z6562 u28 28) u116 116),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z535,(R Z4495 u36 36),Z535,Z535⟩,⟨Z1338,Z5272,Z1338,Z1338⟩,⟨(R u121 Z2115 121),Z5719,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3258,(R (R Z6996 u28 28) u104 104),Z3258,Z3258⟩⟩,⟨⟨(R u7 Z722 7),(R Z4787 u36 36),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1496,Z5396,Z1496,Z1496⟩,⟨Z2346,(R Z5842 u48 48),Z2346,Z2346⟩,⟨Z3470,(R Z7734 u28 28),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z3741,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨(R u84 Z1008 84),(R Z4946 u78 78),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1740,(R (R Z5528 u36 36) u117 117),Z1740,Z1740⟩,⟨(R u54 Z2729 54),(R Z6276 u104 104),(R u54 Z2729 54),(R u54 Z2729 54)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4206 u36 36),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u71 Z1172 71),(R Z5201 u48 48),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z1924,Z5652,Z1924,Z1924⟩,⟨(R u57 Z3029 57),Z6644,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u44 Z564 44),(R Z4575 u117 117),(R u44 Z564 44),(R u44 Z564 44)⟩,⟨Z1377,(R Z5299 u117 117),Z1377,Z1377⟩,⟨(R Z2185 u108 108),Z5753,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3318,(R Z7150 u116 116),Z3318,Z3318⟩⟩,⟨⟨(R (R Z806 u78 78) u79 79),Z4811,(R (R Z806 u78 78) u79 79),(R (R Z806 u78 78) u79 79)⟩,⟨Z1562,Z5423,Z1562,Z1562⟩,⟨Z2430,Z5976,Z2430,Z2430⟩,Z3524⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3595,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z882,(R (R Z4842 u36 36) u48 48),Z882,Z882⟩,⟨(R Z1604 u79 79),Z5454,(R Z1604 u79 79),(R Z1604 u79 79)⟩,⟨(R u57 Z2518 57),Z6080,(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨Z270,Z3823,Z270,Z270⟩,⟨(R Z1070 u69 69),(R Z4985 u78 78),(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨Z1764,(R Z5567 u48 48),Z1764,Z1764⟩,⟨(R u120 Z2859 120),(R Z6412 u28 28),(R u120 Z2859 120),(R u120 Z2859 120)⟩⟩,⟨⟨Z453,Z4350,Z453,Z453⟩,⟨(R u84 Z1225 84),Z5238,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u7 Z1987 7),(R (R Z5676 u36 36) u117 117),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R Z3119 u116 116),(R Z6839 u28 28),(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨Z612,(R Z4671 u48 48),Z612,Z612⟩,⟨Z1427,(R Z5353 u36 36),Z1427,Z1427⟩,⟨(R Z2238 u108 108),(R Z5789 u48 48),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3382,(R Z7322 u28 28),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3642,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z907,Z4867,Z907,Z907⟩,⟨Z1652,Z5479,Z1652,Z1652⟩,⟨(R (R Z2608 u116 116) u118 118),(R Z6152 u104 104),(R (R Z2608 u116 116) u118 118),(R (R Z2608 u116 116) u118 118)⟩⟩,⟨⟨(R u7 Z310 7),Z3868,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1107,(R Z5012 u78 78),Z1107,Z1107⟩,⟨Z1813,(R Z5592 u36 36),Z1813,Z1813⟩,⟨(R u57 Z2946 57),Z6508,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R Z492 u78 78),(R Z4443 u48 48),(R Z492 u78 78),(R Z492 u78 78)⟩,⟨(R u121 Z1280 121),(R Z5257 u36 36),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R Z2053 u36 36) u56 56),(R Z5700 u36 36),(R (R Z2053 u36 36) u56 56),(R (R Z2053 u36 36) u56 56)⟩,⟨(R u126 (R Z3210 u118 118) 126),(R Z6899 u116 116),(R u126 (R Z3210 u118 118) 126),(R u126 (R Z3210 u118 118) 126)⟩⟩,⟨⟨(R Z673 u30 30),(R (R Z4747 u78 78) u117 117),(R Z673 u30 30),(R Z673 u30 30)⟩,⟨(R (R Z1470 u30 30) u61 61),Z5373,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z5822 u48 48),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3441,(R Z7589 u28 28),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3708,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z952 84),Z4893,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u65 Z1698 65),Z5513,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2658,(R Z6228 u116 116),Z2658,Z2658⟩⟩,⟨⟨(R u7 Z338 7),(R Z4002 u36 36),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u7 Z1143 7),(R (R Z5041 u48 48) u78 78),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1893,Z5627,Z1893,Z1893⟩,⟨(R u121 Z2962 121),Z6576,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R Z544 u79 79),(R Z4510 u36 36),(R Z544 u79 79),(R Z544 u79 79)⟩,⟨Z1358,(R Z5278 u48 48),Z1358,Z1358⟩,⟨(R u121 Z2123 121),Z5730,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3263,(R Z7043 u28 28),Z3263,Z3263⟩⟩,⟨⟨Z761,Z4793,Z761,Z761⟩,⟨(R u126 Z1530 126),(R Z5401 u48 48),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u126 Z2382 126),(R Z5852 u48 48),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3488,(R Z7742 u28 28),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3754,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R (R u84 Z1018 84) u116 116),(R Z4953 u78 78),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨Z1746,(R Z5538 u117 117),Z1746,Z1746⟩,⟨(R u62 (R u54 Z2780 54) 62),Z6304,(R u62 (R u54 Z2780 54) 62),(R u62 (R u54 Z2780 54) 62)⟩⟩,⟨⟨(R u1 Z392 1),Z4235,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1184,Z5209,Z1184,Z1184⟩,⟨Z1937,(R (R Z5656 u36 36) u48 48),Z1937,Z1937⟩,⟨(R u57 Z3034 57),Z6672,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z577,Z4599,Z577,Z577⟩,⟨Z1384,(R Z5308 u117 117),Z1384,Z1384⟩,⟨Z2189,Z5760,Z2189,Z2189⟩,⟨Z3323,(R Z7161 u116 116),Z3323,Z3323⟩⟩,⟨⟨Z811,Z4816,Z811,Z811⟩,⟨Z1574,Z5429,Z1574,Z1574⟩,⟨Z2439,(R Z5990 u28 28),Z2439,Z2439⟩,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3568,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u65 Z843 65),Z4825,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1583,(R Z5439 u117 117),Z1583,Z1583⟩,⟨(R Z2453 u79 79),(R Z6012 u104 104),(R Z2453 u79 79),(R Z2453 u79 79)⟩⟩,⟨⟨(R u84 Z186 84),Z3787,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z1023,(R Z4965 u78 78),Z1023,Z1023⟩,⟨Z1753,Z5550,Z1753,Z1753⟩,⟨Z2825,Z6340,Z2825,Z2825⟩⟩,⟨⟨(R u65 Z418 65),Z4283,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1208 u20 20) u56 56),(R Z5215 u48 48),(R (R Z1208 u20 20) u56 56),(R (R Z1208 u20 20) u56 56)⟩,⟨Z1959,(R Z5662 u36 36),Z1959,Z1959⟩,⟨(R u121 Z3055 121),Z6708,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨Z586,Z4630,Z586,Z586⟩,⟨Z1389,(R Z5333 u48 48),Z1389,Z1389⟩,⟨Z2204,(R Z5769 u48 48),Z2204,Z2204⟩,⟨Z3351,(R Z7192 u28 28),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3613,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 Z892 84),Z4850,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5460 u117 117),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2548 121),Z6110,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨Z292,Z3835,Z292,Z292⟩,⟨Z1076,(R (R Z4992 u36 36) u78 78),Z1076,Z1076⟩,⟨(R Z1790 u36 36),Z5576,(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨(R u120 Z2913 120),Z6440,(R u120 Z2913 120),(R u120 Z2913 120)⟩⟩,⟨⟨Z469,Z4390,Z469,Z469⟩,⟨(R u57 Z1239 57),(R Z5243 u117 117),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u7 Z1996 7),(R Z5685 u36 36),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6887,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z625,Z4707,Z625,Z625⟩,⟨Z1432,(R (R Z5359 u36 36) u117 117),Z1432,Z1432⟩,⟨(R u44 Z2246 44),(R (R Z5798 u48 48) u117 117),(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨Z3390,(R Z7413 u28 28),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3651,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z917,Z4874,Z917,Z917⟩,⟨Z1657,(R Z5488 u48 48),Z1657,Z1657⟩,⟨Z2620,Z6176,Z2620,Z2620⟩⟩,⟨⟨(R u71 Z319 71),Z3883,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z1124 u118 118),(R Z5020 u78 78),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R (R (R Z1865 u104 104) u108 108) u116 116),Z5602,(R (R (R Z1865 u104 104) u108 108) u116 116),(R (R (R Z1865 u104 104) u108 108) u116 116)⟩,⟨(R u121 Z2951 121),(R Z6542 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z515,(R Z4471 u36 36),Z515,Z515⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z5263,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u57 Z2086 57),Z5708,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R Z3234 u61 61) u64 64),Z6929,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u7 Z707 7),Z4773,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1476,Z5381,Z1476,Z1476⟩,⟨Z2330,(R Z5828 u117 117),Z2330,Z2330⟩,⟨Z3451,(R (R Z7595 u28 28) u116 116),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3729,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z997 84),(R (R Z4925 u36 36) u78 78),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1712,(R Z5521 u36 36),Z1712,Z1712⟩,⟨(R Z2663 u116 116),Z6248,(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4055 u78 78),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u71 Z1158 71),(R (R Z5047 u78 78) u117 117),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z1899,(R (R Z5634 u48 48) u117 117),Z1899,Z1899⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6600,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u44 Z550 44),Z4535,(R u44 Z550 44),(R u44 Z550 44)⟩,⟨Z1369,(R Z5288 u117 117),Z1369,Z1369⟩,⟨Z2136,(R Z5736 u48 48),Z2136,Z2136⟩,⟨(R u126 (R u120 Z3301 120) 126),(R Z7080 u116 116),(R u126 (R u120 Z3301 120) 126),(R u126 (R u120 Z3301 120) 126)⟩⟩,⟨⟨(R Z782 u48 48),(R Z4801 u36 36),(R Z782 u48 48),(R Z782 u48 48)⟩,⟨(R u126 Z1544 126),Z5407,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2413,(R Z5864 u117 117),Z2413,Z2413⟩,⟨Z3501,Z7779,Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3574,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u65 Z851 65),Z4832,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1590,(R Z5445 u36 36),Z1590,Z1590⟩,⟨(R (R Z2502 u104 104) u108 108),Z6032,(R (R Z2502 u104 104) u108 108),(R (R Z2502 u104 104) u108 108)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3800,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1044,(R Z4973 u78 78),Z1044,Z1044⟩,⟨Z1757,(R Z5555 u117 117),Z1757,Z1757⟩,⟨Z2843,Z6376,Z2843,Z2843⟩⟩,⟨⟨(R u65 Z427 65),(R Z4298 u117 117),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u120 (R u84 Z1215 84) 120),Z5222,(R u120 (R u84 Z1215 84) 120),(R u120 (R u84 Z1215 84) 120)⟩,⟨(R (R Z1974 u104 104) u118 118),(R (R Z5668 u36 36) u117 117),(R (R Z1974 u104 104) u118 118),(R (R Z1974 u104 104) u118 118)⟩,⟨(R u121 Z3059 121),(R Z6738 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R Z596 u108 108),Z4647,(R Z596 u108 108),(R Z596 u108 108)⟩,⟨Z1393,Z5341,Z1393,Z1393⟩,⟨Z2230,Z5774,Z2230,Z2230⟩,⟨Z3357,(R Z7254 u28 28),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3619,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z899,Z4857,Z899,Z899⟩,⟨Z1637,(R Z5469 u117 117),Z1637,Z1637⟩,⟨(R u54 Z2567 54),Z6124,(R u54 Z2567 54),(R u54 Z2567 54)⟩⟩,⟨⟨(R (R Z297 u69 69) u78 78),Z3858,(R (R Z297 u69 69) u78 78),(R (R Z297 u69 69) u78 78)⟩,⟨Z1082,(R (R Z4997 u36 36) u78 78),Z1082,Z1082⟩,⟨Z1796,(R Z5583 u117 117),Z1796,Z1796⟩,⟨(R u120 (R (R Z2928 u104 104) u118 118) 120),Z6460,(R u120 (R (R Z2928 u104 104) u118 118) 120),(R u120 (R (R Z2928 u104 104) u118 118) 120)⟩⟩,⟨⟨Z481,(R Z4405 u117 117),Z481,Z481⟩,⟨(R u121 Z1268 121),(R Z5249 u36 36),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u71 Z2019 71),(R (R Z5691 u36 36) u48 48),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 Z3199 126),(R Z6891 u28 28),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R (R (R Z649 u69 69) u78 78) u79 79),(R Z4738 u78 78),(R (R (R Z649 u69 69) u78 78) u79 79),(R (R (R Z649 u69 69) u78 78) u79 79)⟩,⟨(R u84 Z1437 84),Z5365,(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R u44 (R Z2266 u36 36) 44),(R Z5803 u117 117),(R u44 (R Z2266 u36 36) 44),(R u44 (R Z2266 u36 36) 44)⟩,⟨Z3420,Z7460,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3670,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z941 u20 20),(R Z4883 u48 48),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u1 Z1666 1),(R Z5495 u117 117),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2635,Z6192,Z2635,Z2635⟩⟩,⟨⟨(R u71 Z329 71),(R Z3947 u48 48),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1128 u118 118),(R (R Z5029 u48 48) u78 78),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R (R (R Z1869 u104 104) u108 108) u116 116),(R Z5613 u117 117),(R (R (R Z1869 u104 104) u108 108) u116 116),(R (R (R Z1869 u104 104) u108 108) u116 116)⟩,⟨(R u121 Z2955 121),(R (R Z6550 u28 28) u104 104),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z522,(R (R Z4486 u36 36) u48 48),Z522,Z522⟩,⟨Z1331,Z5268,Z1331,Z1331⟩,⟨(R u57 Z2100 57),Z5715,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3255,(R Z6972 u28 28),Z3255,Z3255⟩⟩,⟨⟨(R u7 Z716 7),Z4778,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1487,(R Z5390 u48 48),Z1487,Z1487⟩,⟨Z2339,(R Z5838 u48 48),Z2339,Z2339⟩,⟨Z3456,Z7653,Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z141,Z3737,Z141,Z141⟩,⟨(R u84 Z1002 84),(R (R Z4933 u78 78) u117 117),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R Z1736 u36 36),(R (R Z5525 u36 36) u48 48),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R (R (R Z2689 u20 20) u36 36) u56 56),Z6264,(R (R (R Z2689 u20 20) u36 36) u56 56),(R (R (R Z2689 u20 20) u36 36) u56 56)⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4107 u78 78) u117 117),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u71 Z1167 71),(R Z5196 u36 36),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R Z1921 u69 69) u117 117),Z5642,(R (R Z1921 u69 69) u117 117),(R (R Z1921 u69 69) u117 117)⟩,⟨(R u57 Z3020 57),Z6628,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z557,Z4567,Z557,Z557⟩,⟨Z1374,(R (R Z5294 u48 48) u117 117),Z1374,Z1374⟩,⟨Z2171,Z5745,Z2171,Z2171⟩,⟨(R u126 (R u120 Z3305 120) 126),(R (R Z7135 u28 28) u116 116),(R u126 (R u120 Z3305 120) 126),(R u126 (R u120 Z3305 120) 126)⟩⟩,⟨⟨Z803,(R Z4806 u48 48),Z803,Z803⟩,⟨Z1557,(R Z5414 u117 117),Z1557,Z1557⟩,⟨(R Z2426 u48 48),Z5964,(R Z2426 u48 48),(R Z2426 u48 48)⟩,Z3517⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3591,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z859,(R Z4839 u36 36),Z859,Z859⟩,⟨(R Z1600 u79 79),(R (R Z5450 u36 36) u117 117),(R Z1600 u79 79),(R Z1600 u79 79)⟩,⟨(R (R Z2506 u104 104) u108 108),Z6052,(R (R Z2506 u104 104) u108 108),(R (R Z2506 u104 104) u108 108)⟩⟩,⟨⟨Z267,Z3809,Z267,Z267⟩,⟨Z1051,(R Z4981 u78 78),Z1051,Z1051⟩,⟨Z1761,(R Z5562 u117 117),Z1761,Z1761⟩,⟨(R u120 Z2856 120),Z6400,(R u120 Z2856 120),(R u120 Z2856 120)⟩⟩,⟨⟨Z436,Z4319,Z436,Z436⟩,⟨(R u120 (R u84 Z1221 84) 120),(R Z5235 u36 36),(R u120 (R u84 Z1221 84) 120),(R u120 (R u84 Z1221 84) 120)⟩,⟨(R u7 Z1981 7),(R (R Z5673 u36 36) u48 48),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u44 Z3079 44),Z6767,(R u44 Z3079 44),(R u44 Z3079 44)⟩⟩,⟨⟨Z605,(R (R Z4658 u48 48) u117 117),Z605,Z605⟩,⟨Z1424,(R Z5348 u117 117),Z1424,Z1424⟩,⟨Z2235,(R Z5779 u117 117),Z2235,Z2235⟩,⟨Z3375,Z7264,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3635,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z904 84),Z4862,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1642,(R Z5474 u48 48),Z1642,Z1642⟩,⟨(R Z2584 u58 58),Z6144,(R Z2584 u58 58),(R Z2584 u58 58)⟩⟩,⟨⟨(R u7 Z304 7),Z3862,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1103,(R (R Z5005 u48 48) u78 78),Z1103,Z1103⟩,⟨Z1803,(R Z5589 u36 36),Z1803,Z1803⟩,⟨(R u57 Z2940 57),Z6484,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R Z488 u78 78),(R Z4421 u36 36),(R Z488 u78 78),(R Z488 u78 78)⟩,⟨(R u121 Z1276 121),(R Z5253 u36 36),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2024 u104 104),(R Z5696 u36 36),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u126 Z3205 126),Z6895,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z654,(R (R Z4744 u48 48) u78 78),Z654,Z654⟩,⟨Z1447,(R Z5369 u117 117),Z1447,Z1447⟩,⟨Z2310,(R Z5818 u48 48),Z2310,Z2310⟩,⟨Z3427,(R Z7568 u28 28),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3692,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z947 84),(R Z4888 u48 48),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u65 Z1692 65),(R Z5505 u117 117),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2655,Z6212,Z2655,Z2655⟩⟩,⟨⟨(R u7 Z335 7),Z3983,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u7 Z1137 7),(R (R Z5037 u48 48) u78 78),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1879,Z5619,Z1879,Z1879⟩,⟨(R u121 Z2959 121),(R (R Z6564 u28 28) u116 116),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R Z540 u79 79),(R (R Z4497 u36 36) u117 117),(R Z540 u79 79),(R Z540 u79 79)⟩,⟨Z1339,(R Z5273 u117 117),Z1339,Z1339⟩,⟨(R u121 Z2117 121),(R Z5721 u117 117),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3259,(R (R Z6999 u28 28) u116 116),Z3259,Z3259⟩⟩,⟨⟨(R u7 Z723 7),Z4788,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1497,(R Z5397 u48 48),Z1497,Z1497⟩,⟨Z2347,(R Z5845 u48 48),Z2347,Z2347⟩,⟨Z3471,(R (R Z7736 u28 28) u104 104),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z3750,(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨(R u84 Z1010 84),(R (R Z4948 u78 78) u117 117),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1741,(R Z5530 u36 36),Z1741,Z1741⟩,⟨Z2735,Z6284,Z2735,Z2735⟩⟩,⟨⟨(R Z386 u104 104),Z4210,(R Z386 u104 104),(R Z386 u104 104)⟩,⟨(R u71 Z1174 71),Z5202,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z1925,(R Z5653 u36 36),Z1925,Z1925⟩,⟨(R u57 Z3030 57),Z6652,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z573,Z4587,Z573,Z573⟩,⟨Z1378,Z5301,Z1378,Z1378⟩,⟨(R Z2186 u108 108),(R Z5754 u48 48),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3319,(R Z7156 u116 116),Z3319,Z3319⟩⟩,⟨⟨(R (R Z807 u78 78) u79 79),Z4812,(R (R Z807 u78 78) u79 79),(R (R Z807 u78 78) u79 79)⟩,⟨Z1563,(R Z5424 u48 48),Z1563,Z1563⟩,⟨Z2432,Z5980,Z2432,Z2432⟩,Z3545⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3596,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z884,(R Z4843 u36 36),Z884,Z884⟩,⟨(R Z1605 u79 79),Z5455,(R Z1605 u79 79),(R Z1605 u79 79)⟩,⟨(R u121 Z2535 121),(R Z6084 u104 104),(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨Z271,Z3824,Z271,Z271⟩,⟨(R (R Z1072 u69 69) u117 117),(R Z4986 u78 78),(R (R Z1072 u69 69) u117 117),(R (R Z1072 u69 69) u117 117)⟩,⟨Z1765,(R (R Z5568 u48 48) u117 117),Z1765,Z1765⟩,⟨(R u120 Z2860 120),Z6416,(R u120 Z2860 120),(R u120 Z2860 120)⟩⟩,⟨⟨Z456,Z4351,Z456,Z456⟩,⟨(R u120 (R u84 Z1226 84) 120),Z5239,(R u120 (R u84 Z1226 84) 120),(R u120 (R u84 Z1226 84) 120)⟩,⟨(R u7 Z1990 7),(R Z5678 u36 36),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R Z3120 u108 108),(R (R Z6846 u28 28) u116 116),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨Z615,Z4675,Z615,Z615⟩,⟨(R u84 Z1428 84),(R Z5354 u36 36),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R Z2239 u108 108),Z5791,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3384,Z7332,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3644,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z908,Z4868,Z908,Z908⟩,⟨Z1653,(R Z5481 u48 48),Z1653,Z1653⟩,⟨(R Z2611 u118 118),Z6158,(R Z2611 u118 118),(R Z2611 u118 118)⟩⟩,⟨⟨(R u7 Z314 7),Z3875,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1108,(R (R Z5014 u48 48) u78 78),Z1108,Z1108⟩,⟨Z1814,(R (R Z5594 u36 36) u117 117),Z1814,Z1814⟩,⟨(R u57 Z2947 57),Z6512,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z493,(R Z4455 u117 117),Z493,Z493⟩,⟨Z1282,Z5258,Z1282,Z1282⟩,⟨(R (R Z2054 u48 48) u56 56),(R Z5701 u36 36),(R (R Z2054 u48 48) u56 56),(R (R Z2054 u48 48) u56 56)⟩,⟨Z3211,Z6900,Z3211,Z3211⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z4749 u78 78),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5375 u48 48),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R Z2321 u61 61),Z5823,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3443,(R Z7590 u28 28),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3715,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z956,(R Z4899 u117 117),Z956,Z956⟩,⟨(R u65 Z1700 65),(R Z5514 u48 48),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2659,Z6232,Z2659,Z2659⟩⟩,⟨⟨(R u7 Z339 7),(R Z4023 u48 48),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u7 Z1145 7),(R Z5042 u78 78),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z1894,(R Z5628 u117 117),Z1894,Z1894⟩,⟨(R u121 Z2963 121),Z6580,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R Z545 u79 79),(R Z4511 u36 36),(R Z545 u79 79),(R Z545 u79 79)⟩,⟨(R Z1363 u28 28),Z5279,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u121 Z2125 121),Z5731,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u126 Z3291 126),Z7052,(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨Z770,(R Z4795 u117 117),Z770,Z770⟩,⟨(R u126 Z1533 126),(R Z5402 u48 48),(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨(R u126 Z2386 126),Z5855,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3489,(R (R Z7743 u28 28) u104 104),Z3489,Z3489⟩⟩⟩,⟨⟨⟨Z182,Z3756,Z182,Z182⟩,⟨(R (R u84 Z1019 84) u116 116),(R (R Z4954 u36 36) u78 78),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨Z1749,Z5542,Z1749,Z1749⟩,⟨(R u62 (R u54 Z2781 54) 62),(R Z6312 u28 28),(R u62 (R u54 Z2781 54) 62),(R u62 (R u54 Z2781 54) 62)⟩⟩,⟨⟨(R u1 Z396 1),(R Z4239 u117 117),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R Z1203 u20 20),(R Z5210 u36 36),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u54 Z1940 54),(R Z5657 u36 36),(R u54 Z1940 54),(R u54 Z1940 54)⟩,⟨(R u121 Z3045 121),(R Z6680 u104 104),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨Z578,Z4603,Z578,Z578⟩,⟨Z1385,(R Z5309 u117 117),Z1385,Z1385⟩,⟨(R u44 Z2194 44),(R Z5761 u48 48),(R u44 Z2194 44),(R u44 Z2194 44)⟩,⟨Z3326,(R (R Z7165 u104 104) u116 116),Z3326,Z3326⟩⟩,⟨⟨(R u1 Z814 1),Z4817,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1578,(R Z5431 u36 36),Z1578,Z1578⟩,⟨Z2444,(R Z5992 u28 28),Z2444,Z2444⟩,Z3551⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3569,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z845 65),(R Z4826 u36 36),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1584,Z5441,Z1584,Z1584⟩,⟨Z2484,Z6020,Z2484,Z2484⟩⟩,⟨⟨(R u84 Z187 84),Z3789,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1025,(R Z4966 u78 78),Z1025,Z1025⟩,⟨Z1754,Z5551,Z1754,Z1754⟩,⟨Z2836,Z6352,Z2836,Z2836⟩⟩,⟨⟨(R u65 Z421 65),(R Z4287 u48 48),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u84 Z1209 84),Z5216,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z1968,(R Z5663 u36 36),Z1968,Z1968⟩,⟨(R u121 Z3056 121),Z6713,(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩,⟨⟨Z589,Z4631,Z589,Z589⟩,⟨Z1390,Z5334,Z1390,Z1390⟩,⟨Z2207,(R (R Z5770 u48 48) u117 117),Z2207,Z2207⟩,⟨Z3352,(R Z7217 u28 28),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3614,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u84 Z894 84),(R Z4852 u48 48),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5464,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R Z2556 u117 117),Z6116,(R Z2556 u117 117),(R Z2556 u117 117)⟩⟩,⟨⟨(R (R Z294 u69 69) u78 78),Z3837,(R (R Z294 u69 69) u78 78),(R (R Z294 u69 69) u78 78)⟩,⟨Z1077,(R (R Z4993 u36 36) u78 78),Z1077,Z1077⟩,⟨Z1791,(R Z5577 u117 117),Z1791,Z1791⟩,⟨(R u120 (R (R (R Z2925 u104 104) u116 116) u118 118) 120),Z6448,(R u120 (R (R (R Z2925 u104 104) u116 116) u118 118) 120),(R u120 (R (R (R Z2925 u104 104) u116 116) u118 118) 120)⟩⟩,⟨⟨Z470,(R Z4395 u48 48),Z470,Z470⟩,⟨(R u57 Z1242 57),Z5246,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u7 Z1997 7),(R (R Z5687 u36 36) u48 48),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6888,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z644,(R Z4718 u117 117),Z644,Z644⟩,⟨(R u84 Z1434 84),(R Z5361 u36 36),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R u44 Z2252 44),(R Z5800 u48 48),(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨Z3413,(R Z7418 u104 104),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3661,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z935,Z4875,Z935,Z935⟩,⟨Z1658,(R (R Z5490 u48 48) u117 117),Z1658,Z1658⟩,⟨Z2623,Z6180,Z2623,Z2623⟩⟩,⟨⟨(R u71 Z321 71),Z3884,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1125 u118 118),(R (R Z5022 u48 48) u78 78),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R (R Z1866 u104 104) u108 108),(R Z5604 u117 117),(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,⟨(R u121 Z2952 121),(R Z6544 u28 28),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z517,(R Z4474 u36 36),Z517,Z517⟩,⟨Z1320,(R Z5264 u117 117),Z1320,Z1320⟩,⟨(R u57 Z2089 57),(R Z5710 u48 48),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3246,(R Z6936 u28 28),Z3246,Z3246⟩⟩,⟨⟨(R u7 Z710 7),Z4774,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1481,(R Z5383 u48 48),Z1481,Z1481⟩,⟨Z2332,Z5831,Z2332,Z2332⟩,⟨Z3452,(R Z7596 u28 28),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3732,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z998 84),(R Z4927 u78 78),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1729,(R Z5522 u36 36),Z1729,Z1729⟩,⟨(R Z2664 u116 116),Z6252,(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4093 u48 48) u78 78),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u71 Z1161 71),(R (R Z5052 u78 78) u117 117),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z1902,(R Z5636 u48 48),Z1902,Z1902⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6604,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z551,(R Z4539 u117 117),Z551,Z551⟩,⟨Z1370,Z5291,Z1370,Z1370⟩,⟨(R u44 Z2140 44),(R Z5737 u48 48),(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨(R u126 Z3302 126),Z7081,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R Z783 u48 48),Z4802,(R Z783 u48 48),(R Z783 u48 48)⟩,⟨(R Z1547 u78 78),(R Z5408 u117 117),(R Z1547 u78 78),(R Z1547 u78 78)⟩,⟨Z2415,(R Z5865 u117 117),Z2415,Z2415⟩,⟨Z3503,(R Z7788 u104 104),Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3575,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u65 Z853 65),(R Z4834 u117 117),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1592,(R Z5446 u36 36),Z1592,Z1592⟩,⟨(R Z2503 u108 108),Z6036,(R Z2503 u108 108),(R Z2503 u108 108)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3805,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1046,(R (R Z4975 u78 78) u117 117),Z1046,Z1046⟩,⟨Z1758,(R Z5559 u48 48),Z1758,Z1758⟩,⟨(R Z2848 u56 56),Z6380,(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4299 u117 117),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u120 Z1217 120),(R Z5228 u48 48),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R Z1975 u118 118),(R Z5670 u36 36),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u121 Z3060 121),(R Z6746 u116 116),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R Z597 u108 108),(R Z4650 u48 48),(R Z597 u108 108),(R Z597 u108 108)⟩,⟨Z1421,Z5342,Z1421,Z1421⟩,⟨Z2232,(R Z5775 u117 117),Z2232,Z2232⟩,⟨Z3359,Z7258,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3620,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u84 Z901 84),Z4859,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1638,Z5471,Z1638,Z1638⟩,⟨(R u54 Z2573 54),Z6126,(R u54 Z2573 54),(R u54 Z2573 54)⟩⟩,⟨⟨(R (R Z298 u69 69) u78 78),Z3859,(R (R Z298 u69 69) u78 78),(R (R Z298 u69 69) u78 78)⟩,⟨Z1088,(R (R (R Z4998 u36 36) u78 78) u117 117),Z1088,Z1088⟩,⟨Z1797,Z5586,Z1797,Z1797⟩,⟨(R u120 (R (R Z2929 u104 104) u116 116) 120),Z6468,(R u120 (R (R Z2929 u104 104) u116 116) 120),(R u120 (R (R Z2929 u104 104) u116 116) 120)⟩⟩,⟨⟨Z482,(R Z4406 u117 117),Z482,Z482⟩,⟨(R u121 Z1270 121),(R Z5250 u36 36),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u71 Z2021 71),(R (R Z5692 u36 36) u48 48),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u126 Z3200 126),Z6892,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R (R Z650 u69 69) u78 78),(R (R Z4739 u36 36) u78 78),(R (R Z650 u69 69) u78 78),(R (R Z650 u69 69) u78 78)⟩,⟨(R u84 Z1438 84),(R Z5366 u48 48),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R (R u44 (R Z2267 u36 36) 44) u48 48),Z5806,(R (R u44 (R Z2267 u36 36) 44) u48 48),(R (R u44 (R Z2267 u36 36) 44) u48 48)⟩,⟨Z3422,(R Z7491 u28 28),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3689,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z942 u20 20),(R Z4884 u48 48),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u1 Z1672 1),Z5498,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2637,(R Z6196 u28 28),Z2637,Z2637⟩⟩,⟨⟨(R u71 Z332 71),Z3951,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1129,(R Z5030 u78 78),Z1129,Z1129⟩,⟨(R (R (R Z1870 u104 104) u108 108) u116 116),Z5615,(R (R (R Z1870 u104 104) u108 108) u116 116),(R (R (R Z1870 u104 104) u108 108) u116 116)⟩,⟨(R u121 Z2956 121),(R (R Z6552 u28 28) u104 104),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z523,(R Z4490 u36 36),Z523,Z523⟩,⟨Z1336,(R Z5270 u48 48),Z1336,Z1336⟩,⟨(R u57 Z2102 57),Z5717,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3256,(R Z6993 u28 28),Z3256,Z3256⟩⟩,⟨⟨(R u7 Z719 7),Z4782,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1490,Z5391,Z1490,Z1490⟩,⟨Z2342,(R (R Z5839 u48 48) u117 117),Z2342,Z2342⟩,⟨Z3458,(R Z7676 u116 116),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3738,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u84 Z1004 84),(R Z4942 u78 78),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R Z1738 u36 36),(R Z5526 u36 36),(R Z1738 u36 36),(R Z1738 u36 36)⟩,⟨(R (R (R Z2692 u20 20) u36 36) u56 56),Z6268,(R (R (R Z2692 u20 20) u36 36) u56 56),(R (R (R Z2692 u20 20) u36 36) u56 56)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4119 u78 78),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u71 Z1169 71),Z5197,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R Z1922 u69 69) u117 117),(R Z5643 u117 117),(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,⟨(R u57 Z3021 57),Z6632,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u44 Z559 44),Z4571,(R u44 Z559 44),(R u44 Z559 44)⟩,⟨Z1375,(R Z5296 u48 48),Z1375,Z1375⟩,⟨Z2180,(R Z5748 u117 117),Z2180,Z2180⟩,⟨(R u126 Z3306 126),Z7146,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z804,Z4807,Z804,Z804⟩,⟨Z1558,(R Z5419 u36 36),Z1558,Z1558⟩,⟨Z2427,Z5968,Z2427,Z2427⟩,Z3519⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3593,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z864,(R Z4840 u36 36),Z864,Z864⟩,⟨(R Z1602 u79 79),(R Z5452 u36 36),(R Z1602 u79 79),(R Z1602 u79 79)⟩,⟨Z2507,Z6068,Z2507,Z2507⟩⟩,⟨⟨Z268,Z3818,Z268,Z268⟩,⟨Z1054,(R Z4982 u78 78),Z1054,Z1054⟩,⟨Z1762,Z5565,Z1762,Z1762⟩,⟨(R u120 Z2857 120),Z6404,(R u120 Z2857 120),(R u120 Z2857 120)⟩⟩,⟨⟨Z440,(R Z4322 u36 36),Z440,Z440⟩,⟨(R u120 Z1223 120),Z5236,(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R u7 Z1984 7),(R Z5674 u36 36),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z6783 u28 28),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z606,(R (R Z4659 u48 48) u117 117),Z606,Z606⟩,⟨(R u84 Z1425 84),Z5351,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R Z2236 u108 108),(R Z5784 u117 117),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3376,Z7295,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3637,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z905 84),(R Z4864 u117 117),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1646,Z5475,Z1646,Z1646⟩,⟨Z2596,Z6148,Z2596,Z2596⟩⟩,⟨⟨(R u7 Z306 7),Z3864,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1104,(R (R Z5008 u78 78) u117 117),Z1104,Z1104⟩,⟨Z1805,(R Z5590 u36 36),Z1805,Z1805⟩,⟨(R u57 Z2941 57),Z6492,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R Z489 u78 78),(R Z4422 u36 36),(R Z489 u78 78),(R Z489 u78 78)⟩,⟨(R u121 Z1277 121),(R (R Z5254 u36 36) u117 117),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R (R Z2051 u36 36) u48 48) u56 56),(R Z5697 u36 36),(R (R (R Z2051 u36 36) u48 48) u56 56),(R (R (R Z2051 u36 36) u48 48) u56 56)⟩,⟨(R u126 Z3206 126),(R Z6896 u104 104),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z657,(R Z4745 u78 78),Z657,Z657⟩,⟨Z1461,Z5371,Z1461,Z1461⟩,⟨(R (R Z2318 u46 46) u61 61),(R (R Z5819 u48 48) u117 117),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3428,(R Z7578 u28 28),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3694,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z948 84),(R Z4890 u117 117),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u65 Z1694 65),Z5508,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2656,(R Z6216 u104 104),Z2656,Z2656⟩⟩,⟨⟨(R u7 Z336 7),Z3997,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u7 Z1139 7),(R (R (R Z5038 u48 48) u78 78) u117 117),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1885,(R Z5621 u117 117),Z1885,Z1885⟩,⟨(R u121 Z2960 121),(R Z6566 u28 28),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R Z541 u79 79),(R (R Z4498 u36 36) u117 117),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨Z1340,Z5275,Z1340,Z1340⟩,⟨(R u121 Z2119 121),(R Z5725 u48 48),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3260,(R Z7025 u116 116),Z3260,Z3260⟩⟩,⟨⟨(R u7 Z725 7),Z4789,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1498,(R Z5398 u48 48),Z1498,Z1498⟩,⟨(R u126 Z2377 126),(R Z5846 u48 48),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3472,(R Z7738 u28 28),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),Z3752,(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨(R u84 Z1013 84),(R Z4950 u78 78),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1743,(R Z5531 u36 36),Z1743,Z1743⟩,⟨(R Z2745 u61 61),(R Z6288 u116 116),(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨Z387,(R Z4227 u48 48),Z387,Z387⟩,⟨(R u71 Z1175 71),(R Z5204 u117 117),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z1928,(R Z5654 u36 36),Z1928,Z1928⟩,⟨(R u57 Z3031 57),(R Z6656 u104 104),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z574,Z4590,Z574,Z574⟩,⟨Z1379,(R Z5303 u117 117),Z1379,Z1379⟩,⟨Z2187,Z5755,Z2187,Z2187⟩,⟨Z3321,Z7157,Z3321,Z3321⟩⟩,⟨⟨(R (R Z808 u78 78) u79 79),Z4813,(R (R Z808 u78 78) u79 79),(R (R Z808 u78 78) u79 79)⟩,⟨Z1566,Z5425,Z1566,Z1566⟩,⟨Z2433,Z5984,Z2433,Z2433⟩,Z3546⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3609,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z885 u20 20),(R (R Z4845 u36 36) u117 117),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1606,Z5456,Z1606,Z1606⟩,⟨(R u121 Z2541 121),Z6092,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨Z285,Z3825,Z285,Z285⟩,⟨(R (R Z1073 u69 69) u117 117),(R (R Z4987 u78 78) u117 117),(R (R Z1073 u69 69) u117 117),(R (R Z1073 u69 69) u117 117)⟩,⟨(R Z1787 u36 36),(R Z5570 u48 48),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2868,Z6424,Z2868,Z2868⟩⟩,⟨⟨Z459,(R Z4354 u117 117),Z459,Z459⟩,⟨(R u120 (R u84 Z1227 84) 120),(R Z5240 u48 48),(R u120 (R u84 Z1227 84) 120),(R u120 (R u84 Z1227 84) 120)⟩,⟨(R u7 Z1992 7),(R Z5679 u36 36),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R Z3121 u108 108) u116 116),Z6884,(R (R Z3121 u108 108) u116 116),(R (R Z3121 u108 108) u116 116)⟩⟩,⟨⟨Z618,Z4691,Z618,Z618⟩,⟨(R u84 Z1429 84),(R Z5355 u36 36),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R Z2240 u108 108),Z5795,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3385,(R Z7333 u28 28),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3645,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z909,(R Z4869 u48 48),Z909,Z909⟩,⟨Z1654,Z5482,Z1654,Z1654⟩,⟨(R (R Z2612 u116 116) u118 118),Z6166,(R (R Z2612 u116 116) u118 118),(R (R Z2612 u116 116) u118 118)⟩⟩,⟨⟨(R u7 Z315 7),Z3880,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1110,(R Z5015 u78 78),Z1110,Z1110⟩,⟨Z1815,(R Z5596 u36 36),Z1815,Z1815⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z6516 u104 104),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z499,Z4467,Z499,Z499⟩,⟨Z1288,Z5259,Z1288,Z1288⟩,⟨(R (R (R Z2055 u36 36) u48 48) u56 56),(R (R Z5703 u36 36) u117 117),(R (R (R Z2055 u36 36) u48 48) u56 56),(R (R (R Z2055 u36 36) u48 48) u56 56)⟩,⟨Z3231,Z6920,Z3231,Z3231⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z4768,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5376,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2323,(R Z5824 u117 117),Z2323,Z2323⟩,⟨Z3445,(R Z7591 u28 28),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3725,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z958,(R Z4900 u117 117),Z958,Z958⟩,⟨(R u65 Z1701 65),Z5515,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2660 u116 116),Z6236,(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨(R u7 Z340 7),Z4031,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u7 Z1146 7),(R (R Z5043 u78 78) u117 117),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z1895,Z5631,Z1895,Z1895⟩,⟨(R u121 Z2964 121),(R Z6584 u104 104),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨Z546,Z4514,Z546,Z546⟩,⟨(R Z1364 u28 28),Z5284,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u121 Z2126 121),(R Z5732 u48 48),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 (R u120 Z3292 120) 126),Z7065,(R u126 (R u120 Z3292 120) 126),(R u126 (R u120 Z3292 120) 126)⟩⟩,⟨⟨Z772,Z4797,Z772,Z772⟩,⟨(R u126 Z1535 126),Z5403,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u126 Z2388 126),Z5856,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3491,(R Z7753 u28 28),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u84 Z183 84),Z3757,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R (R u84 Z1020 84) u116 116),(R (R Z4959 u48 48) u78 78),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨Z1750,(R Z5544 u48 48),Z1750,Z1750⟩,⟨(R u62 (R u54 Z2789 54) 62),Z6316,(R u62 (R u54 Z2789 54) 62),(R u62 (R u54 Z2789 54) 62)⟩⟩,⟨⟨(R u1 Z398 1),Z4259,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1205 u20 20) u56 56),Z5211,(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨(R u54 Z1943 54),(R Z5658 u36 36),(R u54 Z1943 54),(R u54 Z1943 54)⟩,⟨(R u121 Z3046 121),(R (R Z6684 u104 104) u116 116),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z580,Z4619,Z580,Z580⟩,⟨Z1386,(R Z5320 u48 48),Z1386,Z1386⟩,⟨(R u44 Z2195 44),Z5762,(R u44 Z2195 44),(R u44 Z2195 44)⟩,⟨Z3328,Z7171,Z3328,Z3328⟩⟩,⟨⟨(R u1 Z817 1),Z4818,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1579,Z5435,Z1579,Z1579⟩,⟨(R Z2450 u79 79),Z5996,(R Z2450 u79 79),(R Z2450 u79 79)⟩,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3570,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z847 65),Z4828,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1586,(R Z5443 u36 36),Z1586,Z1586⟩,⟨Z2490,(R Z6024 u116 116),Z2490,Z2490⟩⟩,⟨⟨Z189,Z3793,Z189,Z189⟩,⟨Z1032,(R (R Z4967 u36 36) u78 78),Z1032,Z1032⟩,⟨Z1755,(R Z5552 u48 48),Z1755,Z1755⟩,⟨Z2839,(R Z6362 u28 28),Z2839,Z2839⟩⟩,⟨⟨(R u65 Z422 65),Z4291,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u120 Z1212 120),(R Z5218 u117 117),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R (R Z1971 u104 104) u118 118),(R (R Z5665 u36 36) u48 48),(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,⟨(R u121 Z3057 121),Z6731,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R Z594 u108 108),(R Z4635 u117 117),(R Z594 u108 108),(R Z594 u108 108)⟩,⟨Z1391,(R Z5336 u117 117),Z1391,Z1391⟩,⟨Z2226,(R Z5772 u48 48),Z2226,Z2226⟩,⟨Z3353,Z7218,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3615,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z895,Z4853,Z895,Z895⟩,⟨Z1633,(R Z5466 u48 48),Z1633,Z1633⟩,⟨Z2560,Z6118,Z2560,Z2560⟩⟩,⟨⟨(R (R Z295 u69 69) u78 78),Z3841,(R (R Z295 u69 69) u78 78),(R (R Z295 u69 69) u78 78)⟩,⟨Z1079,(R (R (R Z4995 u36 36) u48 48) u78 78),Z1079,Z1079⟩,⟨Z1793,Z5580,Z1793,Z1793⟩,⟨(R u120 (R (R Z2926 u116 116) u118 118) 120),Z6452,(R u120 (R (R Z2926 u116 116) u118 118) 120),(R u120 (R (R Z2926 u116 116) u118 118) 120)⟩⟩,⟨⟨Z476,Z4399,Z476,Z476⟩,⟨(R u57 Z1248 57),(R Z5247 u36 36),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u71 Z2016 71),(R (R Z5688 u36 36) u48 48),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u126 Z3195 126),Z6889,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R (R (R Z646 u69 69) u78 78) u79 79),(R Z4719 u117 117),(R (R (R Z646 u69 69) u78 78) u79 79),(R (R (R Z646 u69 69) u78 78) u79 79)⟩,⟨(R u84 Z1435 84),Z5363,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u44 Z2258 44),(R Z5801 u48 48),(R u44 Z2258 44),(R u44 Z2258 44)⟩,⟨Z3415,(R Z7444 u28 28),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3663,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z938 u20 20),(R Z4876 u48 48),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1659,(R Z5492 u48 48),Z1659,Z1659⟩,⟨Z2632,Z6184,Z2632,Z2632⟩⟩,⟨⟨(R u71 Z322 71),Z3885,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1126 u118 118),(R Z5023 u78 78),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R (R Z1867 u104 104) u116 116),(R Z5610 u48 48),(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨(R u121 Z2953 121),(R Z6546 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z518,(R Z4478 u36 36),Z518,Z518⟩,⟨Z1322,Z5266,Z1322,Z1322⟩,⟨(R u57 Z2095 57),Z5711,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3247,Z6951,Z3247,Z3247⟩⟩,⟨⟨(R u7 Z713 7),Z4775,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1484,Z5384,Z1484,Z1484⟩,⟨Z2334,(R Z5833 u117 117),Z2334,Z2334⟩,⟨Z3454,(R Z7633 u28 28),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3733,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z999 84),(R (R Z4930 u48 48) u78 78),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R Z1734 u36 36),(R Z5523 u36 36),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨Z2665,(R Z6256 u28 28),Z2665,Z2665⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4095 u48 48) u78 78),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u71 Z1163 71),(R (R Z5053 u78 78) u117 117),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z1919 u69 69),(R Z5637 u48 48),(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨Z3018,(R Z6612 u104 104),Z3018,Z3018⟩⟩,⟨⟨(R u44 Z553 44),(R Z4561 u48 48),(R u44 Z553 44),(R u44 Z553 44)⟩,⟨Z1372,(R Z5292 u48 48),Z1372,Z1372⟩,⟨(R u44 Z2151 44),(R Z5739 u117 117),(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R u126 Z3303 126),(R Z7097 u28 28),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z801,Z4803,Z801,Z801⟩,⟨Z1553,Z5411,Z1553,Z1553⟩,⟨(R Z2423 u48 48),(R Z5871 u117 117),(R Z2423 u48 48),(R Z2423 u48 48)⟩,⟨Z3505,(R Z7790 u104 104),Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3577,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u65 Z854 65),Z4837,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1594,(R (R Z5447 u36 36) u48 48),Z1594,Z1594⟩,⟨(R Z2504 u104 104),Z6040,(R Z2504 u104 104),(R Z2504 u104 104)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3806,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1047,(R Z4978 u78 78),Z1047,Z1047⟩,⟨Z1759,Z5560,Z1759,Z1759⟩,⟨(R Z2849 u56 56),(R Z6384 u104 104),(R Z2849 u56 56),(R Z2849 u56 56)⟩⟩,⟨⟨(R u65 Z430 65),Z4311,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u84 Z1219 84),(R Z5231 u117 117),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R (R Z1976 u104 104) u118 118),(R Z5671 u36 36),(R (R Z1976 u104 104) u118 118),(R (R Z1976 u104 104) u118 118)⟩,⟨Z3069,Z6749,Z3069,Z3069⟩⟩,⟨⟨(R Z598 u108 108),(R Z4651 u48 48),(R Z598 u108 108),(R Z598 u108 108)⟩,⟨(R u84 Z1422 84),(R Z5345 u48 48),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2233,Z5777,Z2233,Z2233⟩,⟨Z3372,Z7262,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3632,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u84 Z902 84),Z4860,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1639,Z5472,Z1639,Z1639⟩,⟨Z2576,Z6128,Z2576,Z2576⟩⟩,⟨⟨(R u7 Z302 7),Z3860,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u54 Z1089 54),(R (R Z5000 u36 36) u78 78),(R u54 Z1089 54),(R u54 Z1089 54)⟩,⟨Z1799,(R Z5587 u36 36),Z1799,Z1799⟩,⟨(R u120 (R (R (R Z2930 u104 104) u116 116) u118 118) 120),Z6472,(R u120 (R (R (R Z2930 u104 104) u116 116) u118 118) 120),(R u120 (R (R (R Z2930 u104 104) u116 116) u118 118) 120)⟩⟩,⟨⟨Z486,(R Z4407 u117 117),Z486,Z486⟩,⟨(R u121 Z1271 121),(R (R Z5251 u36 36) u48 48),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u71 Z2022 71),(R Z5693 u36 36),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u126 Z3202 126),Z6893,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R (R Z651 u69 69) u79 79),(R Z4741 u78 78),(R (R Z651 u69 69) u79 79),(R (R Z651 u69 69) u79 79)⟩,⟨(R u84 Z1440 84),Z5367,(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R (R u44 (R Z2268 u36 36) 44) u48 48),(R Z5813 u117 117),(R (R u44 (R Z2268 u36 36) 44) u48 48),(R (R u44 (R Z2268 u36 36) 44) u48 48)⟩,⟨Z3424,(R Z7502 u28 28),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3690,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z943,(R (R Z4885 u48 48) u117 117),Z943,Z943⟩,⟨(R u1 Z1674 1),(R Z5499 u117 117),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2651,Z6200,Z2651,Z2651⟩⟩,⟨⟨(R (R u71 (R Z333 u69 69) 71) u79 79),Z3955,(R (R u71 (R Z333 u69 69) 71) u79 79),(R (R u71 (R Z333 u69 69) 71) u79 79)⟩,⟨(R u7 Z1132 7),(R (R Z5032 u78 78) u117 117),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1871,Z5616,Z1871,Z1871⟩,⟨(R u121 Z2957 121),(R Z6560 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z529,(R Z4494 u36 36),Z529,Z529⟩,⟨Z1337,Z5271,Z1337,Z1337⟩,⟨(R u121 Z2112 121),(R Z5718 u48 48),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3257,(R Z6995 u28 28),Z3257,Z3257⟩⟩,⟨⟨(R u7 Z720 7),Z4786,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1495,(R Z5393 u117 117),Z1495,Z1495⟩,⟨Z2344,(R Z5841 u48 48),Z2344,Z2344⟩,⟨Z3469,Z7704,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3739,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R u84 Z1007 84),(R (R Z4945 u48 48) u78 78),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1739,(R Z5527 u36 36),Z1739,Z1739⟩,⟨(R u54 Z2723 54),Z6272,(R u54 Z2723 54),(R u54 Z2723 54)⟩⟩,⟨⟨(R u71 Z366 71),Z4191,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u71 Z1171 71),Z5198,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R Z1923 u69 69) u117 117),(R Z5649 u117 117),(R (R Z1923 u69 69) u117 117),(R (R Z1923 u69 69) u117 117)⟩,⟨(R u57 Z3022 57),(R Z6636 u104 104),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u44 Z561 44),(R Z4574 u117 117),(R u44 Z561 44),(R u44 Z561 44)⟩,⟨Z1376,(R Z5297 u48 48),Z1376,Z1376⟩,⟨(R Z2183 u108 108),(R Z5749 u117 117),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3317,(R Z7147 u104 104),Z3317,Z3317⟩⟩,⟨⟨(R (R Z805 u78 78) u79 79),(R Z4809 u117 117),(R (R Z805 u78 78) u79 79),(R (R Z805 u78 78) u79 79)⟩,⟨Z1560,Z5422,Z1560,Z1560⟩,⟨Z2428,Z5972,Z2428,Z2428⟩,Z3521⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3594,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z873,(R Z4841 u36 36),Z873,Z873⟩,⟨(R Z1603 u79 79),(R Z5453 u36 36),(R Z1603 u79 79),(R Z1603 u79 79)⟩,⟨(R u57 Z2509 57),Z6076,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨Z269,Z3821,Z269,Z269⟩,⟨Z1060,(R (R Z4984 u48 48) u78 78),Z1060,Z1060⟩,⟨Z1763,(R Z5566 u48 48),Z1763,Z1763⟩,⟨(R u120 Z2858 120),(R Z6410 u28 28),(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨Z452,(R Z4343 u48 48),Z452,Z452⟩,⟨(R u120 Z1224 120),Z5237,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u7 Z1986 7),(R Z5675 u36 36),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R Z3118 u108 108) u116 116),(R Z6808 u28 28),(R (R Z3118 u108 108) u116 116),(R (R Z3118 u108 108) u116 116)⟩⟩,⟨⟨Z609,(R Z4667 u48 48),Z609,Z609⟩,⟨Z1426,(R Z5352 u36 36),Z1426,Z1426⟩,⟨(R Z2237 u108 108),(R Z5785 u117 117),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3380,Z7320,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3641,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z906 84),Z4866,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1649,(R Z5477 u117 117),Z1649,Z1649⟩,⟨(R (R Z2607 u116 116) u118 118),(R Z6150 u104 104),(R (R Z2607 u116 116) u118 118),(R (R Z2607 u116 116) u118 118)⟩⟩,⟨⟨(R u7 Z308 7),Z3866,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1105,(R Z5010 u78 78),Z1105,Z1105⟩,⟨Z1808,(R (R Z5591 u36 36) u48 48),Z1808,Z1808⟩,⟨(R u57 Z2945 57),Z6500,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R Z491 u78 78),(R Z4441 u48 48),(R Z491 u78 78),(R Z491 u78 78)⟩,⟨(R u121 Z1279 121),(R Z5256 u36 36),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R Z2052 u36 36) u48 48),(R (R Z5698 u36 36) u117 117),(R (R Z2052 u36 36) u48 48),(R (R Z2052 u36 36) u48 48)⟩,⟨(R u126 Z3209 126),Z6898,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z663,(R Z4746 u78 78),Z663,Z663⟩,⟨(R (R Z1469 u30 30) u61 61),Z5372,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z5821 u48 48),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3430,(R Z7588 u28 28),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3696,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z950 84),Z4892,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u65 Z1695 65),(R Z5509 u36 36),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2657,Z6224,Z2657,Z2657⟩⟩,⟨⟨(R u7 Z337 7),Z3999,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u7 Z1141 7),(R (R Z5040 u48 48) u78 78),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1888,(R Z5625 u48 48),Z1888,Z1888⟩,⟨(R u121 Z2961 121),(R Z6568 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z543,(R Z4506 u36 36),Z543,Z543⟩,⟨Z1341,Z5276,Z1341,Z1341⟩,⟨(R u121 Z2121 121),(R Z5728 u117 117),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3261,Z7038,Z3261,Z3261⟩⟩,⟨⟨Z758,(R Z4792 u48 48),Z758,Z758⟩,⟨Z1499,(R (R Z5399 u48 48) u117 117),Z1499,Z1499⟩,⟨(R u126 Z2380 126),(R (R Z5848 u48 48) u117 117),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3475,(R (R Z7739 u28 28) u116 116),Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u84 Z179 84),Z3753,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R u84 Z1017 84),(R Z4952 u78 78),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1744,Z5534,Z1744,Z1744⟩,⟨(R u62 (R u54 Z2777 54) 62),Z6292,(R u62 (R u54 Z2777 54) 62),(R u62 (R u54 Z2777 54) 62)⟩⟩,⟨⟨(R u1 Z389 1),Z4231,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1182,Z5208,Z1182,Z1182⟩,⟨Z1931,(R Z5655 u36 36),Z1931,Z1931⟩,⟨(R u57 Z3032 57),Z6664,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z575,(R Z4595 u48 48),Z575,Z575⟩,⟨Z1381,Z5305,Z1381,Z1381⟩,⟨(R Z2188 u108 108),(R Z5757 u117 117),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3322,(R Z7158 u104 104),Z3322,Z3322⟩⟩,⟨⟨(R Z809 u79 79),(R Z4814 u36 36),(R Z809 u79 79),(R Z809 u79 79)⟩,⟨Z1568,(R Z5427 u117 117),Z1568,Z1568⟩,⟨Z2435,Z5988,Z2435,Z2435⟩,Z3547⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3610,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z887 u20 20),(R Z4847 u36 36),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1614,(R Z5457 u48 48),Z1614,Z1614⟩,⟨(R u121 Z2542 121),Z6100,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨Z286,Z3830,Z286,Z286⟩,⟨(R (R Z1074 u69 69) u117 117),(R Z4990 u78 78),(R (R Z1074 u69 69) u117 117),(R (R Z1074 u69 69) u117 117)⟩,⟨(R Z1788 u36 36),(R Z5571 u48 48),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2869,Z6428,Z2869,Z2869⟩⟩,⟨⟨Z462,Z4371,Z462,Z462⟩,⟨(R u120 Z1228 120),Z5241,(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R u7 Z1993 7),(R (R Z5680 u36 36) u48 48),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R Z3123 u108 108) u116 116),Z6885,(R (R Z3123 u108 108) u116 116),(R (R Z3123 u108 108) u116 116)⟩⟩,⟨⟨Z620,(R Z4695 u117 117),Z620,Z620⟩,⟨Z1430,(R (R Z5356 u36 36) u48 48),Z1430,Z1430⟩,⟨Z2241,(R Z5796 u48 48),Z2241,Z2241⟩,⟨Z3386,(R Z7359 u28 28),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3647,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z910,Z4870,Z910,Z910⟩,⟨Z1655,(R Z5484 u117 117),Z1655,Z1655⟩,⟨Z2613,Z6168,Z2613,Z2613⟩⟩,⟨⟨(R u7 Z316 7),Z3881,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1114,(R (R Z5017 u78 78) u117 117),Z1114,Z1114⟩,⟨Z1817,(R Z5597 u36 36),Z1817,Z1817⟩,⟨(R u121 Z2949 121),Z6524,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z503,(R Z4469 u36 36),Z503,Z503⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z5261 u48 48),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R (R (R Z2056 u36 36) u48 48) u56 56),(R (R Z5704 u36 36) u117 117),(R (R (R Z2056 u36 36) u48 48) u56 56),(R (R (R Z2056 u36 36) u48 48) u56 56)⟩,⟨(R (R Z3232 u61 61) u64 64),Z6925,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4771,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1474,(R Z5378 u117 117),Z1474,Z1474⟩,⟨Z2325,Z5826,Z2325,Z2325⟩,⟨Z3446,(R (R Z7592 u28 28) u104 104),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3726,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z961,(R Z4921 u78 78),Z961,Z961⟩,⟨(R u65 Z1703 65),(R Z5517 u117 117),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2661 u116 116),Z6240,(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4035 u117 117),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u7 Z1148 7),(R Z5045 u78 78),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z1897,(R Z5632 u48 48),Z1897,Z1897⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6592,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z547,(R Z4527 u48 48),Z547,Z547⟩,⟨(R Z1365 u28 28),(R Z5285 u48 48),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u121 Z2128 121),(R Z5733 u48 48),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 Z3293 126),Z7067,(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨Z779,Z4799,Z779,Z779⟩,⟨(R u126 Z1539 126),(R Z5404 u117 117),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R u126 Z2391 126),(R Z5858 u117 117),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3498,(R (R Z7754 u28 28) u104 104),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u84 Z184 84),Z3763,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R (R u84 Z1021 84) u116 116),(R Z4960 u78 78),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨Z1751,Z5545,Z1751,Z1751⟩,⟨(R u62 (R u54 Z2790 54) 62),Z6328,(R u62 (R u54 Z2790 54) 62),(R u62 (R u54 Z2790 54) 62)⟩⟩,⟨⟨(R u1 Z402 1),Z4263,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R Z1206 u56 56),Z5212,(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z1955,(R (R Z5659 u36 36) u117 117),Z1955,Z1955⟩,⟨(R u121 Z3047 121),(R Z6688 u104 104),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z583,(R Z4623 u48 48),Z583,Z583⟩,⟨Z1387,Z5321,Z1387,Z1387⟩,⟨(R u44 Z2196 44),(R Z5764 u117 117),(R u44 Z2196 44),(R u44 Z2196 44)⟩,⟨Z3333,Z7176,Z3333,Z3333⟩⟩,⟨⟨(R u1 Z823 1),(R Z4819 u48 48),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1580,(R Z5436 u48 48),Z1580,Z1580⟩,⟨(R Z2451 u79 79),Z6004,(R Z2451 u79 79),(R Z2451 u79 79)⟩,Z3564⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39982 ok39982)
