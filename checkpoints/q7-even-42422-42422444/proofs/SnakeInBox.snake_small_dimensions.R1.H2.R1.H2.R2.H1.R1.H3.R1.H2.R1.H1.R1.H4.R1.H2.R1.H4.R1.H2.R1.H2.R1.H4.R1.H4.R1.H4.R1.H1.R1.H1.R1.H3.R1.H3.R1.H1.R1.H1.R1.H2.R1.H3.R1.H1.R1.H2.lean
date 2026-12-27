import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1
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
private def s34512 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3473785) (lf 57349) (lf 57349)) (node (lf 127005875298467) (lf 8486484158687564480566) (lf 127005875298467) (lf 127005875298467)) (node (lf 110514274869385) (lf 134701315325990) (lf 110514274869385) (lf 110514274869385)) (node (lf 132507192058063) (lf 122052770775128) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 7379382255801213173892) (lf 1105996) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 11879702699) (lf 123158725116000) (lf 11879702699) (lf 11879702699)) (node (lf 123709085524113) (lf 5682272789415183171592) (lf 123709085524113) (lf 123709085524113)) (lf 16577781943)) (node (node (lf 7748434236364146507923) (lf 126454038577176) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1098979476296204436) (lf 136354743648356) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 745549) (lf 7674755338759085572108) (lf 745549) (lf 745549)) (lf 3227925)) (node (node (lf 6375596055) (lf 900819993112264756) (lf 6375596055) (lf 6375596055)) (node (lf 106115691372719) (lf 1103472077786349576) (lf 106115691372719) (lf 106115691372719)) (node (lf 61029942616103) (lf 765702103586127908) (lf 61029942616103) (lf 61029942616103)) (lf 3260743))) (node (node (node (lf 1597573) (lf 10201653272) (lf 1597573) (lf 1597573)) (node (lf 101166211170440) (lf 1008916280579457088) (lf 101166211170440) (lf 101166211170440)) (node (lf 129207314800843) (lf 1103503966308384816) (lf 129207314800843) (lf 129207314800843)) (lf 1657386792662138928)) (node (node (lf 385041) (lf 15436144742) (lf 385041) (lf 385041)) (node (lf 62126769446957) (lf 14630469708) (lf 62126769446957) (lf 62126769446957)) (node (lf 14698569923) (lf 765686709349597192) (lf 14698569923) (lf 14698569923)) (lf 17181868268)) (node (node (lf 47832447000599) (lf 8855473066865280729112) (lf 47832447000599) (lf 47832447000599)) (node (lf 105015642742935) (lf 8412724221582542372950) (lf 105015642742935) (lf 105015642742935)) (node (lf 122610245099727) (lf 8781325800401094754324) (lf 122610245099727) (lf 122610245099727)) (lf 3162407)) (node (node (lf 3422871587) (lf 109963243405364) (lf 3422871587) (lf 3422871587)) (node (lf 4765294659) (lf 1103478675124649996) (lf 4765294659) (lf 4765294659)) (node (lf 1108012517094375590) (lf 101166210678822) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3178841))) (node (node (node (lf 2483200005) (lf 1053936877918584843) (lf 2483200005) (lf 2483200005)) (node (lf 1053937981860438178) (lf 131954281152576) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 1695823) (lf 134703328460868) (lf 1695823) (lf 1695823)) (lf 974899)) (node (node (lf 1187857) (lf 1080983764853276683) (lf 1187857) (lf 1187857)) (node (lf 16174686381) (lf 123153758814284) (lf 16174686381) (lf 16174686381)) (node (lf 135804653068439) (lf 6051198665889813790732) (lf 135804653068439) (lf 135804653068439)) (lf 3227907)) (node (node (lf 13745439023113) (lf 109962706124844) (lf 13745439023113) (lf 13745439023113)) (node (lf 16711622839) (lf 8486529214475047567450) (lf 16711622839) (lf 16711622839)) (node (lf 6913040483) (lf 7010510428015306260502) (lf 6913040483) (lf 6913040483)) (lf 3211569)) (node (node (lf 10773132750418740527108) (lf 8486484157588052852788) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 55530505150531) (lf 1103496267847827476) (lf 55530505150531) (lf 55530505150531)) (node (lf 131407546245323) (lf 1071957878195994672) (lf 131407546245323) (lf 131407546245323)) (lf 3457381))) (node (node (node (lf 1122439) (lf 1080963973643681803) (lf 1122439) (lf 1122439)) (node (lf 130303739076749) (lf 14631370842) (lf 130303739076749) (lf 130303739076749)) (node (lf 14966972619) (lf 134704133898320) (lf 14966972619) (lf 14966972619)) (lf 2007221)) (node (node (lf 1712273) (lf 8412490000317058220056) (lf 1712273) (lf 1712273)) (node (lf 12148170899) (lf 123159932829786) (lf 12148170899) (lf 12148170899)) (node (lf 1549304248956297240) (lf 6272586616372495335436) (lf 1549304248956297240) (lf 1549304248956297240)) (lf 3326217)) (node (node (lf 1270031589404983306) (lf 136350985551916) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 12752142506) (lf 1117015861346893920) (lf 12752142506) (lf 12752142506)) (node (lf 1876069) (lf 8781541974282720559126) (lf 1876069) (lf 1876069)) (lf 3350935)) (node (node (lf 125905692565637) (lf 1080973873946427446) (lf 125905692565637) (lf 125905692565637)) (node (lf 12027736550504854511622) (lf 1103475378200330276) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 16175177901) (lf 882809986475393086) (lf 16175177901) (lf 16175177901)) (lf 3342703)))) (node (node (node (node (lf 548869) (lf 3219847) (lf 548869) (lf 548869)) (node (lf 12416508069) (lf 8855446061760190873654) (lf 12416508069) (lf 12416508069)) (node (lf 936859236700815496) (lf 1103486373719425066) (lf 936859236700815496) (lf 936859236700815496)) (lf 1080995317913796814)) (node (node (lf 614411) (lf 123151745384459) (lf 614411) (lf 614411)) (node (lf 11745452199) (lf 125357748371556) (lf 11745452199) (lf 11745452199)) (node (lf 1008921229322158224) (lf 6493929528659879837704) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 66528440295513)) (node (node (lf 1243006692703223812) (lf 10201579544) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 11437512784544503578646) (lf 136354877866086) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 69825498701915) (lf 8781559983183671934988) (lf 69825498701915) (lf 69825498701915)) (lf 3227927)) (node (node (lf 1843353) (lf 8412535051706494795828) (lf 1843353) (lf 1843353)) (node (lf 175926223028272) (lf 1103486371437723656) (lf 175926223028272) (lf 175926223028272)) (node (lf 108203214782563847118798918) (lf 828755801064947750) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3195211))) (node (node (node (lf 1335443) (lf 1053925884748972056) (lf 1335443) (lf 1335443)) (node (lf 10994466657705893576714) (lf 1117002671636545600) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 128657491869899) (lf 134703329247300) (lf 128657491869899) (lf 128657491869899)) (lf 132507192107185)) (node (node (lf 647179) (lf 16107233392) (lf 647179) (lf 647179)) (node (lf 11216124835161333678124) (lf 15704342604) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 52232775721031) (lf 101164197281800) (lf 52232775721031) (lf 52232775721031)) (lf 1720444884563509310)) (node (node (lf 84023517546408279848181766) (lf 8043591158634331406380) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 9076653869361651925158) (lf 9150611998930776129622) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 123160269340878) (lf 828753600833699860) (lf 123160269340878) (lf 123160269340878)) (lf 3309863)) (node (node (lf 12013838499) (lf 117659824472116) (lf 12013838499) (lf 12013838499)) (node (lf 5570617411) (lf 1103496267310956556) (lf 5570617411) (lf 5570617411)) (node (lf 66527500755045) (lf 999890383050309670) (lf 66527500755045) (lf 66527500755045)) (lf 3342681))) (node (node (node (lf 10000343173) (lf 963869285364187188) (lf 10000343173) (lf 10000343173)) (node (lf 24741897609229) (lf 8412697187890150195264) (lf 24741897609229) (lf 24741897609229)) (node (lf 7449747535) (lf 1103496271203270726) (lf 7449747535) (lf 7449747535)) (lf 2007267)) (node (node (lf 3288473609) (lf 1053967664244621323) (lf 3288473609) (lf 3288473609)) (node (lf 12953460881) (lf 1080990361923141708) (lf 12953460881) (lf 12953460881)) (node (lf 1108007568553951382) (lf 828743704692031500) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 3318163)) (node (node (lf 1261056275853262868) (lf 1117002670294368300) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 12416622745) (lf 1026940570264436826) (lf 12416622745) (lf 12416622745)) (node (lf 6913024035) (lf 765694405930991638) (lf 6913024035) (lf 6913024035)) (lf 3375413)) (node (node (lf 12148056227) (lf 8855464075059188760628) (lf 12148056227) (lf 12148056227)) (node (lf 1459221259950268420) (lf 1103512760522489876) (lf 1459221259950268420) (lf 1459221259950268420)) (node (lf 131407411962027) (lf 1071953475720249392) (lf 131407411962027) (lf 131407411962027)) (lf 3457383))) (node (node (node (lf 1122313) (lf 12886007872) (lf 1122313) (lf 1122313)) (node (lf 1062946280693858444) (lf 15705112682) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 16040845519) (lf 134705073422430) (lf 16040845519) (lf 16040845519)) (lf 8121147479)) (node (node (lf 1812111379) (lf 13423018008) (lf 1812111379) (lf 1812111379)) (node (lf 1466531) (lf 131956025983066) (lf 1466531) (lf 1466531)) (node (lf 6107586635) (lf 8781343810401557757964) (lf 6107586635) (lf 6107586635)) (lf 3260685)) (node (node (lf 1269907) (lf 8412697176895033917484) (lf 1269907) (lf 1269907)) (node (lf 104465551409306) (lf 1080989263351119972) (lf 104465551409306) (lf 104465551409306)) (node (lf 1603336999258325028) (lf 1071939182068957206) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3473729)) (node (node (lf 56628540137507) (lf 119858981978166) (lf 56628540137507) (lf 56628540137507)) (node (lf 127007083520195) (lf 1103490771363348516) (lf 127007083520195) (lf 127007083520195)) (node (lf 62129856929895) (lf 999906875724726340) (lf 62129856929895) (lf 62129856929895)) (lf 3457393)))) (node (node (node (node (lf 548875) (lf 3408255) (lf 548875) (lf 548875)) (node (lf 12416508041) (lf 8855464076158700388406) (lf 12416508041) (lf 12416508041)) (node (lf 114362699776136) (lf 1103512761998884906) (lf 114362699776136) (lf 114362699776136)) (lf 1080995317645164718)) (node (node (lf 81000834017446539126980612) (lf 14630838362) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 16040452263) (lf 126457259999334) (lf 16040452263) (lf 16040452263)) (node (lf 1080987069898621072) (lf 8781325793804024987656) (lf 1080987069898621072) (lf 1080987069898621072)) (lf 206716307046488)) (node (node (lf 12147925139) (lf 963853891597418520) (lf 12147925139) (lf 12147925139)) (node (lf 101717107957911) (lf 15704506474) (lf 101717107957911) (lf 101717107957911)) (node (lf 69825364451415) (lf 6124994653782087483412) (lf 69825364451415) (lf 69825364451415)) (lf 3490073)) (node (node (lf 12953264273) (lf 8043645206227906461748) (lf 12953264273) (lf 12953264273)) (node (lf 12953575609) (lf 1103496267042521096) (lf 12953575609) (lf 12953575609)) (node (lf 127008828350631) (lf 8781442903887011250214) (lf 127008828350631) (lf 127008828350631)) (lf 3211601))) (node (node (node (lf 1089541) (lf 810742494416699403) (lf 1089541) (lf 1089541)) (node (lf 11745468587) (lf 981890277923455040) (lf 11745468587) (lf 11745468587)) (node (lf 5436448843) (lf 16443179096) (lf 5436448843) (lf 5436448843)) (lf 141303419117745)) (node (node (lf 81605370723245044590002182) (lf 16643981323) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 11879702701) (lf 1026938369496236108) (lf 11879702701) (lf 11879702701)) (node (lf 103367511432038939215151174) (lf 855758702970912776) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 17249018049)) (node (node (lf 118209782161559) (lf 8264961094718503436332) (lf 118209782161559) (lf 118209782161559)) (node (lf 9076653868811560468630) (lf 1080981566769725526) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6510338129) (lf 7674755343157132083220) (lf 6510338129) (lf 6510338129)) (lf 3244331)) (node (node (lf 15235080355) (lf 126455917625396) (lf 15235080355) (lf 15235080355)) (node (lf 15235326147) (lf 1103472078591655956) (lf 15235326147) (lf 15235326147)) (node (lf 1621361843598311524) (lf 1071947978162110502) (lf 1621361843598311524) (lf 1621361843598311524)) (lf 3277151))) (node (node (node (lf 13221601413) (lf 109963377696822) (lf 13221601413) (lf 13221601413)) (node (lf 1351104630041640972) (lf 8855464081656258527296) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 6375989319) (lf 1103512763877933126) (lf 6375989319) (lf 6375989319)) (lf 2023635)) (node (node (lf 9731940489) (lf 125352782102539) (lf 9731940489) (lf 9731940489)) (node (lf 8855301943827497320592) (lf 119861129461846) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 66526963769431) (lf 7453151215494289850380) (lf 66526963769431) (lf 66526963769431)) (lf 3514795)) (node (node (lf 101715094462613) (lf 1035922479140929580) (lf 101715094462613) (lf 101715094462613)) (node (lf 16711688377) (lf 8855491117547673960538) (lf 16711688377) (lf 16711688377)) (node (lf 15772459235) (lf 101165136805910) (lf 15772459235) (lf 15772459235)) (lf 3522869)) (node (node (lf 12148121765) (lf 9150620987438333214772) (lf 12148121765) (lf 12148121765)) (node (lf 109964384813188) (lf 1103486372377247766) (lf 109964384813188) (lf 109964384813188)) (node (lf 1071986469458690218) (lf 1071965575314260038) (lf 1071986469458690218) (lf 1071986469458690218)) (lf 3342697))) (node (node (node (lf 1188963496369373188) (lf 1638411) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 4228259887) (lf 981902379933450326) (lf 4228259887) (lf 4228259887)) (node (lf 62127843418129) (lf 5534689829625983565832) (lf 62127843418129) (lf 62127843418129)) (lf 8523800631)) (node (node (lf 10403094675) (lf 1080973871933161496) (lf 10403094675) (lf 10403094675)) (node (lf 169328347856932) (lf 126458870415456) (lf 169328347856932) (lf 169328347856932)) (node (lf 122610245066907) (lf 7453250294686092181516) (lf 122610245066907) (lf 122610245066907)) (lf 3211535)) (node (node (lf 1269909) (lf 8486511174787770613804) (lf 1269909) (lf 1269909)) (node (lf 69823350956079) (lf 1080990362862747750) (lf 69823350956079) (lf 69823350956079)) (node (lf 1099008066820260036) (lf 828753601236353050) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3178821)) (node (node (lf 10847144912192639614982) (lf 128655075131446) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 127007486173379) (lf 1103503965503078436) (lf 127007486173379) (lf 127007486173379)) (node (lf 61030076833839) (lf 999907975236354118) (lf 61030076833839) (lf 61030076833839)) (lf 3424627)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3539327) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12416589961) (lf 1080963974583681078) (lf 12416589961) (lf 12416589961)) (node (lf 58829979639883) (lf 1103490772168654896) (lf 58829979639883) (lf 58829979639883)) (lf 62129856913457)) (node (node (lf 94567664820356) (lf 15033171979) (lf 94567664820356) (lf 94567664820356)) (node (lf 35737416622125) (lf 1117024662405972080) (lf 35737416622125) (lf 35737416622125)) (node (lf 12470404365078690807826) (lf 6493947543058389352456) (lf 12470404365078690807826) (lf 12470404365078690807826)) (lf 140754200461496)) (node (node (lf 810731505810817156) (lf 1008889887871205400) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 101717107859607) (lf 8412697199984778100822) (lf 101717107859607) (lf 101717107859607)) (node (lf 105784551419033653416149022) (lf 7010438369321756573716) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3277083)) (node (node (lf 1335331) (lf 13423247412) (lf 1335331) (lf 1335331)) (node (lf 12953526449) (lf 1103512759717183496) (lf 12953526449) (lf 12953526449)) (node (lf 135805189808295) (lf 909828290939273254) (lf 135805189808295) (lf 135805189808295)) (lf 3277139))) (node (node (node (lf 4630585349) (lf 11543830572) (lf 4630585349) (lf 4630585349)) (node (lf 15772000427) (lf 123158187999296) (lf 15772000427) (lf 15772000427)) (node (lf 5436448837) (lf 134702925807678) (lf 5436448837) (lf 5436448837)) (lf 9445818464107209818288)) (node (node (lf 1433735) (lf 1080981567373705302) (lf 1433735) (lf 1433735)) (node (lf 16174686383) (lf 1117012562409111628) (lf 16174686383) (lf 16174686383)) (node (lf 122609976631447) (lf 1071931485487562760) (lf 122609976631447) (lf 122609976631447)) (lf 1157561459784024256)) (node (node (lf 7896026202252887867526) (lf 105564659515436) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 136901614297269) (lf 8634085152666482901082) (lf 136901614297269) (lf 136901614297269)) (node (lf 17248821471) (lf 6493947550754970746902) (lf 17248821471) (lf 17248821471)) (lf 3440941)) (node (node (lf 1351717) (lf 12080627764) (lf 1351717) (lf 1351717)) (node (lf 14161633475) (lf 134702523645972) (lf 14161633475) (lf 14161633475)) (node (lf 1630363545429098570) (lf 909820590197129258) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 3342691))) (node (node (node (lf 73735) (lf 981884783385329718) (lf 73735) (lf 73735)) (node (lf 95119232770189) (lf 128656283091020) (lf 95119232770189) (lf 95119232770189)) (node (lf 14027448519) (lf 134703731245130) (lf 14027448519) (lf 14027448519)) (lf 1728691)) (node (node (lf 1187977) (lf 131950456062064) (lf 1187977) (lf 1187977)) (node (lf 3557187603) (lf 128657222615126) (lf 3557187603) (lf 3557187603)) (node (lf 1549304248956297302) (lf 666609717644263436) (lf 1549304248956297302) (lf 1549304248956297302)) (lf 3211529)) (node (node (lf 12416393365) (lf 125355869110316) (lf 12416393365) (lf 12416393365)) (node (lf 12819259563) (lf 8634112177562782056544) (lf 12819259563) (lf 12819259563)) (node (lf 15504007363) (lf 8191210135125922136086) (lf 15504007363) (lf 15504007363)) (lf 3244351)) (node (node (lf 15369412773) (lf 8412580088802280210486) (lf 15369412773) (lf 15369412773)) (node (lf 1630279) (lf 134700241584150) (lf 1630279) (lf 1630279)) (node (lf 16175177963) (lf 122058139484248) (lf 16175177963) (lf 16175177963)) (lf 3457387))) (node (node (node (lf 13490004101) (lf 128656283328618) (lf 13490004101) (lf 13490004101)) (node (lf 7449468971) (lf 1035947774485250138) (lf 7449468971) (lf 7449468971)) (node (lf 123709085573321) (lf 828743704423596040) (lf 123709085573321) (lf 123709085573321)) (lf 16712130791)) (node (node (lf 12013723795) (lf 117657945423896) (lf 12013723795) (lf 12013723795)) (node (lf 101716973625493) (lf 15033417824) (lf 101716973625493) (lf 101716973625493)) (node (lf 122060489179290) (lf 101164465848332) (lf 122060489179290) (lf 122060489179290)) (lf 3326223)) (node (node (lf 2080595991) (lf 1026915281496997932) (lf 2080595991) (lf 2080595991)) (node (lf 11732417495893667069982) (lf 1117024657439916144) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 1099008066820014244) (lf 7231916395095520575514) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 3342661)) (node (node (lf 15503515811) (lf 8043744286519220420662) (lf 15503515811) (lf 15503515811)) (node (lf 8486430125394151096454) (lf 1103486373450989606) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 110621361578709332299202606) (lf 999910174259609674) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (lf 3375481))))) (node (node (node (node (node (lf 90117) (lf 3506553) (lf 90117) (lf 90117)) (node (lf 127005875364007) (lf 8855419040162426601526) (lf 127005875364007) (lf 127005875364007)) (node (lf 114912455614601) (lf 1103512761730449446) (lf 114912455614601) (lf 114912455614601)) (node (lf 132507192058031) (lf 130849266532440) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 106507) (lf 622603) (lf 106507) (lf 106507)) (node (lf 11879702695) (lf 1035953272043389028) (lf 11879702695) (lf 11879702695)) (node (lf 132505178546321) (lf 6051207670890045292552) (lf 132505178546321) (lf 132505178546321)) (lf 16577650871)) (node (node (lf 1220629) (lf 128653061865496) (lf 1220629) (lf 1220629)) (node (lf 1499191) (lf 15301853284) (lf 1499191) (lf 1499191)) (node (lf 794701) (lf 909804096448970764) (lf 794701) (lf 794701)) (lf 3277077)) (node (node (lf 6375858207) (lf 100067638165556) (lf 6375858207) (lf 6375858207)) (node (lf 12819292335) (lf 1103473177297993736) (lf 12819292335) (lf 12819292335)) (node (lf 57731273252903) (lf 792723701350400036) (lf 57731273252903) (lf 57731273252903)) (lf 3293511))) (node (node (node (lf 1204359) (lf 10200743947) (lf 1204359) (lf 1204359)) (node (lf 101166882275464) (lf 1035937878343729216) (lf 101166882275464) (lf 101166882275464)) (node (lf 129207314768067) (lf 134701986414640) (lf 129207314768067) (lf 129207314768067)) (lf 1657386792661942320)) (node (node (lf 647185) (lf 15435874315) (lf 647185) (lf 647185)) (node (lf 62125695672337) (lf 15033172044) (lf 62125695672337) (lf 62125695672337)) (node (lf 14698569875) (lf 7453277314084833198088) (lf 14698569875) (lf 14698569875)) (lf 69826438225983)) (node (node (lf 84022336846697872777953286) (lf 9150666008041444212760) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 135802505322663) (lf 8486511197877514797142) (lf 135802505322663) (lf 135802505322663)) (node (lf 1008928926708973774) (lf 6051225691885624573972) (lf 1008928926708973774) (lf 1008928926708973774)) (lf 3211559)) (node (node (lf 6644097059) (lf 12080218164) (lf 6644097059) (lf 6644097059)) (node (lf 5033730115) (lf 134702523580428) (lf 5033730115) (lf 5033730115)) (node (lf 1108016365720617126) (lf 1071957877524906022) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3211609))) (node (node (node (lf 4630683653) (lf 94566456066059) (lf 4630683653) (lf 4630683653)) (node (lf 1417261) (lf 136352327729216) (lf 1417261) (lf 1417261)) (node (lf 5436465227) (lf 134703328591940) (lf 5436465227) (lf 5436465227)) (lf 811059)) (node (node (lf 1140957193) (lf 119855223881739) (lf 1140957193) (lf 1140957193)) (node (lf 106114751766673) (lf 1035953265466703948) (lf 106114751766673) (lf 106114751766673)) (node (lf 135804116066455) (lf 6124985642184786214924) (lf 135804116066455) (lf 135804116066455)) (lf 3252619)) (node (node (lf 48929945346069) (lf 13423181868) (lf 48929945346069) (lf 48929945346069)) (node (lf 136901614297241) (lf 8634103167064992415834) (lf 136901614297241) (lf 136901614297241)) (node (lf 7181475939) (lf 7305658333195195957270) (lf 7181475939) (lf 7181475939)) (lf 3244337)) (node (node (lf 10773348923200854310916) (lf 8855419039062914973748) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1459208065340948484) (lf 134700107235348) (lf 1459208065340948484) (lf 1459208065340948484)) (node (lf 130307900334283) (lf 8781541988576371720240) (lf 130307900334283) (lf 130307900334283)) (lf 3539301))) (node (node (node (lf 1237127) (lf 1116992772206690358) (lf 1237127) (lf 1237127)) (node (lf 1062946280693907620) (lf 15034024032) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 16040714443) (lf 1103512764549021776) (lf 16040714443) (lf 16040714443)) (lf 2023543)) (node (node (lf 14027202705) (lf 98966247473176) (lf 14027202705) (lf 14027202705)) (node (lf 1499315) (lf 125358956118106) (lf 1499315) (lf 1499315)) (node (lf 1794139) (lf 7305604284502109274124) (lf 1794139) (lf 1794139)) (lf 3178765)) (node (node (lf 10404368998033136959498) (lf 11543756844) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 12752142490) (lf 1035953267077333092) (lf 12752142490) (lf 12752142490)) (node (lf 57731139018789) (lf 909809594007109654) (lf 57731139018789) (lf 57731139018789)) (lf 3375425)) (node (node (lf 125906229436549) (lf 12214435894) (lf 125906229436549) (lf 125906229436549)) (node (lf 98531217821735768159698950) (lf 1103478676735262756) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15906676909) (lf 8781541996272953114686) (lf 15906676909) (lf 15906676909)) (lf 3375473)))) (node (node (node (node (lf 155655) (lf 3416479) (lf 155655) (lf 155655)) (node (lf 11208532105) (lf 1008906380545622070) (lf 11208532105) (lf 11208532105)) (node (lf 936859236700815496) (lf 1103496269324222506) (lf 936859236700815496) (lf 936859236700815496)) (lf 1080995317913796782)) (node (node (lf 1155085) (lf 131948912148491) (lf 1155085) (lf 1155085)) (node (lf 12819226795) (lf 1053968770064531558) (lf 12819226795) (lf 12819226795)) (node (lf 1080978823360086160) (lf 828744803935240200) (lf 1080978823360086160) (lf 1080978823360086160)) (lf 1693419988264484952)) (node (node (lf 10182836929063844724740) (lf 8043744270026546003992) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 11437512780695877238806) (lf 15436071014) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 69825498701911) (lf 936825695286984716) (lf 69825498701911) (lf 69825498701911)) (lf 3277079)) (node (node (lf 1581201) (lf 8486322028001467220020) (lf 1581201) (lf 1581201)) (node (lf 21475369022) (lf 1103489669972656136) (lf 21475369022) (lf 21475369022)) (node (lf 108203214782563847118798886) (lf 765703203097755686) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3244363))) (node (node (node (lf 1597587) (lf 1080947482513244184) (lf 1597587) (lf 1597587)) (node (lf 90068884478223274941366282) (lf 109964048711744) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 128657491845314) (lf 134703463465030) (lf 128657491845314) (lf 128657491845314)) (lf 141303419363505)) (node (node (lf 385055) (lf 16107044875) (lf 385055) (lf 385055)) (node (lf 11216124826914795126800) (lf 16107044940) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 52232775720983) (lf 101164197412872) (lf 52232775720983) (lf 52232775720983)) (lf 1720444884026638398)) (node (node (lf 84023517546408279781031942) (lf 8412526040109193527340) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 9076653869361651925142) (lf 1026938371241181270) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 122610177982670) (lf 765693306419363860) (lf 122610177982670) (lf 122610177982670)) (lf 3326247)) (node (node (lf 15235063971) (lf 119858847760436) (lf 15235063971) (lf 15235063971)) (node (lf 13356277955) (lf 134699570364428) (lf 13356277955) (lf 13356277955)) (node (lf 66528037642343) (lf 91266445148198) (lf 66528037642343) (lf 66528037642343)) (lf 3162463))) (node (node (node (lf 11074084997) (lf 1080962875676033076) (lf 11074084997) (lf 11074084997)) (node (lf 26941055082509) (lf 8634058116775067467840) (lf 26941055082509) (lf 26941055082509)) (node (lf 5302214727) (lf 134703462678598) (lf 5302214727) (lf 5302214727)) (lf 2007251)) (node (node (lf 5435957257) (lf 1080989263955099748) (lf 5435957257) (lf 5435957257)) (node (lf 16174817457) (lf 1117019159478976588) (lf 16174817457) (lf 16174817457)) (node (lf 1108003719927611542) (lf 7010429357724455305228) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3326211)) (node (node (lf 1261056275853262856) (lf 109962706534444) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 16711622837) (lf 8634112174264247173210) (lf 16711622837) (lf 16711622837)) (node (lf 7181459523) (lf 8781415873493153955862) (lf 7181459523) (lf 7181459523)) (lf 3391797)) (node (node (lf 15369281699) (lf 9150611980239078457396) (lf 15369281699) (lf 15369281699)) (node (lf 125907571876035) (lf 1103473178237517846) (lf 125907571876035) (lf 125907571876035)) (node (lf 131407411765419) (lf 104465953521726) (lf 131407411765419) (lf 131407411765419)) (lf 3178857))) (node (node (node (lf 9739988966106397196292) (lf 12885426187) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1433647) (lf 16107765872) (lf 1433647) (lf 1433647)) (node (lf 8781650092566125297862) (lf 134706147213416) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 8121147447)) (node (node (lf 5570207763) (lf 963880281621315608) (lf 5570207763) (lf 5570207763)) (node (lf 1466515) (lf 136354072559706) (lf 1466515) (lf 1466515)) (node (lf 6107521051) (lf 738667311682322444) (lf 6107521051) (lf 6107521051)) (lf 3293453)) (node (node (lf 14698111123) (lf 8486484153190006341676) (lf 14698111123) (lf 14698111123)) (node (lf 1564735) (lf 1117018060370149476) (lf 1564735) (lf 1564735)) (node (lf 1603338648727093284) (lf 8781650060673777647638) (lf 1603338648727093284) (lf 1603338648727093284)) (lf 3506497)) (node (node (lf 56628540203047) (lf 123157516910646) (lf 56628540203047) (lf 56628540203047)) (node (lf 118211393167559) (lf 1103492970386636836) (lf 118211393167559) (lf 118211393167559)) (node (lf 69826572574827) (lf 107759119564868) (lf 69826572574827) (lf 69826572574827)) (lf 3482023)))) (node (node (node (node (lf 286739) (lf 3441023) (lf 286739) (lf 286739)) (node (lf 12416589989) (lf 1026920779055136822) (lf 12416589989) (lf 12416589989)) (node (lf 1663051) (lf 134702523875376) (lf 1663051) (lf 1663051)) (lf 1076488969238724782)) (node (node (lf 9887797121270128132100) (lf 14630469643) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 16040583343) (lf 1080992566852059242) (lf 16040583343) (lf 16040583343)) (node (lf 1728595) (lf 6051225685288554807304) (lf 1728595) (lf 1728595)) (lf 140754200477940)) (node (node (lf 10268876933) (lf 8265123213309972791320) (lf 10268876933) (lf 10268876933)) (node (lf 105015777091751) (lf 136355548954736) (lf 105015777091751) (lf 105015777091751)) (node (lf 69825364451407) (lf 6272568606372032331796) (lf 69825364451407) (lf 69825364451407)) (lf 3162395)) (node (node (lf 15100747921) (lf 8412580087702768582708) (lf 15100747921) (lf 15100747921)) (node (lf 141300197744825) (lf 134699301928968) (lf 141300197744825) (lf 141300197744825)) (node (lf 135805726941383) (lf 855785095410728998) (lf 135805726941383) (lf 135805726941383)) (lf 3244369))) (node (node (node (lf 872488965) (lf 819749693805658123) (lf 872488965) (lf 872488965)) (node (lf 129204361732267) (lf 105561572606016) (lf 129204361732267) (lf 129204361732267)) (node (lf 44535388921869) (lf 134705074077790) (lf 44535388921869) (lf 44535388921869)) (lf 1153054011731837136)) (node (node (lf 1187975) (lf 1106046) (lf 1187975) (lf 1187975)) (node (lf 106114751783085) (lf 1117010363385823308) (lf 106114751783085) (lf 106114751783085)) (node (lf 103367511432038939215151126) (lf 891787499989942280) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 17248952545)) (node (node (lf 118209782145171) (lf 8412535047308448284716) (lf 118209782145171) (lf 118209782145171)) (node (lf 106115288719541) (lf 1117010363788755030) (lf 106115288719541) (lf 106115288719541)) (node (lf 53332690018385) (lf 909808494495481876) (lf 53332690018385) (lf 53332690018385)) (lf 3260715)) (node (node (lf 12013887651) (lf 128654940913716) (lf 12013887651) (lf 12013887651)) (node (lf 13624729795) (lf 1103473178103300116) (lf 13624729795) (lf 13624729795)) (node (lf 1621361844068098150) (lf 792726999885283370) (lf 1621361844068098150) (lf 1621361844068098150)) (lf 3318163))) (node (node (node (lf 11074183301) (lf 12214919222) (lf 11074183301) (lf 11074183301)) (node (lf 97318390292645) (lf 9150611986836148224064) (lf 97318390292645) (lf 97318390292645)) (node (lf 7449731143) (lf 1103496271471706186) (lf 7449731143) (lf 7449731143)) (lf 2023603)) (node (node (lf 1187981) (lf 1080992560946429963) (lf 1187981) (lf 1187981)) (node (lf 1466419) (lf 123159664394326) (lf 1466419) (lf 1466419)) (node (lf 53332287348761) (lf 7674512144379207122956) (lf 53332287348761) (lf 53332287348761)) (lf 3547567)) (node (node (lf 10268893321) (lf 117659287601196) (lf 10268893321) (lf 10268893321)) (node (lf 136902151184537) (lf 1080983765792981082) (lf 136902151184537) (lf 136902151184537)) (node (lf 15369789635) (lf 999900282413105174) (lf 15369789635) (lf 15369789635)) (lf 3359031)) (node (node (lf 11611185285) (lf 1035926878798266420) (lf 11611185285) (lf 11611185285)) (node (lf 1026930679425286276) (lf 1103489670912180246) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1071986469458493610) (lf 111063023288394) (lf 1071986469458493610) (lf 1071986469458493610)) (lf 3359083))) (node (node (node (lf 1188963496839159814) (lf 117661167050838) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 7449485359) (lf 1008923977697722454) (lf 7449485359) (lf 7449485359)) (node (lf 12396644407632502292496) (lf 5682263782215928414216) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 7986798679)) (node (node (lf 12013707411) (lf 1117002668952191000) (lf 12013707411) (lf 12013707411)) (node (lf 169328347856916) (lf 128657893703776) (lf 169328347856916) (lf 169328347856916)) (node (lf 122610245001371) (lf 765688909446594572) (lf 122610245001371) (lf 122610245001371)) (lf 3244303)) (node (node (lf 1269901) (lf 1008900882987483180) (lf 1269901) (lf 1269901)) (node (lf 69823350956063) (lf 1117019159881777254) (lf 69823350956063) (lf 69823350956063)) (node (lf 1099008066820260004) (lf 6494019610548032061466) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3195205)) (node (node (lf 10847144912193109417990) (lf 131953610063926) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 127008023044291) (lf 134701181108260) (lf 127008023044291) (lf 127008023044291)) (node (lf 69826438324303) (lf 108858631192646) (lf 69826438324303) (lf 69826438324303)) (lf 3473779)))) (node (node (node (node (lf 1106053) (lf 774702707851493400) (lf 1106053) (lf 1106053)) (node (lf 828759099600830600) (lf 109964048302144) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 99739700883462732043010058) (lf 1103492971191943216) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 62129856716849)) (node (node (lf 139275) (lf 15301640199) (lf 139275) (lf 139275)) (node (lf 62125695688749) (lf 131954818138224) (lf 62125695688749) (lf 62125695688749)) (node (lf 14698602707) (lf 828753600028393480) (lf 14698602707) (lf 14698602707)) (lf 2105589)) (node (node (lf 1237015) (lf 8486529178191163850776) (lf 1237015) (lf 1237015)) (node (lf 135802102669479) (lf 8486484176279750525014) (lf 135802102669479) (lf 135802102669479)) (node (lf 123710025195735) (lf 7231799298206673846292) (lf 123710025195735) (lf 123710025195735)) (lf 3293467)) (node (node (lf 2617548835) (lf 981894682009878580) (lf 2617548835) (lf 2617548835)) (node (lf 17248559281) (lf 1103463281961631756) (lf 17248559281) (lf 17248559281)) (node (lf 1108016365720846534) (lf 936849888703545382) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3342675))) (node (node (node (lf 1409392645) (lf 11543085067) (lf 1409392645) (lf 1409392645)) (node (lf 11745452195) (lf 125357211287616) (lf 11745452195) (lf 11745452195)) (node (lf 44535388872717) (lf 1103503967247908926) (lf 44535388872717) (lf 44535388872717)) (lf 1153054011731607728)) (node (node (lf 1695879) (lf 1117010364392734806) (lf 1695879) (lf 1695879)) (node (lf 132504104607919) (lf 119855223881804) (lf 132504104607919) (lf 132504104607919)) (node (lf 118211661586583) (lf 1071931485487693832) (lf 118211661586583) (lf 118211661586583)) (lf 3162371)) (node (node (lf 963870386017198214) (lf 8043645201829859950636) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 12953526455) (lf 8855446081551400173658) (lf 12953526455) (lf 12953526455)) (node (lf 17248821457) (lf 6125057705276382412822) (lf 17248821457) (lf 17248821457)) (lf 3457325)) (node (node (lf 55528894275619) (lf 8855401024664405458996) (lf 55528894275619) (lf 55528894275619)) (node (lf 15235375299) (lf 1103489670777962516) (lf 15235375299) (lf 15235375299)) (node (lf 1630363545429098538) (lf 93465468403754) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 3375461))) (node (node (node (lf 188423) (lf 1026920779659116598) (lf 188423) (lf 188423)) (node (lf 130303739125901) (lf 136352864600140) (lf 130303739125901) (lf 130303739125901)) (node (lf 14966989007) (lf 1103512764146368586) (lf 14966989007) (lf 14966989007)) (lf 1108019663920054450)) (node (node (lf 11879456905) (lf 131949851967499) (lf 11879456905) (lf 11879456905)) (node (lf 12282405043) (lf 131955757547606) (lf 12282405043) (lf 12282405043)) (node (lf 1549291054346977304) (lf 8781316788803793485836) (lf 1549291054346977304) (lf 1549291054346977304)) (lf 3227913)) (node (node (lf 12416393353) (lf 126455380754476) (lf 12416393353) (lf 12416393353)) (node (lf 12819259547) (lf 8855473106447699329120) (lf 12819259547) (lf 12819259547)) (node (lf 15504007331) (lf 855766399552307222) (lf 15504007331) (lf 15504007331)) (lf 3277119)) (node (node (lf 15369281669) (lf 109963377213494) (lf 15369281669) (lf 15369281669)) (node (lf 12027664488512300269574) (lf 1103512760656707606) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 15906726117) (lf 12348883032) (lf 15906726117) (lf 15906726117)) (lf 3162479))) (node (node (node (lf 10268844169) (lf 131954818211952) (lf 10268844169) (lf 10268844169)) (node (lf 4228243495) (lf 1117012567778066522) (lf 4228243495) (lf 4228243495)) (node (lf 132505178595529) (lf 7010429355525432049672) (lf 132505178595529) (lf 132505178595529)) (lf 16712130775)) (node (node (lf 14161207443) (lf 119856968712216) (lf 14161207443) (lf 14161207443)) (node (lf 1098979476296319140) (lf 126459138850916) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 120410617757850) (lf 1071957875780075532) (lf 120410617757850) (lf 120410617757850)) (lf 3490065)) (node (node (lf 4228112411) (lf 9150620983040286703660) (lf 4228112411) (lf 4228112411)) (node (lf 11732696719070564040734) (lf 1103458883646619656) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 1892455) (lf 7453277323980437848090) (lf 1892455) (lf 1892455)) (lf 3162439)) (node (node (lf 12282355879) (lf 8486466144289054965814) (lf 12282355879) (lf 12282355879)) (node (lf 8486466154191170060422) (lf 1103490771497566246) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 132507192090855) (lf 111057654448202) (lf 132507192090855) (lf 132507192090855)) (lf 3408249))))) (node (node (node (node (node (lf 155653) (lf 3539321) (lf 155653) (lf 155653)) (node (lf 8486322024707295297670) (lf 8412724203990356328502) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 114912455598217) (lf 1103478677137915946) (lf 114912455598217) (lf 114912455598217)) (node (lf 131407411994831) (lf 1071978764487688286) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 221195) (lf 119852807847943) (lf 221195) (lf 221195)) (node (lf 12819243183) (lf 1080989268317175908) (lf 12819243183) (lf 12819243183)) (node (lf 132506252353681) (lf 6124994647185017716744) (lf 132506252353681) (lf 132506252353681)) (lf 1117028512710705334)) (node (node (lf 29138736029715) (lf 131951596797976) (lf 29138736029715) (lf 29138736029715)) (node (lf 34638307581975) (lf 128658296356966) (lf 34638307581975) (lf 34638307581975)) (node (lf 1826911) (lf 8191264172823892541452) (lf 1826911) (lf 1826911)) (lf 3162391)) (node (node (lf 1253521) (lf 7896026217641687826484) (lf 1253521) (lf 1253521)) (node (lf 105565935550638) (lf 1103478674856214536) (lf 105565935550638) (lf 105565935550638)) (node (lf 61029808365607) (lf 1071957877390688292) (lf 61029808365607) (lf 61029808365607)) (lf 3342663))) (node (node (node (lf 1335431) (lf 963853892201398296) (lf 1335431) (lf 1335431)) (node (lf 101166882259080) (lf 1053952276853243968) (lf 101166882259080) (lf 101166882259080)) (node (lf 119860593516738) (lf 1103512762401538096) (lf 119860593516738) (lf 119860593516738)) (lf 1657386792259289136)) (node (node (lf 253963) (lf 15704342539) (lf 253963) (lf 253963)) (node (lf 62126769446929) (lf 15301640268) (lf 62126769446929) (lf 62126769446929)) (node (lf 1761367) (lf 792708307113869320) (lf 1761367) (lf 1761367)) (lf 1720444884563640414)) (node (node (lf 84023517438318590189256710) (lf 900818893063749676) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 135802505322647) (lf 8855446079352376918102) (lf 135802505322647) (lf 135802505322647)) (node (lf 123160269373654) (lf 6272586620770541846548) (lf 123160269373654) (lf 123160269373654)) (lf 3227943)) (node (node (lf 11208532131) (lf 963869282075770932) (lf 11208532131) (lf 11208532131)) (node (lf 5570601027) (lf 1103490769752735756) (lf 5570601027) (lf 5570601027)) (node (lf 9076870067985174806694) (lf 8781505954281794551846) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3227993))) (node (node (node (lf 4630814725) (lf 109963243479092) (lf 4630814725) (lf 4630814725)) (node (lf 26941055131685) (lf 12885934144) (lf 26941055131685) (lf 26941055131685)) (node (lf 5436465223) (lf 1103512763743715396) (lf 5436465223) (lf 5436465223)) (lf 1666396739890462770)) (node (node (lf 3288473613) (lf 1053965465221333003) (lf 3288473613) (lf 3288473613)) (node (lf 132504104607917) (lf 1080989262411497548) (lf 132504104607917) (lf 132504104607917)) (node (lf 1108007568553951430) (lf 6272559594774731063308) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 3260675)) (node (node (lf 48929945346057) (lf 981894681473007660) (lf 48929945346057) (lf 48929945346057)) (node (lf 12953526453) (lf 8855464095949909688410) (lf 12953526453) (lf 12953526453)) (node (lf 7181492323) (lf 747680008495218710) (lf 7181492323) (lf 7181492323)) (lf 3309873)) (node (node (lf 10773348927598900822020) (lf 1008905281033994292) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 11953940561512599404548) (lf 1103503964429336596) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 130307900137643) (lf 96764003287088) (lf 130307900137643) (lf 130307900137643)) (lf 3359079))) (node (node (node (lf 1368199) (lf 100064618856502) (lf 1368199) (lf 1368199)) (node (lf 1062946280693907596) (lf 15302459492) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 14966972615) (lf 16442523736) (lf 14966972615) (lf 14966972615)) (lf 8523817079)) (node (node (lf 1204243) (lf 100065759117336) (lf 1204243) (lf 1204243)) (node (lf 12282388643) (lf 126458467762266) (lf 12282388643) (lf 12282388643)) (node (lf 6376087635) (lf 7453178237092054122508) (lf 6376087635) (lf 6376087635)) (lf 3195149)) (node (node (lf 1270064574753816586) (lf 8043744281021662281772) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 12752076954) (lf 1053967665586847844) (lf 12752076954) (lf 12752076954)) (node (lf 1603338648727339076) (lf 936831191771381782) (lf 1603338648727339076) (lf 1603338648727339076)) (lf 3408193)) (node (node (lf 8412526040113556504708) (lf 1026920777310109750) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 113812943986883) (lf 134702523777060) (lf 113812943986883) (lf 113812943986883)) (node (lf 1080994218402152620) (lf 909831584239665214) (lf 1080994218402152620) (lf 1080994218402152620)) (lf 3408241)))) (node (node (node (node (lf 155659) (lf 3359103) (lf 155659) (lf 155659)) (node (lf 12416589991) (lf 8486529194683838267446) (lf 12416589991) (lf 12416589991)) (node (lf 110514207752328) (lf 134701583630378) (lf 110514207752328) (lf 110514207752328)) (lf 8855513644349823500462)) (node (node (lf 9887652990688889487364) (lf 8456339467) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 16040452267) (lf 1080990367828803686) (lf 16040452267) (lf 16040452267)) (node (lf 1080987069898670224) (lf 7010438362724686807048) (lf 1080987069898670224) (lf 1080987069898670224)) (lf 206716307161192)) (node (node (lf 10268876947) (lf 8265105198911463276568) (lf 10268876947) (lf 10268876947)) (node (lf 105015777091763) (lf 131957099724906) (lf 105015777091763) (lf 105015777091763)) (node (lf 69825498701855) (lf 76972793987084) (lf 69825498701855) (lf 69825498701855)) (lf 3293463)) (node (node (lf 1843345) (lf 900825490670485556) (lf 1843345) (lf 1843345)) (node (lf 21475369008) (lf 1103490769484300296) (lf 21475369008) (lf 21475369008)) (node (lf 131407143526599) (lf 8781415882289246978086) (lf 131407143526599) (lf 131407143526599)) (lf 3342667))) (node (node (node (lf 1597603) (lf 1116976279532273688) (lf 1597603) (lf 1597603)) (node (lf 10994736874783114616842) (lf 12885524544) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 1053962173398212802) (lf 134703731900490) (lf 1053962173398212802) (lf 1053962173398212802)) (lf 132507191877809)) (node (node (lf 647199) (lf 16643981319) (lf 647199) (lf 647199)) (node (lf 11216124835161333678096) (lf 16643981388) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 48934106488855) (lf 1071957875511640072) (lf 48934106488855) (lf 48934106488855)) (lf 17249018097)) (node (node (lf 100615582834835) (lf 100067101294636) (lf 100615582834835) (lf 100615582834835)) (node (lf 9076626847213796245654) (lf 1035945570495938646) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1843297) (lf 101165002588180) (lf 1843297) (lf 1843297)) (lf 3162411)) (node (node (lf 11476983971) (lf 123157382692916) (lf 11476983971) (lf 11476983971)) (node (lf 13624713411) (lf 134699570495500) (lf 13624713411) (lf 13624713411)) (node (lf 66528037642341) (lf 999890383721447462) (lf 66528037642341) (lf 66528037642341)) (lf 3211615))) (node (node (node (lf 13221568645) (lf 1080962874132037643) (lf 13221568645) (lf 13221568645)) (node (lf 1351106279510458404) (lf 1008911878103760960) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 6375989323) (lf 1103503967784779846) (lf 6375989323) (lf 6375989323)) (lf 2007219)) (node (node (lf 5436219409) (lf 1080989262411497483) (lf 5436219409) (lf 5436219409)) (node (lf 16174686353) (lf 1117024657037197388) (lf 16174686353) (lf 16174686353)) (node (lf 1108007568553853078) (lf 7231790286609372577804) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 3449251)) (node (node (lf 10268893333) (lf 11543347244) (lf 10268893333) (lf 10268893333)) (node (lf 136901614280857) (lf 8855473103149164445786) (lf 136901614280857) (lf 136901614280857)) (node (lf 106993846205060452603936802) (lf 792716003695263766) (lf 106993846205060452603936802) (lf 106993846205060452603936802)) (lf 3424565)) (node (node (lf 125905692565667) (lf 1026919679543509044) (lf 125905692565667) (lf 125905692565667)) (node (lf 125907571875973) (lf 1103478675795738646) (lf 125907571875973) (lf 125907571875973)) (node (lf 129207851638955) (lf 1071964475802632260) (lf 129207851638955) (lf 129207851638955)) (lf 3228009))) (node (node (node (lf 9739988966106397196292) (lf 963875882433953856) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 3288719403) (lf 16644636792) (lf 3288719403) (lf 3288719403)) (node (lf 1712209) (lf 5460866824533992112136) (lf 1712209) (lf 1712209)) (lf 8523800679)) (node (node (lf 1812127763) (lf 1008916277895102488) (lf 1812127763) (lf 1812127763)) (node (lf 1482805) (lf 14630764634) (lf 1482805) (lf 1482805)) (node (lf 52232909840411) (lf 828753600296828940) (lf 52232909840411) (lf 52232909840411)) (lf 3326221)) (node (node (lf 1794203) (lf 8634058105779951190060) (lf 1794203) (lf 1794203)) (node (lf 35738356211743) (lf 9150639029324633423974) (lf 35738356211743) (lf 35738356211743)) (node (lf 125909316706469) (lf 1071939182069088278) (lf 125909316706469) (lf 125909316706469)) (lf 3522881)) (node (node (lf 10846928735012479320070) (lf 125356540198966) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 127007486189767) (lf 1103496268921569316) (lf 127007486189767) (lf 127007486189767)) (node (lf 69826572574823) (lf 1071964470836396100) (lf 69826572574823) (lf 69826572574823)) (lf 3359091)))) (node (node (node (node (lf 548883) (lf 3473791) (lf 548883) (lf 548883)) (node (lf 11879620745) (lf 8855473083357955145782) (lf 11879620745) (lf 11879620745)) (node (lf 58829040083011) (lf 1103486374122078256) (lf 58829040083011) (lf 58829040083011)) (lf 1974385)) (node (node (lf 11611021453) (lf 15033171975) (lf 11611021453) (lf 11611021453)) (node (lf 8781505959783715651750) (lf 1117021363871088746) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 6107619411) (lf 6125012661583527231496) (lf 6107619411) (lf 6107619411)) (lf 1153058410315284664)) (node (node (lf 12147957909) (lf 981868290106933272) (lf 12147957909) (lf 12147957909)) (node (lf 105015777091735) (lf 16107159664) (lf 105015777091735) (lf 105015777091735)) (node (lf 69825364418639) (lf 6493929535256949604372) (lf 69825364418639) (lf 69825364418639)) (lf 3195163)) (node (node (lf 15101075609) (lf 8486367063997741006900) (lf 15101075609) (lf 15101075609)) (node (lf 12953575601) (lf 1103503963624030216) (lf 12953575601) (lf 12953575601)) (node (lf 135805726941351) (lf 882806693175001126) (lf 135805726941351) (lf 135805726941351)) (lf 3342673))) (node (node (node (lf 1409359877) (lf 109962706608172) (lf 1409359877) (lf 1409359877)) (node (lf 11611234467) (lf 117660629778496) (lf 11611234467) (lf 11611234467)) (node (lf 5167996997) (lf 16443179112) (lf 5167996997) (lf 5167996997)) (lf 1153054011731837104)) (node (node (lf 1433745) (lf 1032203) (lf 1433745) (lf 1433745)) (node (lf 132503030849709) (lf 1035947767908483148) (lf 132503030849709) (lf 132503030849709)) (node (lf 103367511432038939215052822) (lf 909801897425715208) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 17248952513)) (node (node (lf 819738705199775878) (lf 8855256905078282829868) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 12416639157) (lf 8412724223781565628506) (lf 12416639157) (lf 12416639157)) (node (lf 6510288977) (lf 1071938082557329428) (lf 6510288977) (lf 6510288977)) (lf 3309867)) (node (node (lf 15235113123) (lf 131953475846196) (lf 15235113123) (lf 15235113123)) (node (lf 14161600707) (lf 1103475377126588436) (lf 14161600707) (lf 14161600707)) (node (lf 1925227) (lf 101166479114282) (lf 1925227) (lf 1925227)) (lf 3342687))) (node (node (node (lf 13221666949) (lf 12214255627) (lf 13221666949) (lf 13221666949)) (node (lf 97318390292621) (lf 1026926276613275712) (lf 97318390292621) (lf 97318390292621)) (node (lf 7449862223) (lf 134703731114058) (lf 7449862223) (lf 7449862223)) (lf 1859795)) (node (node (lf 11879456909) (lf 128651317035019) (lf 11879456909) (lf 11879456909)) (node (lf 3691421747) (lf 125358687682646) (lf 3691421747) (lf 3691421747)) (node (lf 66526426882073) (lf 666609716570521612) (lf 66526426882073) (lf 66526426882073)) (lf 3383707)) (node (node (lf 12416393367) (lf 119858310889516) (lf 12416393367) (lf 12416393367)) (node (lf 16711622809) (lf 1117012562812010586) (lf 16711622809) (lf 16711622809)) (node (lf 15369789603) (lf 7305766419586253045782) (lf 15369789603) (lf 15369789603)) (lf 3424567)) (node (node (lf 15369347237) (lf 9150666023434607001652) (lf 15369347237) (lf 15369347237)) (node (lf 125357547602052) (lf 1103490770423824406) (lf 125357547602052) (lf 125357547602052)) (node (lf 1062978719843958954) (lf 114361558171728) (lf 1062978719843958954) (lf 1062978719843958954)) (lf 3391851))) (node (node (node (lf 9731907717) (lf 125357748445284) (lf 9731907717) (lf 9731907717)) (node (lf 3154468903) (lf 117661166977110) (lf 3154468903) (lf 3154468903)) (node (lf 12396716465226540220432) (lf 6272559592575707807752) (lf 12396716465226540220432) (lf 12396716465226540220432)) (lf 7986798647)) (node (node (lf 14161191059) (lf 109961364357144) (lf 14161191059) (lf 14161191059)) (node (lf 169328347742228) (lf 131956428636256) (lf 169328347742228) (lf 169328347742228)) (node (lf 122060489244874) (lf 7453277316283856453644) (lf 122060489244874) (lf 122060489244874)) (lf 3260687)) (node (node (lf 1220749) (lf 8634103141776224976940) (lf 1220749) (lf 1220749)) (node (lf 69823216672815) (lf 9150666053121420951658) (lf 69823216672815) (lf 69823216672815)) (node (lf 1099004218327990436) (lf 7453250302382673575962) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3227973)) (node (node (lf 88859811120685952352403462) (lf 136351656640566) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 127008023109831) (lf 1103512761596231716) (lf 127008023109831) (lf 127008023109831)) (node (lf 110620845065368920025317422) (lf 999907975907491910) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 3539315)))) (node (node (node (node (lf 1204357) (lf 819738704125280280) (lf 1204357) (lf 1204357)) (node (lf 101166882275492) (lf 13423345728) (lf 101166882275492) (lf 101166882275492)) (node (lf 99740291179273090748661770) (lf 1103496269726875696) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 62129454063665)) (node (node (lf 139271) (lf 15301640203) (lf 139271) (lf 139271)) (node (lf 62126769446959) (lf 136352864649336) (lf 62126769446959) (lf 62126769446959)) (node (lf 14430134467) (lf 747672310840082440) (lf 14430134467) (lf 14430134467)) (lf 2105581)) (node (node (lf 30238247673875) (lf 8855464059666025971736) (lf 30238247673875) (lf 30238247673875)) (node (lf 135802102669463) (lf 8855419057754612645974) (lf 135802102669463) (lf 135802102669463)) (node (lf 123710025195727) (lf 7453160227091591118868) (lf 123710025195727) (lf 123710025195727)) (lf 3195173)) (node (node (lf 2885984291) (lf 1008916279774150708) (lf 2885984291) (lf 2885984291)) (node (lf 1153027620231119024) (lf 1103472078054785036) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1108016365720846502) (lf 101166210547750) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3359063))) (node (node (node (lf 2483134469) (lf 981879282806915079) (lf 2483134469) (lf 2483134469)) (node (lf 15772016811) (lf 126456722931776) (lf 15772016811) (lf 15772016811)) (node (lf 5436448781) (lf 134702925938750) (lf 5436448781) (lf 5436448781)) (lf 1153054011597390000)) (node (node (lf 1695919) (lf 117656804900950) (lf 1695919) (lf 1695919)) (node (lf 12953460909) (lf 1053965465221333068) (lf 12953460909) (lf 12953460909)) (node (lf 135804653068487) (lf 5534689831825006821388) (lf 135804653068487) (lf 135804653068487)) (lf 3187075)) (node (node (lf 963870385950048390) (lf 8412580083304722071596) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 136902151184567) (lf 9150593986731289870426) (lf 136902151184567) (lf 136902151184567)) (node (lf 140752589668560) (lf 6272640665065582018582) (lf 140752589668560) (lf 140752589668560)) (lf 3522861)) (node (node (lf 55528894341157) (lf 963869284760207412) (lf 55528894341157) (lf 55528894341157)) (node (lf 8338874188302428700867) (lf 1103490770289606676) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1630363545428901930) (lf 936849889374634032) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 3391845))) (node (node (node (lf 319495) (lf 1035927978913873974) (lf 319495) (lf 319495)) (node (lf 97318390243469) (lf 13422805068) (lf 97318390243469) (lf 97318390243469)) (node (lf 16040730831) (lf 134704133767248) (lf 16040730831) (lf 16040730831)) (lf 2040053)) (node (node (lf 14026940553) (lf 136348502573176) (lf 14026940553) (lf 14026940553)) (node (lf 1482931) (lf 136353804124246) (lf 1482931) (lf 1482931)) (node (lf 1549304248486510616) (lf 6493929530858903093260) (lf 1549304248486510616) (lf 1549304248486510616)) (lf 3260681)) (node (node (lf 828746454143238280) (lf 128654404042796) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 12819194011) (lf 1035951068054077536) (lf 12819194011) (lf 12819194011)) (node (lf 15772442819) (lf 8781505945485701529622) (lf 15772442819) (lf 15772442819)) (lf 3309887)) (node (node (lf 99517413499013) (lf 13423263798) (lf 99517413499013) (lf 99517413499013)) (node (lf 12027736546106338197510) (lf 134700510019610) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 15906726061) (lf 122058139566174) (lf 15906726061) (lf 15906726061)) (lf 3285391))) (node (node (node (lf 13490069641) (lf 136352864723064) (lf 13490069641) (lf 13490069641)) (node (lf 7449468967) (lf 119860190232666) (lf 7449468967) (lf 7449468967)) (node (lf 132506252353743) (lf 7453151213295266594824) (lf 132506252353743) (lf 132506252353743)) (lf 16712130743)) (node (node (lf 12013756563) (lf 123155503644696) (lf 12013756563) (lf 12013756563)) (node (lf 1098979476296319124) (lf 128658162139236) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 999919527894007962) (lf 7453367388276404027404) (lf 999919527894007962) (lf 999919527894007962)) (lf 3178773)) (node (node (lf 6375596059) (lf 9150666019036560490540) (lf 6375596059) (lf 6375596059)) (node (lf 12953575607) (lf 1103463281693196296) (lf 12953575607) (lf 12953575607)) (node (lf 57731273482279) (lf 101165405372442) (lf 57731273482279) (lf 57731273482279)) (lf 3211591)) (node (node (lf 15503581351) (lf 963870384271835190) (lf 15503581351) (lf 15503581351)) (node (lf 8486466157489704943750) (lf 1103496269055787046) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 132507192090831) (lf 1071967769371279434) (lf 132507192090831) (lf 132507192090831)) (lf 3424633))))) (node (node (node (node (node (lf 286725) (lf 3187075) (lf 286725) (lf 286725)) (node (lf 11879637157) (lf 8486511180285328752694) (lf 11879637157) (lf 11879637157)) (node (lf 114362699792580) (lf 134702523826218) (lf 114362699792580) (lf 114362699792580)) (lf 131407411994799)) (node (node (lf 352267) (lf 123151745384455) (lf 352267) (lf 352267)) (node (lf 16040468655) (lf 1117018065336205412) (lf 16040468655) (lf 16040468655)) (node (lf 1080987069898670280) (lf 6272568599774962565128) (lf 1080987069898670280) (lf 1080987069898670280)) (lf 2039929)) (node (node (lf 29138736029701) (lf 136349643374616) (lf 29138736029701) (lf 29138736029701)) (node (lf 11437512784544503578662) (lf 131956831289446) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 53332690034775) (lf 909804097522712588) (lf 53332690034775) (lf 53332690034775)) (lf 3211543)) (node (node (lf 1581209) (lf 8043600170231632674868) (lf 1581209) (lf 1581209)) (node (lf 1581121) (lf 134702523547656) (lf 1581121) (lf 1581121)) (node (lf 61029808136231) (lf 90166933520420) (lf 61029808136231) (lf 61029808136231)) (lf 3162443))) (node (node (node (lf 1597575) (lf 1026904286984699928) (lf 1597575) (lf 1597575)) (node (lf 1400875) (lf 1080973874617516096) (lf 1400875) (lf 1400875)) (node (lf 128656686538946) (lf 134702926594110) (lf 128656686538946) (lf 128656686538946)) (lf 132507192107217)) (node (node (lf 385035) (lf 16107044871) (lf 385035) (lf 385035)) (node (lf 11215908654132681342992) (lf 15435874380) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 52232775721043) (lf 8781442887394336833544) (lf 52232775721043) (lf 52232775721043)) (lf 1720444884563640382)) (node (node (lf 84023517546404981246148614) (lf 98967589650476) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 7010591510958326464662) (lf 9150593984532266614870) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 123160269373646) (lf 6493947549655459119124) (lf 123160269373646) (lf 123160269373646)) (lf 3260711)) (node (node (lf 11476967587) (lf 981883680853688372) (lf 11476967587) (lf 11476967587)) (node (lf 5033746499) (lf 1103492968776024076) (lf 5033746499) (lf 5033746499)) (node (lf 62129454243941) (lf 8191246172719034187814) (lf 62129454243941) (lf 62129454243941)) (lf 3277145))) (node (node (node (lf 9463472261) (lf 12080021515) (lf 9463472261) (lf 9463472261)) (node (lf 26941055131661) (lf 963875881829974080) (lf 26941055131661) (lf 26941055131661)) (node (lf 6376005711) (lf 1103492972668338246) (lf 6376005711) (lf 6376005711)) (lf 2023669)) (node (node (lf 5435957261) (lf 123153758814219) (lf 5435957261) (lf 5435957261)) (node (lf 132503030833297) (lf 1117018059967332428) (lf 132503030833297) (lf 132503030833297)) (node (lf 999917328870719638) (lf 6493920523659648335884) (lf 999917328870719638) (lf 999917328870719638)) (lf 3293443)) (node (node (lf 48929945329673) (lf 1035937877001551916) (lf 48929945329673) (lf 48929945329673)) (node (lf 106115288703129) (lf 9150612001129799385178) (lf 106115288703129) (lf 106115288703129)) (node (lf 6913024067) (lf 7674611229068567592982) (lf 6913024067) (lf 6913024067)) (lf 3326257)) (node (node (lf 11611185315) (lf 8486529193584326639668) (lf 11611185315) (lf 11611185315)) (node (lf 1459221259480481796) (lf 134700107366420) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 131407411962059) (lf 1071953475720118320) (lf 131407411962059) (lf 131407411962059)) (lf 3408231))) (node (node (node (lf 1630343) (lf 12885426183) (lf 1630343) (lf 1630343)) (node (lf 1062944631225090188) (lf 15436677222) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 16040714439) (lf 134706147213400) (lf 16040714439) (lf 16040714439)) (lf 8121147495)) (node (node (lf 1543675923) (lf 105563317338136) (lf 1543675923) (lf 1543675923)) (node (lf 12282388627) (lf 128657491050586) (lf 12282388627) (lf 12282388627)) (node (lf 6376087627) (lf 693631315408535564) (lf 6376087627) (lf 6376087627)) (lf 3244301)) (node (node (lf 10404368998033136959498) (lf 8634040091381441675308) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 11946770586) (lf 9150666049822886068324) (lf 11946770586) (lf 11946770586)) (node (lf 1603338648727339044) (lf 82470352125974) (lf 1603338648727339044) (lf 1603338648727339044)) (lf 3440961)) (node (node (lf 1368103) (lf 117659958689846) (lf 1368103) (lf 1368103)) (node (lf 118210990497987) (lf 1103489671851704356) (lf 118210990497987) (lf 118210990497987)) (node (lf 1957999) (lf 1071961172301643838) (lf 1957999) (lf 1957999)) (lf 3441009)))) (node (node (node (node (lf 286731) (lf 3383707) (lf 286731) (lf 286731)) (node (lf 11879637129) (lf 8634103147273783115830) (lf 11879637129) (lf 11879637129)) (node (lf 114362699792520) (lf 134701583761450) (lf 114362699792520) (lf 114362699792520)) (lf 1080995317913600174)) (node (node (lf 9887797105876965343236) (lf 14362402902) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 12819226791) (lf 1117019164847833190) (lf 12819226791) (lf 12819226791)) (node (lf 8855446076609906933904) (lf 7453160220494521352200) (lf 8855446076609906933904) (lf 8855446076609906933904)) (lf 206716307161176)) (node (node (lf 99516071190675) (lf 8855401009271242670104) (lf 99516071190675) (lf 99516071190675)) (node (lf 101717107957927) (lf 136355146301546) (lf 101717107957927) (lf 101717107957927)) (node (lf 52232909938767) (lf 6051207677487115059220) (lf 52232909938767) (lf 52232909938767)) (lf 3326231)) (node (node (lf 1843393) (lf 105565196386356) (lf 1843393) (lf 1843393)) (node (lf 106115691389105) (lf 1103492968507588616) (lf 106115691389105) (lf 106115691389105)) (node (lf 131407143526567) (lf 828759099599880230) (lf 131407143526567) (lf 131407143526567)) (lf 3178833))) (node (node (node (lf 873787397950718084) (lf 83571944439832) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 10994736874783047434250) (lf 963875879145537600) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 44535388921925) (lf 134704134553680) (lf 44535388921925) (lf 44535388921925)) (lf 132507057660081)) (node (node (lf 647215) (lf 16644104312) (lf 647215) (lf 647215)) (node (lf 11216124835161333661712) (lf 1032268) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 52232641372183) (lf 855758701897170952) (lf 52232641372183) (lf 52232641372183)) (lf 17249018081)) (node (node (lf 118207768879251) (lf 8043600165833586163756) (lf 118207768879251) (lf 118207768879251)) (node (lf 9076653869361651826838) (lf 9150639020528540401750) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6510338137) (lf 855765298966937620) (lf 6510338137) (lf 6510338137)) (lf 3195179)) (node (node (lf 12013854883) (lf 125356405981236) (lf 12013854883) (lf 12013854883)) (node (lf 14161584323) (lf 1103464382010146836) (lf 14161584323) (lf 14161584323)) (node (lf 1621357445551800420) (lf 8781650069469870669862) (lf 1621357445551800420) (lf 1621357445551800420)) (lf 3244383))) (node (node (node (lf 11074117765) (lf 98964502642699) (lf 11074117765) (lf 11074117765)) (node (lf 1351106279510458380) (lf 8634103152771341254720) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 7449731147) (lf 134703462809670) (lf 7449731147) (lf 7449731147)) (lf 2023651)) (node (node (lf 10035389090457605734408) (lf 125353386295396) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 132504104607889) (lf 136347898544204) (lf 132504104607889) (lf 132504104607889)) (node (lf 9076798001593970114710) (lf 7305577262904345001996) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3482023)) (node (node (lf 84122774184073) (lf 1008900880974053420) (lf 84122774184073) (lf 84122774184073)) (node (lf 12953526425) (lf 1035947769519194202) (lf 12953526425) (lf 12953526425)) (node (lf 15504023779) (lf 8781442895090918227990) (lf 15504023779) (lf 15504023779)) (lf 3473717)) (node (node (lf 125906229436579) (lf 8855473082258443518004) (lf 125906229436579) (lf 125906229436579)) (node (lf 125357748953282) (lf 134702523662358) (lf 125357748953282) (lf 125357748953282)) (node (lf 1071986469458690250) (lf 999907981276201030) (lf 1071986469458690250) (lf 1071986469458690250)) (lf 3309929))) (node (node (node (lf 1188959098322862084) (lf 1638535) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 3288719399) (lf 1638526) (lf 3288719399) (lf 3288719399)) (node (lf 62128917192781) (lf 630578720528236552) (lf 62128917192781) (lf 62128917192781)) (lf 8523800663)) (node (node (lf 10134659219) (lf 1035937875659374616) (lf 10134659219) (lf 10134659219)) (node (lf 29140480991253) (lf 125359358771296) (lf 29140480991253) (lf 29140480991253)) (node (lf 122610245066955) (lf 7453232280287582666764) (lf 122610245066955) (lf 122610245066955)) (lf 3162383)) (node (node (lf 14698111123) (lf 8855419034664868462636) (lf 14698111123) (lf 14698111123)) (node (lf 69823350956087) (lf 9150666050922397696102) (lf 69823350956087) (lf 69823350956087)) (node (lf 130307497435301) (lf 6494001596149522546714) (lf 130307497435301) (lf 130307497435301)) (lf 3547567)) (node (node (lf 10847144907794593103878) (lf 126456051843126) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 127008023060679) (lf 134701180977188) (lf 127008023060679) (lf 127008023060679)) (node (lf 69826438324327) (lf 1071964470836527172) (lf 69826438324327) (lf 69826438324327)) (lf 3391859)))) (node (node (node (node (lf 548899) (lf 3506559) (lf 548899) (lf 548899)) (node (lf 12416491657) (lf 1035927978309894198) (lf 12416491657) (lf 12416491657)) (node (lf 58829979623499) (lf 1103489672657010736) (lf 58829979623499) (lf 58829979623499)) (lf 62129856913489)) (node (node (lf 11610988677) (lf 15033491552) (lf 11610988677) (lf 11610988677)) (node (lf 1450033) (lf 128656283254890) (lf 1450033) (lf 1450033)) (node (lf 5839151171) (lf 6272586614173472079880) (lf 5839151171) (lf 5839151171)) (lf 136905708437688)) (node (node (lf 12147925125) (lf 8855446045267516456984) (lf 12147925125) (lf 12147925125)) (node (lf 135802505339063) (lf 16644030584) (lf 135802505339063) (lf 135802505339063)) (node (lf 69825364418591) (lf 828744804740546580) (lf 69825364418591) (lf 69825364418591)) (lf 3244315)) (node (node (lf 123158188458128) (lf 109963242995764) (lf 123158188458128) (lf 123158188458128)) (node (lf 17248559295) (lf 134699302060040) (lf 17248559295) (lf 17248559295)) (node (lf 131407143297191) (lf 891813892429758502) (lf 131407143297191) (lf 131407143297191)) (lf 3227987))) (node (node (node (lf 2483101701) (lf 11543085063) (lf 2483101701) (lf 2483101701)) (node (lf 129204227498147) (lf 119859653066816) (lf 129204227498147) (lf 129204227498147)) (node (lf 42336231399437) (lf 134706147819630) (lf 42336231399437) (lf 42336231399437)) (lf 1085498367919390896)) (node (node (lf 1695889) (lf 1035945571099918422) (lf 1695889) (lf 1695889)) (node (lf 12953460911) (lf 1053962166686400588) (lf 12953460911) (lf 12953460911)) (node (lf 122609976631495) (lf 74773770731528) (lf 122609976631495) (lf 122609976631495)) (lf 17248821441)) (node (node (lf 963853893275631750) (lf 900825490133614636) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 101717107974297) (lf 8486511200076538052698) (lf 101717107974297) (lf 101717107974297)) (node (lf 15101321425) (lf 6272586621870053474326) (lf 15101321425) (lf 15101321425)) (lf 3391789)) (node (node (lf 8338730055520019054755) (lf 136351522422836) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 15235342531) (lf 1103478675661520916) (lf 15235342531) (lf 15235342531)) (node (lf 61030076604459) (lf 1071957877793341482) (lf 61030076604459) (lf 61030076604459)) (lf 3514795))) (node (node (node (lf 13221798021) (lf 963870384875814966) (lf 13221798021) (lf 13221798021)) (node (lf 130304007577771) (lf 1638476) (lf 130304007577771) (lf 130304007577771)) (node (lf 14027448523) (lf 1103503968053215306) (lf 14027448523) (lf 14027448523)) (lf 1859763)) (node (node (lf 14026940557) (lf 1117024657037197319) (lf 14026940557) (lf 14026940557)) (node (lf 3557187619) (lf 126458199326806) (lf 3557187619) (lf 3557187619)) (node (lf 66526963769369) (lf 8191020978444014092300) (lf 66526963769369) (lf 66526963769369)) (lf 3178761)) (node (node (lf 10268876937) (lf 123156845821996) (lf 10268876937) (lf 10268876937)) (node (lf 9150449853405433594008) (lf 1026943868799320160) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 15772475619) (lf 855766398478565398) (lf 15772475619) (lf 15772475619)) (lf 3522871)) (node (node (lf 12148056197) (lf 105565330604086) (lf 12148056197) (lf 12148056197)) (node (lf 125357748953220) (lf 134700241453078) (lf 125357748953220) (lf 125357748953220)) (node (lf 1071985919098699946) (lf 1071971072872398928) (lf 1071985919098699946) (lf 1071985919098699946)) (lf 3441003))) (node (node (node (lf 10268778629) (lf 126457260073062) (lf 10268778629) (lf 10268778629)) (node (lf 4228243499) (lf 1008926176720978010) (lf 4228243499) (lf 4228243499)) (node (lf 12396716473473078771728) (lf 6493920521460625080328) (lf 12396716473473078771728) (lf 12396716473473078771728)) (lf 7986667575)) (node (node (lf 10403111059) (lf 10201169944) (lf 10403111059) (lf 10403111059)) (node (lf 101716973740181) (lf 136354475212896) (lf 101716973740181) (lf 101716973740181)) (node (lf 122060489244826) (lf 792710507210866700) (lf 122060489244826) (lf 122060489244826)) (lf 3293455)) (node (node (lf 10335977612) (lf 9150611975841031946284) (lf 10335977612) (lf 10335977612)) (node (lf 69823216672799) (lf 1117021358905032810) (lf 69823216672799) (lf 69823216672799)) (node (lf 9003074083391570215076) (lf 8781415875692177211418) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3260741)) (node (node (lf 12282290339) (lf 12214845494) (lf 12282290339) (lf 12282290339)) (node (lf 7896134315035445444742) (lf 134702523793446) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 110621361578709332567638062) (lf 8781650087062056714310) (lf 110621361578709332567638062) (lf 110621361578709332567638062)) (lf 3252619)))) (node (node (node (node (lf 1335429) (lf 109961364430872) (lf 1335429) (lf 1335429)) (node (lf 96768164659336) (lf 981894682815184960) (lf 96768164659336) (lf 96768164659336)) (node (lf 120410416439491) (lf 134701986283568) (lf 120410416439491) (lf 120410416439491)) (lf 1657386792662138960)) (node (node (lf 253969) (lf 15435874311) (lf 253969) (lf 253969)) (node (lf 35737416605713) (lf 14362001484) (lf 35737416605713) (lf 35737416605713)) (node (lf 14430134419) (lf 6494019600652427411464) (lf 14430134419) (lf 14430134419)) (lf 2007277)) (node (node (lf 30238650343447) (lf 9150611964845915668504) (lf 30238650343447) (lf 30238650343447)) (node (lf 105015642841239) (lf 9150566962934502342742) (lf 105015642841239) (lf 105015642841239)) (node (lf 123710025162959) (lf 675621314945531924) (lf 123710025162959) (lf 123710025162959)) (lf 3227941)) (node (node (lf 2886000675) (lf 1035937877538422836) (lf 2886000675) (lf 2886000675)) (node (lf 1597507) (lf 1103475376589717516) (lf 1597507) (lf 1597507)) (node (lf 1071983720075411622) (lf 999900283486847014) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3490135))) (node (node (node (lf 4630618117) (lf 1026915279751708683) (lf 4630618117) (lf 4630618117)) (node (lf 15771984035) (lf 128655746220096) (lf 15771984035) (lf 15771984035)) (node (lf 5167947789) (lf 1103496271069052996) (lf 5167947789) (lf 5167947789)) (lf 974947)) (node (node (lf 113261375783046) (lf 1053962166686400523) (lf 113261375783046) (lf 113261375783046)) (node (lf 11879686289) (lf 1117015860944044108) (lf 11879686289) (lf 11879686289)) (node (lf 122609976533143) (lf 5682263784414951669772) (lf 122609976533143) (lf 122609976533143)) (lf 3195139)) (node (node (lf 1253401) (lf 8855301941074556616748) (lf 1253401) (lf 1253401)) (node (lf 12416639129) (lf 1008926171754922074) (lf 12416639129) (lf 12416639129)) (node (lf 1859683) (lf 828753600967917590) (lf 1859683) (lf 1859683)) (lf 3178801)) (node (node (lf 55528894275589) (lf 8412697181293080428596) (lf 55528894275589) (lf 55528894275589)) (node (lf 1613893) (lf 1103492969312894996) (lf 1613893) (lf 1613893)) (node (lf 1630361895557480490) (lf 101166881767472) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 3424613))) (node (node (node (lf 581639) (lf 1080963975187660854) (lf 581639) (lf 581639)) (node (lf 130304007577741) (lf 14362935382) (lf 130304007577741) (lf 130304007577741)) (node (lf 13893198023) (lf 1103503968455868496) (lf 13893198023) (lf 13893198023)) (lf 2007269)) (node (node (lf 1450129) (lf 94568200896536) (lf 1450129) (lf 1450129)) (node (lf 12148170915) (lf 14362329174) (lf 12148170915) (lf 12148170915)) (node (lf 12691900407449987498008) (lf 7453160222693544607756) (lf 12691900407449987498008) (lf 12691900407449987498008)) (lf 3293449)) (node (node (lf 1269787) (lf 131952938975276) (lf 1269787) (lf 1269787)) (node (lf 12013887643) (lf 1080987064327864416) (lf 12013887643) (lf 12013887643)) (node (lf 15772442787) (lf 891795196571336726) (lf 15772442787) (lf 15772442787)) (lf 3326271)) (node (node (lf 125906229502117) (lf 1035937877672640566) (lf 125906229502117) (lf 125906229502117)) (node (lf 12027736550504384708614) (lf 1103473179177041956) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16175177957) (lf 130854232637544) (lf 16175177957) (lf 16175177957)) (lf 3309935))) (node (node (node (lf 13490135177) (lf 13422878846) (lf 13490135177) (lf 13490135177)) (node (lf 7449600047) (lf 1053965471529648224) (lf 7449600047) (lf 7449600047)) (node (lf 132506252353737) (lf 8781316786604770230280) (lf 132506252353737) (lf 132506252353737)) (lf 16577781975)) (node (node (lf 14161240211) (lf 125354526933016) (lf 14161240211) (lf 14161240211)) (node (lf 1098977826827436180) (lf 131956697071716) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 794715) (lf 7453376395475658784780) (lf 794715) (lf 794715)) (lf 3195157)) (node (node (lf 4228112407) (lf 7084369478396991160372) (lf 4228112407) (lf 4228112407)) (node (lf 12953575599) (lf 1103464381204840456) (lf 12953575599) (lf 12953575599)) (node (lf 61029942616135) (lf 828753601907441700) (lf 61029942616135) (lf 61029942616135)) (lf 3227975)) (node (node (lf 15503646887) (lf 8412697182392592056374) (lf 15503646887) (lf 15503646887)) (node (lf 114912455614661) (lf 134701315194918) (lf 114912455614661) (lf 114912455614661)) (node (lf 132507192090799) (lf 114356189331536) (lf 132507192090799) (lf 132507192090799)) (lf 3449251))))))
set_option maxRecDepth 524288 in
private def p34512 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3c341bd43fd80ce0ff277dc5270a523a7624d84fa8e333bec38c475d8f661d72392c27b00ba05ec1bc87251d391ca678287288e4b1c943fb87588f1b1d843c64713900e1c4a7b3c083018a092c01e808c83df1fdc404871f0e4a1d040e181ef0b4e0aaa7b2c065063204d27b1c02d07a93d8609681009ebf0fbc2654e35809a38d27aec28d0c253d6e5008a030b4e27fa37ac05d03dd02c637a80b09eb3090c7abc04701a202627aac0e31ea7116405f4f5181c63d3e22d80be9e9b00ac1ea4f4b856e02fa7a4c2b9017d1c0e3ee87029e8f186c23a4f4588fe18f27a1c77b0dad3d0638a877c9e7f0cfc1944f3d8b121fbc3e34ec19d8202c279dc2751d393ce63be878990121e2279bc281017d3cd606f80be8ddf016405886ef100e1b5c03780071d3d0b1e16380be9d8702c476181249e67019414180be9e6314b423b4f2f88c210a2796c3051d593cae01980909e531b6c3984f278192112c3614f25888601641d383dc9e4701641ee4f21819211442c186c29e3f1e3c23a4f1380b23c4a78ec0d704d11be637c80b09e371a8c1bd4f1981621bbc40386d700dd3c5e36d87928d8701643614f158dde02c2789c00700dd3a7e74f81ee9e1b3c3405847ef90161fbc322406b80b201aa788c6db0e8501ce02c807280d700dc0354f0f80b21fa2765c059007201b2756c0591d961ecc39481ed0026001c7564ecb80b21b7c3868eca9d833b040f94f0d8dea1d6e3ee875a9e171c2438b4eb1803202c475886be9e131ecc39a4f07850e184a3bac7f70ee91e163b087849e0b1ecc38d46f18de202c2759c0b11d660582781c2870c653c0677a838c9dff0164061808d00da3bf636d86e68453021c1144efb8fba1cca77cc7950ec21bb277bc7350f661baa77ac7fd0ecd399e332868c902f1c2439847fd8ffe1ff237bc6f701611e7e3cf87b7102d1cb63968e67054d3a3e74782f09de719bc28586a89de31504777c5a91c552036407880d1d211bfe37f88090db13bb622e80be9dd711a42934ee980c60c5409a4ee7845602c4758872e9dcb201c3964ee38fee1c9236dc7f70db53b6602e8ed89dc3016c0588ec302553b7e1788edd9d1e1a3276dc72f1d8e0aaa732c0491cc93b6601a806a8dcb20243724e999d320aaa76bce190f753b3e043805d033e3b3c11587231dab20243974ec19d821c9275ec0d701311dfe02e8ece8e43011c02481768d93115c21446bd8e421ca435e86c90dae1e0c75e46f38de602c2361c0b10dde1bcc35e86c30dae1dfc75ecebd00dd3b4e3fb877e9da31ca43d987829d9f067c0f74ecd874e12bc1f14ecb80d600140914ec9811a0a9c3728ec790121d02762c457017d3afe75f80b08e131fdc3844ec38e123b063fb86f29d7f1bd473081228e8b1b243a24ebd80120f72382c8070e091fa603580b10fd21b5a75dc7dd0e310f4e1ff83d29d533aa43904eb982f2048a75bc8070e411c5640487148ef7201c3bd416382c63ad60588eb38e2a3ac640486f09d5f03bc09a470b8e161f743934ead824601ac755c7051d53201c36b4ea790121bfa752c40309893a8e36487289d4320443eac80b0fa93a7e39480b10d921bda74ec19f03d93a6e1538e9981621cfc3f4c8070ddd1b3e36787e89d2f19943538e959c361a2a70fc1d915891d5e232852a8da7199470f41b18da61d5a0d7c1af0362196a36ac6d510193a4e098832c9d2319943544e8f8ff61d2e405874a9d17198474546cd8ffa1b343b383888dab1b543fc868e9d1b0a5c1c44e8b85b60bf219ec67d0cba1ac419e86949d13197435686929d0f19943474e85835200ba741c6710d510d3608a834c9d031d8c3a9c80f0ea50d3632e82dd069a0bf23a6c74d07161b343b34e7f901a203c3a44e7d85aa0bca73dc07f081d1fc609083088e231fc432246d18da21c4273cc65d0d2539de366875506111e76407879c9ceb0d8c1b282e904810b3e3ff874c85770b3c15d80be9ce706d414682409ce304842594e6f854a0e32736c28904811246352861f101a203c3f14487890e02dc2484e6b8ce20dbc1834acd86c60d9c0d38acb85160902564c4bf096e0402266c3b309992b1e22f83b308592b16330834505f52b0e5618ac50b4e16b45654ac5959a16a45644ac3958e2b142d58ac28d331abc34c4e6985561c84733c8070e7d399603080d902ae0202000c009000a000422284ad07b60494731c7811cc31f743854e5f85ba0bea0d5c0bb005d06a60d481ab0cb53976033845f07ed396e319863d050e396623480be9caf193c32a84c89cab116c2914e538d621a62728c6790d2d1eae40387aa9c9f197434c4e4d8a6e392e22d848e9c93037c1684e4788e61dec403878e9c8b0a1c30844cd88be1092263c4cd0ca2131a721c53b0d41390633081d90af138fe1d68e329c7b116403383ff07560fe271dc5371c73116c2934e3780c2116420183f89c6b018406e8405010138ce22b84249c63116420183f69c5f127424f86590c960bec0e7c1e3039e00ba716c66b09ae1a3a715c68d0ace38a63fd87bd90161ef2713c6590ca20cfc712c1ff0659388e2cb8e089c4311e424080be9c3f1a3470ec6a71c371fe470cc80f1019385e33484d50d1d3856328864b0d5e0d0c34a4e1395ea134456d4e118cd61a3a707c68f1c1b19041784e0b85421892704c1ad05120812703c2a10499) (ReplayFast.packedGroup 6 0x19242e7502f84721742816c23906c140ae0d38240a0530224043901ea04f1ff43eb5025857a0e72811c7fd0d1d408624280bea03f150c2df501d80ba1e0c7698ea30de6003c37a501b8112113c3db501981a602fa80bc6e50ef940561d3901387ba40467a1806e89e3119425b84f1031a148a807c0e11e9d403602d84af0fd6398c095500b80724026064806ea00f155c2e75005818a10dc01f8090a00700e41ee8f4300d94006684858719fd3ffe07b872e9ffb155c3074ffb8c2e15fc2fa4ff982a23c127fbc17f060a048a7fac49b0a3613d27cec3ab097e3e72375c275033e1baa7d1c5db1f453b6e122819d1db53fce02880989fe30e540cb4fef9f7208827f6c03700dd3c362af8f0c9fd716342c9865a9fd303bc25f81369fcf0a141684c8f991e050c65a43b5876e0ed432d4fe58f0a0f6a759c08704ee3aca7f1cea90de93f8618280e71e761c2c0914fdf80a23f7679583d087370e6c3504fdb87de24027ecc45907f13f5e12f80988e3303a438c4fd59cb614f27e9c3031e09205e40b822e9fa30b6c17d4fcf88ca0ff27e6c537032d3f2e019843b1f9301b47e3cefd011d3f16370879508ed3f0e74083888e33067c38c4fc18aa215c27d9cfb307093efe7518f3a8c63018c05f462f8c6218bc3504fbd84f21bca7ddc0ed02c13ede13b87131dca3edc009822e9f730354027825d01313ede0bd81609f6b0c0c1c24fb385c60d9a7d8c2851ea13ebe1d083da9f5b17f405f4fab8f9e1caa7d4c6cf0f313da60318f689f4f0c0c0f94fa584de160430c85f49cb30a4c72c4fa38aa217527d0c7010dcd3e7e2ab85a09f3b11941fb4f9b8876023a7ccc45907ed3e5e178874b0eca0e227cac1251cc21b127c9c45909113e4627d852a84c309843504f8f87560f42734c26f0b02186473486f49f1b12bc0954f1f8f6e3c7a7c5c02903c93e2608881c9005d3e1e0928f0b02cd1c0e38186c49f0b0eac1fe4eb187423ac2405c0c9048e202a7c1c4e302cd3e06252857b07f91c660b08719045d358e7548f3a9a3b34740a081471ac534ce36d806e9a3b34740a28d329e4703247914f29819209b41228f289eff198432e83568e5b1e5c3a446c1852618420f7c0e9033e01741368087048a1cb402087d9045607bc398871f1dc61b040e181c103da151c16a867507161d943de87ef074a15927bec45907f93dee2ee82629ef315047154f7785263dd623380be9db709b476d822a9ee7034c04c4f71852602fa794c19d006e08ac794806c9edf1774132472d810e09140ce872c9edb3ca403746eb84563c24375808c9eab1db41c54f2b87620ebc32d4f2782fa1eda791c61b089211d2790c29307093c563a987489dff1ab47274ed1865e04da767c2f91d9b014c08c4ec9818a09bc01e819b049607b43918ec18dca0232197c68306510c9e1938653065d3a7e0f9880f9da20f72405c0330119143e0c1850e8e5b09b4396480981063b22403c05d1d3d1ffe02e8ec08fef012408c47f581123c9a3f9c26f1e411af602f86bc8fdb032c23947eb889a3b323f0c0831dfd1f7e0338f548fbb111479147db81063caa3ecc2751d9d01be02c806e80e30164038406d80b201b20b0c08502c107b602e81ec8123020c04840938106024a115c0870455059e042816687bf017c1ef43dd80be0f72046c08301191076044841c87b7017c1ed43e380be0f8a1f0c05f07c107c602e81f083eb01740fa41f380ba07ca095c05b0255049602d8124824f016c093412980b604a2091c05b0245106e044841a811f020c047422f810e08ba116c0870459059604281648d27197434947d382aa3d92388c7ff0e211d563ff87548f7f1ffc3df473790161cda24cc7f709311b063fb86c08f9b1fdc3e647a58fee1e9238fc7f70e3d1c063fb87008f6f201c78a46bb900e1aea3c3c8070fb51dbe40387868edb1dbc3b647518ede1d4239ec76f0e79033e3db80ce8fa31fac3ec47c98fd61f223e0c7eb0f811e5e40787968f8b203c3e94761901e1f122a6c7610a991bee3b086fa8f9f1d843f047b98ec21f423dac7610f691ea63b087a88f2b1d843ca47798ec21de23d9c7b30fbd1ec63d987ce8d971f7436547a78fba1ec23cdc7dd0f4d1afe40486be8ee720243b9471d90121c72322c7f50c891e663f986448f2f1fb4322454d8f72153224cc79709311bee3cd84988d971e6424c40cf8df6033a00cc6cb00311b1e36380188d8b1b1400c46c18d82006235fc6bf00311aee35d80189e77017479d4eb981da016c75c46998cba1a62728c65d1ca1394e32e8e529c63019c7184e4d81c239322b9c65f0ae50bfe33082fe9c470194711420580ca08121fcc06707f104ee031813a827b018c09e408180c2020209cc063027104de03181368ae3197c2b845798cbe15e22bac65f0ae915de32f857685fb198417e43018cc20c0217dc66105f51a5e32e86968d2b197434a43fb80ce0fea1fbc06707ed3dae33c8e889cbf198472f4e5d87663972704c0651c113da61498eec826b018c0aa81349d5f018c0a68eae9e1b15740174f0580c604d239dc2510e9e1fac39d4ed981923b62397c06302a604d2349c67b0d2507be02e873103de1cba396c72d045d3b1e763872e8e6b02140bd80ed04f6067c11787350f661c6c0b04e558a6e3952287c50f1dc204ac289870d0eba0dea287c5110a1e)) (q (ReplayFast.packedGroup 6 0x368a3dfc7bf0fcd39de33c8d389c1f41843e14d8d9fc601ba6bdce190d4d35e62ef86a09ae7179c353474f8f821d3a6b7c67f1ebd35862278d5f8bf21ecc37b4d4b8a86159a3f8c6770fe135262259014836319ac0d84d479cee204a0d8c3090d1e06c44024d438cc21a823edc03300da3bf43ed4d3d8cf61a5269cc6b10d2934de0d981b50cb534ae32d81b506cd349e043826d0ded344e2c383e0996b41d42164c9f84f6060c3794c8981aa095404c4c778cda1a9a63ac38b14ab1d943b3874b0ffa383a479c04b01011bae63a81971e42322465a8ca306ae0b741b58385017202f4147828505160d9c0b8817302d20bfc09a81b9042e075c0e481d9005e12746938a550d6618d42ec84290992198c63b8b0f0dd623ca63bcc771de2299263bc8ef15161bae3758c9f18ed29566898a55161634ac5418d358b5a2a32695ce67100a1db41c58a2294ab199c5428d2b0d1a1fec40287bd0eda42041c58a549a57199c34686d30ff620142f687bd0eda42041c58a50950b16ac2d48a849a272c2458b866d1a25349e33f85590b39344e2bd8d12996b0d5c16e86610a6e14e41c280b9050a0a2c31d836702e205a417f81350372075c0e481d9005e127465a84cb0cc619fc689480d901a1fe2690ce031b56161c6f94d1d9c521a32689ca6d14ce29ac53285ab1ef132d624e84bd076e196a644cc7506ae0b740cb8cb50a6e0e1405c828b06ce05c40b482ff1912075c0e48ca7081d32d665a8cb9817a0e1265acca519020d9c0b8816905fe04d40eb81c9098e329e1f3802e994b018c6934ca38936411a650c5430ad13246219842f1999323e57385011551321e81385ba98ff1884367880098fb40e47084c75a13e065a375cc9f0dd6323c63e46eb993e321c3758c750b6e31fa375c1430dd5321e64385b71921327e68e8c9f0282051c6b485b71a91327e64f81451a2616dc6904c9f9a5616dc69a4c9d99aa051465e4c89842e0bfc8504c6f884a175a375cc6f193a32e46508cb5018a00ec12385b70dd531de6448c9f194e31dc6528ca30b6e050c4814d2780ce131a692c0e101a6334a691cd5f1ac216046a14d1b888a40441f04d158b6e3b6a688c4ed0835325e1238c9699bb09cc6c64c97811a3bdc1144c958b2e08120b2c16507220c0c8518165072242ac0cb4c7382f23eea638cf1708e905960ac816506b6022c0bb416598e231cc0b24c9380860422641c5b70bed320614580be98e704fc25280ed214d31c60b283910cb2194c0aa84c9099605640ad8c71051e3ed2638c35b02ee0ba4175835906b6019c232813f203209ac1428c71190600c40288c8119ba31cc64b8c951926039c0cf824504521cc4687c70102113376232813f216642bc2da8cdd1a4a3ca46914cdd819201b436c8ea71933039c0844c8180ce119480c826b00b635cc64c8d6f1a4e35e4043819f01ce01c436b8ee50d7608bc1d185b5215e35ea37fc0350dfe01b20f7c0e701da32fa0b2c3030722196432981550992132c033846502b205940f78c8119ba321614283849903194c32c81550996019c264846502b604fc80c8285191200d40b98d3901d201c437fc6ff021131c6027864d0cb2194c0d482eb190507be68a8cbd050a40620b2c3030cb2194c0aa84cb02b2056c09f90ad04d60a3c14581651a22344c63880c906060e447908d2100ce194c326865903de00c401b80391a1e346c0d483ab0e330bac01741ef80da1b5c75b877f0b02347a0b2c30302aa42b4145828f04d60e44790815b06b6059404f80c9190e320464290b50e31059617482eb06b60d64329865902aa132c264846502b2056c09f836b215a09ac1478177190600c40f78d4b190e34dc69e80e91a8e3b6429386d709c61c4c0b24d478a5a14dc6a3861b089234ee7e2806c83df196432984c90996320c09f90b503dd320e0338465005e0ecc85941ef8062013c69d87310db601b46408c8503de320a85bc0e902c934ee1179095033e34ea85ac6530cb2132c26484650b6a42bc859c1891df542c635f86d8a15f11941d98426a15b0e441c250ab860642a605a83849d833b0436c4ec380b63b0a853c17902c23c2c09250a580ae00ba851c2dd21430d5c84fc67b213b1abc73c509b8ab24266340865aa12f02dc05a860e9d8f09b41538ec704514256136819d048a08aa849c4530afe0f72848c61b0559423e07b813ca0d7117c835508d8cfa0ce434a508b8b7642261b5822706c1421e1ad8fb284bf097c06a8098a10b0df4841c2e306c1144e28985f30d4942062a08566a0ff162c3b087ba9f533ea4310507d86a2394a83dc11505f941e60e882faa0ef1ac43505075893613da839c5eb0d4d41c61458384a0df1764350506d81ae1232835c3b307f141a62b287bf0fad419e35686a087af177c31e43cf879e00841eb5065875a0f42831ce790c9e15ca830c75105e1417e0ef82fea0bb05b40bb505b8522184a82cc6b5059618d282bc1d90601415635b853c9fab037c7ea50538d661a82828c2d506de0c22827c6550ae615c402b83af07a1413611c83668b7b17ac2de504b8aa2173a824c36b06c5411e0b684f6a08b01fc20850438ee61e42820c7fb0d1d40fe35a86a0a07b15542a9802e858f022404385bc856b0ad4163503b8d1e40e677a838aa06f063405f424f8542093a81ac1d905f540ce1b5838aa063) (ReplayFast.packedGroup 6 0x19748ecc6af0d41475e24e802e9e033c0434751d58d6614f28e9c2c104d14746338836f0d4d473e0ff859ea39b19fc26251118a8a199c88851cb87760eb42b851c98b5646fc8ced19d1025471e32a864f09893a5e2f685ab1d2d47167478690a38716b431051bd8a9e46f28e0c7d50fca187a8dfc66d0bda1a928ddd1bb161946f633c859aa37717b458251b9931a0dbc4c051b78bd617bc54651b58bd617bc58351b389a2297a2d1c5a30ff546c601782eb235f127c32d4b238a222c8a78fc0cd1e3d419e32e9066a35b0b0c13450778cba41da8d5c38502b20cb28d4c5e916152036406868e9d2b17ac2d68e94a34f069c2bb51a5857a09a2543ca871525468e2f58e968dab1b547795115a22a38428d0c7d1102a1a9a8cfce1b1c2146763fe8e66a33717b463b5199852e09a28cbc1d50aed46560ea8578a3270a3431b5027a04e16f28c8c4d111f1463e146860e9bef169c6fb50d9819643620b0c27102c142f626b90bc9f13075c7c44eb382f63aca404c0c5101141fe2d3907ea16716a485951258cda44923c5c3a30f1542460669090993f017464f514588b614a268dc0cb1a3540360c0900c9ff7114c7fd4fe182fe3f82898c5dd22893fc606f8ff0812303a4898403d807a0242899c05d2265433e0be90ce9a27114c6894d358b5234d27cdc0c71f3546361428f349e8b1acc7a24fcb818e3f2a3f5c05f0fd5452622191489fc717747f1518b8b4e420264ac291192946261b78e829ff303dc7fc5057868a415a7ebc0d71fad461e16e8360a097176c8254d3d8d5e34f219bc115066d39ce2e48e72a30b171412d9183a2da45ec04c5181809e07928bfc429084e0ee4823517d843218da8bdc01f004245e612080bd084d45de2c386bca2eb05b427c517382da45c627b916f8cb20d9a8b6c0b5016e09040168426a2d711a48b4c28d017d459e0de8250a2cb0b8c194516386aa393a8b0c66f0d49457e7dd8eaea2bb404c0f8515b8cae16828acc5510bb615ca375c3910dd5455e16e8362a2ab0e841ef515388c60a342e5860c8d7b404c35e463b833e18ea8a8c6730cd219bc5b94a8f950e2a442f48a96950f17b42f58a8a950b169c2d68a8e95072a1c5428a828fc300cc3f04757896e1d5a8a7c65b1e5645362ad802e9d2b199474a86a4a2970eac7cc5149874610bc20d5147831240dc28f81369cdb06b4736452788c213cc2934ee981ee3ba288cc6b32231432601090c905b60462305c1a50409182630480bd0c15451611c8262a0ff150484085ed20fd410e21d803f088a0e848218faf0efa1dcc1e15043887600fc06384d30786410c239514389a6135457b50b38cce1504859868ca283225c268888ea223444434650db8b0e436a89fc6d50d4944f639186f4a27708a47848d26a273414c2455137830212bc092513585420e32899c087033e1afa898c03b021144be08487010e2d44b603380650cfe1682895c6d700d902461258090a25320043485127833607b2892c5ed0b11448e2f6836f18ed4486334868e8e9f067c403456b837a0bd43a7856a8eff09d43bf511f90d20a84454511d901a399a88dc71d0e8144662f086a0a22f05b486f51158ff61d2c73e511389e6325a0d1c1a303421e5a888c7970ff1443e3c08ed31cc21bcc0068124a21b153c2b9510b8caa193c265510984f63cb22d1c74b05e9167e2d1864f0b3d441e33286a4a20b066c8715103874e106a880c74b05e143fe2a085649f43023c7d08108a1fb176421350f3868243ca809c017000e404a87dc5df0ae143e61e287730db143de36b877b07b5405e80b808ea1eb178c350500380d61b5c0f587b69ffb019c030840e9f2f0b547cb4f118742400a702c72d05e137de70790809beb3c441554daf8176019c03185291b5e149a6a9c36b066122de45b83511aa5373e2d08ffd0b45354e45b80b306aa065a45bcdf5116d124633685ed092122de0318067098e01946ec8dcf1aa6367c25686970cf222dc2c18ddc9beb02ec03380630a52149c33d8daf8936132a6d6c1f50e1604aa6d3cdf51b5a369c2bf8dae9beb38146fa85811bed38162c185871c0943ce03280630cfa0b8c19650f186de3a0c877c38921db1db440c50eb80ca018c16d832ca1d3178c2bc50e780ce0194872c54f0b41438e13788068d7b1af437a50e18caa19640db50df85c60d8a86ec19b21b709f437a50d988e634ce6998792a1af011c06880808f17110c217841b07861dd43c550d588ce0fe2869c6050aae166a868c0b7016a184a64bc3ad0849058612390d102c200140098c96a1a31c6c75d8f090dd208a4003808ca19f13b40b34f1b830609fc78d4c9784da325a866c17901da04aa865c05b03021bda864c49d218f0eec32d50c5829a04da861c4f3099918ee13a81f48c6f18dc34e863aa18303ec25d813ca17f05fc09547d9811216dc0cf88070dea1f6439582a30f9e17d285ed0390d2142ee29e8ca51c4142e623185c70776109a85acae90a022aaa859c7fb0f7a1592857c6830cb542b635b86a09efb10347be8410a15719f41a08694a14f150c2b250a38d06132219bc3371d1542862dc8ea10d4941a6332868aa0c3153c2b850158ae615c402b90649fc7154411985d09f771a0c2624fb58a8641a42dc4f5f8bd215142dc4f2987960f340174ef7803a3d32778c36f07153b666c48d990b6e))) (q (q (ReplayFast.packedGroup 6 0x422494952ffa5fe0bcc989c50313454bfe4d682f385e649b69868af6a34f17ac33886a485e7493493681b30a0a469c179816d240e140c5548aaf1556278c95688130ffa38b40c388f685e749340b6926d240e469c96a8af315ea27ac16a81b315f214142f5910710221d2c17982f1020606e47b98575079a4b92936d2ff261a49b273ac3851ce94aae24d868325554c362818aaca4db4bfc57b51a782da177c98681b3234e1964936531188c2109a8d3c36706c60a2c8d3530f8a062a7a97fd24d02da06cc28292e5261a4bfc2818aa9129a2abc5168aab0cca17ac1509107102620543fe86cf0d1e14d431152ff82da4bfa986d2d50bbe43ec97383cd0796196417482eb03564c2e21384faa5ff2be444b895715e628e497f8af50bd60a8488390f1103227ac3b682e320920e220d9c16d036613e2984c50315514c1e2f582a125394c1680a904f09f54c0e40087c90b154c062a792f6a5ff177c913d2e7244e0ba41758f28a5df19fc97752fd87de103a97dc1f90b414ad60d392b4a5f3153c2ba52f787de47c297ac68125dd4bce2ef910ca5e3177c2bc52ef87de16827b9cf7302ed4bb62f5861ea34f469c12092eb803e00b41e852e9809a087a973d2d5159a15ca84cc65f0a9e4262972ca570a06298a971c1db0af14b864408503112d4b7e1509262990f321c34652dd8e760bc296dc4ff14c14b6657c84d712114b5e16a866b060d4b5632b855515954b4e08c92b8a5a3118429451b394c646cc53652cf8e320d82966c3f70b3d4b2e332866b0cce285a964c461255d4b1e2d0859b03fa183a962cacb02ee007c0c58098a587140c27f89a6a5831c641b152bf88d2148a95ec4d709a223aa95dc169159523b647684d514e51c661748718a57305dc0698196a56f0a841c452b585020902959c1db0ae94ac61b08e730cb54abe1d68426a55b17ac883526d89f611849368426a557197c17485550cb54aa62a285ef211631da953c68103fe153c2ce52a58bbe419a909c68124254a8e87786a6a2c314448b052278ae2489c2bc52a18bd61fec3fc87d51c3216f42739106a53f1444883529d98fe399a94dc5ed0b56187a94cc5a10b3a119c1fb5297a3a20dbc877527d844e49f24a7c501129d4a563b3838ca52717ac2dc863f0d4d485e1be90850d06485a948c3bb0ae14a3e2368406a43342141be9218a51b06f42d692878cca4a1a945c3ad08554a2615081bd1f2d4a1e73391019c561fec32191009c1f19047074b399e0a133a55ecabd156f140c27f8ab6957b2ce42808abca3c3140c52c4abf8a12478255ccab90a0213fc55f4ab9967a140c55c5285841e167a941c6810ab6196a593c5110a122c9a940ce6d06c149fe32a865124fd49069208acb86ce2b2c1b14abb89fe140c55d4ac19582140459f527f8402169293ec36b06c92c862888b20a4f7195c1b052799c521a2a93bc555039615ca93ac5df20c149ce33f865aa4e30b8c1c18360a4df0dbc63e852f071643b4741514f8d02453a936c5df239549ae2f7917b1d4231da8c1c5df230549a632e82e30cfa196a8d3d1a70481499e4f484ff13d549964f1850113d1498e366868ca4c328dc92bc501145948fe1c283608227044c91f9256a4bf2b942808aa6a4bb2bb492dc501155d496657185011549495e089924ca4ab0dbc7cb52538c6e167c107840e9a3b347485352518a022ab2926d24d0a0213fc551524f954e140c578524d9542140c570524b9356492628089a2a48f45ec750923ca48b47f421452438f661e0a920c6530b35469e2aa91a6a47f1b248ea523d8bde19b4352504185aa1fbc820520583fe481291dc6470c92166a91cc2110b3d48de23f86368227044c2f081b2a46b142c35241b3836645ca900c69d240148ce3b087f8a46306f4777c5410cce3bba917c2d50cea1e5a916c2cd0c793a361b58e8ca4570b2c1ce4f039e0618f2914d0ef23a13c1e783863ca44f195c56652258cf63a22911c49b1f7548862a791fb8d0247ea90fc1bd243b339c7084e8f85aa3a3c347521b8d5a42aa90cce6d22c9485e736833b22c938960988e249e930b347a452158cfe0fbc262521383fe3cfa8fac66723e9044e0899172a4230a5c31b520f8bce4742906c1bd23570b5417850c78772431a8c1c6ad0c6545fe886859f040e18da8bdc5450bde16e28bcc47f0c651c7e38f81c0836745e48bd91831cda45fc0b68ca3017a107c0d584f702ee39d40d98651023243140ac81872419044e08991ab0d6a482a8d5d18322f645e4736917f02da328c05e841f035613dc0bb8e750366194408c90c5235548361968384a41705b4350864b09ed482623180bea40f0b8c1be8362a40b1a048b25203831204628bcc029005645e2900c47f0a7947fe1608262a3fb115c29e51fb83fe16828dec2c12379291e3348a46a3f3128c0b784f6a3ef115c21351f58b521a328f9c2c10c7947c633f859aa3df0ecc22f8426a3db101c026840e822705b427b91710c96128c1dc8235207e1a8421386b3016e06ac04b81770226065a8f5ce9123d33d5440c51bd83aa098a8cbc3ad232d33a64f4836f15d9339e16a8e8e99c7020c0428ce919c646f4451857f19cd457e8af84c6a3cf19e42d245a38b461a3a8f2c16902ed478e1608636a3c3142c58c50238cca408a8efc33b064d31f61b78c7ca3bb00ac0108118a3b7) (ReplayFast.packedGroup 6 0x41045058e2520d216b49ac8a08929f156c97d4343a49a0d0c9a7834705da14bc0b68521159a0d8c1b3931526ca0dac1138e6d129e4dac8d9494f929e1994958494f92e6293444bc1bd18e912ce3ce8e19092a144425986a90236354a1a3c52f068e2bca3e2c16d06c50d1e29789ad269e27142978d39167e225c1a391eb068a0bec0dc87c4912f2cfc9a789c50a5e34e44a782fb20f606e48f587c59dd6352c3dd8e190f8a4aa444b4eeba3d616a444bc661112e2bc49a99362929f4b9c9a789c50a8619942978b3f242e253c17f81b91c5616a469c912923d5253e27185430cca04544a791eb066a28e47758e671c561fec3fc880524ce1f5470c876d06de46241c484e7048a16fa775c33509c616a45788a630cfe0fbc9a28ff92216131c775859aa42f14bc90b82fb159a05b45705217967e19849a7852f242e04fc08a82ff159a05b49a55217a3d62b840b6849b26ca0d8c5658367062e34da8f5cad309aa23f2894c89715e2298c33f936304120fbc2ac85a0967f27149a7924d158319940b6836306ce0dac11392b0938b2714271852f1581271629789c526aa2cfa3cfc66f024246243cf84b28a5f13fc297480d8cca20324b3d1290acd14be29789670a424d3c8f584d7030e23ea8f5c52f12ce485c9a7930b0cca4a044b391eb0a423a3c4aa522b84e2033474d4e8f837a3a3c93351eb8a424b0a811c33b1c09259e29789672499381635a922a92cf4d3c9858665250205b499b9207159a0d8c1b384932626259c26891eb13ce2b640de85431c09259e99b836b09264b6c9b389671de73bcc8118812a6cf089c1b5816d240e150c712904120d216b49ac8934a5b74cdc2498665037a140c554816d240e150c71490410b5a4d644f952b18d1e38963fd87f90faa386480f8e910826141427c452f8a5e4d9c9a792812616148496189550cca1a0c0de92b109ae23ec57385431c5616a419f8e2515c94ac60de86650d062adc71485a925b62b9434783ef03fe1fe42cf85a11c32179c32a86490d4e0dac958452fa6164da49b3852f24991b562688ad08a5f4d3c940816d159a0d8c1b3931506d639b429791eb0cca1b544a951eb89a2254a297c1bd26da134429791eb14694db663a8a1d26d701fc19f8220a6d34a049895367a69e4c2c9b3936526bf25540de935f24ce28dc2979338a6cf4a044d5936582da41c2396c1bd05aa1cb2290c16d0a422b2a96ec2d525b927e6334866b13f14d8e0e481d7005d4d8634081ff0ab20fa42d05281a5022b141a29341959a05c417e5281a6aa2adc9aa934f261619949a0833709fe28dc47d84d70d1e1fec3fc88050faa38643b692a907162b941b5868125014d069af84d709fe4d028cfc939125a467c8c4535f89fe499c63e8a36a6ab4d549aec16d26b72b3472f833520e14d6673682cb072208729abc38505260a3c2cf530b8a062aba920c5e7248114860b6802d1946126c290930a9ceb0fbc203414d82da196432982e3266e411c27d85211cea02d40a68196a6ab0b740b69157159a0e4472f5353893a1564939509b893a426a9a8c3351cbd469e2f591a71d4216ea9a7c34324d94d3656682fea6974b9c48952df8b5a4b7a9a4c07f08194d1e3b786e2a2531f04894534585ba198469583670caa39b42d0513b84da44ea9a1c0cd0c3609cc74c5341a5ce23ea940c335250141063359040a67b0b3424186369c531a2c7148d4a9af7140c47b47e39af61f8a914c36f0bd648a295dc0b10f4e1462940c2e325024592702c2d51c0934e601492ba86870d0c926472d8cee1cb48d543438686328c32e849b02da19ec69582eb05c6148477d933d1946148424d816d0cf605368f78427099600840a68f72868734e41a1533f85aa19dc3884d3982da4cdc328865906c60e4469c533d9e0a19ec8f784ca9f17014c7c54e7786a239da99dc5090a162c7299cd1891cfe46aa4c2c66f0ce2261296ec1bd25b9242e284850b121546868d093358a8616ea39ec1bd04a21cf46a5434382da4cdc328865909462b2c1b39335003e39b47b99071068643141964d2b9a562b2a99bc16d25a3411c96884faa66b05b456693151cbe0ce4838533386861a5239ec73d0f854c5698a8acaa66300a408c4f7580ce3dd2997c1b3265b140c552532b82da4ae2994c9ed11fe048456a52ff876a0ff2955c01f00524bfa0d9c1b3249a4ca495589aca65306cc994931289a7297c26988e8a6534934955c2dd02da2b3417f81151cbe0d9c565915707224ca48388197255602dc294532989f245b40cb4e1d9c3a1a3a993c0e1032d4c961b58227230d4c8e16e92e7869241ea1a3c34720f54b160ec8574916f127432d43538bd64a72179cea70ef9078e08b81e305fd06ce17682f3116e49340b681b306a62b2c962801f00524b9c08c435382da196432982eb09f634e42308353084e008497fc1191ee54b9e1a98e52a5ab2ba41508954a5a73dcc913c05102ed22de97f924d02da06cc28288b725a641c432992270d3a39e2969c16d25fe4b54171867d24d22b2c97384a3003e1a749698f7302b21a52990cf290ae14c7e2f591d0a63b0d0434b531b8412168298cc3b50b4141c61b3907106c54c5e1508620a62b007c01492d2a60b0f342ba5227a5aa489c982508b85020d82355c7e50fc61f5470c86a50d5618fc84552938fca1f8c3ea8e190b7a)) (q (ReplayFast.packedGroup 6 0x28cc2818a4c9b53160c6d44e919d22290a8cbc683093e0b9c32d4e938d063a4a8b8c131064d32be08a8300922b3eec34189138cb20ca2486cd57028232ba485c90b122614444864911922a141c48846858d0a196a8a6c755102503ce07980f50cb544a605b8196830b061405f50a181f2132a83dc667165936be2a885dd047217446d790a102da0d941498fb2a0d346748834daf8aa2177411c85d10baa118c32f902120d2194c83d8daf214308e42a885dd0baa17442319197084942361bf80be9b5f40840b6917106ca36bc72c507b8bba42b2834c36706c205b41bf80bf004e1092810c095058609927fcd34105f53f6e28088f69dd70f542064e8f9d1e41ca758c465081d3a5626a89049d2328d426a88e69c5b23ec26a8ad09c2b16b41b786d29a871ef48534ca192a6135446f4b3f95b213544814ab38cfe16724d2cf050995251628089a49283250428089449433266c2808996941719943348b30939f19943358a18938b16a42d689ce92e317b46ef496782da13ea44bc17120e1224606b8ff291031abc855421b851e086a39ec5430b711cb611188f3043912ce33784b28d57105c55945698a222cfa1a6d2cb0d1506d60a6818f03690a660a686b70bca350a0dac29905c60b740da834d138a225c4aa434d8e7a25c214cc299069a1cb4647434d869a4d6a14cc6ab036a22043968569112239c42a181b5029a282c92481bd12ce140492e85a911060a6492f8a57153e11fc9b083ef158347b41ea84069417150c4d58aed037a199434787fb0ffa1ef43ea929514c2328414b847f0c6e2a842f384350b712246440872d24c115a6440872d0a8622442b4895512c6249c496919f09ca41022b4c8971c2a150c280925d0ad2268a44bc9ab243e27a2448c98f1272487c4eb4881829a225c9ae8a0b11221984280925d1102199434787fb0ff20cd43ea8e1905f60bf49548f8924be156434081ff2631224657688910cca1a3c3fd87f9066a1f5470c82fb05fa4aa47c48a6126c22b92505cac11416385628089e294173844280925d0ff2282c70c829723a2179c31b847f14ad2b0657689e91c22282c3fc82971c32474453085e7246d225e5228a2d1582385239ec501134606f490e89e28d571cf485a873d036a38b444b86aa9d1f422499a48978b5a225c4d9895d162238960de9286912f225c7128962912f150c2d68e25112e26e2355ca3f0d5624e2738c95512e314044a64897837a259a39ece2d036a05b41b1836712e20dac113808b1ce23a3c39e895f112e26d2747c9b3112e257239ec5ad234626e439e89629ce3263c5208a3f127216b439e4e2d836a4d747164ca38bd60a846514e2da4ba498464790b51c4b16b483488010d9e1fec3ea85431d2a17ac31085b909ce4b5270ac501146d383e9b182fa9acb0dbc1c44a0b86de282a69cc5eb194731fc83446ab946e290452286ab0b5a19942f590691c52188412292a0967f12547384a0b8d9a38420dac1b5141627142894a0b8ca642740a649c585ba0bac32c814d02da411c27d851d084e00849018f72836b06d44e2814d0a26282628d8ca2938b427c0a6497392fa06f44ea49719a7205345658177003e480a3a8c6710c8b0dbc4b84569837a19c4906933905aa1d442728644836b06d42b4879f831e0532396c14d067305b419c8aca8ad3144c0a6816d15964d6c19cc189255506d60a6818f067206d41a6c16d191d0ce60da816d029a476c2f2834d067227e490d84950a8614044f1894d0e5a268a19cc14d23b61794576814d0d5e476c51b89ab215625540de89e914c20ce499c434d836a05b40a691db0bca34e41a6813712e627142b4879f13f3140454f479f892a144428089e311ee1e7c516456995a20d342a18aa1146e27a447d8ce90242298423f8d65087215a24e2c1b502da49724b9c14d0d5e423219cc505240106d60a68acd15960d9c83881b524d23854955833905f525c62f582a125451aae2f586ab09ce4a4a2b4c38b20e21d940b887bd05fe06e42b449318cf24272297c0b70a55144e9288aea836711f4810414d829a06cc577814d265d0d0e26b88fe85b3134456a414d829a2bcc92682d9269e05341a182e305d2195c32c816d208e4cdc27d85050826144c0de89eb0a8619ac71585a915f22bc453190a107de4902289c3430cb205b427d84130ca6411c282934f0a8605341718657126225cc33590a1248e179c4b891ef0b350b660a6834305ba26b20a6d309249a05b41a1865909f6104c16c8ca30a0a05349a782e305d6194c297851309ae061c78288e91212132c9238fda8a2705b432c84fb08260b8c0c385128dab140c4f145138daa258c49688df0a2638b236ac1bd243a27dc33285130d1d14be1a182dd2625144e3fd87f90faa386480f927d1d210b6616c83430cb24cdc9a782e30a2613fc4aa451389fe27e436a8e8e85b30d0c16e8659266e4b0a0a6c14d269e0d0c17182d9157613fc9af42d9829a0d0c16e92c2829b05341a1429f9c1e159a14cc511092a06f433285430d1e168c3fd87f90ffa1ef43f78e190f3a4a5465082d705b2144c74884b105320a7c021837300be3ac2290c67f0cb60d1e2ac914c868714bc579924d068e0d0c9a7852f0a42061c8f54347868e14bc570850115450d1e1a18521266e124c9a7852f02da481c1b3822706c60dac5668543068e) (q (ReplayFast.packedGroup 6 0x297c4478fd5261e2b4a7eac69b0d3e3f52a2ad4410c653f5623f8fd51e89514e323869b0d3e192c05b83eb08f6396c26254518c064df248cc0432751244625684ab1899242e48589111231513e3408330990f15142f485ab190d40961a89024a89b0ee4277842ca89720043465449837a0a7aa23c23506cd51162f181df2219510e0ea85e30ae54dce9b9802ea88311a4959543f843a087c03f8356a87b11a42309006a877126c96a54398cbe1a842f18ff2a813032430e9408804b00b4012801f259d50de2849106a86b17ac2dd543388d2507a9a5c557269550c607880f509ed12462d38490a85f0a349be542d84f607ca489c65112253a7e2c1827b1d3d50ae33f894f27ce00baa14c45322ed43e601c83a3086e43e4a13c0c300dd509619d81ff0439508e8768ef0a843038429e4f9f8c1e3e7c308480f88a6203aa0fc2930c1d50760768124a83703b40b3511388c2444aa0cc461192d505e123826d054d452e1ff914aa82b0e9c22583dca82700cc036541181f604f2957c457255d503e20984f4a81b021c0428ce0a81706741228ec6a26709d48994735999632f465f8cc30e6a3312a04c26d05591bb63bc86eca63b19f498e54078bba476aa02c0f7026d500e06c8196a803117c1d983fca7ff160486e872b0f7216ba9fec01127f7005c4035243a48617d29d2c5db27494fe602d805d061544f630f91490e7944ce899913c82a31784131413982a203bc09c51fd8a3a47f427a510189ee13ec23083ad211a4b0214fd1010c7e0a7a880d1010d193de63338f789beb03246fa806ea7ef063c1ab4e93a7ce47b474950a1893e428432d53f5888611d29f9c48300fa103a9f8c05703c94fbe300859c8d2f19ec34b4ef389a23bca9f6c3ab07a93fe616e8ff8a7d70b7456253e980fe4bf29f3c55907e616829f2c47f08211a9633385ef0d494f8e32a84f709f60eec98853e191be135c4ab53df994225823d6c51902ce1c543d647bf8c3e1efc2b253dd8862188a9edc5eb1a3a1cf4217861ea7b317b48c587bf23854f5e0ff93d58d024f4e2ab859ca457111c0c1922aa7a317b42b287bb1c321d848cd858b06d6079c19448158f9220529e7c42309e94f160c1837527894f3624f84caa797466c76b918aa793165c206433386663a2a9e3c3331fa14f1606684471d354e562a187c10fa24e542b351c1a38216e29e1c05726294f0603192c101ee00ba78ac6711e29351e3388d471d054efe807845909894ef611e823102994eee0708ec49e8f03347a34f1980b23c629dcc18109564b6a9dbc4511f5d4ed622284ad1f5d4ece3838ea702154ec614480bea75f112c1d383daa75b0ffc7ce4fc9886e3f229d5c3970d413e360c08f8ca7530e841e153a78b96463a9d2c5510ba14e461b59390a7471b7403653a18aae40ba9cfc16d0cb20d8a9ccd399066107ae0f5858a90db21b41b78856a73b114c0cd880ea737172c213539986d62032896d10b22594e5e2288c9ea72b4cd40dc822704c54e4e2f086b5058a18d29c8c06700ca018c340935b0cae0cc29c7d02f047249ea817c5dd205d41fe336907ea12309cc848534b8bb24d2a9c6c5e3232900f6062803ca33b178c8ce50c581de4312999c67d0d5e4cca801c05d2005143e02d850ea28f018c8a34d618112358275fc05b1d7d443e02d910ea71701041d08563078d203e2c3880f21b54e260258e848587414c0a642b385860acc05f5387809202029c2c1fd0b394e0e2b892771e514e0606e807f09154dfe02a83d0a6fb0384776537b84620d929bcd0390d194ace1438f349e0f3c1c31950e780fe3546098815c9a5b0b9c172868121ce153c9b08f29256647b2654cd2d195205046a851ad812a46b29bbc13322154aae09984cb255613229bac13306594dce8f69248a6e30c5c32d536f825a0cb29b6c3f50c0247c29b5c2b90c0618da827c6510ca604027efc5df0cbe413c0ea82c10af215cc13486570c9e3f7a9b4c54f26cf1a040ff929882c303140b0535f8af215cc2a983d0a6bb0c9c10385730cae193c19545958b2a196a9adc6810b41413e32f85df20a605342a89015209e259c926519d8aaa07342b94b3d80aa0462593cb27233a2cf29acd203005d4d560178169258145461718e92916f1a0c45b4f61821a3d8283dd15120f54d4e26b8aa2a69f146c83a534b8bf617428d7c67f235d37a62ef85729bc337a46f0530ba6162be29a2c169022205da6f2cde51bf14d068f690ae9bfb3a748a284f89bcb37f43518de49bdb140c5164de99bd21a8c6f650af893642ba966cab325994cbe14082870ba14c6602b85709f3700fc7cd4b2f85ba0bf258fc0f71e091aae58f86ab165d4c561d6802ea5f7141488e475f8bee1f3c3af52db81ce049296ac3b908494b0e09b832ca57b1d3417852b18526184a955c46507f14a863389050a52b0b6c8574ed19da20c9a7eccfd921aa18da949c49f0201480e251816b24064a1e98884faa40713d427b842702d606aa78ad1ab1e2a4142697c63d240618d2486c90d1a5d4a0634091ed0cb549f601a806c91db4af44765269865a499e07d865aa4931a0c8d752478ae6195c2a9855505fe4906088802ea42f0b7c170802ea3db0b948f6520388ba12228f6c2e7005d47ae22d8488a33f23a426b8a629c3b199470e47d984fa1f6289fc665227d46762858b1e949b) (ReplayFast.packedGroup 6 0x42c987865f0cba3f541d488f911fe241c4828eeb120224242a4c5412282399a1d4c10b1faa4c3c32f86490c8e197434f86610286051c1d48add15aa2b6ca248ca10a922b5c61a8bd9172e06340c782190422085c1ab826326b616741f6828d0c611526085865d15ba197c56a930f289232848fa88050eda152414b82bd071a3a422a4c65f15aa197456e930f1ef206e4333810b2892328434f8263044e321c11c8b3e8753042c7ea930f0cbe197477583a9162a2c0c5858589162e3de4a2481b90a92258a2c4c18d1aa11526333869f0562098c1138233190e2c422a3c29326f90ea60858eeb02863f5498785470752199473387f90ea615244f79051031e28f22a4d30f1cce1fe470c865f0a922bfc4f69123031e28ea2a4d30f1cce041c08285412282229c45587968753041c082930f0cbe19744588b011626136458489f5115a1e841d486bb037607a483f43a98a8219b42f687c70aca1eec3b0922f075216222a3c10b1faa19747758107020a4c3c32f86470c9a151c4588b011626136458488ad0bda1e8c3d2866d0a82152435f87c7245a159419d87bb0f86290c70c87610eda39bc1c591bf0b124e5c2c547c78a8219b41d083a5224a1f1c3de87ef05de462a2a4c65d0cbe2c0416b94588a8f042c7758107020a3f54987865f0c8e1a6c3258e670ff2386444f8afb15fe227444d91bf228214142a48547098a14f435d81c10ee20f1a44fd30f02163f547758107020a192434f8e2512be228c4ad889f0f2e150c582829f037208e42e882630baa118c72253a9847242123cbce670ff61ef43fc86650aca38ac17781bb0f2e1bee1d286bb00321dc437d85010785257e73388010f921994324869f0a8245044af93a907b20fac2c485e7236a2c342e88233206d4ea673387f91c321924323864b098a1414834923d0bce40bc58651418ff2386440087c90c8e192c89291bf07b214142624f1d874a1bec00c4d518d3651dc05f4c43875a0f52085c10b069e4502085c10b261e056c61a410b821604fc987948328ba310c03886dd0f36318429a84da9887310c22c810b28ba3544a41813f261e197c32e869f0cc201c436e879b14da266453284db0a5a0a7ca24848f0372250c0718f1c9fc309f41378c249887042ca2e8fe1290604fc03886d90dba1dcc3cd8c42a1cf066c13786f498874c3c6218c4f21ce4ea2a41c65f006a010ca4154879e8601c2a2cc1bb1bed4f461e190e78a06136a836c52d0919391e72393ae86db110c86c41c187fe310a085c07f1aa204fc08186470c964f441b694590216132c0aa8c2b170e00d403886d70ef64ebc61690e708c241b40e08408a02f031c9d78433202d439e293817683831b5c3bd93af020630b432f83ad192e0f5427992268217521c01a948702060db41f790e71aa204fc987865f0cc201c436c86dd1d4e1c743cd84dd25961a343fd88050f7a1db4a4489b1136a263c08589af231644d400981c0a913040c1b69459097e0fbc873813f290e01c436e879b09ba4b2c987868d0ff21d4c36c8ea70dae1c145ec80e7024e5224a45c17f25b5522616a8c990611521e03f945da61e2e5aa2cc36d261e191c32584c902aa30d21b6c65d261e197c3308a3515ba2b544d4829f00820db272dc0df04d10db632e8add00fe04fc5cb8c3500e20cfc0aa86d713ce2f643828e5b06da4b6aa29c0cb1d954f46296807f027e4c3c5cb803500e21b743cd84daa6f310cc86c522d8a824f426a8c1891aa145069878c349fc3197c1e74d51a61e45046a84e5b8cd64de26a8c65d2366354409f869b0d3e396ca2982b9245a18d40a9828d05220a4c5ec8c0f18023f8461e5453a8b6191c32593bf017d45069878d5100fe5164916865d017e514c8a088baa45b04fc34d869f057218d414682910526303c6008223187a3f840aa8bd89aa3064c916865d020601ec8d98d5113ba064450e8a6f21520dbc61e4d51867e3542987d45d261e4b92a42ca6528ff16a45334e5b8d361a7c3198f0328b6191c3258e5b017e119c262530fa61e5174a40947f28b6197c53285a9290e299c242847d0d361a7ca425487a8b61a6c34f853d1e0618f428f8f34a90b514405f82b90c69520e1e78b8aa8ff51fca40c65d14d951fe32f947d94ca51e62d68a6aa8bb4c3ca2d945d1dd651d4a3c947b8cbe1974a375479a8b63baca3a865d1faa49b2a29d45b28a602faa3bc51f217524762d5891ca8eb197ca328fd528e751c42d4834386862bbaa38caf109ae2402a37cb01162651a62d38b089dd7516c32f86490c8e192c1f7859b0b42132c26281ff052211a4782801d005602fc03e8eeaa8bb4c3c324864728ba51a41f781fd0b4151a6987865d28d22c24a2d94651faa493aa36c503154d51a6987946d00fe5174a3785a70c9a51c4a398b830b0251a45cc5473827e00d403886dd0f361372a38c69b0cba1a7c14882830c6a2c4aa37c65f0cba2c02873c33f21cd51b6a2d85a90cbe51947ea946ba65a2bbaa34c28d05260d82a32c65f28ca519e2d585ad15f5519632f946395fe51862d48b06a45b1a6c34f84832459517e323864b07d6131422d840ea8bb4c3ca2e83eb28b60612a2ec07f28b6191c32584c5081e116c0c2545b8c8e192c031806709954c3e32e930f15b9516634d869f08f618cc233840ea8af0ae40fd8222a61f197c56a85ad15b6))))) (q (q (q (ReplayFast.packedGroup 6 0x53562c08cd8a9a71d5c66054d1802a005c092870b0de9533e3c087831cc23a8ca66c12500261bd2a65c06101b602faa64c08704ee1bcaa63c1551991531605180ad088a110c2238449199e334466b8cdb280251040b28cc6a9873aa40f954c19d5201caa5fc3b31c61429679590a4a97b332418c8cbca9770f74a5cc58319b1527e66380cd006e01bc36b877b292e336c234846319ae3344a4f93aea96f03646928c6d296b00dca5654b3806e3522a58c399199152be2568cd4a95b032c03754a782b63322871c0d900c252b40088017074e3344a5794a708c6438c2c18cc3052202fa871c0d900c211141f084a5095a12a465e8cd702a6501431894411cb232fc1488cc7199605ec66180cd21c552b6a5694af99b61d1ca5554ad81b21114a5383dd07b6160c25684a9198632f466b829108d218c2a53c0d900c21e0c75194a71da61e4c222846919ae14cca5494ab998e086466454a9819a187423b54a7817e09ac1468291198a330c0cf85830de952963a38cd8a947091415554a186323322a4fc4a919a9527697f8ccea89b08e408984612899526e1898cc88e9f021c3a754958b0e114c7698ee307ba430600b90da9ff7033413e94289dd313cc5634e4d810e0214662835d197d0d66137805d100e1bdc74c8199033e1ecc1218cc50bea0d742da8359159531462c084b718a1363622f80670c3216041378c81198a1dfc39587cf0bea16d48f74757842e33222c9c6190b0202b41378cd30e8e333c033845f076613342e08ccb0b263204662877f0e561f3c2fa85b5084d17060c1817b19ae13cc65f459399a61d1c66783b308be019c14b81e71736164c65f817902fa32f466b84bf09de50042e0813702760074940855727c5170606c81550445164e2798cd7030232f405a81851dd2332225bc003001e36320b2c57b08ca019c2cb8cc304de170480780bf19a60364636858d19a212dc0b2458d8112110c37744b781b231b42cb8cc30af62e6c25b8ccb0b1a32f42c98305199a50b4754900a8b1b0fa41f7858d0af6019c7fd8303285a3adc36b807300de04fc018813701f64a0225bc3ef01b211945cd852f0a52104427781930b263fac18f813a82cb119403385c1017e03646368597198609bc5cd8e5d097e12dc65e8f2d193a3fac7568ccb02ca33222e0ccd90b2e330c137857b05260a34303860319963314043819f0efe201c77187430b823934669861d08860aac6688cc9048a397466084bf042e3cb463645c188ca0fbc294853719a6110c8f78cd08b270eac2cb858d0b262e6c98890c30b6a172c2e0873505264eac1c282e30cb613bc3ab4ffb827a430407c8fea9e5b32f464e8f2c9f5717d47d586f48e8f15fc30d80cd088a1d1c1ee8ed31ff51d1e30d80cd088a1d1c7fdc79329291d1e00b80090c3609cc06687470556090c2bf84450db63b8c03786f518da330c1058cc1048a331473685b51ff61e1c3c794948e8f15fc139861b019a11143a1873f0e8e3b4c3c3879521260f847fd85f908ee0e7c1d3850b0b6a33449888cd6a92f331c13980cd2852330ca4b949984123322a4bccc70c3611140668cc1006e01bc3708795292b3d1c2818476a9274fdc95846eb88a642e466d4135826a055407b813b197e05ec665839121521baaa48c6170c32334c66382850fbd3c2e122822898e743347858c72a91f467c536548d80f21042a44c4d715dd520e2f082c1179d06be25b84bd035d51de9f089608987130c32d4d31a8ee34c421b8cd2a8ef10ec2178cd09a67032c6998d3aa8bb0e84849545b98d6313c2c38c00a7eb015c1ea47db81861f6a7b1c0511887197c6214d3b885e4fd200fc65f003e3d8a628c27d0ddd2f560658d3a92232f546258bbd1222042a5fdcbfb0b02160c6284bfb980615fc5fd4ef99df211d2641c27919054f4e2fd93d2a8b33b0c887940b802a0f6a9fbc6570b920d9a8f3c55723cd4e1e06e9386a2c71ab48b15015a02a0f3a9cbc1ff04454cfe32c84faa61f0334a05530da846462293cc2c10c69490e32986570b3548be24a922ea45b177c32f82c2a2df195c2ba515b842216826c8cd910b06370a8a0c65322b542ce1228cc6a0ff33042b18ccca0cf45bc27d505183fe168432b83288fd71fac7a0cf41219d3de60e88cae9dd717848334edd892a105c99f87d70b713b2693c90a69cdf1544015823905d640bc7d1836708c605bc2124bcf83a2098a57bc2930ba1272632e8b12938f036447949c58a3614f24afc69b0d3e18f2456ceab024d227e4e289c70b56272244dc3911e411f1e06580c918391f0e799859c8343066c0d082f083e3066c0f847a38cd63b748d547a18c860bc23cbc16d240d1d8692183e08a9301c41e0cf43275d0ea606b82ef88ae122a085c10b261e197c32e86610ec20bbc47189a9136e26bc26b89ad13323f5477589b9136a15244d842ef85de042c6bd82ef09ae197498682ef8ec20ea40858ad30cba2bdc47e919f1dd62bc408381050cbe2bbc98791f50ff6197c5778aa30a82197457b8667112a22648598e2b07820bbc0dd86c50fde14043654761a8b6223a1d4c10b075223a4085930f020619340a181470f2e435c5c38b7f0ec205cc18a83628f2f1974330818f02ee1e8418187968f4330d45cb8219042e08446118bf3175a3b24600479786ae2c7c5e747618cba19849fb8b868753) (ReplayFast.packedGroup 6 0x58a097c1351d3e332c2ca8cc301ee32fc07d94f927f6334c66d845908b6115c6678cd709fa33442c384ed0e4a31b40648cc719aa12a4a7e8b1b14f204bc23c8ff0826b3a7c66590c119920c5409a50c188821654661805d01ee32fc04280ab01621bdc3798ebb1d463b4c8718cdb2942117c6678587218211041ee54a181ee32fc04280ab08821654661805d01623aec8718cdb0de63b4c0728cd1219e335c2328ccf0b0e0e9c1ee50e381ca11a42319508996b05ec05580e50056067c3a7877f02ce112c39184e319a23b5421685b5045d130e8718cb50985521e25f90e2a7f7008c06094f9017e117466952c1a7f60f8a942c4cd19a1492607c80f708aa114c2278cd7199e334456494009e8300ac00e802325813a7e07b836b01f20d8a2cad4a10b2923ce63686c30afe33622cac0fb01f200a45cd82050b2a333c2e4c5910b32196a2cacb9b01f603e401482050b1e336c2bd80f7197e02ac1ec859511e631b474f85c902fa335c230845b19a2334c92494969d3f114c07294f919a6115c22d8cd119ae0e9c7a083dc8b932e6c2c788f318da336c229857b010a1b0a2cacb9b01f603e401482050b1e336c01180bf0b2a31b474f80dd19a516565cd80fb01f200a4102858f19b6008c05f8d251e6a525a055c029173609aca5d948719b64a1410280ab197a03e407d858e815709ac0118595290e336c01494bb250a081430280bf0af6172466780af01560394a5994eb2a1a04841f08cc90f0a082437094b719815436a578124a9d752bc09554b384d600a4a5d9285040a15ec2e48ccf015e1c3c3c294af07c14a16a5d937d198e09c4a755249999e0814103857b250a3304a598c6c8b931654a5d8b9b0b9233442e3948719b5171e0158029192a165c2e382e72491521ea4394ba8b9352eca8694eb05ce1654a5d802b173609fc13b8cdb198a165c2e49249a492438aa86c4130b2a52ec135802b003a00a464a8cdb2096336413f82731996331ca4887df040e083c6698cc118da00dc69983d519991656a5d859519b6521e1399486aa13335c86fd0cf19a13e36a85812a8b2b52ec13580e500521654233846908c6333c66b8cd12a12081418190df197a12bc7c6950b9cc64eba86fc029297609aca84820501ee0c8486f55098b2a119c667846319a20e9c2348cd7297602bc072802b003a008c5cd857b07ba1df438a8719219e163c07f8cbeaa0f0b34306459584d6008ca5d802b003a2e6c38c95070c26163e2c78594aa0f00aca5d826b01ca03ec25180ff093e32f42168cbf19a2184c2bd8597199e1fac2958cd6a9b35364251852aa977330c13d8ccb04de331ca5d8023231952ee661827d19b6118c6688467199e0e9c2348cd704ea331413d8ccb015e03941ae8cbf219e1c5c76994ba996b118c2e38cb4a507060c09a8315199514362c0827d0dea1cac3ca87cf0a1949fe172927f25055416224845319a61f7c66755038af6165c3ee8cceaa03112413f86f2a9ff52a466c54cb850e532a776c2871dd953f62f383d90b3d53ee3958eb70f0a1b5c1ee800900e1443e88783daa9f3032ca7654f79d5601caa7ac27d18a153ce2ab85cb0b3953c664e8c6ca9df0324a76c72518d94576139915ca9d7526c66554e9888e3c62a73c70f0f0a0f82a55c4af07c1529e4798c6ca90f331c9bec20d1991457630c82ac9b5b12ac66a4d8d80ce02fc640826b051e0a146628cc3198e067c6d686f50e561f3c7d285b71b1a3342286c27d0882119422c845f0bf2335c6698cd1019616342868476a23715fca4383e0a1c7119c1fe50d58b064572859c0df0c6141fe22183a308393dde14884670c193a7e10794a5198d1c9639288f384223322392c72519a91d5e30e8d3a8e4b52ac6618cd901b20184a738ccd0eae334c22e88f3199e0e843928cc519020a34665900f0c62335c65e8451060a3a7a392ccc319b223cc667858329561d5c66994e7199a0364030937d0526332ca538f770efe32f4395878522aa1294254813b280a335c1818cbf1f9a0e1c3924f77860a3cec3958785095a4552479c75719a6100c4794757a9ce52ac66c80d900c2438c66784671eee331405f94ab198633641438cc7019a18743ab819f04ea3334660907f008a0914a51911b038523ce66194ab1eee33140cf8cd929ce0364a5388f30102330483f8021006243542bd877f0e461c7466481c3043242caa55d4ab29cf529c66a804d19b203640408e350802334c8718ccea95733646618cdb29561d5ca7254ab99b21864a5554e5998241fc9ff4f7788ce036403091689b5b160c2c08ccf1eee336a0f7c289198a021c1418cc70522336c02d826b017a0334224861b0df21bc43e787150bea17e42db86a319a2335c29584e309e632fc0f7816683eb05fc02d83051b5a1bcc7708ee3002607d26d6c00d001e36b2a71c26b05060a146618ccb033e0c140fa870b21993c7e30d8f1e891f336c05e80b50892114c22a8cd3199e335c1f983ef29c6155c9a58c6f0a36123aa71c3ef14de17cc53447d9889e1f62a70ccbd0642332a933c0f924cd3aa6754806e9e633cc429441af9736110c222844719a2333c66b81af2801537e66d838f1e41527e7828cbc9e1709b47854fff830205f465e8cbf1ffe527c63654dd8ef6526c7118e09199e15ec1f054db897e335aa6cc5cb1f21535e66482091981)) (q (ReplayFast.packedGroup 6 0x4ae0978cbd01560394220846508be116466b8cd119a6060404494f90256130c761412b825e32f42328dad19ad049e0978cbd01560394093844108ca117c22c8cd719a2334c0c0808929f236b47704127825e049c73086dd0e4a31b40b28cc30256331c64e850fa9de01ca1b4c3ff193a3b2c666412b973604ac1418f330fbe54141b48cd282cb1c9463681271cc21b743868ea3015613f40b28cc7014604aa0b2c0ab02ca01ba27ed00902cb001c0f64127825e32f40158b9b0a1e332c27e809f015a06040bc8cd7197e1c9407e80ff18da0594661812707fa14547f58d250b8f04d466d4127825e32f407284a5193a049a28ac12b198e02ac0158b9b07fa15ec7f581f319b61cac30d87951e61059604f828f02c913f60978cbd01ca13f2287c12f197a03940bf84fd8246130e39294f0825704bc65e805b0156039401584c3050e0a0c142828119b6330c6658cc502fe021c09586f329f2334c27e8cd90b0218ec75184030e1a31b464e8ff689fb0fdc1fc84a50af642fc385863a8987008c79a44199cc2000c9d14165804602fc0978cbd01ca00ac5cd818102f2335c65f872509e203f463685c907fa129464e88ad00e502c60b28cc701620dee9be8cc286d3110c66d8cd10b2e171ca8340b1825e32f40bf808700b602ac18283690882119423380b119ae336c3ad8f1a86d304bc65e8305033e0594663817f010e016c05580e50056008c09587310eb21bcc117837b0be64acc66d4165825e32f40bf808700b602ac072802b02ca32fc1b48cd10832330c18284c302561bcc221844d19a6335c0b58e3a8987110423284671a4e335c2618cda8833059465f80ff01fa04bc65e817f00b600a45cd85c9083202f4220846508ce08146938cd719b60c0c261c75d1e3510665cd8165197e03f407f85c906d23344043802b00520ff427e84a5089e106466d830319290da60b28cbf01fe03f4043802b00522e6c22f8369198617241fe84fd094a10641818c951992336c104845519b2330466b86191dd216d476d4419825e32f40bf80ab01ca42fc383870d1cc23b543ae86dd06f61c9463684191e2608ba20cc5b50be6416c66d436988be059465f812f197a05fc043805b01560394015819f060a04ac39887590de608bc1bd85b51dd23cec66b87270a2a398485f412b8e123b8c0958f810c7505960978cbd02fe0dac11380e502be0da40b384e3098605946688ac70b6a1cd20b2c0e5025e32f40bf836902ce02ac04384e30b26130c66183050a1e335c0cf802b02ca0ff42528ee1219a106440b41658af61f640b28cda8b27119422f8cd709da3342261c08702be130c27ec12f197a05fc02d80ab0de61b6c6648211041231b47f68cc0898704bc01580290882130c64a859705ce4a4c1fe44c399b6113c9424369825e32f40bf8227010e016c055802b0e2e3aec36d870901620aec66183690522336c2248cd3098638f471b8ccd201631b2261c29119b61124669812f0056123c7188c6d085b32740394369888204bc65e802b004600a405f83690b2e336c2248d2486d308141fe8303094a433215dc7171dc6067c0b1c30503d904be05580e500562e6c07b80f901f632fc042812f02c60aec66d82870522331c66194ef00ba0da42168ccf290e335c2618cd1219e113475a442d825e0aec66d829119860a34662819f015610b4a5c86f4885b04bc15d8cdb0522330c02e80f7197e0a34662819f050e331ca778163017a021405580e500561c8c7718ed50e2a1bcc1178167089616d42164369825e0aec66d829119860a34662819f050e331ca778293199602f407b8cbf01f603e40558b9b0af63fac6678cb50e521bd215dc12f0576331c07b8285050203e41b4442d89c610b466842bb8576330c3928c6d00b203dc65f812f051e332c1448cc529de03940fe92491d650aeea77816301ee32fc04282bb19ae115427e8c6d29aa53bc2c94595a9de161c2c9d10529a513f60b18359a9ea336215dd4ef0156007401482bb0892114c227924919a6333c668857b097e4eb4a5f8ccd18da336430c900b29ca1b5c36f8eb70e8a1ec40f982ab0b5e0c0c1218561027633241a481e4857753bca76816300ba03dc65f808501561bcc09780bd00560aeca4a8cce857712fc1fe857b0ddd058e09780bd016a03dc65f80ab0046027c056817d02f6335c6658e590e4a0a3c66d8c6d198604d4a148cce826b363466c412f80461654661812f017e0aec66d813519a203848598cc702c6164c66c4163804604bc05f8d250576336c8598cc70c3611240608e9f1996165466180f7197e02141ac82bb19b61654a6a8cc2826b0aec66d844f004604bc05f80c10b2a330c02e80f7197e021407c80ab01ca13f46678163159204d466b41638576336c2278413004604bc05f80c10b2a330c07b8cbf01f602ac07281631f22335a27ec2bb19b61654661858709f90aee07b80fb01f22e6c53c82bb27ee196a15dc12f21c6184430a80f701f23a7c6658a792182334401180bf018232fc05580e5064a0d9c1c283870576331c15687410e2a433c66b84c129b1438e5cd80f701f203ec53c90c119a215ec7f584fd199d43062e5836694f304bc74f8ccb01f603e40158b9b256215ec7f58ccf09fa109c66844fd804604bc05f80c10b2a330c055844b0e4a1af4636416380ba021409ac17d09da) (q (ReplayFast.packedGroup 6 0x32f4a578c9d197a53bc66394f919a601a420c87df199e028c04f80a107f2335c7a880651986160ca6894cf07b90fe664e8cbd29de331ca7c8cd300d210643ef8ccf01460fe41f194ab00ca160c66143f98f021e1473086e107f244da2c8d4ef2962331a20ccc6d29de331c05180ab050e0a0c1408cdb198633142c0877f0e561e1420c8ccf1a2653ec252813f026e327220ccc6d29de331c1418cc3050e336c2c08281198a1dfc393875b050a332c20c94c70a5f02ac09b8f05097e0c0c78d8cd6883332f464e94ef198e0a0c661828519960c141438cdb0b020a04662877f1d6e1b5c3938e61013e048c1fcc00500e10f8e06094f919a653bc6638eed19b61f7c05f8ccf08ae424c1d38cd085770164704860b198a33040438277006e1fa2097c0652762331436f87450dae1e1c02c80bf1e660a441478cc719b6332ca778619089e406c8ae8373190504ae0718eec824f52e405840ff88c213cc21240ab815605a465f40fd8b0e02c680e93fd07c502ae0588ccf025e32f402d80ab010a05e407e8cc301fe331c09394ef0af604ac66b84af08a21be43c292c0825703fc09380fd025e057c82780b1199e04ac2258cd10dd61682095c0ff198e0aec01194ef025602fc0978cbd02f202140af805b01560394015801d0de21c5438c81670202138c20c40ff81fe336c011828727f63cd4095c0ff19b604bc65e8179010a02c4667805b0156110423184690df2334466b87850255049e07f8cdb025e32f40bc80850162333c02d80ab198e53bc1fc86f90f0a049c231846919a2335c095c3a7095e0f6a093c15f00560074011812b025e32f45cd815f209e03fc66d8cc70576049c07e8cc3060a332c2978cd7004602fca7781790156021402d83f90de21c5407290d10b96437a297c023017e00ac00e802921a2524c38c91b129b20d9a1fcccc7057603fc66d815f0162333c015801d0046110422580bf19a243442e5812b8e320d9a093ccc7057602c46678023024e331ca77812a857753bc07f8cdb01fa330c097815f209e32f40bc80b1199e02ac07280bd05260a346658cc5060a0aec095816708a2138c66b93cd0a5503fe07e8cc3025e32f40bc80b1199e02ac2c384530a5e164466394ef01fe0c141fc8cca8b2314bc0588ccf01fa330c2c3812f197a0a0466294af29c514be0588ccf01fa330c2c3812f197a0394011852f018253e405f8cd308b6115c66b87eb19a114be0588ccf08a603f46618587025e32f40bc808500b602ac37b86f91d461e1407f852f198e165486d8c6d002e001c1f181210fd114be0978cbd01fa330c66480b1199e114c0bc80ab010a016c37b8ea30b0e084c86e8cc081ff02c46678453025e32f40bc80ab010a03f466185870ffd03f60588ccf025e32f40728023005203f407f80c129f253bc6698cc705063ccc7768f51040a115c66d8cd70606334466c857f201903fe0af80fd0a5e04bc65e8179010a02c466780ab01fe336c664821111e503fe042812f197a05e4055815f01fa14bc0588ccf01ca00a41488205060603fa297c0b1199e04bc01180290882114c2288cdb19ae0a4410280bf05ce04042518419893e14ba095c0b1199e04bc65e808502f2039405580ffa95e3b8207ec15f0162333c097802301fa0a4407f81278882111469280be81ff04bc058815f01fa0a449fd857b025e32f40bc80850162333c0558cc904221b0c63640fda09e490c2cd8655020102c60978cbd00b602ac5cd8127025615ec05884191986165c66d8cd901fa32fc042817901fe1bdc3a287b30b22332c9be8cc70c3245742c9c36f0bf116460978cbd00b602c45cd812b0832330c07e8cbf02f202ac04280ff0dee1ecc378871519b2165c66d85990b2215ec072802b003a008c01494910e3246c42e484a302ce17d42c985b5158e14aca8440ff8256106466181fd00460304a7c80bf08b2334a07ec0fd01fe172220cc72518da04ac2bd8127025e32f418284191996027c0bc811f197e0d7466294c10efd14d636b8072883304bc65e8127060a332c055812b0af602c41fc830319921064663838f871e0e1220cc12b015653bc058857b0e4a31b43a78cc5025e32f4093830519960d7465f80850ddd0fe6142828b198e3314a77874e816353b40978c9d0162028c03940b1815a04bc65e80e500461b5c3828125094a02c4a628cd2816300ac22080e5015a04bc65e86d70e0a049425283f719aa12ac66b80b1090214a2058c6d71d6e028c2208023017e0fe4661828f2762332c0588cc487f304ac2bd8127025e32f401183050efe332c6408cc4825704bc65e80e5005604ac1fe83f9094a14d4669840318da327420c80ad014604947558368883300ac09583f90a6a334c2018c6d07fe333401c812f193a0ff42528cbd01ca106466b8181024a398436e8070883314d4669812b024e04bc65e80230832331c7d880e319963ccc1828cc2883300ac09583f90a6a334c2018c6d19b204bc65e802329de10640bf8ccb1a4a39646c68cda8a6b04ac0978cbd00461c946368c9d0be602b40bf8ccb231a14d4663463b807234cc8618cd08a6b31b466a94f919b201cc30e86e10f2a14d423b45f3805604ac1fe812f0e4a31b464e94f9094a32f40728515a9ee049220cc02b02560ff4252812f197a02ac0728515024a10647614515825e32720b2c35d1989) (ReplayFast.packedGroup 6 0x3f46678459026a049e07e8ccf00ce027c0978cc304de1c9463694ef0882049c0518c9d1996320466282af19a60f8c1b48cdb1c7a333401c806d0dae336475b85810efd0abe1578cd7013e04bc661826f29de1c9463681270146332c07e8ccf00ce112472c8cda86d303f4667806707c6336c2278cd11d8a110404f812f198609bca77872518da049c0518ccb190233142bd848f0efe397475b86d706d10f8e1578cd7013e04bc661826f29de1c9463681270146332c07e8ccf00ce3962157c09f025e330c13794ef0e4a31b409380a3199603f46678067088e11542268cd319b633441498ec4824f03f466780670e4a31b404f812f198602ac5cd94c71e0a04dc18184bb097e335c2238455089a334c66d8cd107663b141468cc51e763adc36b9009201600c466691ed229e38f207ec0ab055e02b407e8127094a0e3ea638136855f04bc66194b9013e09bc3928c6d29de1af20f7c303015604fc08f949e824f03f40318127089607bc6684127813e04bc661826f29de049a0f7c1ef19a63b1404f812f198609bc3928c6d29de50a466d8cd9051a160c662877f0e563adc3c286d707be002480440fd83de334c1ec809f025e330c137872518da53bc65e80fd0af60abc66d845d0d7a114466b8537295e0e3c6658e59225a14a21c7c305285a1c9c75b8e610dae42fc0029008855f1c94636809f025e330c13794ef285103f665e809f025e330c137872518da53bc02c82af19b6161c22980fd1146201c3ff87b7000e048489542af83de334c04f812f198609bc3928c6d29de33642c188a30fea1fcc6688cd7055e33143bf8eb70dae10b2157d42f0b96009c98841ef813e04bc661826f0e4a31b4a77844529721af2097c09f052e1c9463682af0522336c1c78cd3025e525c667412f83de0abc04f8289198a09aca77872518da33641f181fd198241ac09741ef855e0a4466d809f071e334c30d844905123314043828f199609ac03294ef0e4a31b405583e319820694a528ccf0832335c094857b07de080c09e8cbd02fe07ba20cc72518da0164055818329d21edc018878f0d850f8e01b8245033a01bc36b8ee504510e3e1578289198a0a4466d809f29de1c946368cd90c3252646608edb07f216d42db874319a21b6c957900b199904be0d2809f0e4a31b41578289198a0a4466d826b017a01940558cd10b6e04bc8058ccd00ae00bc1d583b1199e175c2bf81fd15150abe03282af19a63b1466883e3071e333a1f1c2af19a601947a9438f855e334c032838f1e9e335a1c7c2af19a6019466c809f0e4a31b405f845d19b615fc13987f505770f8c66442af80ca027c14b872518da336405f82af0b92333c3a38cdb0be611a4231820519ae33441818599297a12bc7c693af000a1e1437094ac855f1c946368cd9013e53bc05582af199e165c232845f07ea336c66b8cd103fe07e409e838f05750abe2bd84410e4a31b404f861d29de1d1c66d84630c0a334479287831da61e143a287930dc252a4039852d027e065c1c39409055e33141218e6c87f309b4a5143e3a5060e3e0c08cbc813f331c04f8cd886f711b46988d33074652b42f486d70ede10720f8cfc52959027e1bd809f0b02160c66d8ccf01430a1c7ba409f8e4a31b4050806300ca019c65e809f1986333c1c781f110ba0c146658cc90426330401b806f0dae0fe4a6f41f181421c9463680651986018c04f830303e233041098cc8871f1c9463680a100ce01946618063013e45041c783030d020cb41098cc103e307c401b8ea8871f332405083e301720e3a1f1c72518da01946618063013e332c13d80a281430dec3778cdb0e4a31b413e80a11e6e02fc6628419050a1dfc66587271d6e1d6c36b83e3199e114c35e43e38e4a31b4039813f0a5e3272050c27d0e4a31b405e844101421af466787df08ca117c6698cd719a2185c2c6850d02fa060c0cf8cbf02ca332a050c72518da02ac04f83e301421e0c09f8ea31f4e3c12377c72518da04ac1438cd3017e53e4220846708c611a46678cd119ae3c9404487831da63a8c6a480371982081c661872518da327c86a8ccb06060e541c246eba9b632f2361c02f07560ecc6668d3b19a1182e23194ca8be70a5c66d846919ae066402f94f9088206940d68cc1198a091489d85991ffd1726663861d29de119c22f8cdb19a217240d281ad1982345466245c988be33442328cd708ce336ca7780ab040a166415d94a68b3306040c194e085770164044827308823c7c78c8c9100620eac0d54129a6fa3354232806500b2331c15d83fd097e32f464e850f0db6166409480be8b3353e414782890522332c6628cdb02fe021ca8042bb8756333401c83b319a234cc0d7c61d19b104a62cc80ab198e3324094813f1eca3272094c0ab02521f4c65e41298dae3b942e48ccb0e0a02dc5cd817f035e0c0c18d830f02521294256949c835f030405a82bb040a06bc69245c9816a08246608313040a38240cc8f0b19891666a6b8595806e1646060806e864302ac25284ad197a0c8409e43f99d6e1dec86d801721250f7613794ef01561b6c771807309fa04fc7e98c9c814732f40bf8f2c8143531ca778cc729f2334c03484190fbe333c06080631dda336c2bf8f51216602ac09b8f050b2244a434184c51c4219542cd88ee813f53bc66394f919a601a420c87df199e)))) (q (q (ReplayFast.packedGroup 6 0x75488640a3888e060c3db409f813e36cc1248d82813f092c1238d8080d70a1c31682d0801b2a0c69a8a851531001e304861108c61752001c003000e037c6638271199609b4662827319b609bc66180af001a333c03586d729ba0c8466a406b800e037c663800304de330ca5b94d6801b000c1388ccb04da33141398cdb04de330ca4d8e228007027c00380c10e4a31b4001806b1a4a11240068cdb1986028c664889b199501ae001830300d6330c056809f197a001c060872518da3274756406b800e3494006c00d199e1c9463684470892335c66d85970251003600384451a49001616e82fe800704d4002806b0dae3b9404f8cbd02f232fc001800d1986049c663835d198a535c0ce8f0a800b000c0068cc31c9a049c663809f197a001c060872518da01643f48031000a00e401b8ebf199a33041818122801b1c94636800d1982066c00380c1000602ac36b8eb703da03f47728127198e3c2c66286f5013e32f4726835d200605e465f40fd801a33040cd80ab0dae3adc0f68003000e03043928c6d00b207bc72687b681570034660872518da00dc15d400d813e1c946368c9d000600341c88cc8801b049c6638003013e32f4003872518da39340068179197e349403586d71d6e02ac6678ffb19b63c841818f3b02c902ae003809f197a34940c08cd702f232fc05b80b30e4a31b40558b9b09e203f466681af0c7503f602b83ab005e06640d486f5097a15ec7c2406b800e0304392807318d9003600380c10e4a31b402c87b70a69000e00380fd000e03043928c6d00b2027c65e8ccb02fe000c3798ee30f6e1b5c0068cc3060a13f2006c1ad013e32f4665817f0e4a31b402c80070182000c3db86d7001a33340358031006e3304091c1a5000e02d4059872518da02ac102857b005e4c541d58cd10fea333a035c09f197a332c0bf872518da016400380c100061edc36b830e8007332c04f8cbd000e02cc05580870112003c6628cd1000633040d393c3199a003436b8eb702c65264661400d800e1c9463681f51a49000e04f8ccb000e03043928c6d0006028c6614003800e332c0d68d2501c21c946368087198a00440018297013e32f40608e090af600340a28cd90c3a01bc36b86df0ef61e1c3a287b12a060ab42d98cdb0c6e17e463e8860801b15ec3928c6d0022003404f8cbd02fe001c060806b02461b5c36f877b0f0e1d14a818cdb19b218642c99090835b332c0f98cc3052a0abc66680ab010e33140d6808919a2001c05993c319820034181809f197a05fc060872518da3274091430f8e4a31b415dc591000d048e0918eab00d50abe00380fd052a02246688087198a003404f8cbd02fe001c6928303013e32f400380c1016e2e6c1578705024604fc664830f06360aec36f86e10e8a1e5466c861d29520ab4155852d070e090c8b6932b0b9a4b5432d42bb8e4a07d463642af8e4a31b436b81f4852b027c65e817f000e03043928c6d00b21edc36b82af052a07d466642af9a4a001a14ac09f197a05fc3928c6d000e030405980ab17363324187831b052a330401b8f18852b069485241f3813e32f4665817f000e03043928c6d221204d604f84c2825f3adc0f6409f800e037c04f8135199e12fc66b8cd50e4a31b4663812f19860f743c981f319a6111c29994fe83e703840034135998e04bc661826f013e129409a86d70ef63adca5c86f5002e0f7a09ac72518da001c06080ab026a3c1409f8072826b1c946368cc7025e330c04f84a5000e030405980ab17360c0c341813519ae12e42ca806f00e6330401c82af03524294666413584de1c94636800708a23494a5684fd00123f94395412f81561f4c664412781be001a07ec0df198d027e055838e800f03f46678295000e119415d8cd6800f03f46678295000e32f40bf8ccb024e019c1f1400786b204d4669812701fa333c033809f025e330c137872518da02ac09e8137060604fc1b486d71d6e3cec0f681f3198a001c2bd94011f0a02fc6688ccd051a0dec66d43698e4a31b4287809e86b30d646658295024e03f4667806706d232f41f1c18119ae39642e34369826a334c09380fd199e04bc661809f0e4a31b425f8cd519ae14cc1ee879329fd0d6614a80fd199e05fc0c186ea852b0d64662812701fa333c033809f025e330c137872518da53bc02c82950de60224668845f017e0a3466d83690af612da1b4c12f198653544514359824e027c0978cc304de1c9463694ef00b2021c37982958e4a31b404f812f07ba330a0fac039295904d609380fd199e019c04f812f198609bc3928c6d29de016422c8135017e0a34662808703ea1bcc3a786db0af6402c71e8ccc83eb04d407e8ccf00ce116405f829303e904d666c813519a2022466d80fd199e1164093809f025e330c137872518da53bc02c86190b02363466581f51ac2406c3ff836f0e7e45720facccb08b205fc0c18cbd19ae12fc29b8528826b336c09380fd199e027c0978cc304de1c9463694ef026a332c0fa940119b2028c62884bf0306335a0fac12f01fa333c0338ec5013e0a5c66d8135052a332c0938cc304de1c9463694ef015615ec0fa83ef014604f41ac86810b8253cc56341f5825e03f4667809f19b604d46658127198609bc3928c6d29de397425281f5197a12fc66b818318a23362157c0ab027e3c141888cc8826b) (ReplayFast.packedGroup 6 0x1ab48314ed18056008c6c68f8926a13b2e34d853c9d87100475fc04d1f1d3aee2568eb5a8b200448874ce5810602246724eb3a9ce0492756c45307c127f633489fc99e3021c041808919e13aae2f08f449d5322dc9b942af86420aba751c043078d3a7e32d8e8b894612840174e858892186c23b4e8381be0e541684e818f7a1f5485384351ebd321e3338c869cff049c231902e9caf384c5894515828a1452726ce090ba1388e0378cd5006a000a70dc2391edd37de32a91c723de13d20b7c463273504060b784a302011d5e06687569643395c5594ac1810a3c9a53ac4ab191525f65908b5692f714242838a748d8710bc2dc45d79c22386c8e845c3809a0f521c8c4211bed057e47289e709aa27d20abc0d900c2057c3618e050bae108c05f8f71051e0e4427b91f90caa19642e885dd0e423dcc01781570fee3e240db439182be1b0c03080d91c0a175c7b893a508460e4432b86490c9e170c2ab93ab12f6056ca0185390d4125ee9d5806101b202fc147918d02be25ec29b8189269e4bfc560872c92f7334c19693648723057c03080d90d86175c7028f71274a02fc147918d084617442ee87211ee6055c4be9403072225ec10e4b7396e62de42d38b6a92fb057c361806101b238142eb8f710ba217743908f7302ae1a7c27780bf051e4634211818f12fa38c4711821c9c631c648384e23a3da4dc24bec7211ee64e94030897b9f124cc40f2497792f625f42d389769c0b10842ebc4f909f6396432a85d68d87036403086c3084237dc27c84fb1cb2195432c84a30942173c2ee87211ee600bc0ab87f7034e2b148944df78a3a13e26d9c08704da1bca479ca7911e534466888f39275d357e2f18d5f233a3ca26d6c2392749363619a8e8a9b0747a48cd4d81895212ac6aa4d798ca6195c2ce4d73846e06da3a3c74707153466231842498f731ec0a28d189ac30e2c77a8e669abf15c481e81e10af134d604284ed089a4aea699c1c703a600ba63bce1918ed34c632b82e7264109de13d82771b11349e28d91fd158d34960ea92f08963125428884b093fb19ac33289fc96ab2c9c5aa48ad8cda22b240ac5a7102910b60ec842c9a2f19bc91a4d15818a505a039c0c900e5344e2248f46996b00a465a41b58ac206d20b0c17b02c13446225910299ef10bc83f4b9b8c922e6a361c0610d8533ce2228fae99d7165c7bb406b81c601aa66dc3491ef13366a32947a99af030ca094151858a054266ac033284d334e0a9940299a319fc9f34ccf88c64e9a666c1432771332e25493b6999301949d84ca78d0e329a663c5db1f813316041940c99871a0c8644cc180c24e2265fc2e724d132f62249342996b007490145698cde15a2657c0c91a9132a63309294994f199483d47f58fea29b253ec5e3237929de2da811294e329c453e850b14ed32762e785d508ce45a264ac3ff1f2532460298e84991705e4a0e4c83880a22440ea83ce98ff0a342e5902a98f3172c8fb4c6d83061a8c6af4c5188f6177c30083ed22fd2e6e327865707f50f4e1d583d296ef179c953485da726217425b4b758cbe35e25b7c4111f0a103a5b6c201036d2d86357869496a704dc999813c967731fc3464b3788d2183a598c5ed0da50d561aa869896371db46b24aed8cbe43d2564d2c708ba47c2563d421091614f2542c7831c120d82541c1bd1bed29e653c8b6f0bde2dd253cc5eb0bda2db2479cb7316f217a45bb48ef9da23c12456c5450bde162a44dc16d1ee521862f081d525e645647ae91bc90bb117470280e11ee120562a091bf102a449240bc5d50b9e1ffe146861083df17b40f747f591d2135452f47f3a8aa18f2269c4d314c51fae0438ee68fd3037c0cb47df899603bc4d247d98bda466c40a858a8fa7048418547bf83ce39aa3d9c23f036d1e860b68aca8f070a3c1024759833e44ca3a7c1b91ddd1d1e74083068ddb00fc1e186ed011d1d060de87bd0e961e842b3453f8a7e18fc6b985d08e7f03f42ce473589a24482314c62b0c521a82394c65705ce0b9479490fa8e4b16a43338ede8e1b428c7dd8133194d1c2e1da83f68ddf045c08883468dd717ac99a46c381b2320235ec0e90dfd18ee2268d108bf352b422290f68be7014c02781768b9b40449d745c981ea475a2cac33f0b29171e7ae92b106c117062ee907683bf40f40ef81ac87f70ed41fd41cf894612840e745998d6641ba2cac1ff22a1164e2318c968b232c9c5b0458d8b5a1b4a29ac349195d14be81e857484cf177411c82668a1f11bc30f41dd822e0772286c5e103a6474a27ec117000913c69c19277207a3ca497144c3a35639fc8e844bd8bf64e8225bc6b50bc20b1431e448f8bfe3eb2227d21705fd10b68b78e1e8833153c98243e387de473a1eec66515d90e4e1f790e4871f07449a841dd83ba0012190d1430642135c569437b80ca0a44904436988c202fa04fc09f19ee33ac1228cf286b31a741ce4321a2862b7218dc50716610c3e58d850b166d0c1659d933b16a50abe1578906857732a415d8d17028e322a15dc145028631e2157d19111f90a56041826d048e3a620f9c5e1091507be2d385410f7d06be170811120bd06b62f1857682cb179c9d24163861212ac741413581da3e1a094ce8706de201470e876d0bce48441c441278bba08e42ea4123862e0e4c1c240fd8cae193c19440ab8bc6)) (q (ReplayFast.packedGroup 6 0xb747a5d36510953a7e74f8a1e9e9305b416e90709e8f17ec82c4f3b8846173a539ca710a1214445394f37844e17848ff4d47824214446a34f3594de29ac50e894305423592798c6050c0e02fa794c60521a6117c8034f0d85d62692770c2b1057e02fa762c0b50522020410f4ea98196352274fc50114353a4e50d8503144126764ce8503132d3a2e0fc90e09cb304f40ae4941a8922502718c221043a013406d80809a830b246a0401b803645aa717c01b1d3d388600d8e8a9c1f006c7544c9180363242699c01b1a65357e00d8d5e9c0b006c7024de7803638c264ec01b193934c600d8d308a8f006c2a347f380361fca42ec01b10b9378e00d8f488a5f006c297472980361ca2227c01b089d073e00d81ce83bf006c0ef436980360da22e4c01b0b910d1e00d83468a43006c29046ef80361bba386c01b0e19373e00d8e92891f006c2474da580363b126b6c01b2149356e00d93c28257006c0954d5980363dc26a8c01b1aa1355600d92809a9f006c81e4589803616226a2c01b2361350600d8f4a9a47006ca154d2180365142659c01b285d32c600d92ce9903006c7ea4c79803651d2159c01b0565237600d910091b3006c9dd48cf80364efa465c01b288113c600d84f0917b006c9ac48bb80364d520c2c01b030922e600d92469167006c98a48af80364d02454c01b2119228600d92168367006c0d9488f803647b243fc01b26c51c6600d871890fb006c794487b80363cda43cc01b1e6921de00d8c8090eb006c8c642b580360ad2439c01b203121be00d903690db006c807486980363e22432c01b1cb1218e00d8fb090bf006c7a8485b803638ba05fc01b017d216600d8e20805f006c0174857a23216640da48538e821f92428c3150275212e52b88498a022982422c23924f6049a41cd39f12cd20be3f29316905b006c74593cf005d20ae8ba920b0b8a45ca414c1992161209e00d8f0c904b077440d48218036383a40fc0951c3505961138164903b1774350481b803645cc82382351d1519ee00d8117248102ee3599178817303bc09b40b3a4ce04da033c5ad2891006e970818f003501963598b7480c717a498b4061888a0f6a013c5ab1e9d008e3898f830849006e437802300ca019c2cf885310d202ec05c80b300c601847cf8dcf0d0219fc1c2801b10fa20b446e88631176103c1b781211aae36047e68d588037214c00d8dcf0172019c032859f01763e7c34083570cfe1944307867b11b220ac45c84d5004d19ee33f88530cf6206c44788249037214c26a88208cf719fc340865110a6018c013882f10ca22f40908d670b5a233c2c3c1d922b1009e05c838500ca019c2cf85e710d20184013913f0bae161c2828857081e144442c918718f213d2011c0231141161e03280670b3e179c43485d71c3a4e4442840238046161c7a3887e8b0f02e440d80230d5a39e433e83850cf6214c434806700ca018c9708d4f103e2144439836f024235046aa85831ab5008e40d882910d2008c46788cb21e6216c1b78d828047206c2c380231039161e1a0801a8047206c05c857b0176184400d80230696209a011c853016601940318d21032e427c41c80231a8a161c6b6402381720e140308145095a008c658483980ce0194031806119660514691482781720e142bd80bb0c2221a403385a711b2212c42f866d05aa0dbc3a38581104d207605c83850af602ec308885310d220ac417881d0b4e17b41b78de69037206c457483588623ed2414c81b115e20a441a88a900c2019c20780b30176123484e867d0c9e427c434801b017201941a5944305a2087c0dc8839016602e4168857b11663cec4364839909222f47988856906b3d1c414c81b10a6006c43480b910fa207c1a590f310fe2114428838506de20a443d86ad244a177c831887303723b82414c87f0af602ec05c806700ca185443b86111bce3694413c5831bc5206e3338f5310de22a42d5868d100a1db440d8875105207544138834905316ac032806122b2087c7b28878904f44d4434481b8cce3d4c43788a90b561a3440086cf00ce0184207846d10364a6c467481b9ea6199c43788a910d216ac34688010d9e0184033840f08da382c40d806700c221a433385ab0d1a2004367840f08da382c41c80670af602ec05c80631b5e510c306910b111e348240dc5ab10a601940308827103636bc0ea8829043e3d9614b8f4e90df214c059886f1a9e065a7a9d1f50ff61ef42a085a90aca0efc437806700c210327a7c6670bd22cea7a3cd4f25c13cee88f88389e73178c8ed4f318bda130a6a7c47f1ff921b605d80b900ce018c2f686111a9d006e00d882110a70624970402390da22f200dc853027e018c03080230036046415d4ca585ba1f12429cf31115e214c1818f3902e202e41c2915690a702cc09f886f00ce01844298ca51f9a103a429c86900ca018c429832721d60dac331903b111f13544474f3980c6018415d4dc7895a367243bc06700ca179c2f685eb10ee479c43c4dc38372397a6a7cd4f1b8612b46e34dcf817602e403380650cf2373a798c69925c13cb62d6866b1675348603380651a413c9e2a093029e3f17a430f4f138a82169c2b24ef589aa3a1a776c23f06cd3ba602a92269dcf08e482683650cae0b8c790902e86bf0d7c32d4ee182423c5276fc5e90d871b0c30f4edb8bbe) (q (ReplayFast.packedGroup 6 0x25f40a5870b03121fcc2ac8b0b0b52287c510cad709aa240250fc5a91d0e20143b686a924bd156603485a90ab228f23f9c47f0d6614f428f87f31bc6176431b92b11eba420a4e3d48d1ee525f6532806928fd1c2e3858aef0e1601a42d48af08e174cb403485a928d91aa681991168d13500464e459580aa0f522acc14b0a170df481144d192fa2cd203ac07506590f8e3549392866711ec24180be85b30b645774315846a098a188d40522ad01d616d8315026e03bc17e40698d02052c0ff806919a2165403a833b05960ccc42e821d272e012c0f2855b1f0a271a03ac14b00d20f8c03a868103fe4f4c66883110b3e0fd42138ff5109512d67ed88fa8623052c344807580ea0f8c0348595233d01d60a5806907c607fc668868127a6142c03a83110b3e0fd42138ff51d3d0c462858075029601a41f181ff19a21a049e98e9f0c02109c7fa407587c628ac34081ff00d2052c1f180751af2167c2688ab314424f4c27f8df7143d01d61f18a21029601a474387f91c32179c89f94370a0a287c24d860103fe334434093d30992378c25a888f062201d2285c50b0e1615640a5806907c63a1c402876d15760dac1c482970c6e0e0c0d94abb8d0207fc6bc859f09a20fd455986490caa33449e9944f026614846f183f1084e37846f2843514ad2ac61c180be8ab3052c03481ff0b3e0fd4668868127a6109c2ac470b8296142c344c601156115667fa925c8a170f8c97244d18a0a12fc9cc44b58936488c7f5869f0d3618f48fb84f487e3015c97440758c06180405f8de300ea4e5a1f1c14b00d207fc1f783e309a2180c0a593f3017d01a6285814b096a01a450e407b83fe141489f85e70b3e11943854077890a02fa034c50b0d0e2aec3fa814b096a01a4285868903fe1a0419f8f91166e0dac537855910321db41c48297272e01dc03d834726ce4d6c2ce83f10d53180c05f45598d661a9c35485e70a0a16742cf853d0ab23e6255dc14b096a01a455d860108fa18dc14b8f010cca345e3348ade9577052c25a80690a161c2c558c60310dd1c2e0ff86811af216742cf86490e15295647184d5135129360da8b02922f0b0475548ed95be1354484450b829612d4034847f26d607fc43784d18c020fb42cf44b586760b2c42e9425272e12d44e3833b05964e5ca12804b03fe1a047c88b3700f60d1c1c093ef017d12d6025833b03fe1a049b0807f06663eec0f2406980d212d46c689ac896b01a425a8d8d135112d625a80691b1a26e2034c069146a142c0348a39096b07fc26884b48a172934034c91700d2295452f88ed03fe298c25ace870ff21e7470c86651de6345c285836b096929565378069922e1a1c157891700d23a1c402876d20663e3a47ecd7b11f912d62f391cf1af20f64a27811b096901a6034836b15be40e48904069922e2b7c57c89090cd201a40dc85a31576040c9954917922e2ac4749491782961a1c48b91b3122e29527ddc02905ca4b0a7c7c1ff0d023b4252acb37067e30c40ff86811f220dac52a8077068e4d9c9ad82e307692cde19f81ff0d023cfc8288d7908ce180c0c24ab1922e052a52ac1ff272e088414b81b914a9245e19f807f28ae4e5c16082cd0d02053405f85d91e51052e558891702962ac42d68b3714d53e2657a85031555052e0a58ab1122f16b4a30480d90b210420a5c80d031e052a406cab1101a245a5add1e90d4d245e2d68ada901b203455885ad1d2a07fc2d68a410d024484402876d122e0e2a406c18902972ac42d485ad101a052c5ad490f88d20a1c05f480d956251e47c78f8903fe2ac42d686811f76179c2ce865515ea243c768933706d64cec4064fbb921e387448bc36b1da1243e4878b2509aa245a487c4d709a2243a7c4cab10b5a3e3c343833f00fe07fc11086811f224d846998e5703fe1a040a692050aae0dac7c4859c9f1f2ac42d68b149aa704cc6a94ab195fe3eec2d5946b15621a1c5048f8f16813eeea3e8ab1166f0fbc34181ff26c23e141f1894f0aae4ddc8e3802f166e01e4143840d00ae087a7d8c51b244512c628886691c321e74883857f09613eb603f833f1f2208846b6802f076a10327d3c4d511fd3e7e32a859c8e7f1a0414282870e7d3e46173936e9f1f14045614ab195622bfc2d58afa95632bfca35818f147651ac0c488ff03fe1a045818f8f1da20dac36684d5163214045584f8f95aa13547c74ed185c63b441b14f8fa22e0dac3664ed1a80a0cc26c6c681066e0b6c434cd8d1da20cd49a881ff10d20cb466881368e6b0dac88b414b8d0e140c56140698e6a200c368866926c207fc7808297043e01a403c814b111e046ca274a5594aa0e227c6c61907111b3670e8e870c321b327c4c5e71c393e0e1be833b24090cce16d83331f0603bc1964f87997e4b0a7c2c1ff25e93e0e43f93c69f030d1459782dd158a07240eb86610dde3de62e492729eef089ca1a449d893a14827bac7f91c321fec3ea86eb264a41ca53fd1e114fd24de49b8f71831e4b927b7d30f0c3d3d462f5850e9e9f0b741a29078944b0dac65249379e9e299453789dd1ea251f40b6866b1cce1fec3ea8f6f144e263494689371ee20dac41c83650826089c11c901f14493dc673387f91c321b4c8cd90730bce288c9d08a249edf1fe470c816d231214147b2d0471ea719648384f51a8fa3a7c1b78d609e9f) (ReplayFast.packedGroup 6 0x21bc30083ed24a514d629a8c6d05fe045c63ac5c90fbd31b632c82e113490c0617d8301022e2282628c67b11420bf2549c59f0c6e07f41994a8d89ea19447cf4a2788aa31b2511c285211527ee1998636872719fc1c949e18cd219ac4fd407780ee01a46288cfb126e27840ea8c75052e0af451185ab1526289c54d91b7252d288e03b89e10cd62a345458cad144531d62f18c7499f701dc53385a91fbe299263ac269012e4d7a628c07718ea3142656cb21152131d60a680770d662dd4a4249e180d2277c2d589e098a3299c2d58a6a9657180405f4a639692141c59549e593ca14044ff410f8cca1a9a03bc077015601a44ee810f14d619ac5348f71143a29bc79a836f14c52c861b78d6514c743b48394a0b86de41ca3f9d1f91d251ca69ab91868d13452c2cf410f9fbe01de034893700ee043c34391b303121fd2087c6890bc201dc034872913ba29bc52f8a1d05820dbc2eb8ef30bce043c53147298d124e4c69084b68d1306d45324347868a3fe208dc0e1017d043e359863480ef043c0348937058201a449b85e125ca1acc31a863d0c02180c03b410f94de043c08d8687291e295c50488488237046c03481b51f0227b463e8a1c821f046c1a4866105ba397c59781c903ae043c1a38f788237046c53745a395de12ce552850114122b8a08dca650f3e01a44ee8999143a250c16a81bd241a130c99c8f150e92179c282811b0ea61efc59044b18a022552195c54f21ca0eac94c431d9d563e2203dc2250626087a034c72900d235b403d832b027e12cc8ac81d9136a26e44d485ab09aa26c4034915903b6331c2a8865f0d0207fc95384b121ca179c1d58e1d111e0dac18e944e896701ec6b6872900d2168c2d58dcf136212cc4cc45a380f61ca47628068865701ec034832b22b2076474f85ab1362238c19f84b1998e176c2a8865f0d0207fc8728cbf07563792195c07b0e5201a43f984b10b5626c41958900896326d4482832b867e3c1a03dcd6d00d212c42d5832b027e01ec2a89159288606e40ed85a3194e288434787fb0e960bd4081889b24bd168e034807b22b2076c0dc85db24ee1544663832b1ada197c34081ff254e43942f383ab1bca223c6aa8cbf1c5e03ec19d944f06d6168c70e8c751489168e09f84d513f238b203dc32b027e12c42d58d6d00f6329c510868f0ff238645828b0b15ae17ac839929f06d6445c572407b865604fc6b6872900d2197c34386810a9e07fc95384b321ca425c9b387f508ce02cc1d5941f0ae2477c245869d032e14f403d8a6e865712c42d58d6d0e5201a419585510bb6510c2d1890114ce0cfc03f8aa70a062bc40ca8c51044607ec42c86888b4745640ed85db24ee1544663865f0d0207fc87283ab111e4d9c7d68e2f09690cae25885ab1ada01a42d18ca7160a24045858a67067e282c2f1919d03aa510c2788d311af2193c0968297057a0cac51e836b21de41ca505c4b10b56168c4808a6700fe0cfc5858b050bd635b4394860900d2256c50583cd154e140c5788195147a0a846e08c510ade097c1108d8519f639b41248db698a30cfc278812d26ba0e0c7244a0b8b562404533807f067e01a42b08dcd195a00e403886d91efa1dcc1cf83c68b4735b439480690d0207fc95384b321ca425c4748467017e507c1438f8e89674a9c34081ff21ca119ca0f8d2d1e7e3142258cd6d0e5201a432f8a0b1f2215442ed9159288649dc0dc81db1d3e2c5456d84d51dea168c3fc810305c612cc58384b111362ba2259c68103fe38bc2598ae89f231ca43f98e9f1ada2c1c58a8b0d236a2b6c70b84d50ff23874258836b222e2ba274fc7291d3e062448247f39ada1ca4034865f0d02153c0ff92a721ca425c23380bf283e0a1c7c782e30fe53e3e0ff833f064e054c9cb4f0785b640d2762c9b51b9f0cd40ec8e5e9adb3c1c2d58ec500d235b43948dcf1e06497a7c2c2e325513c1e76280691ada1ca4555850115d23c0e7fa91ef1f613c067fa8ae89d8b1ca40348dcf1d3e3aae2d5924e9d3f1ca47c44df795ea135c4824d6d8d06197c2ed9159198e2cdc93b82e31ad9373e341865f0a9e07fc9538f8521ca33441fa91971b9e379474985db1bee183a749c1db039600ba6fbc28725f20fc47624de5a21a49dc0ed802e9b9f1a0c0ff90e507ea4a9c19f91711b9e507c0ed91589bc345ec282940e98a3153c340865f21ca16741f687f281eb03d459e431d863a02ca3f9c681283e02cca27472980d2177c39487f31e8a0b3423f80bb0d663c0c628848f1af71acc6bd8f0698a30b3462880be9af711a429e4d7980fe0cfc11247299af21ca403485df24ee1fcc278802b003a35ec2a8915911760e0c199868900fa085424786369af701a43f985df193b13c40158c9c9af301a43f985df09e200ac59b8c9d996a493259bc65f0aa2465a394c7f300d2177c278801d24ee1ca432f86810a9e38bc926468996de103c05b8688848309041409192966b21f46a78570957717f464b42038d02180c101859c8417100410590e492fb1a0c95547f39fbe01a2385d3110225156603e8b6e82971404571406982961c2c034897d0ab206243f98a1f1606052c385818900d22bec56a88ff154a385c3fd85010faa2b8c55d8afd0bb23d1405d82cd091d2aee2f7917b1c3a104c1b58838945714144154a1f9f4e2b522acc0690b52)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x6c403b802500d20e4c2de842d198202ac4f389f113c6448428087f913d238640ef89f68b7b01dc0cd81b1004a01a4343842d02bd0e4e034819b020e16ac4f7806900ee041c0cd81b10d1251142a781d905be0e4c9628e1f07960bfc33d81f9036e27f44fb82270d1e1fec40087d50d9e27c44f1892d13ae17ac2de82a127b91a26343839302bd175e034819b0da906c60cd80251179066e0cd81070b5a51ac0d8819b0cd6041c2d68077135e2bf42eb807f031e1a222ebc19b020e16b42d58afb0bae01dc0348a1f07de19fc40192588baf066c08385ad0bae51aa35fc24302991a2651d87bf160506c60d8819b020e16b4a3541b18362175c0c4819b0cd6041c2d6807700d2287c1f7867f15fa2c0c4a7818f0a6a28ec0e88b210542256217ecc6d068a2b1417e81d718e9175e083819b0b5a2bf42d6818f0ad328ec2a5cb030a5f17ac2eb41b18336519c083419b8362066c055814c892f4c24579439385be076417f8cc10a9e197c1c981f91ef106c6012831d0337062403b8025033610b4055866b020e1a1c0d88ca111da063c74882a116422cfa13dc8f709aa2a7a0d8c077020e066c0d88cc101564454081818f11364984366925c836301dc0d8819b004a10b466080ab0cd6041c4d98a550d1e1fe470c89a30a0226ac4dc81dfa55a14148fc81191135066e0c481b1020e16ac03489b1160a497c0cd934f1fea146c58f8d2c8337240416a88a30cd6288490e91150d1e01043fd87f90ea64fe456b810502421fc4185819b04f61bd439186bf0a96125c3f741b180ee076416f82ff0222078c297887d1a9e2c8c34e81df1c3e06c408386870da207e41c981b70ad23a4465082a111da43c4282853d19661a222b4c66b020e1a3c3fc88051c321db43ce85690d9b0dbc3664569a4ba15a44b1479da4c228fc5228a2520e51b4633581070b5628f45858b050c8a256a2b4c2a1144a0e220efd19d035e21f40ef41078da2062408341b183b20b7c1a482fa82932da42d48b70820f1b440a4802500ee01a457f85a9160e041c33f83ef100642d2083c02502922bfc2d48b0d0a86241445e88a7115601a44e78a9315b604842b489b505aa385c88a9041243a06c43fc8107020a125c0dd87530d7e0c2c391827b0de915a60128adb1526052457f8905117a01a470b87f90f3a2c542b48ae9036a3d3c7a448a18bde175a401c51b1671052601281491f111b460128f88885b0e4c9808a8d1af505260a48025155614045048ae8829305240348025139e2a4c0c7868f0ff21d4c70e414980d200944e7807703b20b7c0f182ff02060444297887d085a07e41c98a930d1e200c36889f3120a2b6c0908148885b01dc16f842d004a01a445089f3161a2aac5208b07162a0dbc935850108263c02450c069004a273c549868f0ff61fe43ea8e19161a2c1c9548b1485bf195c16f82e110fa4b12216d0571c3e10b408b88a09c3b009403489f3120a290458a8adb136a04849504dcd98fa2c526c2c3e9081922861e588a09af7153c32f867f07de39d44a790a110f9339e11a81b69983076c20c47bf85aa17ac59091d109860a5c40981b9043e1d543df4b2b8936146c90a4a939d2a2b6a301cef725fa19fc1f786030b850f1e4f584d711c9006600c8779078d28560348a110b522852546c2910c1d281611a8e8a917b01a44f985ad13d9183e22e860e87c7158c9ff4025940a009425b85e107c6198482988bc940f2afc2684a0587c600947a7807708fe0f8c45ec06910373d2492643e3804a01dc03486870a1a206c1f1848300fa4cf464e90d090370b042f080ab03aa465453e8a8d1c1212dc202821e87c700942868077122e0b042f080690d0e0f8c25b86370bce22f454681b9140e206c5024a07a8e639ec9f69044940b01a49658a050d1d206e40d816d08d23c847ae8364940b1fe470c8a05140e26e42eb89930b522652503c7f91c32339c502c069140e2814a1b8a010b5227fa45ec02505820f8c31b936b1655180e1d789a487c7009403b82c108f6180c9c983e30bc222a47ae836502e609921f1c60300ee11ec1f180248c072a4c012868700d201dc2f082c10c062a340e3847b0a1a245c05f8231249a45cc45e816d1df60f9c9579349032d2a4e012807708f6330428689170a52206a546d43f1c12098a301c07708f600941608a8d07de02fc3018a92951b01dc012891708f602fc294860303fa2a349264cc180ee009448b924c8a1b025c2864c9d881e10441f483d4942f044c27c49e18f6216ba300c66713c1009601285df0c0201dc50b8c5188fe35ec05d4b2383b222e2187c30f0a122c8a50bc0250bbe327403b40258c023614300807700d21a1c6e6814d08fe1acc0c78c5118f214f42828a171c3a16a450f851f10de378c31b92b1051a0a448c38361004a50fc1ab86590ca60bac0f282230042330270ed30d1479285e0348a170b5227b2502c069140937360c48601249e16a4a354db7a3de4abc2064a1780d227ba503c069142616a450b4a05940e16a45024d6d85d635b26c2cb0b0b522c0a6b6c1d9159603c4002410185d60402698c2dd255134b68f784c699f7177c32f903e995b4c4c4d6460180ee053423f860098a301a403b814d08fe063c0da812993da04a451d46d58daa27aa180c30103ae07246284b39893647e459c4a8d8b3e47bc5464601a6d6) (ReplayFast.packedGroup 6 0x27da0d8c1b1020e0b7c2a58063045213a22a5c661223113a60da8a0913c90b7e03186d483d317ac69c91a3255a052e915861e80c713a403a81e900c6052c012866b0d161fe470c8b0d05be2c12274c0250cd6018c34587fb0e9626cc73e8103036213a4297ca09191d13a69958abc85530e842fc422983b237a42a985df24ee39043d6937f0009052e274814b0bbe08a20a5c2a909d206d40a544e98552009433580630d161fec3a589b312ba48349168afc8553018c083866122322bcc7a48ab683d328fc031c1e90cd6009434588010d9e13a40838075092a0aa4297806285530aa4274810700ea152a031c96300c62c2a2a5cb1511422c1a274c0250cd61a2c3fc8e190ff61f540838075148a34c451e42a983d2177c083822983b21efc6f441e9845207a40a5c2dd029507a60da822900ea00940f482a914ce228453742a9804a08a403a81e9055223fc2748aef122e152c57f44e9a17a0dbc58142a99c22200436787fb0faa01d433580250a8638a476482a91b9a14bc5578edf16150e4e9548aaf1dbe2c52154c7fb0faa20040e882c1290617841138e09272a407c10e821f0bce0e8c8be84031b564e746f941e98cd628ec51e85430d161fec40087bd0faa1f2436790a703d628b40f48edf148108a633580250d161fec402874b0eda08a415481b51de22c0a154ca3b127248344c74229804a06c415485a3094a19ac34587fb0f7a352c85382430ff21d4c3ea874b1332011481485430cd60b5473e81bb20824fe41d280eb0d8e1b1478486cb09d21cf480f827904510aa615483930b474cb42d143938cd61a2c3fc87530ff61f543a587bd094a150c81490a71a960e4c6568917136a14bc4dc4393808a19ac16a8e7d037641049fc80eb0df50aa651d8a2d143a0aa448b8a4107262912154c503147106c60d882a913e10b7e8918b1083630aa401281b10e3d0aa616f82a913b912560ec85e30f7e15ca154c2a91c22200436787fb0faa1ef4012810700ea180401387290929180616f8fdf020e198416f8a6510ae4b9216fc2a9020e01d416f89ef0a8a0094300868b10021b3c3fd87d50e7e27cc031892d035e27b44f18edf1d911cfe4f1873f0daa1acc5ba81b513d91cfe48b850313d50a0e141820485bf00941548e110ff61ef43ea88010d9e0b7c08380750e7e009e56d8ad70a8a018c643802712a6089c14b8bcf153e178c76f90a715a91eb66b684f08e7f041c16f873e8f3b09a404a80be8e7f0b7439f879d15a91cfe54f866110ae140c56946ff9352254ca2486ff15a90b7e1548e1110021b3c3fd87d50f7a009408380750f5a0b7c24ac901120a15140318c87004e237c1138297179e23dc2f18edf214e23fa16fc901092a177c0ec82df0e7d12560128e110ff238643fd87d511fe125488882d32552242224ac493092a23ec3308857266d1efe32b873e8f5b009439442a98552275a3cec1d90bbe1cfe0f188b88e53048438fc13b1acd1bfe2ef9052835f06bc6af42a9946a009409d8d670242239a0f4c2ed0c2a090c0e882c12906361c6e28e09008a0aa46d5874303d21c7a2f8c5e91ebe10c430f41eb8a8a17c40f546ef817a233a2b4c0c30ad11b46141873e8d9b033474246bd850a3a0a344c6b1204919be0708fcc8c8b00ac65a4603810a33920b1c66f02c5175e0158cc2852b031414a45bd88a6446a2b4c03f1f9115960be87ac8a43051c35e44fd94422c221dec0d328710ca60a386fe820f1a1c1ab80251bb501d603a8cdb00ea02ac0e8800505ba1bbc083867b0ad2198427e81110a42397c7a7838f004a3d244fe868d0ff6497493087bd06520efc92c85651a3a190c4f88ad912060dbc6a38ae686530fa437785bd06520ef432885a08b7b10a436484632472102a2b4c075071e074400280ab126e1784160817504d114867bc8a050a4114d67fa91ef100510b61578dda87e7035c05f434793fa1a1c54988ed02be2cfc5058e90865307e41088d850cf50b8679585948337117405f41398c1e103a03ac07503b20b7470f80051b9e225a094c3ed10dd04563fa8dda80eb3634991834700ea19840128687029a0454094847f0fea04e442b932882531acc012819b149a215c0944115829a01d416e81151e95052e552936502950a669b2925c83371a1c74888ed02be14f41b792fa822b0fbc23f8603080d01d699182e100ea045414c8a93036a2da45088c7d14a104560cd83450cfe04520cdc19b126d01d603a833705c201d217ed09b10410b8616d868110d101d603a893683bf14d44964115860200b41f982fc80eb04540ef833705b61a0419a81ff00ea0ca20efc2db0d020cd40ff832d26c204cc4104115822a063c0c38345004a1a1c0ef8dda822b15a403f811506924b9c32b82e11cb20fbc2164569804a1a1c0cd89fd0ad2057c0da8a1313b224cc6518a0e8ad315a465081b512f225d4297893c8ad300942b48b3f036a1a2c5b28a4f100a0a8458d45698b7a06d42b4419b85ba0fbc0cd81d7159a1ca40b48e6d1a4516f63438e910c8a23b229ac9d7260e27da216c67f15924fa21c9c66b0d16200436787fb0faa38a42a185eb1a723dbca1a41df855e0fbc33f894f05f904e616e8ddb1ace04e4847934c83632b64090890283370fbc33f894f0a69041e0fc8ce680ef453483940258bae062408385ab033601a44f781070336)) (q (ReplayFast.packedGroup 6 0x1f410886c489a30c9c08b880305ee0be4453867b07d219842ee8557081a0ebc1d685cf0c0a163c44b4117822e200c17b82f9064e1ecc33d87bf09a208440fe8c9d10d3216492644d1864e200c17c82f70f6619ec1f481170cc2155c7bc83450696168432888bd09a221a245ec3e90aae168432887b31ef23274268c07d09a11ece2ab87b2917307f442c48ab95262c4a453c55703f235ca450c0e31fce422c16848979dc2087a3d9c1f90f651bfe2ab81d122621bfc8174869843e01ac2cf432790060d2c19348218f42144a401c34505ba225c59747ef8b5a42d23dfc16d0942108c27d47ad8b5a51a229ac535236a46ea3cec0371d511cfe05a80b70c211ca614382d08a6b2c548d48b10861f0c3c29a470385424f621f2c3b307ca205a37fc2bf1e611bee2fd80ba8d97518c5894283844a0a0c110414982922dca363c5a712451a165038b4909fe2d5a268c55d0d8a1a120a4c1490b5616b45b1429989a20a62362cf310b3d0d160c783448c0302fc42c83ed081d0d161a28601165d1a2e034926c8c034fac0eb81c90c02493471093368c034fac0e881c90cf6075c2e4814d249a108c4b345f980fa088a2d1ce33099a101a2c8c3431dde51c22a5c48d19391346268830f0b4e2afc531430f861e2d3c2838b2c89a314d42d384d08a6b0c3c5ae452f964e16445aa8507166513a62ae865512fa209a25accd50dbe1d141568d1519b912762ab849c8967176431e449da35e127401743c781ce4ecc96d4327926e29b217fd405064d06be17f81ae874b36740a28d3e87270e4c2c085831ba10e4e6cb857f1b450e3600385d08623214418841ab871a3914003855d03550e3641385d0869b09641b343479afe33b41248d888637094c95a431594e629c44bd8a80861700d4019800285ff2a3c17f430596522d1c2888b6a85bf17ac2f48b2c85330a6416f42ffa36e2a6a16fcb2516be14441824299a6760c6c182422981c212320f1cdd11b46160c6ef41af950e2a5a083d2330d19010628d8ff5093606ba013c02703121b540138189092e041c02041afa3de4732020c14d004e336c013813f004a01040f18687154614040d78ae083c70094013813f0082140c52b81df83be4932020c1e3195a010457741e3995a010499641df8c8a357a0d8c2b50f3906be32285e30cbe1a8435c815f9abe3f7a0a5c0cb00d9041e0c4802681d700b41608d330bc20c52031cded1471009e013890301d6018c26b80270a5e2bca075c06309aa2b64013c063004e1a1c4eb815f078e00944fb80eb13de19fc29a926481d7399c3fc8e190ff61f542f7917b247a1b4c20984e71fea33a2013c02701d619ac01281070d1a1fe470c814d02960194114414b81d6009c083866b004a1a34402876d0ff61f543de88df11fe010468e8d4b11c6077c47b410791ce009e075866b004a1a34402876d004e041c7ef8f34820f009408380eb0cd61a343fc8e19029a009c0a581af14120b7414c91d10bde179c980925e835f19ac012868d0ff21d4c3fd874b00c628240d881ae8297009c32f80eb00c60094083814d0cd61a34402876d09aa052c16e81e312a62a7c2808e2d0c8a32940b68d4f06d62b346f4838905422a4a0a5c4d512a619ac34688050eda1bfc89a8a92804f018c33580eb09aa135c0838027029a052c33580250d1a20143b687f91c321fec3ea87bd0966512468e8d4b035e077c55791d10bde282403a925e83bf140421a901f048a0e241b58ca519d106be4d18501141226aa0a5d3e1141239c2013c0250d1a200436787fb0faa1ef434387f512a62b4c50f94491a3a352c4d481b9153e01d416e82ff087210fc013847f02ea342a083c06309ae1a1c7488a39020b282493040418cd61a343fd874b1cfa1e8c3fc875305aa4fe402040eb8cd6009407581070d1a1fe470c810503be052c0d788f1141623d20efc1df01d60b7c2a5893685bf077c08281070cd6009434687f91c32245c114c909141624120efc8fd020b041c33580250d1a1fe470c80eb020a052c0d78a6b141629ba0a5c1af1fbd041633580eb020e0094082868d0ff23864330911902962bfc5058b0282970094083866b1a3a1a343fd87d50a8603ac08287f91c322004367866105ba446403a8393161646d48e8410585ba018c26b80250d1a1fe470c87fb0faa01d457892a915f103ae08288e3004a018c082866b0d1a1fec3a58e7d05aa46ac3fc875327f2010447f865f11fa386488c8347141212d2020c0410d1a1fec3ea8543205234740dd87ef01d60e943818c92820b041432f8063020e19ac012868d0ff61d2c3fc87530296386488c83471412077c4dc8a0b1369077e33580250d1a1fe43a987fb0e9606c673e8143254249720a5c4d7135a39f40a192a115f104160128063020e1a1c1ab81050cd61a343fc8e190296295450489ab13720dbc8c490730a0a26d44d18a772232105c616414b8cd61a34402876d0ff21d4c3fd874b05aa46ac73e81b902860c2c1c681e7052e0872082c4d709aa19ac012868d0ff61d2c1a189ad113222542a18d1d1c560b5473e804503761fbc08293530a023c72083c8e700c6135c121866b004a287443588671472245c5208a450d1a17ac400929d20d21b4c367814a80c7018c4f88063004a06c408381df13e5041e0d8810700ea018c24a8025069a4b2c4f989ed1eea) (q (ReplayFast.packedGroup 6 0x3cc45784703831e32b2195c397105508fe11f88ba858b2c7c7a08f0482a3200c40d85e1058a1ad40c784b72726179c4228e6710020cac9ca8cb31a4205443a78702908b27dc3358b11272a512a406c2c50d6a063c42284b3101a4e4a422c5e1058a1ad411c90211a5d20860c78cad28920c46188895690371e7c401c5d90d6a0b2c40190590c7a20362ff8332900729bc0c785d90d6a0cac92646c383721b0a11fc23f19611ece44488870df11c3611c93a10c0e48fa381cb4b09fe2d6237fd08118ee1eea37dc6d900e11b0e8168e8d226119ee1b5829724c518b62ab8d548c0b263ca248938864f01a419345fd8bb23d1a2c8c8e309ae26b20f5c67503d50bde35982f68ab7156c2c845d3800a50fa2e4c17d1a6915e613f8a26893f02dc70242b38bba44c413391ad012e0acc4548e7f0cae209c0b4904c889f19ac4fb41118056044422742b3908a4e3c23182b287e3177411c902f1e620e321e6c5e7271d0ce62f586c2865705b490586a10a0a1934824911c85ef11fc4e2423b836e02ac0efc49d036e1a04979854f0af245640ef92f903fe4a9c2d0909708021ca410f41dfa2b212740db868125e615e40ff92f9254e0cac668909707a21ca41f841b7836e08ec8ac81df036e13a211dc5790d0e06dc7ef86b922b22bb40a641f7863208920dbc1b703120ce42e99159093a0b8c31682f7271a178c32f86a1079a357c014849f0a721c320dbc5c922b20ce42e98579093a0d2434381b7031207dc171865f0d0615d432a8d2b02d2353c03c8411101a22840fd821e836f17248ac83390af20d243438189036e07de59f8a931d224f7c98388ec836f174c1e6849d05c6456432f8683036e19546a781691a5506de24e86830312174c1e683cb05c6001432f8d45232e2cf496984f103ee1a740db823b06ba42ec8a383308b1f353c2b94339a2b21274002834906724e342e49159093a0b8c1a480050ba60ce43168d5f005213441b5858e86730b8c19c85fc8ba745642e9849d05c618b41a48605194e1a343fc8e190ff61f5492f925d10924aa452c462d82da4f8c1b381ad046a167c7748e208c0b127434185c922b20d2417185d30bc606bc30281ad0caa154c4be8a6b14de353c04b9199253918162f185c922b20d2432f8fdd012e09a414b8a6914d60d4c53745fda4ba1a443fc8e190ff61f5492f92a9191d174e2e491590af20d245348a1d14d629bc98389428b9345642ef8c511fbd161e2a885db0baa2aec9d245798af212742c3938d233a0df42684587a2b21e7a08ac683022915e62bc8687031e161a2bccfdf22b215e414b8349031e3e2424b8d392615167e27d92c909ed16461728b6c8af345642c88fdf031e0d242bc835906d63e2424b91a3261515e62bc8591867612722bcc22526be01342bc458fa16a497474b925e8b0f061ca47454b844e321a268c3cd079622ea24ec4d1249a152c8ac80270bc646b40b6849d27c606b477483d1075e23722a5c4d109d345640a644d1a2b2063c01344b1a15a05b43df8ee91bcd1276322816d27c606b41e683cb10fa10b638c9446876f11747ae438f809a10141e8434b8b8e0ad431b4349a2b200921a2c5d90df50cde6a78e2e865b17cc7b943118a0625320d8c5e103610b6e32a85ce8393331c012400586220b6c002831105ba41e472f81c910420c44002849d0a250bfe7588b6e85f719f45b042dba63a200a0ecce330c6501ae2e885d30aba1092002c06b071e001203ac02f0b9203bc264406b80d607649a8806b03b20d148ac802680d70c4417d806b00ea200c0ebc68103fe4f4a035c06b06223fe208ac2ff06c501ae188800506960d240eb932300d21a1c08a8311000a0d2c1a481d7165e4c8c17d85d900d21a1c19b81c90bb2085403585951dee356c2ae85cf0bfa18b45b7406b842a17641a2840d08223df4a0083b700d6173a0ebc1d703920b6c33086831c1e0cb42ae813310fd0d261a58207000a07ec99181d703920bec2ec806905b60c443438661165e0d24707882701e20d9c7398637066613a21a4c115066f3d142164301891e174217ec8271e7600ba17dc00505b60c4433082fb0d0207fc03a8557197e0cdc17e8f8685f700141a2831106924c8c258830105b60bec0dc85911e064964777925e8963370c25843018692001416d8311068a198472f81b90392075c99184b11c1e157418044b18d0e23b450f8e9127be2a4c38184fc893b1efc180434ba6a200121a4c005062201a46ed43358bda4c5a193ca110b562832188c33500090bde716850104f507462ab92f6800b0d1416e9365068a001401381d0800b0d1433080050bb2414c40d4005800a0d1417b4117952a296c20b8a7a800b161c1a288030696001416e802726ca144a002c3451e9200141a2811683a3200c1a58512800b00140e8834510060d2c193831124b90c9ea3386ca86234b2c34688050eda1fe470c90b524ca49846b29123054212c44a841d185ba0d140e8823922620ac491f4005868a001417bc027022f200c1a58f490a2504062a191a6800b1bfc08b800503ae200c193889b042e3274080860710d10406330834510060c9c08b80050392075c10b8c9d06920b7424e83110412167c08083e907da152c85488ba820311e400285570b3e0fa443f810118de08f442c4117864e045c40182f705f2229c33d83e909a2) (ReplayFast.packedGroup 6 0x463a080c16d1eca089c282849728d63e2436a81012615074e33c81c7263a05b48b9836527c632e429492c723de3a720e3d31d0bba36bc0e986790aae3ca40e382390ba21754790852706c9071e0e38ee107c9074e45788cf07ca071e0e981c703d10f962ee82691ef6025c1f248cf800a0a5c467849328d63e2436a8cad2616493c33882d50bda15042d38fa8919f13d42108ee0915f141440cd46b1f121b54985924f0b4e12448df881110321ef43b690ff08723bc4516488f9dd60c42352c1b906910d366f086a4865f223c197411183ba0b740b49345069a044242bc69d012a396a422d44d22e520be32f8844871b18241488e09071920868dc89a08fd712a43f547f3800a26ca3f5cccb0f021e6c26f475f874610dc31d9347011d1d3e22d80be8dff1d3c4e546f38cce3c9c8fa46b78d0e01a404e83568c4b021c7de459189c61492285c151029909fe1b48da50a7905460c78797067a2ae4842823d031602fc19d8187000a1a2c3cb833d0a161adc7c193a906fa16d4034815108da184471d84592096164434888010d9e1bcc18182970c4a37746e5827f1bbd1bce1ac91c70b9d0546034833b1baa061c19d86b7240e05cc03481508b2316441a1944928ed054637981511bb51bce6e9843319f11ade3cb86f30d6e4932379d0850a16333c2e2833b047a0df42da839d11b20b241b4833b06fa0c0c3508c37186630bc6138c350c2e09fe13f84551e361a8c3af4695831602fa1e6c04b1bd104561be82e3022a0f32342c0250da518ce2f3819e8c531fc43aa86238ece0e2a2fcc36506c6171499f45878cf21a52259c5ef0dfd12be18387a28947075411d44858e8220ba215c0691c49109631184310b710c1e0dc823a80ef19c403b830687af00941a94323895212bc6b3430d861a0d5a180c68d1cce199c54842418bbe09048e5830108561094663915908c6161c31b825300950c0612083010c6e177c8e5816f217243ec2b9805719610c061eb83230602149c2ef91cb0fe5120e0f081cd005d0c2e185806c87af09046f490b923060c0411d926c8647177c24185730bbe472c19183d68907177c8e586550aa24c4427b447d826e22bc78243d789ee128c749432388c2378a180c2410bbe1acc1eb863308c6378a120c5df048247dc95792908483331c2a882410bbe4052120d1590aa2177c2418333091e0c047f1804a8417017c044844b0de507661379126827b082c8304053813a009a027c52f013a1a12025c053119e012c02b804f27ca014c259412388f62082086c0051959014e32f85df20a6013c0d3814d198e014c241847b10ee1342029c04f029a331c0d384d1029a013c2ef81a7198e21f4145835d00a6331c43e85510bbe197c837903f065a18a40798f21091e048c19185f880a718cc31b86b5065a04343f4404f827a09043598b75119e0084029804f20ba06340ec905d0d662dd40028a6d004a26644a0925883b31acc2ec859903b2123c81842419fbe12ca0ecc5d90b96076209ed2a50cba233c00e80210096014c027921b04824174259848508fa063c84f818910ee0fdc09e87eb143a29bc932930d06de360442b88ea8967233c027805320ba4932120c6ad034e090425982131dfd233e0d3800503c917f62fe91be917b0fbc33f87de914f03146d947ed888610bc3f648a1806a352244cc0cd1eb23a62444c76f2291221e382877b095e1144a05913684c30984196473f8e7e065a43fd3650a5521a686391f690af243463d8147028632323f5c85714c9184622e86108d17063c19d833d055e1a2c6ed47e38ca21f8a13acd9708a2367a0cfc0690da5017602e819f04ea1faa406c68310191f6633687d89093117440b48458bb642b241cc67d0d2a1a74830910d0a9e19740ff90e5197e0eac74945718ae215cc02b8e0e83574cbc0d548218bb2123c319481b85c60b042f08e1b209a08e404a881b0601207e171902d209a0e0c40d83f1057e207a40dc55d02d2209c699809704cd203617393749007431c21547e38caa19647c3474f93aa169c4e847298fc64c5a381c2e3205917f676b8f128acf4c74936453f8e7e1ca2075c0eb005d143e02981e48a13199452344d788d218da1f2c23703d10f361be9164856700740b5810d1ee50276002809c83d347e4416409d831e027401281e9101a0aca0f4c09d004a16a415986b5030e176416590590bfa12cc2ff9471066607a2159c09d0b5a3e220f4c94713be487c4cf41d187d20f920a8d35311ed02760c7930b1cce200436788210d0e05440c78561013a07a426b89370566061c47b846f1ea2143c94d85e7055e24040e889028567061c6fb41e995ea2a8c73387fb0f7a07a457985dd056608e40dc902123162bc4195cf31274107a673388010d9e1fec3ea866527b502763818821031e399c3fc8e19048605441c3853f0ace140c04e81e906d64474369919b0a0a14242f38aa927420cac55a41e99cce1fe470c874f15422aa41e69436813b399c3fc8e1910021b3c3fd87d50cca0d4c71490290dd606ec0f4809d1d8d1d3e0b688390f8a0d940c58659277a0da4823456782a23e2229fce670ff21d4c70c87fb0f7a1994121838713d60b549fc8af51006177415982390e9e06e41b5853f0acd200e73387f91c322004367889903d22bca3a7ce670ff61ef42ee82b304724e3c0dc90212316)))) (q (q (ReplayFast.packedGroup 6 0xf432b865317ee036464d80b301a2365405b80b510f2363c4398ced01b2326c0718d9b01a610cc6cc83ad0fc200f41258d7f00ae1c62069ccd70db21b94019810c81a302dc05a887319da036464d80e31b363f2c06c8c9b017200f432b865317ee02ce09f80b3074903060b58d9c8173038c6cd84a50172365406080d91936514c36b877b0e0a33cc6cb84bf1a7e06446458d931ae2522c06a40c181b2129405c8d9501c6366c64d80c11b2e00e415440c1897e0e9205cc4a501c6366c05c80af015a11146cb84bf1b3a34fc06083ab007a013438c40c19b4200f432b86530cb2038c6cd80c1016e02d45fb8c9b10e621e46768d8f0066187428a8df501da091c6b8835f1b1102e66ce80b9007a034464d80d3074a051c18f8eaf1a51034601e86530cb2013406884cb07561c62068c0d119da0134252803d0ca619640718d9b063e03e425f89a51b2e053c694803b202e36641d6871881a702e40698c9a832312940c8803c81a7129401e80b7016a21cc6768cd70dae1c140698d3f0323322c1ad8d7081a700f418f80f91e0a064485440b9894a038c6cd80b7016a364c0698ced01b221e464d8d8f04e2367405c817b02fe35c469f84bf1b2e05ac66b86d70ef601849d7839f01fe36620b5c14701ab05c469440b9993600cc04180c11e3100f611980d91936367405180e31b3600f46ca80b9027e0e940a390431a523fa46cb40b9807a36540b580b7016a21e46c780d91936038c6cd8cd70fb61b5c37082430496091c3b787951afe3624791902b1b4616d42e58cf71b3100f60b580b7016a21e46c780d91936038c6cd803d19ae1f6c37082430496091c3ca8d7f1b123c8c8158da30b9603542218d98807b05ac05b80a3016a21e406c8c9b1b3a038c6cd8bf7027e0e940a38d29017203bc26084b91e56324401e416b81c610f46cd410d8182023a01ecd8f1afe043477e803c8147038c6cd8d9f0146036e2998d9c81ab038c6cd80c11b42335430e8c708147367c06d8d9701aa33b406c80a302d63662051c0d9193600cc05180e31b36111c86c80df1b1e036464d808300be038c6cd8447018202dc5fb843b035242e46ca8d89075a325c13684270b6a077c3988ed51e121b6c37890cb19ae04340be8d3f027e015c6b880f708f9077e123826d00be08ac84a81991afe356c11a88a702fa06046b880f71a7d06a621d816f075a3652051cda30566020c02f80e31b36111c06080b717ee09cc36687930f221e3c36d86e50f6e028c56080d9021a06046c98d71193605ac69f803319ae366407b808f027e10ec78294051b2a0c94a1d81a91ab5035606a80d10445043664d94b51afd036e6cf81e903be36641d980db19da035408640db9b3e07a40ef8d99076607ac64d80db021b363c139826d021a368a0f5c0e31b36111c15981eb0f2608d636d8cd483bf038c6cd844703be1e4c36d82348567037c6c7423581a633b466a80d91935077e0718d9b018211cc2198ced01aa077c6c741e983d208ce0698cec83d7038c0ef8d9a83d3038c6cd8d9f088e030404181e91a7e016c0c087b70df21e3c3da84730866366426684e30a3212ac6ce41e981c6366c6cf8447018202dc05a80d92166326c6c7803300de1b843ca81dfa95236820b5cc9b0066038c6cd844726f104360b78d8881c70374071822282032f1c3504063800a32b4086806302d61b5408081df28d648343a587651de24c2a0efc005195a0434031816b0daa0b54080824303d607a493681df03724af20f4c101021a018c0f581e905423e2476d8101021a018c0b586d503d607a41508f890bbe0a5c35686350bce001465681b909864c2a0f5d24d0202090c1b5814d02da1efc8ac85f3047d07a60028cad021a018c0b586d50202090c7cb81b909d1073633a836f0bda4a8a0b5c16b00d2159a0b5c005195a0434031924d020205ac936921b1f120a840e6946b0e821d9439a8388839b0404086806302d649b490d8f8905420d041218dbf261620e4927853f12e105ae0868063249a1a1c11988050eda1aa2086c1010486142c0028cad021a49340808243039a027436a946b03be072c0ed81b90f46009418e8cc71c42176c0f492e5287a13c4159816b0a5222f4969410d839a040467d946b013a01a4a24810c839b04340808243039a49b483b85db02990736a3581cd20ee49b20e6d26d020206f492681cd0bb23e240b685f906d64c2c9e58e77249d073635f810182020c4498581cd1dd63e242e084970d622bb4a3585431cee1a241a882bd249e0dac2d384b30fb206e40f3821c839b49b49268797013a1b54a35823b000a36bc0dc8cad004a1e8a080c10106220734936924d03d608cc3fc8e19222e0784985836b092e199488e90730a0a3e248239175104a2112119d26d1cce4c2a0f5d24d020249b4188802703c305b477341d3800a26ba0e6d26d039a128ca3541cd804a16a42d6924f1f124b942fd934b058208cc4fd4101862249344478100838f07340f08336835b05b41718daf06ce19149f18235066e078477481ac82033e240e384970202493c2a2931d0daa001465682d52616191429a84e325ca357ca3588190b4e14140e987c10f921f443678f13224a07ac2dc913d1e3e18842f884451a221e3429880cd0a2e1eca0e9c6710f32124c82341018156071c98e810103a50f962ce85a108ce) (ReplayFast.packedGroup 6 0x2cf46ca875f1c663662060c0b3193636740a38d2902e207a46c780b319360e940258d9b01f211e401e80c110ee362413685371b3e14b46ce81471a5243142528eaf003233b40618059027e2fdc6b8934f0b9236642eb8e328183012c6cd80f90a6e367c29681e91b1e02cc64d83a51b3a051c69490c5094a3abc00c8ced018601646c98913122a09c406040f997ee00f409f804b1b36006467680b319360e946ce81471a5207a46c781eb218a3abc34180f90166326c6ce81471a5200f409f83a502e235c40cb90c51d5e1a0c077801919da00cc061804b1b362fdc1c0831f275636946fe8d991c76367c3af8d95167a0b842b78fd083d7030c30a847f08f6065c1c386b50d420e743138877096907a60258d9b17ee18bc0258d9b007a07a423c887b10ea012c6cd85371b3e14b40598c9b074a36740a38d29218a1294757801919da030c02c8d931226245413b80c1818213dc2668d710b9236620f4c0b319360e946ce81471a52431475786830096366c09f8ff101f3244c377822881a31a2c09d40b38096366c05985371b3a04fc01e818f01a234a40a18d3f01f2020400e8021026e3c1469e81e91c6e116443786d10e5907a648a836b14de287453680691ac103e66ce804b1b3604fc71a8d9501a234a405985371b3e14b401e840308fe36846cb83a10952332c3be87810ee61e6c9c58ea309b2009477785ad0d8a2c1a068c04b1b3602cc29b8d9f1b3a04fc71a8d95270e05c420180051ae2365c0be8ccb0efa1fdc8ee871501ca50c471981e902cd02ce6ce804b1b3604fc71a8d95003233b40598d29270e100c0028da11b2e0e840b88d710fee03940778d3f02f212b406884e323f2059c337886d0e2e1c6c1c382b71da61d146c783df1a2a0e4c1468d8881a3012c6cd8e391b42367409f8d9f098e0c847278e530d5a3944187873f072502ce09f81031b3a050c69f8cd3003205dc08a8b1e803305d469480b301a205cc6b8808502ea34a4074804b1b3604fc01e90d7008e38d47ab84031b2a36746d08d9700be0e8400c92b91b1e217424680f908ba18646d140d182ea34a40b9804b1b362fdc29d8e431b3a09840a38c9b008e097c10e404b809605d469480d1016506462318d9881a3012c0ba8d2901a2064469f81431b390346025804701a22fdc0d481df84be0e6a0d4cda11b2e111402f8d8f02e635c404281750c3a06a41cb8d9302f609c444c41a9843a2fdc1304191809604fc86b8cd30a5a05cc0688d97088a11b46ce8191094a4d3c6d0840703be1e04769879b0f2652a46c78215035107a62768d98835314b40d484d883bf365c9d783e11b32164c1c941a99b4201a41a48ef71e09064609f8cd3027604dc015804b027e435c6ce869901a2365c2368da1080e01a406985391b3e12a456e40d3877a170a068c04b027e2fdc06890d7008e10046ce8da102ea34a40a18d3f02e635c407480d319a61a640c8813b026e1f8c034802b15ba06a47e784650c5a4a1c29541a99b3e13dc5758511162d06462968d71094a12fc1f390751b3e111c2b284ed0b463662069c04b007a04fc06890d702ea34a46ce81431a7e05cc6b880851b42063c72982af07d612fc3188d411b3e09ac6c7844702fa14cc30e88951131034602580b302ea34a202dc8750445012e0698d3f009603446ca8ced032236741d28143193634a47328da10802016c0b58d9280b7365c25680e300b6031c041817f0352367c4658da3072654047698eac8353365c06380830a6606a43058d990866391a0d4cda30726185c2bc4191860634fc6ce83a50286326c6948e6502e210046b88d97095a31ca069c0d3027e5014862817681a7034c025813f058a05ae1ca8c8481a7129402580d11b2a33b409f8683101a034c694803b1b4201a40c888751fe234f40d48d9702d6253c80b8b091b32118c1c941a99a7a147c6d0846d08ce0fac6d191d50c2e2a620c8cced01a2365402580d31a5200ec40684a5027e23bc172816b07560cbc6ce804d028e326a0b5cda1007a365c80b8d991166013464d8d1b0726058614384630c6102ce0598c9a81eb326c01984a5075a0eac6cc90171b2d034e0688d95101a012c09f8bf701a60ebc1d88ca91679034e02a880d0d0600bc1978285072a00140b880f51a6e3eca025cd8f027e00f4111872d043a034c69f80d11b2a36740a18d290802365c222805f007a04fc6d0861d000a33b45fb81711ae205e414a8d8923ba170c00280f50ade15b4a2186a1009603e434c853922be22aa07cc1971bee394c58940d381a23654111803d027e1cb410e804d000a034c07c856f0ada072ca218b3501ee3dca086cdf7162503e609f80d11b2a001411180d301f23bdc09b40f999da03446ca803d027e088c39684011b2e34a401d821d094a405c6cc83ad27e903560638ef9011d034e02680ef0231034667680d3193607d406886d881a736840698ced042a03546bf40e38892111c6d188cb1b3d03562b1843b007e3e6c37387750791034e6d08ced0876031c6c7861d01aa35c407180d308e9038e2228443088e365c6cc90c31b3d035630e843b018e00f406987571a2611d46cc8da30882111c6ac8d9f1b260da414681611b11034e3c880d18dca3e6a00cc215191235fc6c480450ac6067400c40b988761bb2051c005023100f601e80a28167051c6ce403d8172)) (q (ReplayFast.packedGroup 6 0x241c0348025013a331c47f40ad9b2e0e840258d2900be00ec0418019007a039c25680c11b3e031c7d79155015a0e4c96d83c71f2a006c383870f05ae36243b987a9033a3a8c39284dc818f00ec3be87810ee61e6c9e840c1999a398c665404d8806013205ccc9b01860052026c3b308be01342454061807a2fdc0308403193603247f78d8e80c30ecc22f83a9009b122435990fd0d4100566ce8d99009634a464d8035003200546cd853300da1b5c36e877b0f3601840268d951996365c20881e880c314cc6cc801908be365c25484da809b367400a8d9b0a66326c2238019009634a401a806d0dc21e5423986d70e0a333469f86dd0f362f5430a8059007a02fc1358ac11ae203dc02683cf25d6055c6ad8d97047612a426f404d993636746cd804b1a52006401a806d0dc21e542998447081e02846d040159b3a012c6948c9b006a006401e8457002a123403686d70ef61c143c38ccd1a7e01349578c951b2e368425480c0809b115c01e848d1b3a36546658d9723de16d430a803d0c6209ac2ff8da308aa17dc351805b1b25005629684570a0a36740258d29193600d400c803d00da1b5c36e877b0e0a1eac3cd8ccd1a7e00546ca8ccb09b613846cb84a523de13341d994011b42155c034908f1e6203d200ac52d08ae367464d83ad255e005423f90fd202a15441e740159c7e138c282804b1a5200d400c803d05de36841ff8d9704ea12a42de85191b46060c7b48d928017018411180610482090c64d80b9002a015c0258d2901a203a46b880e71a7e002c072804d1b36031c01d8019007a08d466b84330db636641d688b301fe069c6cf8d89088e058435e8da31b26060c3124061802a012c69480d101ce34fc0748d7101ca01346cd8da1003208546c7861d14d601fca028f050d2e01a44914015809634a406880e71a7e039405c804d011600f46bf8221002a090c1a3824b1b1e0a04168825f00fe045478240158442012c69480d101d235c40738d3f002a02e46cd80c7007602343738ed300c2097e0a98e3080c3100403f8d97280a12940304241993600643f0415794d641941e78e5d08de015c252823b09bd0356200906481a3366c21e8d9b018e012c694803b00323e8205ccd9b1b2a00640258d291f361b9c38080c71926005405c404d9b36031c0258d29007600640268d951f3602e437380151a1d013630a8d9b009634a401d804d1b3210cc22180d4809b03441d58d9d0c2a366c0258d29007600640ab8d9f0a66111c5ea804d1935055e06883ab007a0da402a8c9b08024dac83540558032335c26680ff09c601546b840d18c2a366c063804b1a5200ec04580191b2e111406a84331b320eb412f80d101fe50649888d7109c6055c64d80550615055e1d681570482170a068cd9b1b2e11146ce86150032367c2998bd508ee326c3c788871a7e4754068425f9b3618546cb8445009634a401d80d5086636640638d9b1b3a365c22284a5075a185400c803d1b42097c6cf853308ee1e4c76987a507c2137c1c9848f0049097e23080c1262105ee01e8051075a0f547f9825f02f6178c8fc84830b1d097e01e8ff300a20eb41ea8daf262105ee6d7928a80ab012c69480e90dae1b6438986e502ce00f40be817b1b3e364c230887710ea0152068c15301a2334a0c8c3ad071d04d60258d2901d2114400c84a90aca138c71f8d950233332c1798c9281eb4d3c27b83fd0ca21672026c04d08020f42076c43307a2014467640a1807a11dca5486171b1e02846d140c5a8a63c5c3f6404b809605d467640559b12202c6c7404b81da326c01980c51b2a01540318019031205c46b881351a7e03bc86284a5269e012c6cd80f5046a10cc6cc84cd2832457c08c885b0b29012e06180590a5a006429b8e3f1b3e366402585c91b2e09ac22c886e826b00640bc81350a6e367c6ce8a750e0e1c54a0d84e309da38fc6cc4135993614b46cd8da102f200cc0618019046a335c21986d70dc2366438987952836138c64b85930882368c30b847681db03146ca80630032367409a825f1b3605c47328d71080236846cb8445014634fc256817901da3ad40008eb304d6405c1c9819110dd097e0628d95080a399209ac0c71b36062471a40c58116018c2968019007a04d406380c3018a366c64d8d8f031214dc7328d9d042a367c23c84031b4235fc43d8d970ac60d1c3f58ee100d2127447041359b3a04d469f817104be018c00c8fcb0ad2366c6cc84570a6e3abc862868328764d3c26684c484bf028c64d4135826a12b46cb81711ae203b40bc803f087e023c371871302ce138c26684eb1b3104d6031803f003209843c086e904be023c6cb84371b32133427181711ae205e409a42618032398464581711ae1097e9da8ccb1b3614dc6cf423599ae030c7e3423380fe0aba115c469017d053e3bd870507b6005409240a381de01240a780a28453458c72541e98032514c37087950dba1e6c26d87ed094a07a20fac5331b3e119429141eb83d6247448f41eb8b521b1a0f4ce5d1b3103e600c85251216367a060c6150b6a365c01e80bf091e09ac6d1839308a61d82059c4ad00970f0466b4019807a04fc0598c9b1b3a0e940a38d291d5e030400c8197067a523a00cc0050096366c0598c9b074a36740a38d29218a04fc0778171269e14dc6cf8d71003233b401980c323ba) (q (ReplayFast.packedGroup 6 0x1b5c28388888047012c694800b193600d400080151b3200641d58023094a452c1fb8d9b088211940658d9f1b3a14cc03686e10f2a03b42394023800200f45fb80231b3600ac69f804319da012c69480e70016326c00c8cd70dae1c14092948b0302364c6cf88630445010e02880ac8057000471e914b08b20eac0258d290016326c01a80151b32022400c803d1f3a18c46cf869704d611340158d930306010c0958d8f01923c3a021cd931b3e368c96686a30aae153c07e8a9d00a62a22015c00108b2002c02d40239b42012c694800b193600d400080151b32006422180cb00da1b843ca80231a7e3e7405080db1b3d008e00c800b1936012c6948035019601b436b87050db611b400092db0302367c2328022801700047618d9d0016366c00080151b32012c69480191b2a010c1d1842f07861e2c3b8877709c61dbc3cd8cf70b6a368401284e109ba14b425281f4801700042018ebf0002100c01e800b03123e4a005cd950002100c00a8d990032435c676843711ed000600a8d99009634a400c8d9708960004015800b00be054c71a8d951f5e23e43be8da10d2e3a9c4838c9300d20394397405f9936012c6948035005600546cc8d9700321522005c02b1b2e00546cc804b1a5200646cd93af0f0a1b840058c9b006a052a005c0151b3200ac6cb93af1da61e4c3c0879b0efa1dcc02f852d009634a40058ced02e6366c000844b003200f43908d9d00c2137c6ca8da1295200940348d8f0d8a1cbc10a81b71e99017e0058ced02e6366c0008bf700be032c0668c9b1b1e1c840ef8cd280bf00546cc802b1b2e4ebc3c286e1001633b40b98d9b0002012c6948019007a49f464d872119a6026415e81a88057020464d84a50002365c6ce84a91b3e00ac00e81370312365c060914519da366c02880b31b2900ae6cb8d9d0952367c0408c9b094a0004015805f031204ec17d87f480bf02e400080fb009634a401a80151b32365c1d3805f011200640608ced02e645146b88d9b01d2032c059806d1b2a1b5c1d786bb033200ba05ccd9d007a46cc26982290a4a002c02a92d08057365c6ce84a91b3e0204252800117ee00ac05c8187027650143f192d101f102e625280811b2e36742548d9f0056000400a80b92822423c27d8d9d0952367c25285248173000401e84a50102365c6ce84a91b3e00ac0cb8c9b009634a401a80151b320e9c02f8089003204b405c80c119da05cc6b880e9228a366c20480cb075e01b4414802e8173365c6ce84a91b3e129405c8ced0183451400540b99b2e36742548d9f0102129400a817309f63954207402b8002062429b8539026e002c204802b19da0ef41ea4081894a00046cb803d02a604ec09b801d005602043458cd31b3a12a46cf85390cde101c00580d319d900066cb8d3f1b8e000469f80151b32365c9d7804b1a52039c00a8d99074e112c00c803d0efa1e043c48e61083a44dc645948b1b3e35c46c9886506ba3b62059c0151b32112c00c945301961b5c3708f110ede1e5467b91491a7617a427192bf1b45000669f80151b32365c0008d95086e33b40258d2901ce00546cc844b003205cc6b88d9d02f212b4649814f0df9000669f80011b36365c01e80b919da02cc64d8405018e367c0c080c0818f14dc8f540c19b3a12b40258d29002a366400c950b25b502ce00a8d99003202cc6ce40b99a7e00046cd80151b32365c225804b1a5200645fb81731ae205e405c8d8f0182326c01a80c91b3a12b4036814f0dad0306641821c817301447eb839b0c5e390c2439327080a0572000c04b1a52039c00a8d991b2e0e9c02f8089003200f4219842f19da36547f981731ae205e405c80cd1b1e095412e8d9d1b1235fc2568001033a3e5205cc179009634a40738d97002a366405c87070e121c54105816704d613b46cf887308d2368c13982791b1e09546c440b982f2012c6948d970032371c96d40ad88b202b489c8f92815b07cc75e409181d235c2030c42f123101363c485912291011e01e861d0c2e363c4878da28047366c64d80cb00b200f402d8d9302fe088c071887b2992362200ac04d19da00540238061004603546ca402380c20ecc22f80911ae202e46cf817d009634a407480191926008c37e40618172367c6ce8d97009634a40488d7101d201346768019023205ec6ca40158172367c0488d71009a33b46ce8413007a2fdc64d8015015a03246cd8d8f08ae01846cb81350c5e41b205cc0c1017213bc048804d19da012c694803d0062010c6ca8ff32592237477340c1809634a40488d7101d2006489780b909c6012c6948091216e35c205cc461007a0da421485b5009634a40268ced08c2325c6ca8043165e02446b880e9003200f4135823d1b12042437e8ee51f6e02e41168d930332067412188651afe4e948c040b98b6a09ac11e822f1b1102b664d80cb00290246026805582e633b2026cd9d009634a40268c9b018601542908d7080ab013464d80191b3a01546cb8cd70dba1e6c36c87730dae1dec20980b91b3e012c69484f3001638fc72a8d95094a0e847d7915509ba3a8c22985a90de50156209804d0172367c64d83b300a9013601e8bf70122013400540919b2e36740258d290032002c0c88d951b4202b469f81530182367c2548ccb0efa1e04753879b012213746b88069163d03060a9866f1ca6) (ReplayFast.packedGroup 6 0x24493a92f30cbe003c0ef8387004e1a040128089010e0b8c84c8f2b1c5e073c38581a71b7107ae00781df070e009c0f488a3004a022404388cd1116197c2a7823b037216fc321850111820b8c857909900aa073c8e2884c83d3022404385450b7d02a604180870151078e041808704a1077e43581b7831e018a0d5c00f0112021c81380f481ef001441840b18106021c96e40a98e7646aa053ccb900d50296002884681370014427400f9162003c031402d85420732008c095012e07840b4823922620cac01688270355003e0428089010e03dc8ed800f04b600440b98d748023501c35781b7280e476c12d8eeb002213cc04380851262182429a8d7680231abca03817303c5003ea03800f198a05b467886af036d003e0ef80890106476c12b8cf50d5e090c68180111a0a14f4a108cb31a12003c67f84a9013633bc144885910e1026e044808319fe026c05480a5014e4004058400f8136003c044808308b233240f44011810602240ef91db04ae33d4121809b001e004467f8465031a006c6648d0903d333bc7348d068023180c04180891a060044677828902d2180c04d80a9014a029c044808302e2451c0018cdf02863aea008c011001e0224041818d0036203c68441e38a7a1b248fb84a109ed077e0c686af046209fa0dbcf2f248903de00286af010a020c043887123b606dc0c4853d01ee05c40ba8ce10c0617148ee931081ef0634357853d031203dc4e3817303be430c20341df8112020c6808cfd0872220a07bc08901064b4c7f991130006340c41188830286140466f889301ee3fd45a941b78a6e06da0e8c501112506de8ed86af11061404449816d105645d48b98a170bca47bc667918519c506be002898e835b2f045db861b179100b601685dd0abe08dc0d041a9885a00ba0d0c5d11a3217520cec6591e1906465dc86a0802b00543ff4187800a26d20bec18900c50156031818900c605f40128b3f04f623b43328e670ff2386402a8a1f00ca2a4c839818f06d6445c013405580c600944768e6710021b3c3fd87d50cca1a1c3fa8b3f0a8601541df843508720ce439e88ab0bce11fc91b8411043237520bec06302fa27e4568417d89aa05f4280818911ed05f60c48e2c82f728542d6832682f31b2ca33946e82cf07ac490891b0b5a2c220b2c16d20cd058600289b082af3d1423f86991262086417f91d482a700141ab414f8c82052e034868c827b19ac09bc2cf0ffa46ac352868c826b16d41eb412f827a4432096c5ad0c3d049e1738f60824b054490c40818cce020208cc5a71d010456a448b00821315740e8410789361abc69340ff8e6e4e941138e0681f319ac92a836f037203e207ec9dd14ca4c7407e80ff0cbe042452d81070a0229ec0b6859f0ca206b2083ca5b05c64bac083410985c608ec251810881ff29944ee80fd05c603fc2ba94430213072c3d0884a81ff03f498e82e30aaa3f7c07f823b21d2296c083c5010f4229ea07fc54f01fa18240d785530c9e4c74171865f03aa076c07f81071bbe37040348207005e2c244068b9b03c5041e19d821304123724034802f153a28a4584866d1b224a8c6a983fa81ff18240d78a6b020e0cec10b820901fe01a41808def197636c43fd8039201209bc3a586d7034204ba083cddf243201a407fca290542252207ed31d00c629b411d81d503b6072c11d81b90aa2197c1718e0f00ca29ac0348a5f0cd205444a180d3143903e61a4926281c7467407140f580d2399a076c1d51db503a61298635076e18f2071c551024e39bc6ad40db896e4e4c22e886081ab19d42f6836f0e51034e34687fb10021cdc36780d19c0e059498b40c7857a481c1be833b06b205cc8d240c59e261ef43f287bb1c3217b48cd81ef237e448c9e28620818317b42d5929c8173030c7608e22816b3a4c11d40b380d251ba056c7a311c5028684f8062813301940314091a63215ca00cc303195633e46da8019000102063368673166501c6350864d06c101860b685eb0dd61cf4113841320cd017e0c1837880b708c41bf836480ab009468e404d9262018a025c667020e162a023c02d00420792021c89f0dfd00f60649095006e3db2015c36f2545008e1578c648033358c66a401588ce1174203400b816a0a1c3e14001807a00ac6ca800100460ffc6cd80151b3210cc67680190016326c0258d29006a032c03686d91d4e05cc6b880e9021100f600c800b1936008c0258d29006a00040158d9507fe366c065806d0dc21e5400a8d99088636846ce847308ea14cc0238d9e8057012c694800b193600d400c86fb009634a400c800b193600546cc83a3006a1dcc75383c3086e33b40b980911925008e0118d95000200546cc8019007a23a40158189085e3e4c6cd402b8032012c0118d291b2a002c00a8d990056367c1d18c9b006a0f0c3b887790ede1b8431d8cd700aa35c2015c02b001600040258019097e0574474402b8086366c0158d9f0a6e4512015c04b1a52002c64d8035003201c452f80151b32113401580231b2a0e8c00c86d70ede106c2718511062a062447a402b8086366c000802b07ee00840118d95002a366401e8bf7086e02b46764043802a36640118d950016326c00c9453018a1b5c36c852d0ede01348a4897b1b3d00ae0118d950016326c00080151b32006422c84651b36367ca2980c514be))))) (q (q (q (ReplayFast.packedGroup 6 0x19ac34687f91c3220043678867253646fc8cd80c1088e03340c18375000a03ec918898e809b021c0268a3c810f291404380a11469021e4eb8005131e0b540208a410bda28ec2d385410cea129406288e70242021c40a8f3d094e1c7a043c867008229044eb8a3b000a263c25282d50b4e0f64541813b010e0c8c1df928f092101060318041122e2872020c065147624e4002898f01e6290c0208a3d0a82486c4eb909f241a28d43a4922f146e3a24329936481e7001451d8041147a16a43024041800a3dac521806300ca28ec4c78a1d068a009c01280410ff61d0448b8938812307fc9099405289d006600c82e30cbe1a040ff9369076a439200cc0ab0a9e03cc2ed80910d0204bc02f87fb0e9608ec0dc813105e20b4c7948cc705ea006432f806900c614b40eb8501039607fc19f8e2f21ca38b40d341d781e6018c296854f0bb60244340812f1e52331c02f87fb0e9608ec0dc813105e20b4c17a80190cbe01a40e581ff067e38bc872827b034f069c0eb40f38262017c3fd874b047606e417a80190ac21a04034805501e607fc660821700c6439429681d71bf632dc6f5841121f23af468641d7a29637ec65b8dff006a10c41b6414b8cca0a840698353136504c60028999026200141b5854f0d0201a400c83130b3a179c36989b88263001488b924a80bf01a4733805f1a2e052a047c03b0475017e0a5866700d2399c58580691cce023c03486911cce29bc02f92d8811f49740348e67165629ba045c75d03a1017e0988e271add010603486910296199c3348e67008201540eb8b2c8083052c0348e670082017c3338b0a80bf018c0348e67068a29ba020c0691cce017c031804124b9017e03180691cce017c17b925c80bf052c33380691cce2a4201dc0690372053c39c87e701a2154432f82430396076c0a8803b044e0934128808b0c3610f402f8e9305c628cc45b9069145e1414288882d1461017e0a881b900d22cdc284868d0ff61d2c17a810300bd022e0a881db0396176c0dc814f0fce01a430f85e701160bf4930408b811601a459b85090d1a1fec3a582f50206479202fc169065900ee03481b9029e1ce43f380d102a20c0c9d28fa30bce188430f829b054607ac7498b370a121a343fd874b05e20bd416b805f04a210f401d808f0dce3b8c0f68db50412362a02fc1b900d2053c39c87e701a23e8c9d285e703d6188414d824300bd07ae2ed91ca80bf05440ed85b50372053c409806906063a4c59b85090d1a1fec3a582f105ea0b5c081822f0e661d6c0f5810f00be41a20f5c89b24b9053e16787fd029e0bc2007c00f257507a60078f1883c7003c65e41df801e327a0e8c00f0ded071e007880682bb003c74c40fb801e3a6a053c0a7186103ce2a791ef23f500662a7865f0d0200640ff8cbf21ca0fa47494019803201a42a7865f0d0237a40e392f9083245641e58d5524421004079887d04020f942ad40198a9e47ec953854f0cbe1a041f48597197e00642ed8de480331a042a7865f254e165c65f83e901f6100411093971f720c6c00c40fb9d264be2079c0fb01e60aec0ae8906839f4cbc47941c78b0e1a7488641ab938625bca248b44834f325c66341179f864b5a08ac2a107ba2cea07bc5ad053d03d611d851281c7001492540c586aa018a058c0b10492092c60240b197c2091c5f140a782162ee2052cecf05f23e2a04dc167021a51cca348114811302246e0861d1bad022630b86191b79021e00780c4810b14bc6d38b0881070c542928e011bf2009408b400f801e02943fd80890136021c04180851b5e210a04dc00f03be215405287fb0cd61a3404383490372020c0538811010a0dbc8e885e70c3236b47cb80f6810f020c053800f03be215405287fb0cd61a342d588a30b5a2044042883f2742483c4684083814e003c0ef8855014a1fec335868d0b5a1d941508d6511a2003c0ef80a50eca215405382a11aca020c043824f0e7204f404d40a790aa077c053836f014a077c054c7650715029e00780a50ff6029c45191f511a2003c05287fb0cd61a3404283490392038c04d8843001e02943fd866b0d1a0d240dc80a8814f236c0428557097a4d2c421809b01620f3446840a5800a02940078089010a03d40dc81a7226206ac0ef8297014e179c42a802b116903d63a580f5108e46ac42a41ab801e19ac42a40f5814a1d2c00780f50296383442741a78e6e00140d38005010a06e441d8847037a456444e41a783c602943a5800f106246ac178814f1065029644180a50e6e0214007889d047606e40f18daf107502963fc8e190e6e077c0418087034e215445a91d10bce029c41d91670149029e04281df070e177411c938f03c2029a0d3c8050eda077c35481d0810b2294007808520521f5c0ef8387004e1ff4044c0f51169021600781df070e009c044808505c6232432f80250476069c46985df00ca231427f88bf02da445c32282c31afa0c5c0e341a7801e0224464823b03be0e1c01388d501ea1fec39b8083010e093c0ea88408113003c0ef8387004e009404487d70ffa03d40a586910cce0154451888d0a02230c2818041118d022600781df070e009c0f488a3011206ac1638b7711a102260f488a303d6227400781df070e009c34080250112020c043865f0a9e4bcc10182e3034e200c6dc8d0704b240aa0d3c5df0a9e) (ReplayFast.packedGroup 6 0xae4166936d017d04e609c80d51c92002e3248647001504e609c816505620e1209cc0d502ca0ac4324864d0d361a7c0da870d00e20744a4092f707de04e20e8c6490c8e083c1f241cf8cba290c1b78b16836b1934816802682cb0354324864702ca002e05e800a82cb0354324864701be07fc05f815f87ea1682099c64d1445035606a816502660adc0af416582660e6461a41498cba18244798c6a8267018c06a865f0cba05940068149031204cc0d882bf056235420d8ce49050249c2099c13301aa129432486470cba1a7c3258153014e1f7c1f585891c8a4cbc53c8c36835f21ec1b04165986a0864109820d02660354324865d0d3e0594a2f8e45112e31ac0e78e4882cb04cca40415f8cbe19740b2800c826719240af869f265e04ca0b2c58900c5057e06a80250c1214d4635413380c616240304107971a119c5cc40fd97e6084c61a40d580c23204031408f99020186030808f23b6018a045c5a701a9018600280fd011e0184535809914ca17640458f711342265c4d9899f0bde19b4280899b2436208493591a10826089c0b240fd811e01847b58a6a80c300140458061011e0d0417d899c80c33dc4045898d0d3a260403089b30bba24944d082a121e228ac50c4061811626047b8898d0d3a01845328aed124a0a84914808b1341018604589811ee2022c4c689a1263e20443ea80611431022e0458a651ee203f434e8aed01f503f60458a650d3a2bb44a18a6f0116299404792a514d6176c15080fd039a48a453f89311515022e53781071ee2023c0998a6b2436458c474808f1286018c04589dd037a427c78a812114bd04ce099869d011e42ac0af41a78bda12120afc10712860a840de925513b904ce7b88a1c820f018c0838881011d041e0478eeb14d617747b8810713b6297452c8a1b28464c7a098d31f229a4a82083c18914de23a40478eeb13ba3dc4047808b05aa023c097850114be041c530412f86de18a2047c005011e2662093c0550369023e536808f024e29945378025053e51244a1866503722994029805f10021b3c3fd87d50f7a009453490a714ae4f6c21a8a6b1e6e407a093ca6d011e018c0938561004a12bc07e4127831e0014251892513660194535898d054204d44d041138bd60412047c063031e023c0898a6b14da24dc171805f100a1db4034800514ca01044cc8067053e1b0c4a14113811e299453685d9022603b4326809d1e95044e536808f0226206c4a1411380be1fec034800514ca1d044cc408f94da0014089812f011e3f7c535408f80be200436787fb0e6e01a4047823b03720344093412f82260c0c2b080fd14da00142518924824f05444c641139fbe044c5358127054229b400289dd025e0d240dc81311f2e2662098c36f14dd04be150866b0d1a20143b68d6514dd049e536800502262774535823b03720754492894b0f46130c30c92548227018c417804c820b1f5c4098e8e81db414c03140eb83b608ea074c5f303c9036e1748eec815702444b54085a49649643a08e70810746042878002803b020c00e80ab14fa0b040ea8231010a135c1a5408588b606c2041c6572885007600e80830cbe46742f182e30ae2154c32a8d2505820754134805101d604cc8514083803a467406d85e3015603b46928a7d0582510c0ea8e090caa193c2a985d304c609a47ec823100a2133c1c293c0803b510c00e8553233a143445d401d810600740af4083810602142a780bd0cae178c6a7816906ce03a49af833323e5021604181130d5a02143158fdf08ce195427a80db1972153c03285e31abe128c584852f03aa098c1ae8127055e37646f88e01062636a2042c1130106021422c91e2810b11ac23d8fde8107195c2a7864f0caa044c8ce80db00ca197c2e392ff020a1ab427a82b50c6e02141c183332366020a042c027150a0212082c54f0cae171c2f19278810f0dbc7aa4041810e28f407d80ab00c628ec516804d0116290c02f88010d9e1fec3ea8069008229040828a350cd204bc51f93db148904be07d925703c228da07dc04d263a03ec51d8041148224e45218067035d03ee0438a3d009a197c2a7808b1486006417180f3a32e22dc05a40878082290404385ed1489022e98e804c810f013404580868143033422381d081172914026830300822904433805f033e20041b586cf05c6022c49c902d06c2152c51f408ba392060c060929b04e20a8c223808b06f1021e98e8a42809717b42d385410606017c02591c901823bbc0cf880103b21f243678ee3224a4a6c22280cd03bd013650e8a4513ae010452080871486013451f85eb01420dac0318005131e24c484e909f147a194c51a8545145a3b743e28a3681430104520804d147e17ac00289d70ce2263c16a808714861a9c40980630eaa0d5484f88e70fe228d2026c04d010e290c32f85db23b2018a043c04d0cbe009c2ed8cc7145a140451b84b100c501360028a3b009a290c0298a45010e28f40208a410b5a263c0338939014203cc83440a1947601345218053008229040338939148a021c51e85ad13ae19ac34688010d9e028430f80f38bce4e82050c04d148628ec0208a4100ce275c16a8053148a021c51e85570b5a19ac34687f90ea628b40318867088e11c40c488e7014216343f885e725ee28d2050c37506ee1a8c07d8f2c810f010452085ad13ae)) (q (ReplayFast.packedGroup 6 0x2c10f4039809e2e2c0228b80806314dc03140138c92191c32e869f0062004c02b80bd188608242d08039161201b422e88170026015c05e80310412197432386490b4200e4584860900db2feca2d40398062004c10486470c92015c05e85a11886002c01c80250c12313c62c8b97184630046358fe1089603248bb40398c921a7c42485ce8027197c32486470d3e004c0568039004a01b40bd859d1e52181c08d406d802600e401280ad00da01840dc86490c8e103422c80a50b3a181c4378062814b009434f840d0212197432f866100863df4252810b243900e601c8031067e0d3c052865d039e27d2056c209006102960188209007200c40aa8013014a2fe466c86490c8e02b2052c0130c92191c0528bd1015a3362052c06d007204fc009800b014a30545c480730dae1c1475b8cd90c92191c2bd859d0efe302461c828d199a03841158c3a814b192432380a5015b151c2ce406d80da029666c801280db00e40308031020e0fa410481590c92191c2ce857b027e002c32f866116fa2edc5dd8bb3201609bc36b86d91d6e1b943bf86f5176a0664036808318fe15a45df406d80162edc1218259000640140b78bbe807300e409140478b062c2201fcbbd0b062eca01cc03f00260184018800b0cbe2e4c60f8c41019200e480586d90dca011c5e180a5048602340ba8baa808f002c60f900b0db23a9c01c865f0cba05e42bd83ef008e2f5c0a08c98808f002c60f820902762ffc18180b8807f004c03080310c9a103422c806d008e2e2c01f8b7d0216050c2528b7f280a21441b1403f80162e1432f86470c9a197434f82091d9e02945c180ef048609bc070817516f6099401f880910ee0e1c1988152808f01b4005865f028a02b41048ecf014a03bc1218bcd179609bc02340ad80da051c0a2865f0cba192c5dd8baf007202b407282af1156501409d853709ee03545e285a7060903961f78cd8815b01a463c83ef027501b632f865d0cc2059c48383ef0d6e287a023c0470e861b6c039900b028a2f4a023c0c90c8e193432e82a705560e1c30c815300d20cc448381450a8e2f6a009c061006206e4005869b0cba1a7c330812303822e5c6118c650072004c08090090dae1c140ac8ecf01de03c45ec8bdd028a3ae40568906802701840918b970016308c06481c100723194018865f0cc2051c085806d094a1b5c75b80e5008e08247be8c010af609bc37a8013065103960308123172e070401c800b18460324632814700da1b743cd86d90dca042c25284590c921a7c12180e5280231648028bad01ae096424685d50a5a04ac27040e5801631945cb8c2301920fa419480e51a65048e2068060820f1924323931a81ab002c5db8303063202e45d9403180622e1c61a80d501fb15ec66c40d59852015c05e8c2b0016304c064865f0d361a7c33093f5075a30b4450941503221e148ee86e1027e01ca05ec65f07a502e613794c3201102be324865d0d3e38242e888f2806300c4005865f0d361a7c3308c13170e30dc1398039044630d40d28619201637d436b82430ef64604287945d17460644615824708b2301c6188289028e061448240318016088c057845d0cbe192434f8661034a0a44018918104b202e42ea80d50c1902e61df840d075100c614881a5015e002c32f8661017a03f40f28c7f0a1e00c46098b871746301c12380b881fb002c34f8ccf04c902f605e820501ab15ec0058c13170e30ac6168039195d02f632f865d03fe30d45d18c2d086e2b0a057c00b04460a442cb86108017002c030404f807200dc5f3402385b22c02005c6490c8e037c00580af004615ec1f68c2b0b4248ec103820f08ba118c5f28b87185e1e74616402381be002c027865d186a008c01280af088202f458480d50002081c1078be5170e33641658333032e30bc29694b501963c5c07e40d58b0616046158467186d02be09980be8047192434f932f0cba002c61a80df0cbe191c34d80bf02463ca40bc400b81be013c324869b0d3e0e643f4800b265e0492005c20d0c92191c011800b02521682011c65d00462c24027820d0a5a0e640a983030432084c06a813902be05240578b830b0616040838b991bc639120a4cbdf0b0616045f4814917e902be06594b50dae1b8475b8795015d057e5fe85830b0231246318149850e119c309413988f211fc77081b0815f03f422080af0892378c7229127180503f623b861519b1035607e8b97029200dc30a8de305720ccc2208c61019607c2011c0d50256192434f932f01aa013c32e839902a601a401180df0d360496437812307e20b42011c65d0045048e05b8122809f035403f804f024a018a095c055004a3192092c0b7017a11e430082ff1d95013e0318c810326013c770864d1fce06ba027cd41032a0d3c15e807f0c8e049461a82c9057a0adc16580d50cbe192c027815f0256369442f813882bf197c325940108ca04e627a8299186504ae205801f0cbe19849f88282809f035432486470c9615ec1f685a12476081c095846906f613d40278b95189a2fc462f879d18ad013e32f865d009d035609c80d502ca0adc16481b502be081c1068be5170e00dc799857b094a1924323869f07ea3ca461591f11a36183c617415f81aa1924323815f1a8204e20dac13901aa1924323820f0b420fd46a04165859604e606a86490272) (q (ReplayFast.packedGroup 6 0x7c00a80071c1201ec18c8cd90016004c3e3805918462fcc61e8bd9006e09c40bf81e318d6454c62c844303d1001e00580150d3e00d4131803d000e007a01ec65f0cba00cc4bb40078016192434f8c2317e600f46358291000d011601a800b044900d600a800b0412304c1048c35006600c630e89c8803f007c1048b86803f00545cb80330cba197c0058b8500262e4430e8b6711ae198402180cd0d3e08945c080b112e606f413482631ec638245c7807b0632110c5c48b7f04e205fc0ae4015802a2e5c00580130062007c00a857b0d3e31840278c6b0b2e313c01c8c35041200d2018c01f002a004c02280310b2e3184635804f807a2fcc1048c34807b00dc330861b136a09cc32f8df5037a2bfa018c00b002601143e381f9003e00542bd865f0cc23184627923b007211142f383bf27e2404c5f9803720121b5c36c877b0e3a505462c8f630062303c04f803d1f6a070a022c015172d00e62058060806b09a45f98f63006e402462c8f431e49007e00a800b1845005600f800b002a0824609401f803e002c00a8b85002630742bd8be3296a1b7c11287b10071007e0058015170a004c60e8061019615ec34f8617184a165c60c840b003e08245f194b5006e1b646a486e518363d8c5d08269006202bc04640318b9639b200fc00b182600562bd8013002a007c30c861d18c6165c0098c4900c2102c00587c7004600dc7f68d490db2314c3728f631ece2ea200fc0150af6004c00f82730062082401c800b0f8e15ec3e587b90ef61b840378fed0012008c5fa87dd0b2e2fa2018c01f04e615ec00a801303fa30bc0228c370f961ee42cb877b0dc230aca5680090fb9007e2bd8015002607e40ff81fd0cc226d400587c70cbe007c0118031044a01143e687b90e861b8415594ad19aa090c01a8082808b15ec323869f0b6600940318f2910dd00c600587c70cba00c401cc5b30b5e198403181890d6d00c63e687b90e861b841568073070e04fc0a9402397da0824617401f806e40246fa86df037a278200ac06100262e4430e8b930026197420792fd07da22ac72b819303fa02fa009c00b0cbe004c00a8061003e008c5c280b1043e01149e48b990c322bfa011c01500c2007c009800b0062307c5f18c170ac6087c66c840d0cbe19741f781fd10b2008a018c0130016087c01880610026007c01c80c9002a01bc36f87b1081a197c32e80450af64f241f7804f0c322fd462285630b62008c0c48a1e809f0fbc2bd85b31172384a022ccd9002900ce324869f00d200941c68e4c80630184009801f0072032400a806f0dbe1ec43a2840d17de31042b1803118aa0114019804f0c32319c67591530b6a00f4606404f8cbe19745b383f900d2382460640338af64f242d7861918cd00c60098bef002a007c62085630072032403786d90ee60e8c21a83c4803f018400a801307fe0114052801f11b23154030801f1726002c60f801317de00dc80486d70ef60ffc6258045002a0e9c65790930af60154633401f8026005403083ff008a0294005803100a2007c01980b910da02b4610403380161a7c00980331122098c00a806107fe035c32f80510062011405286490c8e19740278037017a05d43a789110c6232cc06184790b36026a061c00b02aa0892027c3ff17d202f401a8175176100ce00f80510062004c00a806107fe013c05c80c317d22e7401980bc818700dc80486d90dca02f47b38ba4817b03f465740b98026005402280a5001630645f180370b9a3524256857b179a07dc10240518062004c00a806107fe0114052800b0cbe02e406b8f6300a2311c5f58c1b07aa00dc804839f0dae1dec849819b18b502e60188013002a01841ff8045014a013c00588d917d6306c5d38fed1dfa3d9a018c013002a01841ff8045014a00c446c8b8e814b192432382910b360292018c06107fe00c41f9801f00c20ffc5c680131702002c5c280450cba1a7c1348b7b04963d9c3738ed3282a4ebc2bd84a5040a35e49ef40b19702158c5c540af801602c45d08b9d048a2e7a052c65d0cbe002c324869f051207ec13185d1004a25dc0578c2517ea0914608405585221842022c0130089005600a806108f2018a00acb9700c200540098055017a002c6118bf3081a313c064803700de1b5c36c877b0dca505462c92af014a02e205ec055172e018400a801300160ffc6118bf30072032403786d70db23adc37290e718020294607803d0b6a33ac6db8c6b0b6e3162052cbf30016308c43b80d71ece2eb202ac061002601541ff8039172e002c61180c900de1b5c772857b002a2fcc0058c2300f6087c7048783181e0664785405580c2004c2bd8015081a002c03d821f003e1e0a018cb8d17261924323865d0d3e192c22b845d08b62e3c2e78b95098a13d402a84a90d5500560098bf3172e00c46278037002a00c42bd800b0c92191c6118c3d0b4248ec0648271052201bc05280e10dae31a43bd8369282a3162052c183017900c600a8013001601841ff821f03fa4f2443680a4802b00c4009869b00c631a461e8183172e2fcc01b800b184609c406480bd189e116471e8ac7014a005430480b98172303a05ec45103d102e62da803c815b002c064804f183205d4254810b176d02960058b9718462fcc61e8c6918d6032401b8271030611540f4404f801603240618ba0808b) (ReplayFast.packedGroup 6 0x29244ff89bf24ba2d0433582d506de155c011896905424adc08b802b0ece1d8c0f385e70ffa1d5470c8ab30d1e058c58c40238002144c00985ad0b562d04003881d10ae0caa003c1b900260014289925d0046001c4d5829f24b1001e289866500d216b44ff89bf06de001c8d540238a26004c0028015149203dc4c84013802a498457480f5039606e428980230052005492e8665006200ec06981c900c2004c268823d215232e405f40318002144c2a880eb094624bc1718e0f003225ac001836b00c208fc1e58cc68053128c00289871252017c03487fb10021cdc367830701a1008e92e8513000a0dbc01189c3027a188a011c36f0a2619ac2518005004603e449492b7005608ec3b285e7037203fa011c513094600141508929027a08ec40981b923a218643d1401fa742270200dc9ff002a2924043925c802b144c92e801f0036009473387fb0f7a005404e80c70372352c573401f8f3e006e0a88513013a005692c8015105e018a00ac18f0a26128c0a640138aa2176c7d181eb034100461b7874c801b1acc031400b804e08e42ee83650022099a003c7490e9638643b28f8d0d4d000e2d58b308003192c34f865d0d36191c00380010026018403f800d080648ec0018061000e003400084032476002c34f869b0c6a01fc009865d115613f40368211186e304c30c8c34801b0184003807f002a004c00086490cba101c00d92f707da003443782ae80370184003800100161a6c34f863900fe0054009865f0cba006c6128c4518c631ac61b861d18f2085c5b3856317e9006e03080070002002c34d869f0c7201fc009865f0cba006c086809b003d006e3238061000e006c051864b0046132400a84070002002c34d869f0c72192428d84cd0b9e14d2011c01500260184003801b080e01fc33091dd0cba0abc7e78eca8037001c030807f0002002c32e869b0d3e18e4009801b094a22ac1578ecb00fa005432f840708ca02fc006817918d6007e611861b18c1006e003801500260004005869b0d3e042c0538bc9177606b410b821117622ecc1f18100802b001c0308001080248ec00986470d36197434f864b00fe0054001c4a50996042c0518bc9177a040463c8002802b001c030807f0002100491d800b0d3e1a6c31a84050026197445584fd00da08440448c3480270004005869f0d3618d400080070cbe1924323865d18ca30c4108859d02f1003600086490c8e4e12001c57f161100060038001042e000c030800d000e002c32f865d0d3e1984009801b0216129400f840317e626dc58081bd0466258403e80151d95007e001801300c20034003800b0cbe197434f8661136e2c0403e8bf3006606f400a896080373194009c00d0002001c00f80130422006a009c01f0002001c324864722b6008c0018061000e01fc08584a50cbe197400981788047007c000800b0cbe1924323869b0cba1a7c31e80230b4205e2011c211000d007e030800d000e100c200802300161a6c34f863d0cba007c5898be30c3a2fb2011c00b0d361a7c31e800d182e00c461f401f8cbe197401e400380c2003400080070016197c34d865d0d3e000c1088c1f17de319400d8403080218f462e8c410c3a158c5b3401b97fe319432486470cba312c2d0804680070184003800b0cba1a7c011801f04d2000c03e8029055e4f7c0578cb300363b2a014c061000e198403e800104221fdc077802923ba012434f800b04d2191c326865d00ea219400d8331015e3dfc0c7947680071a7c005801f04d2008c030800d0002001c32f86490d361974080800328ee4f7c1088f4525de25da00fc65d001a197c00f8035006e05d45d8803d8ac62c0201bc69b0d3e00da00fc69b0d3e007c01bc175020100d60ba8bba803f001c000821100c2003432486470cba10042d08b0902ea00fa001c00b17622edc1258002801b0004003800b0d3e056c10b801f006a003486b8269175a308c5f9824b12c500d632f86610d6e2c0a006c0070002056c00f800d006a319434d853d25b100d600386470c96100c63284c511d9007e00f8c65000e036432f865d004a123c7988178803f0034000800702b6179c00f8e6710021b3c0318061000e197c323865d0c963b2c236847f08061314455812d143d007e003865f0c8e198432580690d6e3dfc1a18a1f20aa3a94030400d8002001c0ad80d90bce002c32f869b0cba1a7c282801f227e41a403180250a6e18f47988c790019007e005869f0002001c10b80d90036098c0ad865f0cc22c0c35b801f12c5008e0118060806731a46328c4f0952042a000c00100c5008e03f800680030004003869b0d3e14f406c801b10ca01c2000c08f000e1924323865d08ba008c2018c35186230ac01980010b42160c584938118f100ce011829110b1008e22e800701ba023c2454007800e018401180070016257a011c47f00c5004e32e82af08fe1fd2003c00b000e087c00980610cbe1044207805727d9005600d8262800f0054009800b0cbe19743308007183a31840218033006a008c01b81bd048a2d9c60582a11c120cec52940378016004c00a865f0cba001c630803504121a7c01e82630166382201ac013185e001e00580150c9a00d400380371c1201ec1b1804518462fcc12581731759011632f865d016500de66c801f8016308c5f98245181d001e02280350016)))) (q (q (ReplayFast.packedGroup 6 0x2411d81b9002e1994034814f003a1d9c28086a9000d00a600b8665026e004e1b786228013005c0078959160619940db8a3b005227b401382d506de018c009868d006e2bfc15092b70b5643c40048766805301a400781b714762c0c6b0805f0ff60014034836b222e021200bc0051372018c00280290946249c00b89b5009626cc09a82a1009b063c020404b800a005c4da80290946249c2ed882f01f60a840608161221a06e40a58069130601549254047905e176c034806109e205a417590708053001400789ae802f003c031806503a5003e014800f002e018c029803d013a01344f18aab155e38542f685e727422a9a014c00f002e014c0288046801f00a402b8aab155e012c553866500be1ff400b82e302262aa4381800f2741015e02f88050eda14040038797222e40cc0204029802e17840198062802f06dc03185610052282402b8025004e017c00b87fa80af00a450480370fde00a4504806d24ca19ac0334029824e00dc343817d00ae01a400285ad136a22ac58a8029037a42d449f80591269015e093805700d601b6002805f0ff61584042406b82da445c1c8838310dd015e093817d00c227f4033816d00ae1efc838871900f23ba4337841080cf1a343fd8561002f001404240098cd61ff43468e870eaa0b3c1b7926f06060e1c01385b51cd60c240c084ab07161d943b1876b0e6e3864087845500ce050c0a2811d1cfa002400b81a309ca12643d785188013115413e81c70dea1c8c393872b1daa1b9438e87a70f9e08bc28c85f51f4a140427285ad0c2e1c44067854d0012024c0e28e0680cf115413e84ab0302019c28c87af0e123b8ca66406788aa09f425581810ffa1a34272871103463eac2d694d10dea153439540558606009c031805500b3015c282930c80af05b41c89173047a21ba02ac303004e19ac00281e112c644d43b387fd0d1a16b4581813d137101460b6823903c20d940c5849f1151013e2f5838925461d943b4863f0faa1b3c2124049804a41a2023c501000d0006000881c808b00044344043800212c201fc001215900f60009118806f00042cc4035800249fa019c00120a500c60009196805b0004350402b8cee1f4a014c9b5243a27ca00fce67089e1a3200ecaab01a62532009c0871009001e003907d0026498200ac2390bba0d8491f8cb9052601aa009c0052496004c062800680270074009809915c5004e009802b00c5004e00a801324ba2ba4572802d13d10076009925d000e018c014802b003a4c7400f402b9262001a014d25d0026001c00e921b24c9007e2b0801324ba280c7ad81a71401006e16a836f2579004e031925d0036004c497836f05aa001c35788fb0d2618a44b2401b803e004c00386af24ba23ec0308693003627fc0148b188037001c48b86af0d2600ac84e86531262497400d84790a7a1414232930d080e28041df85fc8057497447d8a0300522c7200dd25d10de08c41b0801b206500a616a812e804724c456b401f800e018c3578aed12a9006e3b18e1924ca448c92f4015a63a001a009c881000f497400080070a260054009801b004d0076008920c8027144c009801d0856038a00ec01d0026090c2da8007029a019492c40138026255200ecae70002001c00dc5d901d9004e00080072232018a007c36b0c65002e6d7801c800f144c00584a3001e001c00289be800f144c92e8665002a003c003802700be200436787fb0faa0094009800513864f6c4d34013801e001c3f9400fa16a001c5738015000e144c013805f0ffa4974332800f004a0d4c15292590016144c003802524ba0d4c3328015004e017c3fc8e1920e6200436792ed255a060c22382430ff61f5414f81bb27b61bac442913a801f292452585eb05c60412005c513000e0094005801b003e004c4b6925d001e0d4a009c513002a019c52480131685007e00f925d000e002c2898029004a008c1a940298a260054013805f100a1db43fd8737149625b495b8e0705c64222011c5130cca0054003802700be1fec3a5801b00161fe470c87d5001e0a8452582f120e60b8c321836b1eee0d82007c5130cca0054013805f0ff2386440086cf0ff61f54012893b107a25b414e82a520e64bb495682e306d60dcc2238531001e4aa41b184a50155007e18385128037002c2898015000e00144c889b31252004e150813524b9002e00580051385002e2898007004a0bb40d58307002a144c0038b51004e017c3fc8e190ff61f543a582f105a6002c5a692a924b9002e0008513002a001c013805f0ff61d2c17882d3004a0bb40d5854f01e60062003d0b5002a498428980130046006ca24925d1cce20043678805010e001c497883d009625ac17180290da604b483491c306d60dc41b980cd088e14c41b1800f094a0242003c81f0046144c92e80070cca0054898867b0015006e011851324ba399c3fc8e190026001400a8991003600ac4c38e152246179c00f402b8046004c92e881f003500a60ff85e727a9006e0008015000a26442898e67100a1db440086cf0cca24a4150833525be4c5c6b289c106d6179c4c3855703fe0b8c340865b0b4a3cfc19884bb1da1004e92e80130046144c73388050052207c00d40298a26399c402876d10021b3c00a8a4912d20a8408a83351aca179c5a093d713fd008e2898013000a005403485ad0b56) (ReplayFast.packedGroup 6 0x26144da89a90bd641cc40888130faa1d543f8864305a616e42dd89a3082e089c0144021804226e2008c06300ae00040c380050022000401680631372249c01d8053005601040458982805b00d449589cd0542018c029802b008207344c4402b80a6014402089d3006e00ac4c54015800a005c018812100790046002803b0002005c4c18015000200440318051005700ac1508926805707344d84015800226e2008c015000300ec015801100c6005c4f98003000e24b401789f10bb627b44f1802d000210e42b5402f93e6001c49682a10086278c0178032800f016402b89e313da27c401685eb000d00ae008801713ed004601d8e7d0e961d943a4875305aa0c0c09f8ef100c6010c0128045002204ec01f865302421fc40158b0b06d60d8c005922f0afa05c468f401195be004473e402f8ca60112006c00d017611fc9008047005d002600485ef002e27c42f3806100d2005c00485ed13e5002603080090bde00144d985ed0bce26d4034c5d90176018a004c0090075004e0128062801319b400480130b0a0b543888493261a1414272800e80130dbc0044047a2fa011c0314065807e011402180628007476c001405f82ae000a02dc1b71971016679c800280af501c0014053a13a000a028c9310005013e9128002809706dc83840499d12000a023c6990005011673c800280871abc00140418cfa000a01fc679000500f60db8a34807706dc0204039836e0e1201bc1b7132900d60db8992806306dc4bf402f80061a4c17f40238006427c0114001836e000c357804113e600b4000892d10a6382a000c001005e27c2016c0030b4e00b2017c5eb000e278a016c93113dd00a602a8366804f01541b24025a13e000a010c1b700820dbc4c1401f836e32e443f4019800624c405b84810ab1005e98e8002802b02640c3400b80aa0d8a001c1b70005001e2a180070c3e47043f284351a85001e21c88348007000c01685df000e00a4012800b0032005c020802700620a841718032801f0154007400b8032000c01685df004a001c01d80290ea2005a004c2d50ce21d1a003c0030bb600b2001c0630042000c02a800b00120d8c1b3828b0b8a001c02b886e8013015406d801f001600dc004865905ba0bac007806701d2015c2e2802f06ca1c840c7818910de1af400a40218012000c02a800b0d3a179401a865905ba003c033931100423dcc0c491dc806b01541b18367051621bc0d980570a79009600480248067013c1b5806906c500b6001800b80aa00b401c800b006619641b18367051621ba019c539001d002e01f80330012015c00780070caa1964028806508be118c1b1836720e22b34565836b044e00d42b9800a807300b4004814d007a00e4032800700ce11a416d403da77a0d9c1b2865715ed00e634a86b900723bec00340398d2a02fc06f80e10012053401e80391f6500f61b280398b9618da00fc05300be019a00ec5eb20e63a8439e40098012000c02a4015861a086a005c02900960124023808123420062004c00300c6016400a81770312002c0038009001e2cf476687f70ca21964133804523de00e2005c063031e00740c6805700162ac47a98066803b0d941b182310cb221bc02b800e802b018c04b8095003a015c00a8063031e025c00e8057012a002c558806b1bcd0076004800f00a606a2005c41300c6063c005803d00963b9c02b9311286600a48f78ab110ee0eec05f854320e2010c1478653003e00742d287ad008e470421c8fb480b30b740ee811106ce06a4118805300ce0164437404386d600a402a83670cb2194c32b82e300ce104c8f780431e4249ac14785a50091002e001800a80870d9c84383648017002c021806d15da14e435c4043808601540368aed00b611840338659072e0d8a02dc05500b61a52021c18f008501b602a80070012003c32a83b90bc606a42418ee90aed001e02a800680d7014c03340698a020152003c4f9000d019e27d800680cb1084003405f8846001a02cc41f000d015e28e800680ab05b400340538942001a028c49b000d01361b780a88087138c021400b892a002a001c00324a1012e0018b008093000c5844047800623ca021c003157100ee0018a428063000c556402980062c3a013c00313e900960018960803f000c5bc401d80062b3a00cc003162d005e0018b12802b4dec05f400f89ee001a004d1f9000d000e00184a30011000e0078b0300c6002401e80030012003c0db817d0d0e017c00f8e8700c2009c0bc8a1f03c2005433f83ef0339000e0078aff036e0104402808713da000c1b5911724b1000e02f87f91c32003c5818665001241cc0cf800315fa179c9d08afa8013018c00b801912c600240328b150476072c00e803b05c61e8492e401d801208ec0dc8019155e005c4fb87a30a0200940e480070bb6010a00cc04d001201941c3801d004a009c73387fb10021fe43ea86cf1c32006432a854f0a6a01240258047160e2c341a6800680330e1c0138009005200640ff8cd1006202d2014c0251cce1fe470c87fb0faa0e1c01385350052012e342837306e201240128e6710021b3c3e487fb0faa0e1c01383030cca4c5c59d861f106e256c4ae80a10a8a22b47df85ba808f1f542738029262e256c7af895c80532c1c7c28b0c803b00243328065005208ec0dc801d13e624b402380d2803b)) (q (ReplayFast.packedGroup 4 0x160038001000a238c00b803b00c6242447f88f711ca0b541b786710036013494481bf0e961f5446f8e7d00ae240c098811900ee0074375841501ce1d62003c9050003001400b80070016018c00081030eaa1d9c01d800324b640cc004400b8002003c00389f700262b7c16a81030fe20dac031800324b60026005802700aa19640bb918500cd001e003801113e600ec8f491d100120194583401180c6001c007803b004a014400882d523d2448c0978ad6802300ec6c189ee800f00ec1b5836f13e6018c01d8025000e014402989e7125a27bc32991350012002c3b18e1922c1003e008800f06060082007c0010022004c03180530cc626d400a89b90076003c2f38b5a801f26e40a180530ca604fc181813b001e010c03289b1001214f400f8d5c801f26e40298651027e0c0c09d80650a6e003c00c80230079006628889b1001235aa00ac011002601840318053136a194c181801900ca00a402d816b007221dc360828f0096007c02a813f060604ec032802b1c02359c7018dc51b7636ac22a8121002a047c16f82a505420172015c13f060604ec0158121128900ae6a686191ad100a6031813f00220c0c009813b1aae048400a89bd1376008e6c180228023005c4c140018002005c002898300c600940028017000200444d980211372) (q (ReplayFast.packedGroup 1 0x12423f800d00be194c8ea84690bb2171a000c17d000224240038063007600140008009002e002c2ed80028017240c46f875111c90026002805900c5) (ReplayFast.packedGroup 0 0xc2018c000804f00a2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34512 : (runProg 6 (evenMask 217) (s34512,get4 s34512 0) p34512).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.H2 := by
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
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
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
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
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
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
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
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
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
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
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
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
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
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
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
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2530 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2751 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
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
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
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
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4213 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4521 := (m.poolC true [37, 44] [2] 0 0 (by decide))
  have Z4525 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4565 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4569 := (m.poolC true [41, 50] [2] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4577 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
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
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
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
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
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
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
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
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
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
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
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
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6458 := (m.poolC false [20, 30] [57] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h36 h42 h46 h64 h69 h78 h79 h80 h84 h93 h102 h106 h108 h116 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u16 := (R u80 Z758 80)
  have u20 := (R u84 Z970 84)
  have u29 := (R u93 Z1447 93)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u94 := (R u126 (R u93 (R u78 Z1536 78) 93) 126)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s34512 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3862,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z958,Z5483,Z958,Z958⟩,⟨Z1848,(R Z6442 u116 116),Z1848,Z1848⟩,⟨Z2857,(R (R Z7849 u108 108) u116 116),Z2857,Z2857⟩⟩,⟨⟨Z189,(R (R (R Z4514 u42 42) u102 102) u106 106),Z189,Z189⟩,⟨(R u71 Z1158 71),(R (R Z5692 u36 36) u127 127),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2074,Z6748,Z2074,Z2074⟩,(R u121 Z3059 121)⟩,⟨⟨Z436,(R (R Z4863 u42 42) u106 106),Z436,Z436⟩,⟨(R Z1340 u94 94),(R (R Z5777 u42 42) u106 106),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R u62 (R u46 Z2356 46) 62),Z7022,(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,Z3415⟩,⟨⟨(R u7 Z723 7),(R Z5315 u36 36),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1584,Z5974,Z1584,Z1584⟩,⟨Z2620,(R Z7510 u116 116),Z2620,Z2620⟩,Z3647⟩⟩,⟨⟨⟨(R u65 Z23 65),(R (R Z4010 u42 42) u106 106),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R u84 Z1020 84) u116 116),(R Z5591 u36 36),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨Z1911,Z6522,Z1911,Z1911⟩,(R (R Z2900 u54 54) u64 64)⟩,⟨⟨(R u7 Z305 7),(R (R Z4570 u42 42) u106 106),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1197,(R (R (R Z5709 u42 42) u102 102) u106 106),Z1197,Z1197⟩,⟨(R u121 Z2126 121),(R Z6825 u108 108),(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126)⟩,⟨⟨Z503,Z4895,Z503,Z503⟩,⟨Z1384,Z5796,Z1384,Z1384⟩,⟨Z2438,Z7052,Z2438,Z2438⟩,Z3498⟩,⟨⟨(R u1 Z825 1),(R (R Z5362 u36 36) u127 127),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u1 Z1663 1),Z6058,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2663 u116 116),(R (R Z7595 u28 28) u116 116),(R Z2663 u116 116),(R Z2663 u116 116)⟩,Z3725⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4239,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1072 u69 69),(R (R Z5614 u42 42) u106 106),(R Z1072 u69 69),(R Z1072 u69 69)⟩,⟨Z1977,(R Z6614 u108 108),Z1977,Z1977⟩,(R u57 Z2941 57)⟩,⟨⟨Z334,Z4639,Z334,Z334⟩,⟨(R u84 Z1221 84),(R (R Z5737 u102 102) u127 127),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2234,Z6887,Z2234,Z2234⟩,Z3321⟩,⟨⟨Z548,(R (R Z5247 u36 36) u102 102),Z548,Z548⟩,⟨(R u84 Z1429 84),Z5823,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u57 Z2509 57),Z7218,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3546⟩,⟨⟨(R Z885 u20 20),Z5392,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1718,Z6150,Z1718,Z1718⟩,⟨Z2748,(R Z7696 u28 28),Z2748,Z2748⟩,Z3780⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4359,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1121,(R (R (R Z5664 u36 36) u42 42) u106 106),Z1121,Z1121⟩,⟨(R u71 Z2018 71),(R Z6682 u116 116),(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u126 (R u121 Z2998 121) 126)⟩,⟨⟨(R u80 (R u71 Z369 71) 80),Z4778,(R u80 (R u71 Z369 71) 80),(R u80 (R u71 Z369 71) 80)⟩,⟨(R u121 Z1271 121),(R (R Z5761 u42 42) u106 106),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R Z2268 u36 36) u42 42),Z6920,(R (R Z2268 u36 36) u42 42),(R (R Z2268 u36 36) u42 42)⟩,Z3359⟩,⟨⟨(R (R Z620 u14 14) u29 29),(R (R Z5275 u42 42) u106 106),(R (R Z620 u14 14) u29 29),(R (R Z620 u14 14) u29 29)⟩,⟨(R (R (R u93 Z1495 93) u94 94) u125 125),(R Z5852 u127 127),(R (R (R u93 Z1495 93) u94 94) u125 125),(R (R (R u93 Z1495 93) u94 94) u125 125)⟩,⟨Z2560,Z7277,Z2560,Z2560⟩,Z3613⟩,⟨⟨Z909,(R Z5451 u36 36),Z909,Z909⟩,⟨(R Z1790 u36 36),Z6354,(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨(R u126 Z2813 126),(R Z7772 u108 108),(R u126 Z2813 126),(R u126 Z2813 126)⟩,Z3825⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3868,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u84 Z998 84),Z5491,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R Z1866 u108 108),Z6458,(R Z1866 u108 108),(R Z1866 u108 108)⟩,(R Z2872 u127 127)⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4527 u102 102),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1167 71),(R (R Z5697 u36 36) u127 127),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2078 u102 102),Z6753,(R Z2078 u102 102),(R Z2078 u102 102)⟩,Z3079⟩,⟨⟨(R (R Z462 u14 14) u42 42),(R (R (R Z4867 u42 42) u106 106) u127 127),(R (R Z462 u14 14) u42 42),(R (R Z462 u14 14) u42 42)⟩,⟨(R Z1364 u28 28),(R (R Z5781 u42 42) u106 106),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2404,Z7026,Z2404,Z2404⟩,Z3425⟩,⟨⟨(R u80 (R u78 Z797 78) 80),Z5321,(R u80 (R u78 Z797 78) 80),(R u80 (R u78 Z797 78) 80)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5994,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2634,(R Z7568 u28 28),Z2634,Z2634⟩,Z3663⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4034,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1044 u29 29),(R Z5596 u36 36),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R (R Z1921 u69 69) u102 102),(R Z6538 u28 28),(R (R Z1921 u69 69) u102 102),(R (R Z1921 u69 69) u102 102)⟩,Z2908⟩,⟨⟨(R u7 Z310 7),(R (R Z4578 u42 42) u106 106),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R Z1204 u20 20),(R (R (R Z5713 u42 42) u102 102) u106 106),(R Z1204 u20 20),(R Z1204 u20 20)⟩,⟨Z2194,(R (R Z6844 u28 28) u108 108),Z2194,Z2194⟩,(R (R Z3234 u61 61) u64 64)⟩,⟨⟨Z518,Z5200,Z518,Z518⟩,⟨Z1389,Z5805,Z1389,Z1389⟩,⟨(R (R Z2452 u79 79) u127 127),(R Z7097 u28 28),(R (R Z2452 u79 79) u127 127),(R (R Z2452 u79 79) u127 127)⟩,Z3505⟩,⟨⟨(R u65 Z845 65),(R (R Z5373 u42 42) u106 106),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u1 Z1674 1),Z6082,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2668,(R Z7627 u108 108),Z2668,Z2668⟩,Z3732⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4278,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1082,Z5626,Z1082,Z1082⟩,⟨(R u7 Z1987 7),Z6634,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u121 Z2951 121)⟩,⟨⟨(R u7 Z340 7),Z4679,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u84 Z1225 84),(R Z5744 u102 102),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R Z2238 u108 108),(R Z6891 u28 28),(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3326⟩,⟨⟨(R (R Z569 u16 16) u28 28),(R Z5256 u36 36),(R (R Z569 u16 16) u28 28),(R (R Z569 u16 16) u28 28)⟩,⟨(R u84 Z1434 84),(R Z5827 u127 127),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R u57 Z2522 57),(R Z7234 u108 108),(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3563⟩,⟨⟨(R u84 Z892 84),Z5405,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R (R Z1738 u36 36) u42 42),Z6166,(R (R Z1738 u36 36) u42 42),(R (R Z1738 u36 36) u42 42)⟩,⟨Z2758,(R Z7732 u116 116),Z2758,Z2758⟩,Z3789⟩⟩,⟨⟨⟨Z141,(R (R Z4430 u42 42) u106 106),Z141,Z141⟩,⟨(R Z1128 u94 94),(R (R (R Z5668 u36 36) u42 42) u106 106),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u71 Z2023 71),(R Z6702 u116 116),(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u57 Z3021 57)⟩,⟨⟨(R u1 Z392 1),(R (R (R Z4839 u36 36) u42 42) u106 106),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 (R u93 Z1279 93) 121),(R (R Z5765 u42 42) u106 106),(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨(R u46 Z2300 46),Z6931,(R u46 Z2300 46),(R u46 Z2300 46)⟩,Z3376⟩,⟨⟨(R u93 (R u78 Z631 78) 93),Z5286,(R u93 (R u78 Z631 78) 93),(R u93 (R u78 Z631 78) 93)⟩,⟨(R (R u93 Z1499 93) u125 125),(R Z5861 u127 127),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z7289 u108 108),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3617⟩,⟨⟨Z932,(R (R Z5465 u42 42) u106 106),Z932,Z932⟩,⟨Z1794,Z6374,Z1794,Z1794⟩,⟨Z2826,(R Z7812 u108 108),Z2826,Z2826⟩,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3882,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u84 Z1004 84),Z5496,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R (R Z1870 u108 108) u116 116),Z6490,(R (R Z1870 u108 108) u116 116),(R (R Z1870 u108 108) u116 116)⟩,(R Z2876 u127 127)⟩,⟨⟨Z270,(R (R Z4558 u42 42) u106 106),Z270,Z270⟩,⟨(R u71 Z1174 71),(R (R Z5701 u36 36) u127 127),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2082 u102 102),Z6763,(R Z2082 u102 102),(R Z2082 u102 102)⟩,(R (R (R Z3097 u28 28) u58 58) u64 64)⟩,⟨⟨(R u78 Z472 78),(R Z4875 u127 127),(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1370,(R (R (R Z5785 u42 42) u106 106) u127 127),Z1370,Z1370⟩,⟨Z2413,Z7040,Z2413,Z2413⟩,Z3437⟩,⟨⟨(R u80 Z801 80),Z5344,(R u80 Z801 80),(R u80 Z801 80)⟩,⟨(R u80 Z1638 80),Z6010,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨Z2655,Z7587,Z2655,Z2655⟩,Z3690⟩⟩,⟨⟨⟨Z35,Z4191,Z35,Z35⟩,⟨(R u93 Z1051 93),(R Z5600 u102 102),(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨(R u46 Z1926 46),(R (R Z6554 u28 28) u108 108),(R u46 Z1926 46),(R u46 Z1926 46)⟩,Z2924⟩,⟨⟨(R u7 Z317 7),(R (R Z4583 u42 42) u106 106),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u84 Z1209 84),(R Z5719 u102 102),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2210,(R Z6854 u116 116),Z2210,Z2210⟩,(R u126 Z3303 126)⟩,⟨⟨Z529,Z5215,Z529,Z529⟩,⟨Z1393,(R Z5815 u127 127),Z1393,Z1393⟩,⟨(R u46 Z2456 46),Z7158,(R u46 Z2456 46),(R u46 Z2456 46)⟩,Z3521⟩,⟨⟨(R u65 Z853 65),(R (R Z5377 u42 42) u106 106),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u65 Z1695 65),Z6114,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R Z2690 u20 20) u36 36),(R Z7632 u116 116),(R (R Z2690 u20 20) u36 36),(R (R Z2690 u20 20) u36 36)⟩,Z3754⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4322 u36 36),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z1101 u30 30) u54 54),Z5640,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u7 Z1995 7),Z6650,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u121 Z2956 121)⟩,⟨⟨(R u71 Z361 71),(R Z4691 u127 127),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1232,(R (R Z5753 u42 42) u106 106),Z1232,Z1232⟩,⟨Z2248,Z6895,Z2248,Z2248⟩,Z3337⟩,⟨⟨Z575,(R Z5263 u102 102),Z575,Z575⟩,⟨(R u84 Z1438 84),Z5832,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u121 Z2538 121),(R (R Z7253 u28 28) u108 108),(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3570⟩,⟨⟨(R u84 Z901 84),Z5410,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R (R Z1760 u102 102) u106 106),Z6198,(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨(R Z2767 u125 125),(R Z7753 u28 28),(R Z2767 u125 125),(R Z2767 u125 125)⟩,Z3800⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),(R (R (R Z4475 u36 36) u42 42) u106 106),(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨(R u7 Z1137 7),(R Z5672 u36 36),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2046,Z6731,Z2046,Z2046⟩,(R u57 Z3031 57)⟩,⟨⟨(R u65 Z418 65),(R Z4846 u36 36),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R Z5769 u42 42) u106 106),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2334,Z6976,Z2334,Z2334⟩,Z3384⟩,⟨⟨(R u80 (R u78 Z679 78) 80),Z5293,(R u80 (R u78 Z679 78) 80),(R u80 (R u78 Z679 78) 80)⟩,⟨Z1562,(R Z5867 u127 127),Z1562,Z1562⟩,⟨(R Z2607 u116 116),(R Z7322 u28 28),(R Z2607 u116 116),(R Z2607 u116 116)⟩,Z3632⟩,⟨⟨(R Z941 u20 20),(R (R Z5469 u42 42) u106 106),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1803,Z6390,Z1803,Z1803⟩,⟨Z2838,(R Z7827 u108 108),Z2838,Z2838⟩,Z3837⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3886,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 Z1013 84),(R Z5507 u127 127),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1885,Z6506,Z1885,Z1885⟩,Z2885⟩,⟨⟨(R (R Z296 u69 69) u102 102),(R (R Z4563 u42 42) u106 106),(R (R Z296 u69 69) u102 102),(R (R Z296 u69 69) u102 102)⟩,⟨Z1184,(R Z5705 u36 36),Z1184,Z1184⟩,⟨(R Z2105 u42 42),Z6768,(R Z2105 u42 42),(R Z2105 u42 42)⟩,(R (R Z3123 u108 108) u116 116)⟩,⟨⟨(R Z490 u106 106),(R Z4888 u127 127),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1375,Z5790,Z1375,Z1375⟩,⟨Z2423,Z7044,Z2423,Z2423⟩,Z3446⟩,⟨⟨Z811,(R (R (R Z5353 u36 36) u42 42) u106 106),Z811,Z811⟩,⟨(R u80 Z1649 80),Z6026,(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨Z2659,(R Z7591 u28 28),Z2659,Z2659⟩,Z3703⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4214 u42 42) u106 106),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u93 Z1058 93),(R (R Z5610 u42 42) u106 106),(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨(R u46 Z1935 46),(R Z6586 u108 108),(R u46 Z1935 46),(R u46 Z1935 46)⟩,Z2928⟩,⟨⟨(R u71 Z328 71),Z4610,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u84 Z1215 84),(R Z5730 u102 102),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z2228,(R Z6880 u108 108),Z2228,Z2228⟩,(R Z3315 u127 127)⟩,⟨⟨Z543,(R (R Z5237 u42 42) u106 106),Z543,Z543⟩,⟨Z1424,Z5819,Z1424,Z1424⟩,⟨(R u80 Z2490 80),Z7177,(R u80 Z2490 80),(R u80 Z2490 80)⟩,Z3530⟩,⟨⟨Z864,(R (R (R Z5381 u42 42) u106 106) u127 127),Z864,Z864⟩,⟨(R u65 Z1703 65),(R Z6130 u28 28),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z7676 u116 116),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z3774⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4338,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1108,(R (R Z5659 u36 36) u102 102),Z1108,Z1108⟩,⟨(R u71 Z2010 71),(R Z6666 u116 116),(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R u121 Z2963 121)⟩,⟨⟨(R u80 (R u71 Z365 71) 80),(R Z4726 u127 127),(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨(R u57 Z1245 57),(R (R Z5757 u42 42) u106 106),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R (R Z2263 u36 36) u42 42),(R Z6899 u116 116),(R (R Z2263 u36 36) u42 42),(R (R Z2263 u36 36) u42 42)⟩,Z3352⟩,⟨⟨(R u80 Z584 80),(R (R Z5271 u42 42) u106 106),(R u80 Z584 80),(R u80 Z584 80)⟩,⟨(R u93 Z1484 93),Z5843,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u121 Z2547 121),Z7262,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3609⟩,⟨⟨(R u84 Z905 84),Z5437,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1765,(R Z6226 u116 116),Z1765,Z1765⟩,⟨(R u126 Z2800 126),(R (R Z7763 u28 28) u108 108),(R u126 Z2800 126),(R u126 Z2800 126)⟩,Z3806⟩⟩,⟨⟨⟨(R u84 Z183 84),(R Z4498 u36 36),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u7 Z1145 7),(R Z5682 u36 36),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2061,(R Z6738 u28 28),Z2061,Z2061⟩,(R u121 Z3046 121)⟩,⟨⟨(R u65 Z427 65),(R (R Z4859 u42 42) u106 106),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1328,(R (R (R Z5773 u42 42) u106 106) u127 127),Z1328,Z1328⟩,⟨(R (R Z2345 u110 110) u125 125),(R (R Z6999 u28 28) u116 116),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3390⟩,⟨⟨(R u7 Z716 7),(R Z5302 u127 127),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1574 u29 29),(R Z5872 u127 127),(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨(R Z2612 u116 116),Z7345,(R Z2612 u116 116),(R Z2612 u116 116)⟩,Z3641⟩,⟨⟨(R u84 Z947 84),Z5473,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1814,Z6414,Z1814,Z1814⟩,⟨Z2850,(R Z7837 u108 108),Z2850,Z2850⟩,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3863,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z961,Z5485,Z961,Z961⟩,⟨Z1851,Z6446,Z1851,Z1851⟩,⟨Z2858,(R (R Z7851 u108 108) u116 116),Z2858,Z2858⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R (R Z4515 u42 42) u102 102) u106 106),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u71 Z1161 71),(R Z5693 u36 36),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2075,Z6750,Z2075,Z2075⟩,(R u121 Z3060 121)⟩,⟨⟨Z440,(R (R Z4864 u42 42) u106 106),Z440,Z440⟩,⟨Z1341,(R (R (R Z5778 u42 42) u106 106) u127 127),Z1341,Z1341⟩,⟨(R u62 (R u46 Z2362 46) 62),(R Z7023 u108 108),(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,Z3417⟩,⟨⟨(R u7 Z725 7),(R (R Z5317 u42 42) u106 106),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u93 Z1590 93),Z5978,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2623,(R Z7520 u116 116),Z2623,Z2623⟩,Z3649⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z4011 u42 42) u106 106),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R u84 Z1021 84) u116 116),(R Z5593 u36 36),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨Z1914,(R Z6526 u116 116),Z1914,Z1914⟩,(R (R Z2902 u54 54) u64 64)⟩,⟨⟨(R u7 Z306 7),(R (R Z4571 u42 42) u106 106),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1198,(R (R (R Z5710 u42 42) u102 102) u106 106),Z1198,Z1198⟩,⟨(R u121 Z2128 121),Z6833,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3231⟩,⟨⟨Z514,Z4901,Z514,Z514⟩,⟨Z1385,Z5797,Z1385,Z1385⟩,⟨(R Z2449 u79 79),Z7054,(R Z2449 u79 79),(R Z2449 u79 79)⟩,Z3500⟩,⟨⟨(R u1 Z827 1),(R (R (R Z5363 u42 42) u102 102) u106 106),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u1 Z1666 1),(R Z6062 u28 28),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2664 u116 116),(R Z7596 u28 28),(R Z2664 u116 116),(R Z2664 u116 116)⟩,Z3726⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4251 u127 127),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1076,(R (R Z5615 u42 42) u106 106),Z1076,Z1076⟩,⟨(R u7 Z1981 7),(R Z6622 u116 116),(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u57 Z2946 57)⟩,⟨⟨(R u7 Z335 7),(R Z4647 u127 127),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1222,(R Z5738 u102 102),Z1222,Z1222⟩,⟨Z2235,Z6888,Z2235,Z2235⟩,Z3322⟩,⟨⟨Z550,(R (R (R Z5248 u36 36) u42 42) u106 106),Z550,Z550⟩,⟨Z1430,Z5824,Z1430,Z1430⟩,⟨(R u57 Z2512 57),Z7220,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3547⟩,⟨⟨(R Z887 u20 20),Z5394,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R (R Z1734 u36 36) u42 42),(R Z6154 u108 108),(R (R Z1734 u36 36) u42 42),(R (R Z1734 u36 36) u42 42)⟩,⟨Z2751,Z7717,Z2751,Z2751⟩,Z3783⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4362,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1124 u94 94),(R (R (R Z5665 u36 36) u42 42) u106 106),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u71 Z2019 71),Z6686,(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3018⟩,⟨⟨(R u71 Z370 71),(R (R Z4789 u42 42) u106 106),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u121 (R u93 Z1274 93) 121),(R (R Z5762 u42 42) u106 106),(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨Z2295,Z6925,Z2295,Z2295⟩,Z3372⟩,⟨⟨(R Z621 u14 14),(R (R (R Z5276 u42 42) u106 106) u127 127),(R Z621 u14 14),(R Z621 u14 14)⟩,⟨(R (R (R u93 Z1496 93) u94 94) u125 125),(R Z5856 u127 127),(R (R (R u93 Z1496 93) u94 94) u125 125),(R (R (R u93 Z1496 93) u94 94) u125 125)⟩,⟨Z2576,(R Z7279 u108 108),Z2576,Z2576⟩,Z3614⟩,⟨⟨Z910,(R (R (R Z5454 u42 42) u102 102) u106 106),Z910,Z910⟩,⟨Z1791,Z6358,Z1791,Z1791⟩,⟨(R u126 Z2816 126),Z7781,(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z3826⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3875,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u84 Z999 84),(R Z5493 u127 127),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R Z1867 u116 116),Z6474,(R Z1867 u116 116),(R Z1867 u116 116)⟩,(R Z2873 u127 127)⟩,⟨⟨Z247,(R Z4543 u102 102),Z247,Z247⟩,⟨(R u71 Z1169 71),(R Z5698 u36 36),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2079 u102 102),(R Z6754 u28 28),(R Z2079 u102 102),(R Z2079 u102 102)⟩,(R (R Z3092 u58 58) u64 64)⟩,⟨⟨(R Z464 u42 42),Z4868,(R Z464 u42 42),(R Z464 u42 42)⟩,⟨(R Z1365 u28 28),(R (R (R Z5782 u42 42) u106 106) u127 127),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2407,(R Z7029 u116 116),Z2407,Z2407⟩,Z3427⟩,⟨⟨(R u80 (R u78 Z798 78) 80),Z5322,(R u80 (R u78 Z798 78) 80),(R u80 (R u78 Z798 78) 80)⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),Z5998,(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,⟨Z2635,(R Z7576 u116 116),Z2635,Z2635⟩,Z3665⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4038,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1046,(R (R Z5597 u36 36) u127 127),Z1046,Z1046⟩,⟨(R (R Z1922 u69 69) u102 102),(R Z6542 u28 28),(R (R Z1922 u69 69) u102 102),(R (R Z1922 u69 69) u102 102)⟩,Z2913⟩,⟨⟨(R u7 Z314 7),(R (R Z4579 u42 42) u106 106),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R Z1205 u20 20),(R (R (R Z5714 u42 42) u102 102) u106 106),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2196,(R (R Z6846 u28 28) u116 116),Z2196,Z2196⟩,(R (R Z3235 u61 61) u64 64)⟩,⟨⟨Z519,Z5202,Z519,Z519⟩,⟨Z1390,(R Z5806 u127 127),Z1390,Z1390⟩,⟨(R (R Z2453 u79 79) u127 127),(R Z7114 u108 108),(R (R Z2453 u79 79) u127 127),(R (R Z2453 u79 79) u127 127)⟩,Z3506⟩,⟨⟨(R u65 Z847 65),(R (R Z5374 u42 42) u106 106),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u65 Z1689 65),(R Z6086 u108 108),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2671,(R (R Z7628 u108 108) u116 116),Z2671,Z2671⟩,Z3750⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4302,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1088,Z5628,Z1088,Z1088⟩,⟨(R u7 Z1990 7),(R Z6638 u108 108),(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u121 Z2952 121)⟩,⟨⟨(R u7 Z341 7),Z4682,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u84 Z1226 84),(R Z5745 u102 102),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R Z2239 u108 108),Z6892,(R Z2239 u108 108),(R Z2239 u108 108)⟩,Z3327⟩,⟨⟨(R (R Z571 u16 16) u28 28),(R (R Z5257 u36 36) u127 127),(R (R Z571 u16 16) u28 28),(R (R Z571 u16 16) u28 28)⟩,⟨(R u84 Z1435 84),Z5828,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u57 Z2524 57),Z7237,(R u57 Z2524 57),(R u57 Z2524 57)⟩,Z3564⟩,⟨⟨(R u84 Z894 84),Z5406,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1741,Z6182,Z1741,Z1741⟩,⟨Z2761,(R (R Z7739 u28 28) u116 116),Z2761,Z2761⟩,Z3793⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R Z4431 u42 42) u106 106),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1129,(R (R (R Z5669 u36 36) u42 42) u106 106),Z1129,Z1129⟩,⟨Z2024,(R Z6710 u116 116),Z2024,Z2024⟩,(R u57 Z3022 57)⟩,⟨⟨(R u1 Z396 1),(R Z4840 u36 36),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u121 (R u93 Z1280 93) 121),(R (R Z5766 u42 42) u106 106),(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨(R u46 Z2304 46),(R Z6957 u116 116),(R u46 Z2304 46),(R u46 Z2304 46)⟩,Z3378⟩,⟨⟨(R u78 Z632 78),Z5287,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1553,(R Z5862 u127 127),Z1553,Z1553⟩,⟨(R (R Z2586 u54 54) u58 58),Z7291,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,Z3618⟩,⟨⟨Z935,(R (R Z5466 u42 42) u106 106),Z935,Z935⟩,⟨Z1796,Z6378,Z1796,Z1796⟩,⟨Z2827,(R (R Z7813 u108 108) u116 116),Z2827,Z2827⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3883,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u84 Z1007 84),(R Z5498 u127 127),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1871,(R Z6494 u28 28),Z1871,Z1871⟩,(R Z2877 u127 127)⟩,⟨⟨(R Z272 u14 14),(R (R Z4559 u42 42) u106 106),(R Z272 u14 14),(R Z272 u14 14)⟩,⟨(R u71 Z1175 71),(R Z5702 u36 36),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2083,Z6765,Z2083,Z2083⟩,(R (R Z3118 u108 108) u116 116)⟩,⟨⟨(R u78 Z477 78),Z4876,(R u78 Z477 78),(R u78 Z477 78)⟩,⟨Z1372,(R (R Z5786 u42 42) u106 106),Z1372,Z1372⟩,⟨Z2415,Z7041,Z2415,Z2415⟩,Z3441⟩,⟨⟨(R u80 Z802 80),Z5346,(R u80 Z802 80),(R u80 Z802 80)⟩,⟨Z1639,(R Z6014 u108 108),Z1639,Z1639⟩,⟨Z2656,(R Z7588 u28 28),Z2656,Z2656⟩,Z3691⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4195,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1053,(R (R Z5607 u102 102) u127 127),Z1053,Z1053⟩,⟨Z1928,(R Z6558 u28 28),Z1928,Z1928⟩,(R Z2925 u116 116)⟩,⟨⟨(R u71 Z319 71),(R (R (R Z4586 u42 42) u106 106) u127 127),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1210,(R Z5723 u102 102),Z1210,Z1210⟩,⟨Z2212,(R Z6867 u116 116),Z2212,Z2212⟩,(R u126 Z3304 126)⟩,⟨⟨Z535,Z5216,Z535,Z535⟩,⟨Z1421,(R Z5816 u127 127),Z1421,Z1421⟩,⟨Z2459,(R Z7159 u108 108),Z2459,Z2459⟩,Z3522⟩,⟨⟨(R u65 Z854 65),(R (R Z5378 u42 42) u106 106),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u65 Z1698 65),Z6118,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2691 u20 20) u36 36),(R Z7641 u116 116),(R (R Z2691 u20 20) u36 36),(R (R Z2691 u20 20) u36 36)⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4330 u42 42) u106 106),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1103,Z5641,Z1103,Z1103⟩,⟨(R u7 Z1996 7),Z6654,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u121 Z2957 121)⟩,⟨⟨(R u80 (R u71 Z362 71) 80),Z4711,(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨Z1235,(R (R Z5754 u42 42) u106 106),Z1235,Z1235⟩,⟨Z2249,Z6896,Z2249,Z2249⟩,Z3339⟩,⟨⟨(R u80 Z577 80),(R (R Z5268 u42 42) u106 106),(R u80 Z577 80),(R u80 Z577 80)⟩,⟨Z1439,(R Z5836 u127 127),Z1439,Z1439⟩,⟨(R u121 Z2541 121),(R Z7254 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3572⟩,⟨⟨(R u84 Z902 84),(R Z5411 u127 127),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R Z1761 u102 102),Z6202,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R Z2769 u125 125),(R (R Z7757 u28 28) u116 116),(R Z2769 u125 125),(R Z2769 u125 125)⟩,Z3801⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),(R Z4478 u36 36),(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨(R u7 Z1139 7),(R Z5673 u36 36),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2052 u36 36),Z6732,(R Z2052 u36 36),(R Z2052 u36 36)⟩,(R u57 Z3032 57)⟩,⟨⟨(R u65 Z421 65),(R Z4847 u36 36),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R Z5770 u42 42) u106 106),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2336,(R Z6980 u116 116),Z2336,Z2336⟩,Z3385⟩,⟨⟨(R u80 (R u78 Z680 78) 80),(R Z5297 u127 127),(R u80 (R u78 Z680 78) 80),(R u80 (R u78 Z680 78) 80)⟩,⟨Z1563,(R Z5868 u127 127),Z1563,Z1563⟩,⟨(R Z2608 u116 116),Z7332,(R Z2608 u116 116),(R Z2608 u116 116)⟩,Z3633⟩,⟨⟨(R Z942 u20 20),(R (R Z5470 u42 42) u106 106),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1805,(R Z6394 u116 116),Z1805,Z1805⟩,⟨Z2839,(R (R Z7828 u108 108) u116 116),Z2839,Z2839⟩,Z3839⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3982,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u84 Z1017 84),(R (R Z5587 u36 36) u102 102),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1893,Z6510,Z1893,Z1893⟩,Z2888⟩,⟨⟨(R u7 Z302 7),(R (R Z4565 u42 42) u106 106),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1186,(R (R Z5706 u36 36) u127 127),Z1186,Z1186⟩,⟨(R u121 Z2121 121),(R Z6808 u28 28),(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u126 Z3200 126)⟩,⟨⟨Z493,Z4889,Z493,Z493⟩,⟨Z1376,Z5791,Z1376,Z1376⟩,⟨Z2428,Z7045,Z2428,Z2428⟩,Z3447⟩,⟨⟨(R u1 Z814 1),(R Z5355 u36 36),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u80 Z1652 80),Z6030,(R u80 Z1652 80),(R u80 Z1652 80)⟩,⟨(R Z2660 u116 116),(R Z7592 u28 28),(R Z2660 u116 116),(R Z2660 u116 116)⟩,Z3706⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4215 u42 42) u106 106),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u93 Z1060 93),(R (R Z5611 u42 42) u106 106),(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨Z1937,Z6590,Z1937,Z1937⟩,(R Z2929 u116 116)⟩,⟨⟨(R u71 Z329 71),Z4614,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1217,(R (R Z5731 u102 102) u127 127),Z1217,Z1217⟩,⟨Z2230,(R Z6883 u116 116),Z2230,Z2230⟩,Z3317⟩,⟨⟨(R Z544 u79 79),Z5239,(R Z544 u79 79),(R Z544 u79 79)⟩,⟨(R u84 Z1425 84),Z5820,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u80 Z2500 80),Z7202,(R u80 Z2500 80),(R u80 Z2500 80)⟩,Z3531⟩,⟨⟨Z873,Z5387,Z873,Z873⟩,⟨(R u65 Z1704 65),Z6138,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2741 u54 54) u61 61),(R (R Z7683 u108 108) u116 116),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,Z3775⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4346,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1112,(R (R Z5661 u36 36) u102 102),Z1112,Z1112⟩,⟨(R u71 Z2012 71),Z6670,(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R (R u121 Z2964 121) u125 125)⟩,⟨⟨(R u71 Z366 71),(R Z4727 u127 127),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u121 Z1265 121),(R (R Z5758 u42 42) u106 106),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R (R Z2264 u36 36) u42 42),Z6900,(R (R Z2264 u36 36) u42 42),(R (R Z2264 u36 36) u42 42)⟩,Z3353⟩,⟨⟨(R u80 Z589 80),(R (R Z5272 u42 42) u106 106),(R u80 Z589 80),(R u80 Z589 80)⟩,⟨(R u93 Z1485 93),Z5844,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u121 Z2548 121),(R Z7263 u116 116),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3610⟩,⟨⟨(R u84 Z906 84),(R (R Z5443 u36 36) u102 102),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R Z1787 u36 36),Z6230,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u126 Z2803 126),(R (R (R Z7764 u28 28) u108 108) u116 116),(R u126 Z2803 126),(R u126 Z2803 126)⟩,Z3818⟩⟩,⟨⟨⟨(R u84 Z184 84),(R Z4502 u36 36),(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u7 Z1146 7),(R Z5685 u36 36),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2062,Z6739,Z2062,Z2062⟩,(R u121 Z3047 121)⟩,⟨⟨(R u65 Z428 65),(R (R Z4860 u42 42) u106 106),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1336 u94 94),(R (R Z5774 u42 42) u106 106),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z7000 u28 28),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3397⟩,⟨⟨(R u7 Z719 7),Z5305,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1579 u29 29),Z5954,(R Z1579 u29 29),(R Z1579 u29 29)⟩,⟨Z2613,Z7347,Z2613,Z2613⟩,Z3642⟩,⟨⟨(R u84 Z948 84),Z5476,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1815,Z6422,Z1815,Z1815⟩,⟨Z2852,(R (R Z7838 u108 108) u116 116),Z2852,Z2852⟩,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3864,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z969,Z5488,Z969,Z969⟩,⟨Z1857,Z6450,Z1857,Z1857⟩,⟨Z2863,(R Z7852 u116 116),Z2863,Z2863⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4521 u102 102),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z1163 71),(R Z5695 u36 36),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2076,Z6751,Z2076,Z2076⟩,(R Z3069 u127 127)⟩,⟨⟨Z443,(R (R Z4865 u42 42) u106 106),Z443,Z443⟩,⟨Z1358,(R (R Z5779 u42 42) u106 106),Z1358,Z1358⟩,⟨Z2401,Z7024,Z2401,Z2401⟩,Z3422⟩,⟨⟨(R u80 (R u78 Z795 78) 80),Z5318,(R u80 (R u78 Z795 78) 80),(R u80 (R u78 Z795 78) 80)⟩,⟨(R (R Z1604 u79 79) u127 127),Z5986,(R (R Z1604 u79 79) u127 127),(R (R Z1604 u79 79) u127 127)⟩,⟨Z2626,(R Z7530 u28 28),Z2626,Z2626⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4014,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R u84 Z1022 84) u116 116),(R Z5594 u36 36),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨(R (R Z1919 u69 69) u102 102),Z6530,(R (R Z1919 u69 69) u102 102),(R (R Z1919 u69 69) u102 102)⟩,(R (R Z2904 u54 54) u64 64)⟩,⟨⟨(R u7 Z308 7),(R (R Z4575 u42 42) u106 106),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1202,(R (R (R Z5711 u42 42) u102 102) u106 106),Z1202,Z1202⟩,⟨Z2189,(R Z6835 u108 108),Z2189,Z2189⟩,(R (R Z3232 u61 61) u64 64)⟩,⟨⟨Z515,(R Z5196 u36 36),Z515,Z515⟩,⟨Z1386,Z5799,Z1386,Z1386⟩,⟨(R (R Z2450 u79 79) u127 127),Z7056,(R (R Z2450 u79 79) u127 127),(R (R Z2450 u79 79) u127 127)⟩,Z3501⟩,⟨⟨(R u65 Z840 65),(R Z5364 u102 102),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u1 Z1668 1),Z6074,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2665,Z7604,Z2665,Z2665⟩,Z3727⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4266 u36 36),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1077,(R (R (R Z5616 u42 42) u106 106) u127 127),Z1077,Z1077⟩,⟨(R u7 Z1984 7),Z6626,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨⟨(R u7 Z337 7),Z4659,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1223,(R Z5740 u102 102),Z1223,Z1223⟩,⟨(R Z2236 u108 108),Z6889,(R Z2236 u108 108),(R Z2236 u108 108)⟩,Z3323⟩,⟨⟨Z555,(R Z5250 u36 36),Z555,Z555⟩,⟨(R u84 Z1431 84),Z5825,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R u57 Z2518 57),(R Z7225 u116 116),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3550⟩,⟨⟨(R Z888 u20 20),(R Z5402 u127 127),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R Z1735 u36 36),Z6158,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2755,(R (R Z7728 u108 108) u116 116),Z2755,Z2755⟩,Z3784⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4366 u127 127),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1126 u94 94),(R (R (R Z5666 u36 36) u42 42) u106 106),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u71 Z2021 71),(R (R Z6694 u108 108) u116 116),(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u57 Z3019 57)⟩,⟨⟨Z387,(R (R Z4803 u42 42) u106 106),Z387,Z387⟩,⟨(R u121 Z1276 121),(R (R Z5763 u42 42) u106 106),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u46 Z2296 46),Z6926,(R u46 Z2296 46),(R u46 Z2296 46)⟩,Z3373⟩,⟨⟨(R (R Z624 u14 14) u29 29),Z5277,(R (R Z624 u14 14) u29 29),(R (R Z624 u14 14) u29 29)⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),(R Z5859 u127 127),(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩,⟨(R (R Z2581 u54 54) u58 58),(R Z7283 u108 108),(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,Z3615⟩,⟨⟨Z915,(R Z5458 u102 102),Z915,Z915⟩,⟨Z1792,(R Z6362 u28 28),Z1792,Z1792⟩,⟨(R Z2821 u102 102),(R Z7783 u108 108),(R Z2821 u102 102),(R Z2821 u102 102)⟩,Z3827⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3880,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u84 Z1001 84),Z5494,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R (R Z1868 u108 108) u116 116),(R Z6478 u108 108),(R (R Z1868 u108 108) u116 116),(R (R Z1868 u108 108) u116 116)⟩,Z2874⟩,⟨⟨(R Z268 u14 14),(R (R Z4551 u102 102) u127 127),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R u71 Z1171 71),(R Z5699 u36 36),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2080 u102 102),Z6755,(R Z2080 u102 102),(R Z2080 u102 102)⟩,(R (R (R Z3093 u28 28) u58 58) u64 64)⟩,⟨⟨(R u78 Z467 78),Z4869,(R u78 Z467 78),(R u78 Z467 78)⟩,⟨Z1368,(R (R Z5783 u42 42) u106 106),Z1368,Z1368⟩,⟨Z2411,(R (R Z7032 u108 108) u116 116),Z2411,Z2411⟩,Z3428⟩,⟨⟨(R u80 (R u78 Z799 78) 80),(R Z5340 u36 36),(R u80 (R u78 Z799 78) 80),(R u80 (R u78 Z799 78) 80)⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),Z6002,(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,⟨Z2651,Z7577,Z2651,Z2651⟩,Z3670⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4042,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1047 u29 29),(R (R (R Z5598 u42 42) u102 102) u106 106),(R Z1047 u29 29),(R Z1047 u29 29)⟩,⟨(R Z1923 u69 69),(R Z6546 u28 28),(R Z1923 u69 69),(R Z1923 u69 69)⟩,Z2914⟩,⟨⟨(R u7 Z315 7),(R (R Z4581 u42 42) u106 106),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R Z1207 u20 20),(R (R (R Z5715 u42 42) u102 102) u106 106),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2198,(R Z6847 u28 28),Z2198,Z2198⟩,(R u126 Z3301 126)⟩,⟨⟨Z522,(R (R Z5212 u42 42) u106 106),Z522,Z522⟩,⟨Z1391,(R Z5810 u127 127),Z1391,Z1391⟩,⟨Z2454,(R (R Z7133 u28 28) u108 108),Z2454,Z2454⟩,Z3517⟩,⟨⟨(R u65 Z849 65),(R (R Z5375 u42 42) u106 106),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u65 Z1692 65),(R Z6094 u116 116),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2677,(R Z7630 u116 116),Z2677,Z2677⟩,Z3752⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4303,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5637 u127 127),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u7 Z1992 7),Z6642,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u121 Z2953 121)⟩,⟨⟨(R u7 Z344 7),Z4683,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u84 Z1227 84),(R Z5750 u102 102),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R Z2240 u108 108),Z6893,(R Z2240 u108 108),(R Z2240 u108 108)⟩,Z3333⟩,⟨⟨(R u80 Z573 80),(R (R (R Z5258 u42 42) u102 102) u106 106),(R u80 Z573 80),(R u80 Z573 80)⟩,⟨Z1436,Z5829,Z1436,Z1436⟩,⟨Z2530,(R Z7244 u108 108),Z2530,Z2530⟩,Z3566⟩,⟨⟨Z897,(R Z5407 u127 127),Z897,Z897⟩,⟨Z1754,Z6190,Z1754,Z1754⟩,⟨Z2764,(R Z7747 u28 28),Z2764,Z2764⟩,Z3795⟩⟩,⟨⟨⟨(R Z163 u36 36),Z4434,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R u7 Z1132 7),(R (R (R Z5670 u36 36) u42 42) u106 106),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2030,Z6713,Z2030,Z2030⟩,(R u57 Z3029 57)⟩,⟨⟨(R u1 Z398 1),(R Z4842 u36 36),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1288,(R (R (R Z5767 u42 42) u106 106) u127 127),Z1288,Z1288⟩,⟨Z2310,(R Z6961 u28 28),Z2310,Z2310⟩,Z3380⟩,⟨⟨(R u93 (R u78 Z635 78) 93),Z5288,(R u93 (R u78 Z635 78) 93),(R u93 (R u78 Z635 78) 93)⟩,⟨Z1559,Z5864,Z1559,Z1559⟩,⟨Z2596,(R Z7292 u116 116),Z2596,Z2596⟩,Z3619⟩,⟨⟨(R Z938 u20 20),(R (R Z5467 u42 42) u106 106),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1797,Z6382,Z1797,Z1797⟩,⟨Z2830,(R Z7814 u108 108),Z2830,Z2830⟩,Z3833⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3884,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u84 Z1008 84),Z5500,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1877,Z6498,Z1877,Z1877⟩,Z2878⟩,⟨⟨(R u78 Z287 78),(R (R Z4561 u42 42) u106 106),(R u78 Z287 78),(R u78 Z287 78)⟩,⟨Z1177,(R Z5703 u36 36),Z1177,Z1177⟩,⟨(R u57 Z2095 57),Z6766,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R Z3120 u108 108)⟩,⟨⟨(R u78 Z478 78),(R Z4882 u127 127),(R u78 Z478 78),(R u78 Z478 78)⟩,⟨Z1373,(R (R (R Z5787 u42 42) u106 106) u127 127),Z1373,Z1373⟩,⟨Z2418,Z7042,Z2418,Z2418⟩,Z3443⟩,⟨⟨(R u80 Z803 80),Z5347,(R u80 Z803 80),(R u80 Z803 80)⟩,⟨(R u80 Z1640 80),Z6018,(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨Z2657,(R Z7589 u28 28),Z2657,Z2657⟩,Z3696⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4206 u36 36),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u93 Z1054 93),(R (R Z5608 u42 42) u106 106),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨(R u46 Z1929 46),(R (R Z6562 u28 28) u116 116),(R u46 Z1929 46),(R u46 Z1929 46)⟩,(R Z2926 u116 116)⟩,⟨⟨(R u71 Z321 71),(R (R (R Z4587 u42 42) u106 106) u127 127),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1212,(R Z5727 u102 102),Z1212,Z1212⟩,⟨Z2214,(R Z6870 u108 108),Z2214,Z2214⟩,(R u126 Z3305 126)⟩,⟨⟨(R Z540 u79 79),Z5219,(R Z540 u79 79),(R Z540 u79 79)⟩,⟨(R u84 Z1422 84),Z5817,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u46 Z2465 46),(R Z7169 u108 108),(R u46 Z2465 46),(R u46 Z2465 46)⟩,Z3524⟩,⟨⟨(R u65 Z856 65),(R (R Z5379 u42 42) u106 106),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u65 Z1700 65),Z6122,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2719,(R (R Z7650 u28 28) u116 116),Z2719,Z2719⟩,Z3757⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4331 u42 42) u106 106),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1105,(R Z5642 u127 127),Z1105,Z1105⟩,⟨(R u7 Z1997 7),(R Z6658 u108 108),(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u121 Z2961 121)⟩,⟨⟨(R u71 Z363 71),(R Z4719 u127 127),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u57 Z1239 57),(R (R Z5755 u42 42) u106 106),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2252,(R Z6897 u108 108),Z2252,Z2252⟩,Z3341⟩,⟨⟨(R u80 Z578 80),(R (R Z5269 u42 42) u106 106),(R u80 Z578 80),(R u80 Z578 80)⟩,⟨(R u84 Z1440 84),(R Z5837 u127 127),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R u121 Z2542 121),Z7258,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3575⟩,⟨⟨(R u84 Z903 84),Z5415,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R (R Z1763 u102 102) u106 106),Z6206,(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨(R Z2770 u125 125),(R (R Z7761 u28 28) u116 116),(R Z2770 u125 125),(R Z2770 u125 125)⟩,Z3803⟩⟩,⟨⟨⟨(R u84 Z179 84),(R Z4490 u36 36),(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R u7 Z1141 7),(R (R Z5679 u36 36) u127 127),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2053 u36 36),Z6736,(R Z2053 u36 36),(R Z2053 u36 36)⟩,(R u57 Z3033 57)⟩,⟨⟨(R u65 Z422 65),(R (R Z4848 u36 36) u127 127),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R Z5771 u42 42) u106 106),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R (R Z2342 u110 110) u125 125),Z6986,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3386⟩,⟨⟨(R u80 (R u78 Z689 78) 80),Z5299,(R u80 (R u78 Z689 78) 80),(R u80 (R u78 Z689 78) 80)⟩,⟨Z1571,Z5869,Z1571,Z1571⟩,⟨(R Z2610 u116 116),Z7337,(R Z2610 u116 116),(R Z2610 u116 116)⟩,Z3635⟩,⟨⟨Z943,(R (R Z5471 u42 42) u106 106),Z943,Z943⟩,⟨Z1808,Z6398,Z1808,Z1808⟩,⟨Z2848,(R Z7830 u116 116),Z2848,Z2848⟩,Z3841⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3990,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R u84 Z1018 84) u116 116),(R (R (R Z5588 u36 36) u42 42) u106 106),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨Z1894,Z6514,Z1894,Z1894⟩,Z2897⟩,⟨⟨(R u7 Z303 7),(R (R Z4567 u42 42) u106 106),(R u7 Z303 7),(R u7 Z303 7)⟩,⟨Z1191,(R (R Z5707 u36 36) u127 127),Z1191,Z1191⟩,⟨(R u121 Z2123 121),(R Z6814 u108 108),(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u126 Z3201 126)⟩,⟨⟨Z496,Z4891,Z496,Z496⟩,⟨Z1377,Z5793,Z1377,Z1377⟩,⟨Z2429,Z7047,Z2429,Z2429⟩,Z3489⟩,⟨⟨(R u1 Z817 1),(R Z5356 u36 36),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1654 u94 94),Z6046,(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R Z2661 u116 116),(R (R Z7593 u28 28) u108 108),(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z3716⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4221,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u93 Z1064 93),(R (R Z5612 u42 42) u106 106),(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨(R u46 Z1939 46),(R Z6594 u116 116),(R u46 Z1939 46),(R u46 Z1939 46)⟩,(R Z2930 u116 116)⟩,⟨⟨(R u71 Z332 71),(R Z4618 u127 127),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u84 Z1219 84),(R Z5734 u102 102),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2232,Z6884,Z2232,Z2232⟩,Z3318⟩,⟨⟨(R Z545 u79 79),Z5241,(R Z545 u79 79),(R Z545 u79 79)⟩,⟨Z1427,Z5821,Z1427,Z1427⟩,⟨(R (R Z2501 u108 108) u110 110),Z7215,(R (R Z2501 u108 108) u110 110),(R (R Z2501 u108 108) u110 110)⟩,Z3534⟩,⟨⟨Z882,(R Z5389 u127 127),Z882,Z882⟩,⟨Z1706,Z6142,Z1706,Z1706⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z7692 u28 28),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,Z3776⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4350,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1114,(R (R (R Z5662 u36 36) u102 102) u127 127),Z1114,Z1114⟩,⟨(R u71 Z2013 71),(R Z6674 u108 108),(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨(R u71 Z367 71),(R Z4730 u127 127),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u121 (R u93 Z1268 93) 121),(R (R Z5759 u42 42) u106 106),(R u121 (R u93 Z1268 93) 121),(R u121 (R u93 Z1268 93) 121)⟩,⟨(R (R Z2266 u36 36) u42 42),Z6906,(R (R Z2266 u36 36) u42 42),(R (R Z2266 u36 36) u42 42)⟩,Z3355⟩,⟨⟨(R Z596 u108 108),(R (R Z5273 u42 42) u106 106),(R Z596 u108 108),(R Z596 u108 108)⟩,⟨(R u93 Z1487 93),(R Z5846 u127 127),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u121 Z2550 121),Z7264,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3611⟩,⟨⟨Z907,(R (R (R Z5444 u36 36) u42 42) u106 106),Z907,Z907⟩,⟨(R Z1788 u36 36),(R Z6286 u116 116),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u126 Z2807 126),(R (R Z7766 u28 28) u116 116),(R u126 Z2807 126),(R u126 Z2807 126)⟩,Z3823⟩⟩,⟨⟨⟨(R u84 Z186 84),(R Z4506 u36 36),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u7 Z1148 7),(R (R Z5686 u36 36) u127 127),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2064,Z6742,Z2064,Z2064⟩,(R u121 Z3048 121)⟩,⟨⟨(R u65 Z430 65),(R (R Z4861 u42 42) u106 106),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1337 u94 94),(R (R Z5775 u42 42) u106 106),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R Z2347 u125 125),Z7010,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3412⟩,⟨⟨(R u7 Z720 7),Z5310,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u93 Z1580 93),Z5958,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2617,(R (R Z7360 u28 28) u116 116),Z2617,Z2617⟩,Z3644⟩,⟨⟨(R u84 Z950 84),(R Z5480 u127 127),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1817,Z6430,Z1817,Z1817⟩,⟨Z2854,(R Z7839 u108 108),Z2854,Z2854⟩,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3866,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u84 Z997 84),Z5489,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R (R Z1865 u108 108) u116 116),(R Z6454 u28 28),(R (R Z1865 u108 108) u116 116),(R (R Z1865 u108 108) u116 116)⟩,Z2864⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4525 u102 102),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1165 71),(R Z5696 u36 36),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2077 u102 102),Z6752,(R Z2077 u102 102),(R Z2077 u102 102)⟩,Z3071⟩,⟨⟨Z454,(R (R Z4866 u42 42) u106 106),Z454,Z454⟩,⟨(R Z1363 u28 28),(R (R Z5780 u42 42) u106 106),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2402,(R Z7025 u116 116),Z2402,Z2402⟩,Z3424⟩,⟨⟨(R u80 (R u78 Z796 78) 80),Z5319,(R u80 (R u78 Z796 78) 80),(R u80 (R u78 Z796 78) 80)⟩,⟨Z1606,(R Z5990 u28 28),Z1606,Z1606⟩,⟨Z2632,(R (R Z7562 u108 108) u116 116),Z2632,Z2632⟩,Z3661⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4026,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1023,(R Z5595 u36 36),Z1023,Z1023⟩,⟨(R (R Z1920 u69 69) u102 102),(R Z6534 u28 28),(R (R Z1920 u69 69) u102 102),(R (R Z1920 u69 69) u102 102)⟩,Z2907⟩,⟨⟨(R u7 Z309 7),(R (R Z4577 u42 42) u106 106),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R Z1203 u20 20),(R (R (R Z5712 u42 42) u102 102) u106 106),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2190,Z6838,Z2190,Z2190⟩,(R (R Z3233 u61 61) u64 64)⟩,⟨⟨Z517,(R (R Z5198 u42 42) u106 106),Z517,Z517⟩,⟨Z1388,Z5800,Z1388,Z1388⟩,⟨(R (R Z2451 u79 79) u127 127),Z7057,(R (R Z2451 u79 79) u127 127),(R (R Z2451 u79 79) u127 127)⟩,Z3503⟩,⟨⟨(R u65 Z843 65),(R Z5365 u102 102),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u1 Z1672 1),Z6078,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2667,Z7615,Z2667,Z2667⟩,Z3729⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4275 u42 42) u106 106),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1079,(R Z5624 u127 127),Z1079,Z1079⟩,⟨(R u7 Z1986 7),Z6630,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u121 Z2949 121)⟩,⟨⟨(R u7 Z338 7),(R Z4671 u127 127),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1224,(R Z5741 u102 102),Z1224,Z1224⟩,⟨(R Z2237 u108 108),Z6890,(R Z2237 u108 108),(R Z2237 u108 108)⟩,Z3325⟩,⟨⟨Z561,(R Z5253 u36 36),Z561,Z561⟩,⟨Z1432,Z5826,Z1432,Z1432⟩,⟨(R u57 Z2521 57),Z7233,(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3551⟩,⟨⟨(R u84 Z891 84),Z5403,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R (R Z1736 u36 36) u42 42),(R Z6162 u116 116),(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,⟨Z2757,(R Z7729 u108 108),Z2757,Z2757⟩,Z3786⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4429 u42 42) u106 106),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1127 u94 94),(R (R (R Z5667 u36 36) u42 42) u106 106),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u71 Z2022 71),(R Z6698 u108 108),(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u57 Z3020 57)⟩,⟨⟨(R u1 Z389 1),(R (R Z4828 u42 42) u106 106),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 Z1277 121),(R (R Z5764 u42 42) u106 106),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u46 Z2297 46),(R Z6930 u116 116),(R u46 Z2297 46),(R u46 Z2297 46)⟩,Z3375⟩,⟨⟨(R Z625 u29 29),Z5281,(R Z625 u29 29),(R Z625 u29 29)⟩,⟨(R (R (R u93 Z1498 93) u94 94) u125 125),Z5860,(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R (R u93 Z1498 93) u94 94) u125 125)⟩,⟨(R (R Z2582 u54 54) u58 58),(R (R Z7288 u108 108) u116 116),(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,Z3616⟩,⟨⟨Z917,(R (R Z5464 u42 42) u106 106),Z917,Z917⟩,⟨Z1793,Z6370,Z1793,Z1793⟩,⟨Z2825,(R Z7796 u116 116),Z2825,Z2825⟩,Z3828⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3881,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u84 Z1002 84),Z5495,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R (R Z1869 u108 108) u116 116),(R Z6486 u116 116),(R (R Z1869 u108 108) u116 116),(R (R Z1869 u108 108) u116 116)⟩,(R Z2875 u127 127)⟩,⟨⟨(R Z269 u14 14),(R (R Z4554 u42 42) u106 106),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R u71 Z1172 71),(R Z5700 u36 36),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2081,Z6758,Z2081,Z2081⟩,(R (R (R Z3094 u28 28) u58 58) u64 64)⟩,⟨⟨Z469,Z4873,Z469,Z469⟩,⟨Z1369,(R (R Z5784 u42 42) u106 106),Z1369,Z1369⟩,⟨Z2412,Z7039,Z2412,Z2412⟩,Z3430⟩,⟨⟨(R u80 (R u78 Z800 78) 80),(R (R Z5342 u42 42) u106 106),(R u80 (R u78 Z800 78) 80),(R u80 (R u78 Z800 78) 80)⟩,⟨Z1637,Z6006,Z1637,Z1637⟩,⟨Z2652,(R Z7578 u28 28),Z2652,Z2652⟩,Z3689⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z4046 u127 127),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R Z1049 u29 29),(R Z5599 u102 102),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨Z1925,(R Z6550 u28 28),Z1925,Z1925⟩,Z2920⟩,⟨⟨(R u7 Z316 7),(R (R Z4582 u42 42) u106 106),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R Z1208 u20 20),(R (R (R (R Z5716 u42 42) u102 102) u106 106) u127 127),(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨Z2207,(R Z6852 u108 108),Z2207,Z2207⟩,(R u126 Z3302 126)⟩,⟨⟨Z523,Z5214,Z523,Z523⟩,⟨Z1392,Z5812,Z1392,Z1392⟩,⟨(R u46 Z2455 46),(R Z7141 u108 108),(R u46 Z2455 46),(R u46 Z2455 46)⟩,Z3519⟩,⟨⟨(R u65 Z851 65),(R (R Z5376 u42 42) u106 106),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u65 Z1694 65),Z6102,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2689 u20 20) u36 36),Z7631,(R (R Z2689 u20 20) u36 36),(R (R Z2689 u20 20) u36 36)⟩,Z3753⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4311 u127 127),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z1100 u30 30) u54 54),Z5639,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u7 Z1993 7),(R Z6646 u116 116),(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u121 Z2955 121)⟩,⟨⟨(R Z360 u16 16),(R Z4690 u127 127),(R Z360 u16 16),(R Z360 u16 16)⟩,⟨Z1228,(R (R Z5752 u102 102) u127 127),Z1228,Z1228⟩,⟨Z2241,Z6894,Z2241,Z2241⟩,Z3335⟩,⟨⟨Z574,(R Z5261 u102 102),Z574,Z574⟩,⟨(R u84 Z1437 84),(R Z5831 u127 127),(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R u121 Z2535 121),Z7247,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3568⟩,⟨⟨Z899,Z5409,Z899,Z899⟩,⟨(R (R Z1759 u102 102) u106 106),(R Z6194 u28 28),(R (R Z1759 u102 102) u106 106),(R (R Z1759 u102 102) u106 106)⟩,⟨(R Z2766 u125 125),(R Z7751 u28 28),(R Z2766 u125 125),(R Z2766 u125 125)⟩,Z3799⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),(R (R (R Z4474 u36 36) u42 42) u106 106),(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨(R u7 Z1135 7),(R (R (R (R Z5671 u36 36) u42 42) u106 106) u127 127),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2044,(R Z6727 u108 108),Z2044,Z2044⟩,(R u57 Z3030 57)⟩,⟨⟨(R u65 Z415 65),(R Z4844 u36 36),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1296,(R (R Z5768 u42 42) u106 106),Z1296,Z1296⟩,⟨Z2332,Z6965,Z2332,Z2332⟩,Z3382⟩,⟨⟨(R u93 Z644 93),Z5289,(R u93 Z644 93),(R u93 Z644 93)⟩,⟨Z1560,Z5866,Z1560,Z1560⟩,⟨Z2605,Z7321,Z2605,Z2605⟩,Z3620⟩,⟨⟨(R Z940 u20 20),(R (R Z5468 u42 42) u106 106),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1799,(R Z6386 u108 108),Z1799,Z1799⟩,⟨Z2836,(R Z7817 u116 116),Z2836,Z2836⟩,Z3835⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3885,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u84 Z1010 84),(R Z5502 u127 127),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1879,Z6502,Z1879,Z1879⟩,Z2884⟩,⟨⟨(R u78 Z290 78),(R (R Z4562 u42 42) u106 106),(R u78 Z290 78),(R u78 Z290 78)⟩,⟨Z1182,(R (R Z5704 u36 36) u127 127),Z1182,Z1182⟩,⟨(R u57 Z2097 57),Z6767,(R u57 Z2097 57),(R u57 Z2097 57)⟩,(R (R Z3121 u108 108) u116 116)⟩,⟨⟨(R u78 Z483 78),Z4886,(R u78 Z483 78),(R u78 Z483 78)⟩,⟨Z1374,(R (R (R Z5788 u42 42) u106 106) u127 127),Z1374,Z1374⟩,⟨Z2420,(R Z7043 u28 28),Z2420,Z2420⟩,Z3445⟩,⟨⟨(R u80 (R Z809 u79 79) 80),(R (R Z5352 u36 36) u102 102),(R u80 (R Z809 u79 79) 80),(R u80 (R Z809 u79 79) 80)⟩,⟨(R u80 Z1642 80),(R Z6022 u116 116),(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨Z2658,(R Z7590 u28 28),Z2658,Z2658⟩,Z3701⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4213 u42 42) u106 106),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1056,(R (R Z5609 u42 42) u106 106),Z1056,Z1056⟩,⟨Z1931,(R Z6566 u28 28),Z1931,Z1931⟩,(R Z2927 u116 116)⟩,⟨⟨(R u71 Z322 71),Z4602,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u84 Z1213 84),(R Z5728 u102 102),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2226,(R (R Z6879 u108 108) u116 116),Z2226,Z2226⟩,(R u126 Z3306 126)⟩,⟨⟨(R Z541 u79 79),(R Z5235 u36 36),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨Z1423,Z5818,Z1423,Z1423⟩,⟨(R u80 Z2489 80),Z7176,(R u80 Z2489 80),(R u80 Z2489 80)⟩,Z3528⟩,⟨⟨Z859,(R (R Z5380 u42 42) u106 106),Z859,Z859⟩,⟨(R u65 Z1701 65),Z6126,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2735,(R Z7651 u28 28),Z2735,Z2735⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4334,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1106,(R (R (R (R Z5653 u36 36) u42 42) u102 102) u106 106),Z1106,Z1106⟩,⟨(R u71 Z2007 71),Z6662,(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u121 Z2962 121)⟩,⟨⟨(R u71 Z364 71),Z4721,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u57 Z1244 57),(R (R Z5756 u42 42) u106 106),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2261,Z6898,Z2261,Z2261⟩,Z3351⟩,⟨⟨(R u80 Z583 80),(R (R Z5270 u42 42) u106 106),(R u80 Z583 80),(R u80 Z583 80)⟩,⟨Z1443,(R Z5842 u127 127),Z1443,Z1443⟩,⟨(R u121 Z2544 121),(R Z7261 u108 108),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3579⟩,⟨⟨(R u84 Z904 84),(R (R Z5433 u42 42) u106 106),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R (R Z1764 u102 102) u106 106),(R Z6218 u108 108),(R (R Z1764 u102 102) u106 106),(R (R Z1764 u102 102) u106 106)⟩,⟨(R Z2771 u125 125),(R Z7762 u28 28),(R Z2771 u125 125),(R Z2771 u125 125)⟩,Z3805⟩⟩,⟨⟨⟨(R u84 Z181 84),(R Z4494 u36 36),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u7 Z1143 7),(R Z5680 u36 36),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2055 u36 36),Z6737,(R Z2055 u36 36),(R Z2055 u36 36)⟩,(R u57 Z3034 57)⟩,⟨⟨(R u65 Z424 65),(R (R (R Z4849 u42 42) u102 102) u106 106),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1317,(R (R Z5772 u42 42) u106 106),Z1317,Z1317⟩,⟨(R (R Z2344 u110 110) u125 125),(R Z6990 u116 116),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3388⟩,⟨⟨(R (R (R u78 Z703 78) u94 94) u110 110),Z5301,(R (R (R u78 Z703 78) u94 94) u110 110),(R (R (R u78 Z703 78) u94 94) u110 110)⟩,⟨Z1572,(R Z5871 u127 127),Z1572,Z1572⟩,⟨Z2611,Z7342,Z2611,Z2611⟩,Z3637⟩,⟨⟨(R u84 Z945 84),(R (R (R Z5472 u42 42) u106 106) u127 127),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1813,(R Z6410 u28 28),Z1813,Z1813⟩,⟨Z2849,Z7831,Z2849,Z2849⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4002 u36 36),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R u84 Z1019 84) u116 116),(R Z5590 u36 36),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨Z1908,(R Z6518 u108 108),Z1908,Z1908⟩,(R (R Z2899 u54 54) u64 64)⟩,⟨⟨(R u7 Z304 7),(R (R Z4569 u42 42) u106 106),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1196,(R (R (R Z5708 u42 42) u102 102) u106 106),Z1196,Z1196⟩,⟨(R u121 Z2125 121),Z6818,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u126 Z3204 126)⟩,⟨⟨Z499,Z4892,Z499,Z499⟩,⟨Z1379,Z5794,Z1379,Z1379⟩,⟨Z2432,(R Z7051 u116 116),Z2432,Z2432⟩,Z3491⟩,⟨⟨(R u1 Z823 1),(R Z5358 u36 36),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1659,Z6054,Z1659,Z1659⟩,⟨(R Z2662 u116 116),(R Z7594 u28 28),(R Z2662 u116 116),(R Z2662 u116 116)⟩,Z3722⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4231,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u93 Z1067 93),(R (R Z5613 u42 42) u106 106),(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨(R u46 Z1942 46),Z6610,(R u46 Z1942 46),(R u46 Z1942 46)⟩,(R u57 Z2939 57)⟩,⟨⟨(R (R u71 (R Z333 u69 69) 71) u79 79),Z4635,(R (R u71 (R Z333 u69 69) 71) u79 79),(R (R u71 (R Z333 u69 69) 71) u79 79)⟩,⟨(R u84 Z1220 84),(R Z5736 u102 102),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2233,Z6885,Z2233,Z2233⟩,Z3319⟩,⟨⟨Z546,Z5244,Z546,Z546⟩,⟨(R u84 Z1428 84),(R Z5822 u127 127),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨Z2507,(R Z7217 u28 28),Z2507,Z2507⟩,Z3545⟩,⟨⟨Z884,Z5391,Z884,Z884⟩,⟨Z1712,Z6146,Z1712,Z1712⟩,⟨(R (R Z2744 u54 54) u61 61),(R (R Z7695 u28 28) u116 116),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,Z3778⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4358,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1118,(R (R (R Z5663 u36 36) u42 42) u106 106),Z1118,Z1118⟩,⟨(R u71 Z2016 71),Z6678,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u126 (R u121 Z2996 121) 126)⟩,⟨⟨(R u80 (R u71 Z368 71) 80),(R (R Z4774 u42 42) u106 106),(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨(R u121 Z1270 121),(R (R (R Z5760 u42 42) u106 106) u127 127),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2267 u36 36),Z6911,(R Z2267 u36 36),(R Z2267 u36 36)⟩,Z3357⟩,⟨⟨Z599,(R (R Z5274 u42 42) u106 106),Z599,Z599⟩,⟨(R u93 Z1490 93),(R Z5851 u127 127),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u121 Z2551 121),(R Z7276 u116 116),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3612⟩,⟨⟨Z908,(R Z5449 u36 36),Z908,Z908⟩,⟨(R Z1789 u36 36),Z6350,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u126 Z2809 126),(R (R Z7768 u28 28) u116 116),(R u126 Z2809 126),(R u126 Z2809 126)⟩,Z3824⟩⟩,⟨⟨⟨(R u84 Z187 84),(R (R Z4510 u36 36) u127 127),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R u7 Z1149 7),(R Z5689 u36 36),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2073,Z6747,Z2073,Z2073⟩,(R u121 Z3058 121)⟩,⟨⟨(R u65 Z431 65),(R (R Z4862 u42 42) u106 106),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1339 u94 94),(R (R Z5776 u42 42) u106 106),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R u62 (R u46 Z2351 46) 62),Z7016,(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,Z3413⟩,⟨⟨(R u7 Z722 7),Z5314,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u93 Z1581 93),Z5962,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2619,(R Z7491 u28 28),Z2619,Z2619⟩,Z3645⟩,⟨⟨(R u84 Z952 84),Z5482,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1845,(R Z6434 u108 108),Z1845,Z1845⟩,⟨Z2855,(R (R Z7844 u108 108) u116 116),Z2855,Z2855⟩,Z3861⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34512 ok34512)
