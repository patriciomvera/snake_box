import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1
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
private def s34142 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 810731504870522904) (lf 90117) (lf 90117)) (node (lf 1335331) (lf 9150395794262824747036) (lf 1335331) (lf 1335331)) (node (lf 126457193447558) (lf 1035933474257322048) (lf 126457193447558) (lf 126457193447558)) (node (lf 7449960551) (lf 7305604282303086018568) (lf 7449960551) (lf 7449960551))) (node (node (lf 106507) (lf 864790093561856052) (lf 106507) (lf 106507)) (node (lf 58827831861283) (lf 94565114003500) (lf 58827831861283) (lf 58827831861283)) (node (lf 123159329734800) (lf 1117015860944044122) (lf 123159329734800) (lf 123159329734800)) (node (lf 16577781975) (lf 693635708623208468) (lf 16577781975) (lf 16577781975))) (node (node (lf 10403094675) (lf 1008911876090232843) (lf 10403094675) (lf 10403094675)) (node (lf 12282388627) (lf 12080332852) (lf 12282388627) (lf 12282388627)) (node (lf 136904298930389) (lf 1130507970007253012) (lf 136904298930389) (lf 136904298930389)) (node (lf 3490077) (lf 8781541981979301953572) (lf 3490077) (lf 3490077))) (node (node (lf 18143619751945) (lf 1117015861950873696) (lf 18143619751945) (lf 18143619751945)) (node (lf 35738356244527) (lf 9150548930943806783542) (lf 35738356244527) (lf 35738356244527)) (node (lf 61029808365607) (lf 1130512369530224682) (lf 61029808365607) (lf 61029808365607)) (lf 3359063))) (node (node (node (lf 1138823) (lf 1008889888475185176) (lf 1138823) (lf 1138823)) (node (lf 1351717) (lf 864776896402423836) (lf 1351717) (lf 1351717)) (node (lf 13691871370) (lf 123159530176596) (lf 13691871370) (lf 13691871370)) (node (lf 62129454063665) (lf 8781505937789120135176) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 81000834017453136398098442) (lf 1116991672695062580) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 59926672416805) (lf 131952938975276) (lf 59926672416805) (lf 59926672416805)) (node (lf 12544308436063486623764) (lf 16845283360) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 2056413) (lf 8781623037976501747732) (lf 2056413) (lf 2056413))) (node (node (lf 86321931657363) (lf 15033171979) (lf 86321931657363) (lf 86321931657363)) (node (lf 4228309015) (lf 1116991671688183860) (lf 4228309015) (lf 4228309015)) (node (lf 15101304989) (lf 1130534358420930582) (lf 15101304989) (lf 15101304989)) (node (lf 3195179) (lf 8781650069469870669862) (lf 3195179) (lf 3195179))) (node (node (lf 118757524668552) (lf 810731499703140376) (lf 118757524668552) (lf 118757524668552)) (node (lf 35738356260913) (lf 105560230330426) (lf 35738356260913) (lf 35738356260913)) (node (lf 9076870068535266394310) (lf 1130514569895690302) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3228009))) (node (node (node (lf 1409392645) (lf 10470088732) (lf 1409392645) (lf 1409392645)) (node (lf 1368103) (lf 9150548916650155622428) (lf 1368103) (lf 1368103)) (node (lf 121510062301381) (lf 126458870415456) (lf 121510062301381) (lf 121510062301381)) (node (lf 811091) (lf 7231790286609372577804) (lf 811091) (lf 811091))) (node (node (lf 385055) (lf 1035927979182309430) (lf 385055) (lf 385055)) (node (lf 3154468903) (lf 7084369478396991160372) (lf 3154468903) (lf 3154468903)) (node (lf 103367511432038939215151126) (lf 1130500272620437512) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3293443) (lf 8560081966206000955414) (lf 3293443) (lf 3293443))) (node (node (lf 7822122132367603810436) (lf 112159515033676) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 3691421721) (lf 105565330604086) (lf 3691421721) (lf 3691421721)) (node (lf 1827030) (lf 137999715434528) (lf 1827030) (lf 1827030)) (node (lf 3277113) (lf 8560199081786545356862) (lf 3277113) (lf 3277113))) (node (node (lf 18143888236557) (lf 105563317338136) (lf 18143888236557) (lf 18143888236557)) (node (lf 5570617411) (lf 123151745499194) (lf 5570617411) (lf 5570617411)) (node (lf 1974505) (lf 1130534361642156102) (lf 1974505) (lf 1974505)) (lf 3359091))) (node (node (node (lf 319495) (lf 11543830572) (lf 319495) (lf 319495)) (node (lf 15637733513) (lf 8855247897879028072492) (lf 15637733513) (lf 15637733513)) (node (lf 7449731147) (lf 8855401042256591503444) (lf 7449731147) (lf 7449731147)) (node (lf 958549) (lf 7010501415318493364236) (lf 958549) (lf 958549))) (node (node (lf 5436088337) (lf 126453166161978) (lf 5436088337) (lf 5436088337)) (node (lf 132504104607917) (lf 98963160514612) (lf 132504104607917) (lf 132504104607917)) (node (lf 53332287348821) (lf 1130500272888872972) (lf 53332287348821) (lf 53332287348821)) (node (lf 3211535) (lf 7010510430214329516058) (lf 3211535) (lf 3211535))) (node (node (lf 118209782145171) (lf 1008923973604081750) (lf 118209782145171) (lf 118209782145171)) (node (lf 11584834534455804051498) (lf 12214681654) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 7181492323) (lf 1130514568150859812) (lf 7181492323) (lf 7181492323)) (lf 3260743)) (node (node (lf 4228128799) (lf 918817893981454360) (lf 4228128799) (lf 4228128799)) (node (lf 14295802051) (lf 131954281152576) (lf 14295802051) (lf 14295802051)) (node (lf 7315742765) (lf 666607513789169672) (lf 7315742765) (lf 7315742765)) (lf 3473789)))) (node (node (node (node (lf 155659) (lf 83571943882776) (lf 155659) (lf 155659)) (node (lf 3422904355) (lf 7527091322972686172188) (lf 3422904355) (lf 3422904355)) (node (lf 50033081294923) (lf 9150593972437638709312) (lf 50033081294923) (lf 50033081294923)) (node (lf 7449927727) (lf 999873890375434248) (lf 7449927727) (lf 7449927727))) (node (node (lf 1155211) (lf 12080734260) (lf 1155211) (lf 1155211)) (node (lf 90068884532267569981440010) (lf 7527136367765052981292) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 5839167571) (lf 131948912394330) (lf 5839167571) (lf 5839167571)) (node (lf 8121147497) (lf 8781343814799604269076) (lf 8121147497) (lf 8121147497))) (node (node (lf 14161207443) (lf 105562445267008) (lf 14161207443) (lf 14161207443)) (node (lf 3557187605) (lf 131953475846196) (lf 3557187605) (lf 3557187605)) (node (lf 1117015867454570708) (lf 1130488178931875862) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 3277089) (lf 7453250308979743342630) (lf 3277089) (lf 3277089))) (node (node (lf 2214797321) (lf 1117019160754192486) (lf 2214797321) (lf 2214797321)) (node (lf 4362592287) (lf 8486511180285328752694) (lf 4362592287) (lf 4362592287)) (node (lf 108203214782563847118798918) (lf 1130525563669954602) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3391835))) (node (node (node (lf 1204363) (lf 1035911486507892760) (lf 1204363) (lf 1204363)) (node (lf 1351843) (lf 117658213859356) (lf 1351843) (lf 1351843)) (node (lf 44535388921925) (lf 136353669906516) (lf 44535388921925) (lf 44535388921925)) (node (lf 13577312604388730732592) (lf 8191291192222633558024) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 112711552835717) (lf 864791193073483830) (lf 112711552835717) (lf 112711552835717)) (node (lf 97318390292621) (lf 918828889097732140) (lf 97318390292621) (lf 97318390292621)) (node (lf 121510330671253) (lf 138001460928574) (lf 121510330671253) (lf 121510330671253)) (node (lf 7986864191) (lf 972859988789952534) (lf 7986864191) (lf 7986864191))) (node (node (lf 117108525670547) (lf 15436177510) (lf 117108525670547) (lf 117108525670547)) (node (lf 105015642841255) (lf 1080962874132480052) (lf 105015642841255) (lf 105015642841255)) (node (lf 1826911) (lf 1130496975293464602) (lf 1826911) (lf 1826911)) (node (lf 3178801) (lf 7305766430581369323562) (lf 3178801) (lf 3178801))) (node (node (lf 50031738724379) (lf 810731502924365848) (lf 50031738724379) (lf 50031738724379)) (node (lf 4362575905) (lf 737338) (lf 4362575905) (lf 4362575905)) (node (lf 1908841) (lf 1130525565012131902) (lf 1908841) (lf 1908841)) (lf 3391851))) (node (node (node (lf 9463472261) (lf 954848892238331932) (lf 9463472261) (lf 9463472261)) (node (lf 10847144912193109417990) (lf 1080949679992946716) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 8707854109071898132676) (lf 15435907174) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 2056439) (lf 7969660049559096819724) (lf 2056439) (lf 2056439))) (node (node (lf 1187979) (lf 1116992772475125814) (lf 1187979) (lf 1187979)) (node (lf 7449468967) (lf 7896026217641687826484) (lf 7449468967) (lf 7449468967)) (node (lf 119311441649815) (lf 1130517864806744072) (lf 119311441649815) (lf 119311441649815)) (node (lf 3514795) (lf 8560145016600784257046) (lf 3514795) (lf 3514795))) (node (node (lf 7822230220957885309060) (lf 963886877818667092) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 8120623129) (lf 864791190053584950) (lf 8120623129) (lf 8120623129)) (node (lf 53332689952801) (lf 138001460477984) (lf 53332689952801) (lf 53332689952801)) (node (lf 3440955) (lf 8781695118660283990078) (lf 3440955) (lf 3440955))) (node (node (lf 10478020867438799962132) (lf 9150449835259330035736) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 13624713411) (lf 126450951569466) (lf 13624713411) (lf 13624713411)) (node (lf 61030211084331) (lf 1130534361910591562) (lf 61030211084331) (lf 61030211084331)) (lf 3375481))) (node (node (node (lf 1368199) (lf 963864887317676076) (lf 1368199) (lf 1368199)) (node (lf 15637815433) (lf 100067101294636) (lf 15637815433) (lf 15637815433)) (node (lf 1712209) (lf 9150666041026793046100) (lf 1712209) (lf 1712209)) (node (lf 8121147495) (lf 7453250294686092181516) (lf 8121147495) (lf 8121147495))) (node (node (lf 14026940557) (lf 9329000506) (lf 14026940557) (lf 14026940557)) (node (lf 16174686353) (lf 7527136372163099492404) (lf 16174686353) (lf 16174686353)) (node (lf 53332287348761) (lf 1130514566540247052) (lf 53332287348761) (lf 53332287348761)) (node (lf 3326223) (lf 7453340374375221149722) (lf 3326223) (lf 3326223))) (node (node (lf 963870386017198214) (lf 1117010364392734806) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 4362575931) (lf 8265060179407863906358) (lf 4362575931) (lf 4362575931)) (node (lf 15504007363) (lf 1130500274633703462) (lf 15504007363) (lf 15504007363)) (lf 3342667)) (node (node (lf 6375596059) (lf 1116976278525526040) (lf 6375596059) (lf 6375596059)) (node (lf 14295801989) (lf 918839884214009920) (lf 14295801989) (lf 14295801989)) (node (lf 1974509) (lf 7674512142180183867400) (lf 1974509) (lf 1974509)) (lf 3383707)))) (node (node (node (node (lf 548883) (lf 10201686040) (lf 548883) (lf 548883)) (node (lf 12013838499) (lf 864776894657544220) (lf 12013838499) (lf 12013838499)) (node (lf 58829979639883) (lf 1116998268758081600) (lf 58829979639883) (lf 58829979639883)) (node (lf 16108085478) (lf 8191102041038283653128) (lf 16108085478) (lf 16108085478))) (node (node (lf 1155085) (lf 963869285364187188) (lf 1155085) (lf 1155085)) (node (lf 11476942986) (lf 9150449846254446313516) (lf 11476942986) (lf 11476942986)) (node (lf 14430150867) (lf 1080987063388291168) (lf 14430150867) (lf 14430150867)) (node (lf 16712122600) (lf 1071938082556870676) (lf 16712122600) (lf 16712122600))) (node (node (lf 1220629) (lf 14228185172) (lf 1220629) (lf 1220629)) (node (lf 99517816152213) (lf 9150503893848021368884) (lf 99517816152213) (lf 99517816152213)) (node (lf 1117015867454554264) (lf 1130496975025029142) (lf 1117015867454554264) (lf 1117015867454554264)) (node (lf 3195173) (lf 8191210143922015158310) (lf 3195173) (lf 3195173))) (node (node (lf 84122774184073) (lf 6641530511643681980440) (lf 84122774184073) (lf 84122774184073)) (node (lf 96111964126363120197550110) (lf 1080963973644107830) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 128108608413863) (lf 1130514568956166192) (lf 128108608413863) (lf 128108608413863)) (lf 3318163))) (node (node (node (lf 1597587) (lf 1116976279532273688) (lf 1597587) (lf 1597587)) (node (lf 1417381) (lf 10469851164) (lf 1417381) (lf 1417381)) (node (lf 44535388872717) (lf 14362165334) (lf 44535388872717) (lf 44535388872717)) (node (lf 132507057660081) (lf 5534689831825006821388) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 7527046280383705464964) (lf 12214951990) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1062946280693907620) (lf 8855401020266358947884) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 990909030104334484) (lf 1130480481410842632) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 210014640652350) (lf 8781388851895389683734) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 117108525703317) (lf 16107044875) (lf 117108525703317) (lf 117108525703317)) (node (lf 135801968320663) (lf 12214288438) (lf 135801968320663) (lf 135801968320663)) (node (lf 6510338135) (lf 1130511268944838682) (lf 6510338135) (lf 6510338135)) (node (lf 3326257) (lf 8781541985277836836906) (lf 3326257) (lf 3326257))) (node (node (lf 85232590831888008332066826) (lf 100065759117336) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12953567408) (lf 16107044922) (lf 12953567408) (lf 12953567408)) (node (lf 197920146980969) (lf 1130512371275055172) (lf 197920146980969) (lf 197920146980969)) (lf 3285391))) (node (node (node (lf 10000375941) (lf 1035913685531148316) (lf 10000375941) (lf 10000375941)) (node (lf 15503646887) (lf 7084360466799689891884) (lf 15503646887) (lf 15503646887)) (node (lf 8707854107422429315212) (lf 16643981418) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2056419) (lf 693631310576697356) (lf 2056419) (lf 2056419))) (node (node (lf 1140957193) (lf 1138746) (lf 1140957193) (lf 1140957193)) (node (lf 62126769446957) (lf 819754095341912116) (lf 62126769446957) (lf 62126769446957)) (node (lf 122609976533143) (lf 666609718516678668) (lf 122609976533143) (lf 122609976533143)) (node (lf 3227913) (lf 8781623039076013375510) (lf 3227913) (lf 3227913))) (node (node (lf 84022336846697872777953286) (lf 1035944471856726100) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 8120705049) (lf 8855301946572114755638) (lf 8120705049) (lf 8120705049)) (node (lf 1585320401054597152) (lf 138003205521440) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3309887) (lf 8560289158177139441734) (lf 3309887) (lf 3309887))) (node (node (lf 121506572230797) (lf 123155503644696) (lf 121506572230797) (lf 121506572230797)) (node (lf 14161600707) (lf 1117024657037197370) (lf 14161600707) (lf 14161600707)) (node (lf 58830516477995) (lf 1130534362850115672) (lf 58830516477995) (lf 58830516477995)) (lf 3473785))) (node (node (node (lf 9739988966106397196292) (lf 1035922481624170540) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 127555161342088) (lf 8855256905078282829868) (lf 127555161342088) (lf 127555161342088)) (node (lf 12396716465226540220432) (lf 9150593984532266614870) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 974935) (lf 8191210129628363997196) (lf 974935) (lf 974935))) (node (node (lf 936845489248239752) (lf 12886007872) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 3691421747) (lf 8265006135112823734324) (lf 3691421747) (lf 3691421747)) (node (lf 66526426865689) (lf 1130485979774369812) (lf 66526426865689) (lf 66526426865689)) (node (lf 3162391) (lf 972874282441244704) (lf 3162391) (lf 3162391))) (node (node (lf 13745439023113) (lf 126453166162010) (lf 13745439023113) (lf 13745439023113)) (node (lf 4362575925) (lf 954863182601158710) (lf 4362575925) (lf 4362575925)) (node (lf 129757943185572) (lf 1130517866820010022) (lf 129757943185572) (lf 129757943185572)) (lf 3178833)) (node (node (lf 35736342732825) (lf 7084324429206577840156) (lf 35736342732825) (lf 35736342732825)) (node (lf 56630687948871) (lf 8855392024062220468288) (lf 56630687948871) (lf 56630687948871)) (node (lf 1941677) (lf 675614713043927048) (lf 1941677) (lf 1941677)) (lf 3506559)))) (node (node (node (node (lf 1138821) (lf 963853892201398296) (lf 1138821) (lf 1138821)) (node (lf 15235080355) (lf 85767947239452) (lf 15235080355) (lf 15235080355)) (node (lf 99740291233317385855918090) (lf 13691076684) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 1974385) (lf 7010555456314998652936) (lf 1974385) (lf 1974385))) (node (node (lf 42334217805837) (lf 1008905281906409524) (lf 42334217805837) (lf 42334217805837)) (node (lf 24741897609229) (lf 11543461932) (lf 24741897609229) (lf 24741897609229)) (node (lf 14430134419) (lf 9150666050922397696102) (lf 14430134419) (lf 14430134419)) (node (lf 958525) (lf 8191246162823429537812) (lf 958525) (lf 958525))) (node (node (lf 46731190509573) (lf 14362001419) (lf 46731190509573) (lf 46731190509573)) (node (lf 12148048020) (lf 963869282344288308) (lf 12148048020) (lf 12148048020)) (node (lf 1558297154224275482) (lf 1130514567211335702) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3260711) (lf 8781559997477323096102) (lf 3260711) (lf 3260711))) (node (node (lf 972861642219094152) (lf 94568200896536) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 12886466742) (lf 918839882200645690) (lf 12886466742) (lf 12886466742)) (node (lf 135805726941383) (lf 1130531061630828592) (lf 135805726941383) (lf 135805726941383)) (lf 3490145))) (node (node (node (lf 872488965) (lf 810733704162213916) (lf 872488965) (lf 872488965)) (node (lf 99517413499013) (lf 918820093004709916) (lf 99517413499013) (lf 99517413499013)) (node (lf 12249124497688531337228) (lf 15435874394) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 1085498367919390896) (lf 6124985642184786214924) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 385041) (lf 963870384875814966) (lf 385041) (lf 385041)) (node (lf 3288719403) (lf 1080958476085968940) (lf 3288719403) (lf 3288719403)) (node (lf 48934106488855) (lf 137997836353544) (lf 48934106488855) (lf 48934106488855)) (node (lf 3195139) (lf 8560036930209727168534) (lf 3195139) (lf 3195139))) (node (node (lf 117108525670533) (lf 954875280517398604) (lf 117108525670533) (lf 117108525670533)) (node (lf 1107986125593821334) (lf 1008906378532044854) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 15034212566) (lf 1130522264061280282) (lf 15034212566) (lf 15034212566)) (node (lf 3522869) (lf 7969930285327948841008) (lf 3522869) (lf 3522869))) (node (node (lf 85772310036618) (lf 9150404799263056248856) (lf 85772310036618) (lf 85772310036618)) (node (lf 1597507) (lf 112157300195386) (lf 1597507) (lf 1597507)) (node (lf 136905372803303) (lf 1130517868967493702) (lf 136905372803303) (lf 136905372803303)) (lf 3408241))) (node (node (node (lf 13221666949) (lf 810742500255236140) (lf 13221666949) (lf 13221666949)) (node (lf 11208532105) (lf 810742496966901804) (lf 11208532105) (lf 11208532105)) (node (lf 6376005711) (lf 1035940071595622476) (lf 6376005711) (lf 6376005711)) (node (lf 1859763) (lf 7969687071156861091852) (lf 1859763) (lf 1859763))) (node (node (lf 2214731785) (lf 9060433978) (lf 2214731785) (lf 2214731785)) (node (lf 12953460909) (lf 918833285130829876) (lf 12953460909) (lf 12953460909)) (node (lf 9076770979996205891734) (lf 137998104789004) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3178765) (lf 909811792090497050) (lf 3178765) (lf 3178765))) (node (node (lf 84023517546408279781031942) (lf 1117009264881107028) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 33539064422427) (lf 117659958689846) (lf 33539064422427) (lf 33539064422427)) (node (lf 123709958095056) (lf 1130496975964553252) (lf 123709958095056) (lf 123709958095056)) (node (lf 3178821) (lf 8781623070961850581072) (lf 3178821) (lf 3178821))) (node (node (lf 990878240020267148) (lf 136349643374616) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1613893) (lf 12885639232) (lf 1613893) (lf 1613893)) (node (lf 13355929156955920744490) (lf 5460866824533992112136) (lf 13355929156955920744490) (lf 13355929156955920744490)) (lf 3375485))) (node (node (node (lf 10268778629) (lf 819754097288069172) (lf 10268778629) (lf 10268778629)) (node (lf 58827026571307) (lf 918828887084318764) (lf 58827026571307) (lf 58827026571307)) (node (lf 123709085556881) (lf 9150666042126304673878) (lf 123709085556881) (lf 123709085556881)) (node (lf 7986667575) (lf 675621310113693716) (lf 7986667575) (lf 7986667575))) (node (node (lf 1812127763) (lf 954868683447631936) (lf 1812127763) (lf 1812127763)) (node (lf 12282405043) (lf 9150449850652492824628) (lf 12282405043) (lf 12282405043)) (node (lf 119311441764505) (lf 1130494775867523092) (lf 119311441764505) (lf 119311441764505)) (node (lf 3293463) (lf 7010528450110397169700) (lf 3293463) (lf 3293463))) (node (node (lf 48930482233367) (lf 136348770959450) (lf 48930482233367) (lf 48930482233367)) (node (lf 4094074909) (lf 8855392018564662329398) (lf 4094074909) (lf 4094074909)) (node (lf 1892455) (lf 1130534359494672422) (lf 1892455) (lf 1892455)) (lf 3391829)) (node (node (lf 87046200935750735069642768) (lf 810733698726395932) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 12027736550504854511622) (lf 963875880487796800) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 7584211051) (lf 7969669054559328321544) (lf 7584211051) (lf 7584211051)) (lf 702645113813434392))))) (node (node (node (node (node (lf 155653) (lf 810731505138958360) (lf 155653) (lf 155653)) (node (lf 2617548835) (lf 819740897981153308) (lf 2617548835) (lf 2617548835)) (node (lf 126458200121478) (lf 105560230543424) (lf 126458200121478) (lf 126458200121478)) (node (lf 7449960527) (lf 855758700152094728) (lf 7449960527) (lf 7449960527))) (node (node (lf 221195) (lf 864790093830291508) (lf 221195) (lf 221195)) (node (lf 90067113590792198824411146) (lf 1080958476085575724) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 131955422757008) (lf 126450951569498) (lf 131955422757008) (lf 131955422757008)) (node (lf 16577781943) (lf 6272586620770541846548) (lf 16577781943) (lf 16577781943))) (node (node (lf 12013707411) (lf 1008911878976176192) (lf 12013707411) (lf 12013707411)) (node (lf 819754100241744018) (lf 123157382692916) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 123709622493337) (lf 1130512368053829652) (lf 123709622493337) (lf 123709622493337)) (node (lf 3178785) (lf 8781623046772594769956) (lf 3178785) (lf 3178785))) (node (node (lf 2214797333) (lf 1117015862219309152) (lf 2214797333) (lf 2214797333)) (node (lf 35738356244511) (lf 1035927976699183158) (lf 35738356244511) (lf 35738356244511)) (node (lf 56631493189671) (lf 1130514568553513002) (lf 56631493189671) (lf 56631493189671)) (lf 3424599))) (node (node (node (lf 1204359) (lf 1008889885857349643) (lf 1204359) (lf 1204359)) (node (lf 1315079681447600162) (lf 864776897476165660) (lf 1315079681447600162) (lf 1315079681447600162)) (node (lf 112163810721930) (lf 126458065109076) (lf 112163810721930) (lf 112163810721930)) (node (lf 13577312605488510992464) (lf 7453376393276635529224) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 112710479126669) (lf 1116991672963498036) (lf 112710479126669) (lf 112710479126669)) (node (lf 90673421238059478307651620) (lf 136350985551916) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 12544308434414017740820) (lf 137999716098084) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 1941725) (lf 8781343815899115896854) (lf 1941725) (lf 1941725))) (node (node (lf 99516071190675) (lf 15033524320) (lf 99516071190675) (lf 99516071190675)) (node (lf 3691307031) (lf 9150593965840568942644) (lf 3691307031) (lf 3691307031)) (node (lf 14832804045) (lf 137999044313114) (lf 14832804045) (lf 14832804045)) (node (lf 3244331) (lf 7010555475006696325162) (lf 3244331) (lf 3244331))) (node (node (lf 1269787) (lf 7084360455804573614104) (lf 1269787) (lf 1269787)) (node (lf 4362592305) (lf 1116998268757737530) (lf 4362592305) (lf 4362592305)) (node (lf 9076870068535266394278) (lf 1130517868430622782) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3309929))) (node (node (node (lf 2483134469) (lf 10470121500) (lf 2483134469) (lf 2483134469)) (node (lf 10846928735012479320070) (lf 1035913683048022044) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 130306155323589) (lf 15033253984) (lf 130306155323589) (lf 130306155323589)) (node (lf 811059) (lf 7305577262904345001996) (lf 811059) (lf 811059))) (node (node (lf 647199) (lf 100064887128118) (lf 647199) (lf 647199)) (node (lf 4228243499) (lf 100067638165556) (lf 4228243499) (lf 4228243499)) (node (lf 122610110881991) (lf 1130507969201946632) (lf 122610110881991) (lf 122610110881991)) (node (lf 3318163) (lf 7453340372176197894166) (lf 3318163) (lf 3318163))) (node (node (lf 7822230220957885309074) (lf 1080976070084001868) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 8120623157) (lf 7527136373262611120182) (lf 8120623157) (lf 8120623157)) (node (lf 1843297) (lf 137999849668640) (lf 1843297) (lf 1843297)) (node (lf 3309881) (lf 8191327250706466537534) (lf 3309881) (lf 3309881))) (node (node (lf 15944730714125) (lf 7896071238244798824472) (lf 15944730714125) (lf 15944730714125)) (node (lf 5570650179) (lf 126450683035706) (lf 5570650179) (lf 5570650179)) (node (lf 2040041) (lf 1130517869235929162) (lf 2040041) (lf 2040041)) (lf 3391859))) (node (node (node (lf 581639) (lf 11543863340) (lf 581639) (lf 581639)) (node (lf 11879620745) (lf 9150395803058917769260) (lf 11879620745) (lf 11879620745)) (node (lf 6375989319) (lf 9150548947436481200212) (lf 6375989319) (lf 6375989319)) (node (lf 958517) (lf 8560027917512914272268) (lf 958517) (lf 958517))) (node (node (lf 5436219409) (lf 7114014727) (lf 5436219409) (lf 5436219409)) (node (lf 132503030833297) (lf 1080962874132086836) (lf 132503030833297) (lf 132503030833297)) (node (lf 66526426882133) (lf 855760902866583564) (lf 66526426882133) (lf 66526426882133)) (node (lf 3244303) (lf 6494019610548032061466) (lf 3244303) (lf 3244303))) (node (node (lf 819738705199775878) (lf 1035945568885194763) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 11584834534455804051482) (lf 131953610063926) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 1892579) (lf 1130525563267301412) (lf 1892579) (lf 1892579)) (lf 3293511)) (node (node (lf 6375612447) (lf 9150503878454858579992) (lf 6375612447) (lf 6375612447)) (node (lf 14295867589) (lf 136352327729216) (lf 14295867589) (lf 14295867589)) (node (lf 7584194637) (lf 6272559592575707807752) (lf 7584194637) (lf 7584194637)) (lf 3506557)))) (node (node (node (node (lf 286731) (lf 83572212318232) (lf 286731) (lf 286731)) (node (lf 6644129827) (lf 7822239228152575868956) (lf 6644129827) (lf 6644129827)) (node (lf 58829174317131) (lf 1035933474525855808) (lf 58829174317131) (lf 58829174317131)) (node (lf 110620845065368920025317422) (lf 6272640657369000624136) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1269899) (lf 918833289358835764) (lf 1269899) (lf 1269899)) (node (lf 94569476931722) (lf 7822284272944942678060) (lf 94569476931722) (lf 94569476931722)) (node (lf 6107603027) (lf 1117024657037197402) (lf 6107603027) (lf 6107603027)) (node (lf 8121147481) (lf 765693303332274196) (lf 8121147481) (lf 8121147481))) (node (node (lf 12013756563) (lf 1116998269764829248) (lf 12013756563) (lf 12013756563)) (node (lf 4094074901) (lf 136351522422836) (lf 4094074901) (lf 4094074901)) (node (lf 1008925627905638552) (lf 137998775877654) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 3293473) (lf 8781415882289246978086) (lf 3293473) (lf 3293473))) (node (node (lf 48930482233353) (lf 131950724382826) (lf 48930482233353) (lf 48930482233353)) (node (lf 4228341815) (lf 9150593966940080570422) (lf 4228341815) (lf 4228341815)) (node (lf 108203214782563847118798886) (lf 1130534359763107882) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3440987))) (node (node (node (lf 1335435) (lf 83572212711448) (lf 1335435) (lf 1335435)) (node (lf 11611185315) (lf 10469720092) (lf 11611185315) (lf 11611185315)) (node (lf 59928820162635) (lf 14362034262) (lf 59928820162635) (lf 59928820162635)) (node (lf 132507192074449) (lf 8191327221019652587528) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 112711552966797) (lf 864791188308672523) (lf 112711552966797) (lf 112711552966797)) (node (lf 95119232770189) (lf 8855355984270085161004) (lf 95119232770189) (lf 95119232770189)) (node (lf 990910679573217476) (lf 138002266234954) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 7986733119) (lf 999881586956828694) (lf 7986733119) (lf 7986733119))) (node (node (lf 117110136283283) (lf 1138794) (lf 117110136283283) (lf 117110136283283)) (node (lf 100617327796375) (lf 1116991671688314932) (lf 100617327796375) (lf 100617327796375)) (node (lf 53332690034775) (lf 1130500273828397082) (lf 53332690034775) (lf 53332690034775)) (node (lf 3244337) (lf 7453340383171314171946) (lf 3244337) (lf 3244337))) (node (node (lf 50031738740763) (lf 9150395792063801491480) (lf 50031738740763) (lf 50031738740763)) (node (lf 4362477601) (lf 15033172026) (lf 4362477601) (lf 4362477601)) (node (lf 66528037642343) (lf 1130531062570352702) (lf 66528037642343) (lf 66528037642343)) (lf 3441003))) (node (node (node (lf 10000343173) (lf 963856091224653852) (lf 10000343173) (lf 10000343173)) (node (lf 88859811120685952352403462) (lf 1116978477548781596) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 8117504253868195217548) (lf 131956831289446) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 2023651) (lf 8191020978444014092300) (lf 2023651) (lf 2023651))) (node (node (lf 1187975) (lf 105557411708935) (lf 1187975) (lf 1187975)) (node (lf 7449600047) (lf 819754094268170292) (lf 7449600047) (lf 7449600047)) (node (lf 122609976631495) (lf 1130522262853320712) (lf 122609976631495) (lf 122609976631495)) (node (lf 3383707) (lf 8191246163922941165590) (lf 3383707) (lf 3383707))) (node (node (lf 1237015) (lf 116557561413716) (lf 1237015) (lf 1237015)) (node (lf 4362510361) (lf 8265006136212335362102) (lf 4362510361) (lf 4362510361)) (node (lf 53332287299617) (lf 138001997414432) (lf 53332287299617) (lf 53332287299617)) (node (lf 3473723) (lf 8781560015069509140550) (lf 3473723) (lf 3473723))) (node (node (lf 10478020865789331144716) (lf 112160387203096) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 14161584323) (lf 1080990361923141690) (lf 14161584323) (lf 14161584323)) (node (lf 59930564976683) (lf 1130525566220091472) (lf 59930564976683) (lf 59930564976683)) (lf 3408249))) (node (node (node (lf 1630343) (lf 963864887586111532) (lf 1630343) (lf 1630343)) (node (lf 96768164659336) (lf 7527091331768779194412) (lf 96768164659336) (lf 96768164659336)) (node (lf 62128917192783) (lf 117654858448982) (lf 62128917192783) (lf 62128917192783)) (node (lf 8121147479) (lf 8560054939110678544396) (lf 8121147479) (lf 8121147479))) (node (node (lf 11879456905) (lf 131950724382778) (lf 11879456905) (lf 11879456905)) (node (lf 132504104607889) (lf 7822284277342989189172) (lf 132504104607889) (lf 132504104607889)) (node (lf 66526426882073) (lf 1130517865075179532) (lf 66526426882073) (lf 66526426882073)) (node (lf 3178773) (lf 7969903251635556663322) (lf 3178773) (lf 3178773))) (node (node (lf 963870385950048390) (lf 1117010364661170262) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 4094124085) (lf 8486421108292781178934) (lf 4094124085) (lf 4094124085)) (node (lf 15504007331) (lf 1130507971215212582) (lf 15504007331) (lf 15504007331)) (lf 3391821)) (node (node (lf 4228112407) (lf 9150666008041444212760) (lf 4228112407) (lf 4228112407)) (node (lf 954875284410613892) (lf 8855355995265201438784) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 16175177933) (lf 7969660047360073564168) (lf 16175177933) (lf 16175177933)) (lf 3408255)))) (node (node (node (node (lf 548899) (lf 918817896196046872) (lf 548899) (lf 548899)) (node (lf 15235063971) (lf 10469457948) (lf 15235063971) (lf 15235063971)) (node (lf 58829979607107) (lf 9150666030031676768320) (lf 58829979607107) (lf 58829979607107)) (node (lf 1966319) (lf 8781397851398063046664) (lf 1966319) (lf 1966319))) (node (node (lf 24740152582149) (lf 963869285632622644) (lf 24740152582149) (lf 24740152582149)) (node (lf 1417261) (lf 112161729380396) (lf 1417261) (lf 1417261)) (node (lf 14295916739) (lf 1117015860944126048) (lf 14295916739) (lf 14295916739)) (node (lf 16712122584) (lf 7453250299084138692628) (lf 16712122584) (lf 16712122584))) (node (node (lf 29139004497941) (lf 14228217940) (lf 29139004497941) (lf 29139004497941)) (node (lf 12148162724) (lf 8486457135990288580660) (lf 12148162724) (lf 12148162724)) (node (lf 52232909840411) (lf 1130500273559961622) (lf 52232909840411) (lf 52232909840411)) (node (lf 3162407) (lf 8560145025396877279270) (lf 3162407) (lf 3162407))) (node (node (lf 119307280507029) (lf 85772107743256) (lf 119307280507029) (lf 119307280507029)) (node (lf 12886466742) (lf 1116992771199942710) (lf 12886466742) (lf 12886466742)) (node (lf 131407143526599) (lf 1130517867491098672) (lf 131407143526599) (lf 131407143526599)) (lf 3375457))) (node (node (node (lf 1597603) (lf 1116976279800709144) (lf 1597603) (lf 1597603)) (node (lf 12148056197) (lf 131951865233436) (lf 12148056197) (lf 12148056197)) (node (lf 12249124497688531386436) (lf 131955757547606) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 132506789224625) (lf 5682263784414951669772) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 7527046286980976582794) (lf 918834388870463542) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 1062946280693907596) (lf 9150548925446248644652) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 990910679573102740) (lf 1130484879457419272) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 210014640521278) (lf 7453232285785140805654) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 99516071190661) (lf 16107266160) (lf 99516071190661) (lf 99516071190661)) (node (lf 855784546461073558) (lf 918834384642457654) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 53332690001951) (lf 1130512368456482842) (lf 53332690001951) (lf 53332690001951)) (node (lf 3375413) (lf 7969903260431649685546) (lf 3375413) (lf 3375413))) (node (node (lf 85232590957989897477251082) (lf 7822239225953552613400) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 1581246) (lf 16643981370) (lf 1581246) (lf 1581246)) (node (lf 16175145191) (lf 1130517868833275972) (lf 16175145191) (lf 16175145191)) (lf 3309935))) (node (node (node (lf 11074117765) (lf 85771235967004) (lf 11074117765) (lf 11074117765)) (node (lf 127005875298467) (lf 98967589650476) (lf 127005875298467) (lf 127005875298467)) (node (lf 8707854109071898083468) (lf 136355548954736) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 2056403) (lf 6272586616372495335436) (lf 2056403) (lf 2056403))) (node (node (lf 2214731789) (lf 112159514787898) (lf 2214731789) (lf 2214731789)) (node (lf 11215908654132681342992) (lf 8855256909476329340980) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 9076798002144061571270) (lf 1130484879725854732) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3260681) (lf 8560289131788860375062) (lf 3260681) (lf 3260681))) (node (node (lf 84023517438318590189256710) (lf 116557561544788) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1405158271735988248) (lf 9150449851752004452406) (lf 1405158271735988248) (lf 1405158271735988248)) (node (lf 123710025179345) (lf 138003608223776) (lf 123710025179345) (lf 123710025179345)) (node (lf 3350935) (lf 8781650087062056714310) (lf 3350935) (lf 3350935))) (node (node (lf 86321998758028) (lf 126454038577176) (lf 86321998758028) (lf 86321998758028)) (node (lf 15235342531) (lf 112163071557696) (lf 15235342531) (lf 15235342531)) (node (lf 13355938164705535475786) (lf 1130531064717836382) (lf 13355938164705535475786) (lf 13355938164705535475786)) (lf 3506553))) (node (node (node (lf 1188959098322862084) (lf 94567328989228) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 127555161325704) (lf 9150404810258172526636) (lf 127555161325704) (lf 127555161325704)) (node (lf 101553901350691461298487312) (lf 8855473100950141190230) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 974903) (lf 7969903243938975268876) (lf 974903) (lf 974903))) (node (node (lf 1204243) (lf 12885426187) (lf 1204243) (lf 1204243)) (node (lf 3959857203) (lf 8486367063997741006900) (lf 3959857203) (lf 3959857203)) (node (lf 66526963769369) (lf 1130488178797658132) (lf 66526963769369) (lf 66526963769369)) (node (lf 3211543) (lf 972881979022753824) (lf 3211543) (lf 3211543))) (node (node (lf 1677910037) (lf 9060565082) (lf 1677910037) (lf 1677910037)) (node (lf 4362575917) (lf 8265096208204882935862) (lf 4362575917) (lf 4362575917)) (node (lf 127558517031076) (lf 1130522264866586662) (lf 127558517031076) (lf 127558517031076)) (lf 3244369)) (node (node (lf 53328528777241) (lf 94568469331996) (lf 53328528777241) (lf 53328528777241)) (node (lf 12027664488512300269574) (lf 9150539929242110165056) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 15906480301) (lf 7010438362724686807048) (lf 15906480301) (lf 15906480301)) (lf 3539327)))) (node (node (node (node (lf 1204357) (lf 963853892469833752) (lf 1204357) (lf 1204357)) (node (lf 12013887651) (lf 85769020981276) (lf 12013887651) (lf 12013887651)) (node (lf 99740291233317385788735498) (lf 131955086458956) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 62129856913489) (lf 7305766411889671651336) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 80999653353768227677749252) (lf 1035926879670681652) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 59926403964965) (lf 123156845821996) (lf 59926403964965) (lf 59926403964965)) (node (lf 963886882651390098) (lf 1117024657037197418) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 892989) (lf 7674755343157132083220) (lf 892989) (lf 892989))) (node (node (lf 46732801187861) (lf 1138778) (lf 46732801187861) (lf 46732801187861)) (node (lf 1499191) (lf 8486466143189543338036) (lf 1499191) (lf 1499191)) (node (lf 1558295504352788506) (lf 1130517865746268182) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3309863) (lf 8191291208715307974694) (lf 3309863) (lf 3309863))) (node (node (lf 118757524684948) (lf 7527046284777389129752) (lf 118757524684948) (lf 118757524684948)) (node (lf 1564854) (lf 954868679756480570) (lf 1564854) (lf 1564854)) (node (lf 135805726941351) (lf 1130534360165761072) (lf 135805726941351) (lf 135805726941351)) (lf 3514795))) (node (node (node (lf 1409359877) (lf 819740903416971292) (lf 1409359877) (lf 1409359877)) (node (lf 12148121765) (lf 9150503880653881835548) (lf 12148121765) (lf 12148121765)) (node (lf 114912724082885) (lf 868442) (lf 114912724082885) (lf 114912724082885)) (node (lf 1085497268139327664) (lf 6272559594774731063308) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 647185) (lf 100064886997046) (lf 647185) (lf 647185)) (node (lf 3288719399) (lf 1116987273641803820) (lf 3288719399) (lf 3288719399)) (node (lf 47834326425623) (lf 1130493675550572552) (lf 47834326425623) (lf 47834326425623)) (node (lf 3227907) (lf 6494019608349008805910) (lf 3227907) (lf 3227907))) (node (node (lf 117110136348821) (lf 112159514902604) (lf 117110136348821) (lf 117110136348821)) (node (lf 1107989974220062870) (lf 1035927976698921014) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 15034212566) (lf 1130525562596212762) (lf 15034212566) (lf 15034212566)) (node (lf 3178809) (lf 8560262124484747264048) (lf 3178809) (lf 3178809))) (node (node (lf 10403070090) (lf 864774695634288664) (lf 10403070090) (lf 10403070090)) (node (lf 4765294659) (lf 117653784674362) (lf 4765294659) (lf 4765294659)) (node (lf 16175145191) (lf 1130522267014070342) (lf 16175145191) (lf 16175145191)) (lf 3441009))) (node (node (node (lf 13221798021) (lf 819749699509993516) (lf 13221798021) (lf 13221798021)) (node (lf 15637733541) (lf 8264952087519248678956) (lf 15637733541) (lf 15637733541)) (node (lf 7449747535) (lf 1080976068272013388) (lf 7449747535) (lf 7449747535)) (node (lf 1728691) (lf 765688905285763084) (lf 1728691) (lf 1728691))) (node (node (lf 3288473609) (lf 9328869434) (lf 3288473609) (lf 3288473609)) (node (lf 11879686289) (lf 98962086772788) (lf 11879686289) (lf 11879686289)) (node (lf 9076798002144061472918) (lf 1130493675819008012) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3195149) (lf 972862187813208090) (lf 3195149) (lf 3195149))) (node (node (lf 100615582834835) (lf 1117009265149542484) (lf 100615582834835) (lf 100615582834835)) (node (lf 34638576115739) (lf 12214550582) (lf 34638576115739) (lf 34638576115739)) (node (lf 123709958062288) (lf 1130500274499485732) (lf 123709958062288) (lf 123709958062288)) (node (lf 3195205) (lf 8781650092559614853200) (lf 3195205) (lf 3195205))) (node (node (lf 120956816359564) (lf 7822338305145354944536) (lf 120956816359564) (lf 120956816359564)) (node (lf 1459208065340948484) (lf 123158187999296) (lf 1459208065340948484) (lf 1459208065340948484)) (node (lf 1941613) (lf 7010393326728413020168) (lf 1941613) (lf 1941613)) (lf 3391869))) (node (node (node (lf 10268844169) (lf 819754097556504628) (lf 10268844169) (lf 10268844169)) (node (lf 58827831877675) (lf 94564040261676) (lf 58827831877675) (lf 58827831877675)) (node (lf 132505178579089) (lf 1035951066443415642) (lf 132505178579089) (lf 132505178579089)) (node (lf 16712130791) (lf 6272568606372032331796) (lf 16712130791) (lf 16712130791))) (node (node (lf 3422773267) (lf 963875882702389312) (lf 3422773267) (lf 3422773267)) (node (lf 12148170915) (lf 112162266251316) (lf 12148170915) (lf 12148170915)) (node (lf 136904298930391) (lf 1130496974890811412) (lf 136904298930391) (lf 136904298930391)) (node (lf 3195163) (lf 8560054952304818077732) (lf 3195163) (lf 3195163))) (node (node (lf 1677910025) (lf 1035951068926492768) (lf 1677910025) (lf 1677910025)) (node (lf 4094009373) (lf 9150539923744552026166) (lf 4094009373) (lf 4094009373)) (node (lf 61029942616135) (lf 1130500274902138922) (lf 61029942616135) (lf 61029942616135)) (lf 3424597)) (node (node (lf 87046201075363972919820304) (lf 7084360458003596869660) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 98531217821735768159698950) (lf 8855401031261475225664) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7584211047) (lf 8191029983444245594120) (lf 7584211047) (lf 7584211047)) (lf 702645114081869848))))) (node (node (node (node (node (lf 286725) (lf 819738704125280280) (lf 286725) (lf 286725)) (node (lf 2885984291) (lf 7084369465202851627036) (lf 2885984291) (lf 2885984291)) (node (lf 1035945575395639430) (lf 1080969471202115648) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7449960495) (lf 936823494652723208) (lf 7449960495) (lf 7449960495))) (node (node (lf 352267) (lf 12080021511) (lf 352267) (lf 352267)) (node (lf 90068884478223274941366282) (lf 1116987273641410604) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 131956429430928) (lf 1080990361923141722) (lf 131956429430928) (lf 131956429430928)) (node (lf 16577650871) (lf 7010456383720266088468) (lf 16577650871) (lf 16577650871))) (node (node (lf 10403111059) (lf 1035933476740448320) (lf 10403111059) (lf 10403111059)) (node (lf 1482805) (lf 126455917625396) (lf 1482805) (lf 1482805)) (node (lf 136903762026649) (lf 1130514567077117972) (lf 136903762026649) (lf 136903762026649)) (node (lf 3211553) (lf 7010528451209908797478) (lf 3211553) (lf 3211553))) (node (node (lf 1677893641) (lf 126453166194790) (lf 1677893641) (lf 1677893641)) (node (lf 4362592315) (lf 100062672404534) (lf 4362592315) (lf 4362592315)) (node (lf 65428391780391) (lf 1130517867088445482) (lf 65428391780391) (lf 65428391780391)) (lf 3490135))) (node (node (node (lf 1335431) (lf 1008889888743620632) (lf 1335431) (lf 1335431)) (node (lf 1315075282931302404) (lf 9150449837458353291292) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 13624688778) (lf 14227947604) (lf 13624688778) (lf 13624688778)) (node (lf 13577312605488510992432) (lf 8191246156226359771144) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 95118293049477) (lf 100059450884103) (lf 95118293049477) (lf 95118293049477)) (node (lf 90673421238059478307602444) (lf 7822338316140471222316) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 12544308436063486509076) (lf 138000118751274) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 16779149532) (lf 855766396733489174) (lf 16779149532) (lf 16779149532))) (node (node (lf 117108257235091) (lf 15436144742) (lf 117108257235091) (lf 117108257235091)) (node (lf 34638307680295) (lf 1035926877456089140) (lf 34638307680295) (lf 34638307680295)) (node (lf 14832803997) (lf 1130493676758532122) (lf 14832803997) (lf 14832803997)) (node (lf 3260715) (lf 7453277332776530870314) (lf 3260715) (lf 3260715))) (node (node (lf 50029859676187) (lf 98966247473176) (lf 50029859676187) (lf 50029859676187)) (node (lf 4362592289) (lf 14227767354) (lf 4362592289) (lf 4362592289)) (node (lf 9076843046387410583718) (lf 972881980969123902) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3342697))) (node (node (node (lf 2483200005) (lf 918820095219302428) (lf 2483200005) (lf 2483200005)) (node (lf 10847144907794593103878) (lf 1116978477548650524) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 114912724033677) (lf 131956428636256) (lf 114912724033677) (lf 114912724033677)) (node (lf 679987) (lf 7453151215494289850380) (lf 679987) (lf 679987))) (node (node (lf 647215) (lf 1080963975456096310) (lf 647215) (lf 647215)) (node (lf 7449468971) (lf 7527091336166825705524) (lf 7449468971) (lf 7449468971)) (node (lf 135804653084887) (lf 1130512367248523272) (lf 135804653084887) (lf 135804653084887)) (node (lf 3350935) (lf 7969849206241004863510) (lf 3350935) (lf 3350935))) (node (node (lf 7822230218758660702340) (lf 1117004867103031372) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 4362526745) (lf 7822284278442500816950) (lf 4362526745) (lf 4362526745)) (node (lf 53332690018385) (lf 138000118136864) (lf 53332690018385) (lf 53332690018385)) (node (lf 3359035) (lf 8560289153779092930622) (lf 3359035) (lf 3359035))) (node (node (lf 18143888187405) (lf 864774697379168280) (lf 18143888187405) (lf 18143888187405)) (node (lf 6644392003) (lf 7114276922) (lf 6644392003) (lf 6644392003)) (node (lf 16712081641) (lf 1130522267282505802) (lf 16712081641) (lf 16712081641)) (lf 3424627))) (node (node (node (lf 1122439) (lf 954857688062918700) (lf 1122439) (lf 1122439)) (node (lf 15637815461) (lf 819749694074175532) (lf 15637815461) (lf 15637815461)) (node (lf 7449731143) (lf 1117009263874228308) (lf 7449731143) (lf 7449731143)) (node (lf 2023543) (lf 6494019602851450667020) (lf 2023543) (lf 2023543))) (node (node (lf 9731940489) (lf 9060565050) (lf 9731940489) (lf 9731940489)) (node (lf 12953460881) (lf 1116991671687921716) (lf 12953460881) (lf 12953460881)) (node (lf 48934106603545) (lf 1130507969470382092) (lf 48934106603545) (lf 48934106603545)) (node (lf 3260687) (lf 7010528444612839030810) (lf 3260687) (lf 3260687))) (node (node (lf 963853893275631750) (lf 1035945571368353878) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 11584834534455803985946) (lf 136351656640566) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 1859779) (lf 1130534359360454692) (lf 1859779) (lf 1859779)) (lf 3342663)) (node (node (lf 2080595991) (lf 9150539907251877609496) (lf 2080595991) (lf 2080595991)) (node (lf 117111747289221) (lf 7822338327135587500096) (lf 117111747289221) (lf 117111747289221)) (node (lf 7584194605) (lf 7305577260705321746440) (lf 7584194605) (lf 7584194605)) (lf 3539325)))) (node (node (node (node (lf 548875) (lf 864774700667502616) (lf 548875) (lf 548875)) (node (lf 11208532131) (lf 819740901202378780) (lf 11208532131) (lf 11208532131)) (node (lf 50032947060803) (lf 8855473088855513284672) (lf 50032947060803) (lf 50032947060803)) (node (lf 16108085478) (lf 7305658325498614562824) (lf 16108085478) (lf 16108085478))) (node (node (lf 1400971) (lf 954862086109429812) (lf 1400971) (lf 1400971)) (node (lf 11544125578) (lf 864785693569187884) (lf 11544125578) (lf 11544125578)) (node (lf 6107619411) (lf 1035951066711900256) (lf 6107619411) (lf 6107619411)) (node (lf 8121032793) (lf 855765297221861396) (lf 8121032793) (lf 8121032793))) (node (node (lf 14161240211) (lf 1116998270033264704) (lf 14161240211) (lf 14161240211)) (node (lf 3557072917) (lf 918833287144243252) (lf 3557072917) (lf 3557072917)) (node (lf 1117012018962530456) (lf 1130493676490096662) (lf 1117012018962530456) (lf 1117012018962530456)) (node (lf 3326241) (lf 7453340380972290916390) (lf 3326241) (lf 3326241))) (node (node (lf 5972959257) (lf 136348770959466) (lf 5972959257) (lf 5972959257)) (node (lf 4228341807) (lf 1035927976967716918) (lf 4228341807) (lf 4228341807)) (node (lf 131407277777095) (lf 1130507971886301232) (lf 131407277777095) (lf 131407277777095)) (lf 3473755))) (node (node (node (lf 1597579) (lf 1080947482513244184) (lf 1597579) (lf 1597579)) (node (lf 12148056227) (lf 123155772080156) (lf 12148056227) (lf 12148056227)) (node (lf 44535388921869) (lf 123159664394326) (lf 44535388921869) (lf 44535388921869)) (node (lf 132507192074417) (lf 8781623031379431981064) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 6346382602072256233604) (lf 864791193341919286) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 97318390243469) (lf 9150503889449974857772) (lf 97318390243469) (lf 97318390243469)) (node (lf 990910679573217428) (lf 138003608412254) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 7449862207) (lf 1044917583901622294) (lf 7449862207) (lf 7449862207))) (node (node (lf 86321931657349) (lf 16107044871) (lf 86321931657349) (lf 86321931657349)) (node (lf 105015642742935) (lf 9150666023434607001652) (lf 105015642742935) (lf 105015642742935)) (node (lf 6510338139) (lf 855768599447978010) (lf 6510338139) (lf 6510338139)) (node (lf 3260721) (lf 8560145027595900534826) (lf 3260721) (lf 3260721))) (node (node (lf 50031738707987) (lf 819738698957897752) (lf 50031738707987) (lf 50031738707987)) (node (lf 11806208975238779502624) (lf 15435874362) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 197919610052710) (lf 1071961172771455038) (lf 197919610052710) (lf 197919610052710)) (lf 3457387))) (node (node (node (lf 11074084997) (lf 85771235835932) (lf 11074084997) (lf 11074084997)) (node (lf 12282290339) (lf 6715425585324827770924) (lf 12282290339) (lf 12282290339)) (node (lf 8707800064226900869260) (lf 136354877866086) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 2023635) (lf 8559955859918876213260) (lf 2023635) (lf 2023635))) (node (node (lf 9664807046) (lf 105562444922938) (lf 9664807046) (lf 9664807046)) (node (lf 1450033) (lf 8264961099116549947444) (lf 1450033) (lf 1450033)) (node (lf 118211661586583) (lf 1130525561388253192) (lf 118211661586583) (lf 118211661586583)) (node (lf 3178761) (lf 8191291199919214952470) (lf 3178761) (lf 3178761))) (node (node (lf 47830836387863) (lf 1008922873824018516) (lf 47830836387863) (lf 47830836387863)) (node (lf 8120705077) (lf 8486367065097252634678) (lf 8120705077) (lf 8120705077)) (node (lf 1585320401457315920) (lf 138002265882656) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3522875) (lf 8191291226307494019142) (lf 3522875) (lf 3522875))) (node (node (lf 10478020867438799912972) (lf 116558433779736) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 15235326147) (lf 131948912394298) (lf 15235326147) (lf 15235326147)) (node (lf 61030076801099) (lf 1071971068376105040) (lf 61030076801099) (lf 61030076801099)) (lf 3424633))) (node (node (node (lf 1122313) (lf 94567328858156) (lf 1122313) (lf 1122313)) (node (lf 127555161342116) (lf 7822239236948668891180) (lf 127555161342116) (lf 127555161342116)) (node (lf 62128917192781) (lf 1117010363385856086) (lf 62128917192781) (lf 62128917192781)) (node (lf 8121147447) (lf 7010555458514021908492) (lf 8121147447) (lf 8121147447))) (node (node (lf 14026940553) (lf 136348770959418) (lf 14026940553) (lf 14026940553)) (node (lf 1080969475564863632) (lf 7896071253637961613364) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 66526963769429) (lf 1130525561656688652) (lf 66526963769429) (lf 66526963769429)) (node (lf 3195157) (lf 8191327230915257237530) (lf 3195157) (lf 3195157))) (node (node (lf 1253401) (lf 123154631229530) (lf 1253401) (lf 1253401)) (node (lf 4094124077) (lf 8855355989767643299894) (lf 4094124077) (lf 4094124077)) (node (lf 15637979301) (lf 1130512369261789222) (lf 15637979301) (lf 15637979301)) (lf 3457357)) (node (node (lf 6375596055) (lf 6641602571436743295004) (lf 6375596055) (lf 6375596055)) (node (lf 1630279) (lf 9150503900445091135552) (lf 1630279) (lf 1630279)) (node (lf 16175177901) (lf 8191020976244990836744) (lf 16175177901) (lf 16175177901)) (lf 3441023)))) (node (node (node (node (lf 77978150488493595035746308) (lf 954846692946640920) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11476983971) (lf 918820090991296540) (lf 11476983971) (lf 11476983971)) (node (lf 99739700883462732043010058) (lf 123158993305676) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16108085478) (lf 7010528434717234380808) (lf 16108085478) (lf 16108085478))) (node (node (lf 42334217707533) (lf 98965106933812) (lf 42334217707533) (lf 42334217707533)) (node (lf 26941055131685) (lf 116559775957036) (lf 26941055131685) (lf 26941055131685)) (node (lf 14295916691) (lf 1080990361923174502) (lf 14295916691) (lf 14295916691)) (node (lf 136905708339416) (lf 7969786154746709934100) (lf 136905708339416) (lf 136905708339416))) (node (node (lf 46731190542357) (lf 14362001415) (lf 46731190542357) (lf 46731190542357)) (node (lf 12148162708) (lf 8855392017465150701620) (lf 12148162708) (lf 12148162708)) (node (lf 50033349713947) (lf 1130507970141470742) (lf 50033349713947) (lf 50033349713947)) (node (lf 3211559) (lf 7453376409769309945894) (lf 3211559) (lf 3211559))) (node (node (lf 119307280507017) (lf 9150287705672744402968) (lf 119307280507017) (lf 119307280507017)) (node (lf 12886466742) (lf 9150666024534118629430) (lf 12886466742) (lf 12886466742)) (node (lf 131407143526567) (lf 1130522265537675312) (lf 131407143526567) (lf 131407143526567)) (lf 3408225))) (node (node (node (lf 7158066364012550996100) (lf 774704907143184412) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1482917) (lf 136349911810076) (lf 1482917) (lf 1482917)) (node (lf 12249124497688531386380) (lf 136353804124246) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 1085498367919587536) (lf 666609712812425228) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 7527046286980775231620) (lf 954863185621057590) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1062944631225090188) (lf 1035922479409578028) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1761367) (lf 1130485978969063432) (lf 1761367) (lf 1761367)) (node (lf 210014103650366) (lf 7969741119849947774998) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 117108257235077) (lf 16644104312) (lf 117108257235077) (lf 117108257235077)) (node (lf 1107989974220161190) (lf 954863182198292534) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 6510338079) (lf 1130514567479771162) (lf 6510338079) (lf 6510338079)) (node (lf 3391797) (lf 8191327239711350259754) (lf 3391797) (lf 3391797))) (node (node (lf 85232590957989897410068490) (lf 8264961083723387158552) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12953567408) (lf 112156226453562) (lf 12953567408) (lf 12953567408)) (node (lf 16712016103) (lf 1130534361507938372) (lf 16712016103) (lf 16712016103)) (lf 3342703))) (node (node (node (lf 13221601413) (lf 1080949681804935196) (lf 13221601413) (lf 13221601413)) (node (lf 1035927981061849222) (lf 7527082324569524437036) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 5436465227) (lf 8855392030659290234956) (lf 5436465227) (lf 5436465227)) (node (lf 2056371) (lf 7010456379322219577356) (lf 2056371) (lf 2056371))) (node (node (lf 3288473613) (lf 116557292929082) (lf 3288473613) (lf 3288473613)) (node (lf 11216124826914795126800) (lf 9150404814656219037748) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 8191327264458147414166) (lf 1130485979237498892) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3293449) (lf 765696601867157530) (lf 3293449) (lf 3293449))) (node (node (lf 84023517546404981246148614) (lf 1080980467862077524) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1405189058732671000) (lf 112162400469046) (lf 1405189058732671000) (lf 1405189058732671000)) (node (lf 123709890961617) (lf 138004682096672) (lf 123709890961617) (lf 123709890961617)) (node (lf 3522881) (lf 8191327260602071187536) (lf 3522881) (lf 3522881))) (node (node (lf 120956816408724) (lf 10201415704) (lf 120956816408724) (lf 120956816408724)) (node (lf 14161633475) (lf 116561118134336) (lf 14161633475) (lf 14161633475)) (node (lf 13355938164705535475754) (lf 1130534363252768862) (lf 13355938164705535475754) (lf 13355938164705535475754)) (lf 3187075))) (node (node (node (lf 1188963496839159814) (lf 1080958477897957420) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 1400875) (lf 864785690750566444) (lf 1400875) (lf 1400875)) (node (lf 12396716473473078771728) (lf 9150621006130030886998) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 7986798679) (lf 8560199054298754662412) (lf 7986798679) (lf 7986798679))) (node (node (lf 1543675923) (lf 12886040640) (lf 1543675923) (lf 1543675923)) (node (lf 3959873587) (lf 864790091615698996) (lf 3959873587) (lf 3959873587)) (node (lf 123709622509781) (lf 137998641659924) (lf 123709622509781) (lf 123709622509781)) (node (lf 3227927) (lf 1071961172301299744) (lf 3227927) (lf 3227927))) (node (node (lf 18143619768329) (lf 9329000538) (lf 18143619768329) (lf 18143619768329)) (node (lf 4362575901) (lf 8486457137089800208438) (lf 4362575901) (lf 4362575901)) (node (lf 129757540286628) (lf 1130525563401519142) (lf 129757540286628) (lf 129757540286628)) (lf 3342673)) (node (node (lf 53330676293661) (lf 7895981168451274506268) (lf 53330676293661) (lf 53330676293661)) (node (lf 12027736546106338197510) (lf 963875879414054976) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1957999) (lf 7453160220494521352200) (lf 1957999) (lf 1957999)) (lf 100064886702087)))) (node (node (node (node (lf 1335429) (lf 83572212580376) (lf 1335429) (lf 1335429)) (node (lf 15235113123) (lf 105563585773596) (lf 15235113123) (lf 15235113123)) (node (lf 13691871426) (lf 136353133035596) (lf 13691871426) (lf 13691871426)) (node (lf 62129856913457) (lf 7453340364479616499720) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 81000833945388945089052676) (lf 98965375500340) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 59926403964941) (lf 126455380754476) (lf 59926403964941) (lf 59926403964941)) (node (lf 1744981) (lf 137998105485324) (lf 1744981) (lf 1744981)) (node (lf 208914994790460) (lf 7969903248337021779988) (lf 208914994790460) (lf 208914994790460))) (node (node (lf 83417800140907063963435012) (lf 15033171975) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 4228309043) (lf 8855401024664405458996) (lf 4228309043) (lf 4228309043)) (node (lf 15101305045) (lf 1130522263792844822) (lf 15101305045) (lf 15101305045)) (node (lf 3326247) (lf 8191327237512327004198) (lf 3326247) (lf 3326247))) (node (node (lf 972861642219094152) (lf 9150359763266782461976) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1581121) (lf 105559156588602) (lf 1581121) (lf 1581121)) (node (lf 131407143297191) (lf 1130511271360757822) (lf 131407143297191) (lf 131407143297191)) (lf 3408231))) (node (node (node (lf 2483101701) (lf 85771235573788) (lf 2483101701) (lf 2483101701)) (node (lf 11611185285) (lf 9150539909450900865052) (lf 11611185285) (lf 11611185285)) (node (lf 114912724082829) (lf 16107044954) (lf 114912724082829) (lf 114912724082829)) (node (lf 974947) (lf 6493920523659648335884) (lf 974947) (lf 974947))) (node (node (lf 385035) (lf 1008906381418037302) (lf 385035) (lf 385035)) (node (lf 4228259887) (lf 9150666019036560490540) (lf 4228259887) (lf 4228259887)) (node (lf 52232641372183) (lf 1130494775062216712) (lf 52232641372183) (lf 52232641372183)) (node (lf 3252619) (lf 7010528442413815775254) (lf 3252619) (lf 3252619))) (node (node (lf 117110136283269) (lf 1008918476045942860) (lf 117110136283269) (lf 117110136283269)) (node (lf 9076653868811560468630) (lf 100062672142390) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1835231) (lf 1130531060154433562) (lf 1835231) (lf 1835231)) (node (lf 3211577) (lf 8781623053369664536624) (lf 3211577) (lf 3211577))) (node (node (lf 1286173) (lf 10201022488) (lf 1286173) (lf 1286173)) (node (lf 5033730115) (lf 117654858416186) (lf 5033730115) (lf 5033730115)) (node (lf 16712016103) (lf 1130525565549002822) (lf 16712016103) (lf 16712016103)) (lf 3457393))) (node (node (node (lf 73735) (lf 94567328596012) (lf 73735) (lf 73735)) (node (lf 11879637129) (lf 8486313016404165951532) (lf 11879637129) (lf 11879637129)) (node (lf 5302214727) (lf 1117004865827848268) (lf 5302214727) (lf 5302214727)) (node (lf 1126035161941164210) (lf 855760899175350284) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 5435957257) (lf 123154631229498) (lf 5435957257) (lf 5435957257)) (node (lf 16174686381) (lf 1008905279020417076) (lf 16174686381) (lf 16174686381)) (node (lf 9076798001593970114710) (lf 1130494775330652172) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3244301) (lf 999883785980084250) (lf 3244301) (lf 3244301))) (node (node (lf 118207768879251) (lf 117656804606038) (lf 118207768879251) (lf 118207768879251)) (node (lf 34638576050203) (lf 123157516910646) (lf 34638576050203) (lf 34638576050203)) (node (lf 123709823844560) (lf 1130507971080994852) (lf 123709823844560) (lf 123709823844560)) (node (lf 3162439) (lf 8781695132953935151192) (lf 3162439) (lf 3162439))) (node (node (lf 2214846491) (lf 7896125281440327368728) (lf 2214846491) (lf 2214846491)) (node (lf 117111747289283) (lf 126456722931776) (lf 117111747289283) (lf 117111747289283)) (node (lf 7584194667) (lf 5534689829625983565832) (lf 7584194667) (lf 7584194667)) (lf 3416479))) (node (node (node (lf 684626317392527492) (lf 98965106671668) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 32438747488291) (lf 1008900880973905964) (lf 32438747488291) (lf 32438747488291)) (node (lf 132506252353681) (lf 123152416637018) (lf 132506252353681) (lf 132506252353681)) (node (lf 16712130775) (lf 7969669061156398088212) (lf 16712130775) (lf 16712130775))) (node (node (lf 5570256915) (lf 105562445135936) (lf 5570256915) (lf 5570256915)) (node (lf 12148170899) (lf 116560312827956) (lf 12148170899) (lf 12148170899)) (node (lf 123709622509721) (lf 1130500273425743892) (lf 123709622509721) (lf 123709622509721)) (node (lf 3244315) (lf 7010555471708161441828) (lf 3244315) (lf 3244315))) (node (node (lf 48929945346057) (lf 123154631311456) (lf 48929945346057) (lf 48929945346057)) (node (lf 1564735) (lf 963870381855916086) (lf 1564735) (lf 1564735)) (node (lf 61029942616103) (lf 855777395541000234) (lf 61029942616103) (lf 61029942616103)) (lf 3490133)) (node (node (lf 87046201075363972919787536) (lf 98966515908636) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 127008023044291) (lf 9150548936441364922432) (lf 127008023044291) (lf 127008023044291)) (node (lf 7584211023) (lf 693629111553441800) (lf 7584211023) (lf 7584211023)) (lf 774702707851493400))))) (node (node (node (node (node (lf 548869) (lf 819738704393715736) (lf 548869) (lf 548869)) (node (lf 2886000675) (lf 100066027552796) (lf 2886000675) (lf 2886000675)) (node (lf 1663051) (lf 1116998268757950528) (lf 1663051) (lf 1663051)) (node (lf 7449927759) (lf 972852292208558088) (lf 7449927759) (lf 7449927759))) (node (node (lf 614411) (lf 12080701492) (lf 614411) (lf 614411)) (node (lf 90068884532267570048622602) (lf 105564659515436) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 1728595) (lf 1117019159478976602) (lf 1728595) (lf 1728595)) (node (lf 2039929) (lf 7453178241490100633620) (lf 2039929) (lf 2039929))) (node (node (lf 12013723795) (lf 105560230330375) (lf 12013723795) (lf 12013723795)) (node (lf 3557187621) (lf 12080463924) (lf 3557187621) (lf 3557187621)) (node (lf 136904298930329) (lf 1130534358286712852) (lf 136904298930329) (lf 136904298930329)) (node (lf 3244321) (lf 7305676356389798494246) (lf 3244321) (lf 3244321))) (node (node (lf 5972893717) (lf 1080990363735162982) (lf 5972893717) (lf 5972893717)) (node (lf 4362592311) (lf 1116992771199811638) (lf 4362592311) (lf 4362592311)) (node (lf 61029808136231) (lf 1130522265135022122) (lf 61029808136231) (lf 61029808136231)) (lf 3359067))) (node (node (node (lf 1597575) (lf 1035911486239457304) (lf 1597575) (lf 1597575)) (node (lf 1315079681447600132) (lf 116558702215196) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 1679437) (lf 131955623329876) (lf 1679437) (lf 1679437)) (node (lf 13577312605488510795824) (lf 8781541966586139164680) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 112710479093893) (lf 100064886734902) (lf 112710479093893) (lf 112710479093893)) (node (lf 97318390292645) (lf 8265060173910305767468) (lf 97318390292645) (lf 97318390292645)) (node (lf 119311307415701) (lf 138000521404464) (lf 119311307415701) (lf 119311307415701)) (node (lf 7986864223) (lf 936831191234117654) (lf 7986864223) (lf 7986864223))) (node (node (lf 99516339626131) (lf 15435874315) (lf 99516339626131) (lf 99516339626131)) (node (lf 34638307581975) (lf 8855473082258443518004) (lf 34638307581975) (lf 34638307581975)) (node (lf 14832738461) (lf 1130494776270176282) (lf 14832738461) (lf 14832738461)) (node (lf 3457325) (lf 8560081977201117233194) (lf 3457325) (lf 3457325))) (node (node (lf 50029725442067) (lf 7527082313574408159256) (lf 50029725442067) (lf 50029725442067)) (node (lf 35738356162593) (lf 14362001466) (lf 35738356162593) (lf 35738356162593)) (node (lf 9076870067985174806694) (lf 1130522266477199422) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3359083))) (node (node (node (lf 4630683653) (lf 954848891969896476) (lf 4630683653) (lf 4630683653)) (node (lf 10847144912192639614982) (lf 1035913683316555804) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 121509793800333) (lf 136354475212896) (lf 121509793800333) (lf 121509793800333)) (node (lf 13651122103079349665842) (lf 7674512144379207122956) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 81605370723245044590002182) (lf 1116992772206690358) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 4228243495) (lf 7822239241346715402292) (lf 4228243495) (lf 4228243495)) (node (lf 122610110881943) (lf 1130514566271811592) (lf 122610110881943) (lf 122610110881943)) (node (lf 3482023) (lf 8191210135125922136086) (lf 3482023) (lf 3482023))) (node (node (lf 7822230220957683957892) (lf 963886877550231636) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 8120705079) (lf 7896071254737473241142) (lf 8120705079) (lf 8120705079)) (node (lf 53332690018337) (lf 138000520839200) (lf 53332690018337) (lf 53332690018337)) (node (lf 3391803) (lf 8781650082664010203198) (lf 3391803) (lf 3391803))) (node (node (lf 33537319477261) (lf 8486367048604578218008) (lf 33537319477261) (lf 33537319477261)) (node (lf 13356277955) (lf 131948912263226) (lf 13356277955) (lf 13356277955)) (node (lf 61030211084363) (lf 1130525565817438282) (lf 61030211084363) (lf 61030211084363)) (lf 3252619))) (node (node (node (lf 1237127) (lf 954857688331354156) (lf 1237127) (lf 1237127)) (node (lf 15637717129) (lf 7084369473998944649260) (lf 15637717129) (lf 15637717129)) (node (lf 7449862223) (lf 8855446078252865290324) (lf 7449862223) (lf 7449862223)) (node (lf 991351) (lf 7010528436916257636364) (lf 991351) (lf 991351))) (node (node (lf 11879456909) (lf 7114014731) (lf 11879456909) (lf 11879456909)) (node (lf 16174817457) (lf 105565196386356) (lf 16174817457) (lf 16174817457)) (node (lf 66526963769431) (lf 1130512367516958732) (lf 66526963769431) (lf 66526963769431)) (node (lf 3293455) (lf 7305766421785276301338) (lf 3293455) (lf 3293455))) (node (node (lf 7896026202252887867526) (lf 1080981567373705302) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 11584825526706189451290) (lf 918834385582129206) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 1859747) (lf 1130496976098770982) (lf 1859747) (lf 1859747)) (lf 3195211)) (node (node (lf 4228112411) (lf 8486511163792654336024) (lf 4228112411) (lf 4228112411)) (node (lf 13758931077) (lf 8265060184905422045248) (lf 13758931077) (lf 13758931077)) (node (lf 7315497005) (lf 7453151213295266594824) (lf 7315497005) (lf 7315497005)) (lf 3359103)))) (node (node (node (node (lf 286739) (lf 10201653272) (lf 286739) (lf 286739)) (node (lf 11476967587) (lf 9150404801462079504412) (lf 11476967587) (lf 11476967587)) (node (lf 58829979623499) (lf 1080969471202246720) (lf 58829979623499) (lf 58829979623499)) (node (lf 16108085478) (lf 7453232278088559411208) (lf 16108085478) (lf 16108085478))) (node (node (lf 1663115) (lf 954862086377865268) (lf 1663115) (lf 1663115)) (node (lf 94569476931722) (lf 8855301941074556616748) (lf 94569476931722) (lf 94569476931722)) (node (lf 5839151123) (lf 9150621011627589025888) (lf 5839151123) (lf 5839151123)) (node (lf 13872496543863466164312) (lf 909808493555613716) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 7748434236364146507923) (lf 13691347020) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 93091568025196665124454420) (lf 8855355988668131672116) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 1117015867454570648) (lf 1130494776001740822) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 3178789) (lf 7969849215037097885734) (lf 3178789) (lf 3178789))) (node (node (lf 5972893705) (lf 1117024658312331376) (lf 5972893705) (lf 5972893705)) (node (lf 4228341791) (lf 9150620988537844842550) (lf 4228341791) (lf 4228341791)) (node (lf 131407277777063) (lf 1130512369932877872) (lf 131407277777063) (lf 131407277777063)) (lf 3490139))) (node (node (node (lf 1335443) (lf 1080947482781679640) (lf 1335443) (lf 1335443)) (node (lf 12148121765) (lf 126454307012636) (lf 12148121765) (lf 12148121765)) (node (lf 42336231399437) (lf 126458199326806) (lf 42336231399437) (lf 42336231399437)) (node (lf 132507191877809) (lf 8560289124092278980616) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 7526974222789667537028) (lf 12214919222) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 792728653582860428) (lf 8855392013067104190508) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 972894631594852500) (lf 138004682154094) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 210014640652382) (lf 1071939182068498454) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 99516339658901) (lf 16107233392) (lf 99516339658901) (lf 99516339658901)) (node (lf 135802505322663) (lf 864791188308705334) (lf 135802505322663) (lf 135802505322663)) (node (lf 53332690001999) (lf 1130507970409906202) (lf 53332690001999) (lf 53332690001999)) (node (lf 3309873) (lf 8781505956480817807402) (lf 3309873) (lf 3309873))) (node (node (lf 85231410240267290920763402) (lf 7084369463003828371480) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12953567408) (lf 868410) (lf 12953567408) (lf 12953567408)) (node (lf 1621361844068098150) (lf 1130534361105285182) (lf 1621361844068098150) (lf 1621361844068098150)) (lf 3244399))) (node (node (node (lf 13221568645) (lf 1008892087766876188) (lf 13221568645) (lf 13221568645)) (node (lf 15503515811) (lf 810742494819418156) (lf 15503515811) (lf 15503515811)) (node (lf 8707854109071898132620) (lf 16107044970) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 2023603) (lf 8781316788803793485836) (lf 2023603) (lf 2023603))) (node (node (lf 1187857) (lf 1105978) (lf 1187857) (lf 1187857)) (node (lf 35737416622125) (lf 8486322028001467220020) (lf 35737416622125) (lf 35737416622125)) (node (lf 135804653068487) (lf 1130534357481406472) (lf 135804653068487) (lf 135804653068487)) (node (lf 3211529) (lf 8191327228716233981974) (lf 3211529) (lf 3211529))) (node (node (lf 47832447000599) (lf 1008922874092453972) (lf 47832447000599) (lf 47832447000599)) (node (lf 8120606745) (lf 864791191127326774) (lf 8120606745) (lf 8120606745)) (node (lf 1585320401457315872) (lf 138002668584992) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3277119) (lf 8191327255104513048646) (lf 3277119) (lf 3277119))) (node (node (lf 86322065875085) (lf 117657945423896) (lf 86322065875085) (lf 86322065875085)) (node (lf 13624729795) (lf 136347495776314) (lf 13624729795) (lf 13624729795)) (node (lf 61030076604459) (lf 1130534362313244752) (lf 61030076604459) (lf 61030076604459)) (lf 3449251))) (node (node (node (lf 9739988966106397196292) (lf 1008900883859898412) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 127554490237064) (lf 819749697295401004) (lf 127554490237064) (lf 127554490237064)) (node (lf 12396644407632502292496) (lf 8855446079352376918102) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 974951) (lf 8560081960708442816524) (lf 974951) (lf 974951))) (node (node (lf 14027202705) (lf 12885426183) (lf 14027202705) (lf 14027202705)) (node (lf 1466419) (lf 864790090541957172) (lf 1466419) (lf 1466419)) (node (lf 53332287332377) (lf 1130534357749841932) (lf 53332287332377) (lf 53332287332377)) (node (lf 3227925) (lf 909820588183601184) (lf 3227925) (lf 3227925))) (node (node (lf 18143619768341) (lf 126452897726554) (lf 18143619768341) (lf 18143619768341)) (node (lf 4094124061) (lf 9150503894947532996662) (lf 4094124061) (lf 4094124061)) (node (lf 129757943185604) (lf 1130514568285077542) (lf 129757943185604) (lf 129757943185604)) (lf 3490125)) (node (node (lf 6375858207) (lf 6715389547731715719196) (lf 6375858207) (lf 6375858207)) (node (lf 56630687883331) (lf 8486457142587358347328) (lf 56630687883331) (lf 56630687883331)) (node (lf 1941709) (lf 5682272789415183171592) (lf 1941709) (lf 1941709)) (lf 3473791)))) (node (node (node (node (lf 1106053) (lf 954846693215076376) (lf 1106053) (lf 1106053)) (node (lf 12013854883) (lf 954848888547131420) (lf 12013854883) (lf 12013854883)) (node (lf 99740291179273090748661770) (lf 126457528238156) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1958118) (lf 7305676339897124077576) (lf 1958118) (lf 1958118))) (node (node (lf 42333143932933) (lf 98965375369268) (lf 42333143932933) (lf 42333143932933)) (node (lf 26941055131661) (lf 117659287601196) (lf 26941055131661) (lf 26941055131661)) (node (lf 14430134467) (lf 1117019159479009382) (lf 14430134467) (lf 14430134467)) (node (lf 16712007896) (lf 7969885233938512265236) (lf 16712007896) (lf 16712007896))) (node (node (lf 46732801155093) (lf 14362402902) (lf 46732801155093) (lf 46732801155093)) (node (lf 99517749035156) (lf 9150539922645040398388) (lf 99517749035156) (lf 99517749035156)) (node (lf 1558297154224275530) (lf 1130512368188047382) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3227943) (lf 8191246172719034187814) (lf 3227943) (lf 3227943))) (node (node (lf 84122707067016) (lf 6641602569237720039448) (lf 84122707067016) (lf 84122707067016)) (node (lf 1573055) (lf 12885426234) (lf 1573055) (lf 1573055)) (node (lf 127008828350631) (lf 1130525564072607792) (lf 127008828350631) (lf 127008828350631)) (lf 3440993))) (node (node (node (lf 1089541) (lf 810733703893778460) (lf 1089541) (lf 1089541)) (node (lf 1351813) (lf 8486421093999130017820) (lf 1351813) (lf 1351813)) (node (lf 12249124496039062568972) (lf 15033172058) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 1085498367919587504) (lf 6051198665889813790732) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 253969) (lf 954863185889493046) (lf 253969) (lf 253969)) (node (lf 1062946280693858444) (lf 8855473077860397006892) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 52232775721031) (lf 1130488177992351752) (lf 52232775721031) (lf 52232775721031)) (node (lf 3187075) (lf 8191102048734865047574) (lf 3187075) (lf 3187075))) (node (node (lf 117110136316053) (lf 16644137080) (lf 117110136316053) (lf 117110136316053)) (node (lf 1107989974220161174) (lf 100061598400566) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 6376087639) (lf 1130517866014703642) (lf 6376087639) (lf 6376087639)) (node (lf 3424565) (lf 7969849220534656024624) (lf 3424565) (lf 3424565))) (node (node (lf 10470252682) (lf 819738702179123224) (lf 10470252682) (lf 10470252682)) (node (lf 1581232) (lf 1008918473160097850) (lf 1581232) (lf 1581232)) (node (lf 1908967) (lf 1130514570432561222) (lf 1908967) (lf 1908967)) (lf 3375473))) (node (node (node (lf 11074183301) (lf 1116978478823964700) (lf 11074183301) (lf 11074183301)) (node (lf 11879637157) (lf 7896017206044386557996) (lf 11879637157) (lf 11879637157)) (node (lf 5436465223) (lf 8855401037858544992332) (lf 5436465223) (lf 5436465223)) (node (lf 1859795) (lf 7453178237092054122508) (lf 1859795) (lf 1859795))) (node (node (lf 5435957261) (lf 116557561364538) (lf 5435957261) (lf 5435957261)) (node (lf 11216124835161333678096) (lf 12080070708) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 9076798002144061571222) (lf 1130488178260787212) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3326217) (lf 855768595756744730) (lf 3326217) (lf 3326217))) (node (node (lf 84023517546408279848181766) (lf 1080980468130512980) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 34638710399003) (lf 116560447045686) (lf 34638710399003) (lf 34638710399003)) (node (lf 123709958095064) (lf 1130494776941264932) (lf 123709958095064) (lf 123709958095064)) (node (lf 3547567) (lf 8560262142076933308496) (lf 3547567) (lf 3547567))) (node (node (lf 120956816408716) (lf 131951596797976) (lf 120956816408716) (lf 120956816408716)) (node (lf 15235375299) (lf 117660629778496) (lf 15235375299) (lf 15235375299)) (node (lf 13355938164705535279146) (lf 1130534363923857512) (lf 13355938164705535279146) (lf 13355938164705535279146)) (lf 3219847))) (node (node (node (lf 9731907717) (lf 1116987274916986924) (lf 9731907717) (lf 9731907717)) (node (lf 32438747504683) (lf 11543199788) (lf 32438747504683) (lf 32438747504683)) (node (lf 132506252353741) (lf 1117010363385987158) (lf 132506252353741) (lf 132506252353741)) (node (lf 7986798647) (lf 8191327223218675843084) (lf 7986798647) (lf 7986798647))) (node (node (lf 1812111379) (lf 918839886428602432) (lf 1812111379) (lf 1812111379)) (node (lf 3959840787) (lf 8855301945472603127860) (lf 3959840787) (lf 3959840787)) (node (lf 136903762043093) (lf 1130493676355878932) (lf 136903762043093) (lf 136903762043093)) (node (lf 3277079) (lf 999917870841004064) (lf 3277079) (lf 3277079))) (node (node (lf 2214797335) (lf 131950724382810) (lf 2214797335) (lf 2214797335)) (node (lf 4094074925) (lf 954863183674900534) (lf 4094074925) (lf 4094074925)) (node (lf 129757942939812) (lf 1130531060959739942) (lf 129757942939812) (lf 129757942939812)) (lf 3375445)) (node (node (lf 87045020344130017658339344) (lf 6715425576528734748700) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 12027736550504384708614) (lf 8486466149786613104704) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 62129856929895) (lf 7674521149379438624776) (lf 62129856929895) (lf 62129856929895)) (lf 136348770959367)))) (node (node (node (node (lf 1597573) (lf 1008889885857349639) (lf 1597573) (lf 1597573)) (node (lf 8338730055520019054755) (lf 7822284264148849655836) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 112163810721930) (lf 117661971955796) (lf 112163810721930) (lf 112163810721930)) (node (lf 62129856716849) (lf 8191210127429340741640) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 81000834017446539126980612) (lf 1080962875944468532) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 26941055082509) (lf 11543593004) (lf 26941055082509) (lf 26941055082509)) (node (lf 12544308436063486623812) (lf 137999045009434) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 2056429) (lf 8191327227616722354196) (lf 2056429) (lf 2056429))) (node (node (lf 83418980732527781374738436) (lf 15033491552) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 4228309031) (lf 9150548929844295155764) (lf 4228309031) (lf 4228309031)) (node (lf 15101305037) (lf 1130525562327777302) (lf 15101305037) (lf 15101305037)) (node (lf 3162411) (lf 8560289140584953397286) (lf 3162411) (lf 3162411))) (node (node (lf 118757524684936) (lf 6715425574329711493144) (lf 118757524684936) (lf 118757524684936)) (node (lf 4362592317) (lf 1035933474257109050) (lf 4362592317) (lf 4362592317)) (node (lf 135805189808295) (lf 1130512370872401982) (lf 135805189808295) (lf 135805189808295)) (lf 3457383))) (node (node (node (lf 4630585349) (lf 864776899690758172) (lf 4630585349) (lf 4630585349)) (node (lf 12148056197) (lf 8855401011470265925660) (lf 12148056197) (lf 12148056197)) (node (lf 112713566560397) (lf 16643981402) (lf 112713566560397) (lf 112713566560397)) (node (lf 974931) (lf 7010429357724455305228) (lf 974931) (lf 974931))) (node (node (lf 647179) (lf 1035927978913873974) (lf 647179) (lf 647179)) (node (lf 7449485359) (lf 819754092120686644) (lf 7449485359) (lf 7449485359)) (node (lf 103367511432038939215151174) (lf 1130496974085505032) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3260675) (lf 7453250300183650320406) (lf 3260675) (lf 3260675))) (node (node (lf 6641530511650192507012) (lf 1035940073810214988) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 4362526773) (lf 1116992771199549494) (lf 4362526773) (lf 4362526773)) (node (lf 15034212566) (lf 1130534358689366042) (lf 15034212566) (lf 15034212566)) (node (lf 3227961) (lf 8191246185913173721150) (lf 3227961) (lf 3227961))) (node (node (lf 18143888236565) (lf 1116976278525132824) (lf 18143888236565) (lf 18143888236565)) (node (lf 5033746499) (lf 1117010363385823290) (lf 5033746499) (lf 5033746499)) (node (lf 16712081641) (lf 1130531063107223622) (lf 16712081641) (lf 16712081641)) (lf 3482023))) (node (node (node (lf 188423) (lf 864785695783780396) (lf 188423) (lf 188423)) (node (lf 15637815463) (lf 810742498040643628) (lf 15637815463) (lf 15637815463)) (node (lf 6375989323) (lf 9150666036628746534988) (lf 6375989323) (lf 6375989323)) (node (lf 991349) (lf 909804095509102604) (lf 991349) (lf 991349))) (node (node (lf 3288604689) (lf 126452897726522) (lf 3288604689) (lf 3288604689)) (node (lf 106114751766673) (lf 1035926877187293236) (lf 106114751766673) (lf 106114751766673)) (node (lf 1777753) (lf 1130496974353940492) (lf 1777753) (lf 1777753)) (node (lf 3162383) (lf 1071941381091754010) (lf 3162383) (lf 3162383))) (node (node (lf 118209782161559) (lf 1008923973335646294) (lf 118209782161559) (lf 118209782161559)) (node (lf 32439015923739) (lf 126456051843126) (lf 32439015923739) (lf 32439015923739)) (node (lf 1859683) (lf 1130512369127571492) (lf 1859683) (lf 1859683)) (node (lf 3227975) (lf 8781695136252470034526) (lf 3227975) (lf 3227975))) (node (node (lf 2214846487) (lf 8486421091800106762264) (lf 2214846487) (lf 2214846487)) (node (lf 13758931139) (lf 12885770304) (lf 13758931139) (lf 13758931139)) (node (lf 7315742797) (lf 5682263782215928414216) (lf 7315742797) (lf 7315742797)) (lf 3441021))) (node (node (node (lf 1138699) (lf 98965375107124) (lf 1138699) (lf 1138699)) (node (lf 58827831894059) (lf 1035922479140782124) (lf 58827831894059) (lf 58827831894059)) (node (lf 131956429430988) (lf 1080987063388209242) (lf 131956429430988) (lf 131956429430988)) (node (lf 16712130743) (lf 8191029990041315360788) (lf 16712130743) (lf 16712130743))) (node (node (lf 10134659219) (lf 1008911876090232839) (lf 10134659219) (lf 10134659219)) (node (lf 12282388643) (lf 117659824472116) (lf 12282388643) (lf 12282388643)) (node (lf 136903762043033) (lf 855765300913094676) (lf 136903762043033) (lf 136903762043033)) (node (lf 3277083) (lf 8560081973902582349860) (lf 3277083) (lf 3277083))) (node (node (lf 5972893719) (lf 1080987065200279648) (lf 5972893719) (lf 5972893719)) (node (lf 35738356244535) (lf 8486466144289054965814) (lf 35738356244535) (lf 35738356244535)) (node (lf 57731273252903) (lf 1130507971483648042) (lf 57731273252903) (lf 57731273252903)) (lf 3539285)) (node (node (lf 87046201075363972785569808) (lf 810733701947621404) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 117661100425350) (lf 1008911876090445888) (lf 117661100425350) (lf 117661100425350)) (node (lf 7584210991) (lf 7010456377123196321800) (lf 7584210991) (lf 7584210991)) (lf 774702708119928856))))))
set_option maxRecDepth 524288 in
private def p34142 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x11946db46c58eca031c36286e88d871c4c38d86b70d861b343b19044a127019c06646bd8d7a424637180c6a11f031c36f86e30d6e1af4366875f208b4114039508d818e0fd4371908b8f8e1d7a844c2ab0519421e38d87910ec5421603080631ad9420e25a8540a1030804148507f840e091283ec3bf07e941ee8378061200a36442a09071096a363c2c39079877e0fea802c089200941de0b6807ca0eb19543248339076e0e52839cfdf005e0a42838c4d10a8141be230846520db36447ce8d8ea0d72adc3008ab8a0d33e746de50678dea0542832cd331f3a34d2831c0f9209d418602f80db02f6031c82fc6df0dc61adc35e86cd0dea4176037800302a1416e04780cca0b3414c063504fa09e031a82bc7c70de9415606f83ab1fe1414e37a90518f8e1b8a827c6e504260542826c0690199412e361872ea093411c69d81ed1a11411e0f281e91a3d411600383f4a087020c0428d28a083017c186817306a6054439d903f8faa1bc281ec05f007a03640ba903b80de40e60638feb9fd61b3281bc603018d1bfe3d886fe842b085414850359f360b4a819c2d9072d40c61488025019940be15d8061018e3fc4371839d0d7a0e5438b831b048540b618d8394a013402438946cb83ca054216fc6cb01120b7c811502b80ca01f2814c3ab05a540963ea87128d970e5c36582d90d3e0acc15b808d2049409e15b9025841e0a4216fc6cb072e0b7c1db4f93884e3e7421f843d1b8236d46e7806308ae0eec7ff8dd50a7a15042a184b51f25407e3ea875c9fff115c03181e9018e1b7c37186b70d7a1dc43af846f0a560fca7fcc7d70dc13fce18d839a9fd31adc38181f89f73037c80e46cb9aaa3ee43658fe91f553ee68038d8b07363ee41968d790582081c030831b1aaa3fe480a808502da060c0c681891a0e374466780ff02ca131c6ea8fe51fba3fcc0638fff0dcd1b2e8038d8b07363ee41968d790582081c030831b1aaa3fe436580cf072e0e7480f46cba00e362c36590212047405406650218d42022404581d710a609ec41e501f848607dc38987d50e0540760fb80c720373fac3814ff39f72355480a86a101a603646778ccf011201247f980ad203307540c8807c9f730e6c18d8d551ff219543248d2100be05dc19c8397073a0edc7dc81510de21adc3818fe903ee036412e8cce9fd306f480b8d3f1fd207040738ceea02f022c0db4fe99fd207040448ceea02b1954324806700d2404e19c839aa023090c807c6f70f621c62806c15100de402e37890098faa1b32382c7050fae1bb2803c08d0519401621e84209f7303cc07c8fb8a007023c21250018df2081c7ffc2431ffb1b0c38d47a98fd61f743d44ffb8e36031c36186e69ff307740ef8d3f1a423fde0458ff29feb081c1214ff3820a06ea7f8c2d31fdf031c7f6c7291fd71f5436f46cb8d960e6a7f4c1bd037e07046838cef00a202b27f2c46308be3f8e6e08f9d1b911b2e36586491f13170c34847bd8c4a1b1e36387bc8d971b2c55185a91f12137c1be8f6c9fbb03ac7d5c3b7072d3db633386b115333db434746cb9f12137c34f865106fa15bc5518fab154218d42348f8515322a7c6e48667081e1ac454987e708ee1b2c54d87930a5a15327d5cdd70ca219242d58a9d1f56168a7c4cfdd1f122a8a7dccfdf1a7d3e267c48fe51ba21a8432a86531fc626640ad8fdf1a7e2a5c54c8a7709c606a454a8fb913e53f9632a815f1fc93f9e23484489fcb26647f1c34f14a63f8611a83129fbf022c0dd4f899fbe0cb46e8868d1bae01a434f865104a2096c2ba8f891a423744329864909b2370425c8a969fbf195432483389fbb19243494fdb85ce3f6630b86368433148c2554217842e086432e4fb18a4e3ec2364c6c90fa53f5e03d819e9fab07cc2a74fd382be0ce27e8c1a903913f3e33386b29f9b176c35247358fba1cd27e5c12f1f930be418a4fc78cfe1a4a7dfcfbf0a9d084610880349f8b19f427f86929f8719cc3594fc1827612b27dfc7790fba1e527dec49109f23eee2928fb9826212b27dbc48b09411f163e286468ef71f3c3bd45b98b723ed633d86908f0f1fa43c347818fd21e0239bc7cf0e6d3ece17580cc9f63028c0eb4faf829e13027d6c6511efd3eae2d5825115393ea635786230fce1fa43db4fa78a9a1e5e3e687cf0f2d3e962b786a309553e8e00d803107d53e8626884cb021d3e7e1e7841e9f3b023c1e784249f371c4c3ea872887ff01ac200868107fd3e663b082138f621bda108c2110426197274fc06b07fd3a6628f844e9cff3a7c73f84b91d313e5e33d869488e71154239431180620f2c1e68147062219727cac51f08a53e4e1f9846f1f231d7426dc7d50ee1107e047841e89ab136c32684d49f1f331c2898ccc9f1b08d42bb4f85811e0f247c24f8b80d63e261e384009f0f0194076807c9f0b10ec20f4f83892e126432d8f81862608fe11f822d00693dfe29386a49efb103c2ef8f7b8a2e1a743c38f798fd21f62145c2150515175e2ef840f0bad3dde34e87270f7e1f827bac51f0d493dce32d864d04a20ce27b8c40f0a353dbe2ce8f669edb1f247b5c7e90fcd31be7b58c6709c631ba7b5c4e709da31827b4c493092a00d27a3c2f506fe0da41b04f3f9e8e3cfc2c38f109ecf085412a4f658bc610ca7b1cbd709ce2f6a7b0cb5909ce2d72347c65f0d1d) (ReplayFast.packedGroup 6 0x29bc3ecc9a906691d161c58385169d1cce7fb83b30caa192419b82770ca21a7c3998b4f0716345419189a91ad51cce13b83850caa192419b82771a2a1ccc5378231170a32a41b486550c920c4c6ae8ad1061a0c1c1a6834b06c62e4c4db87450d2614143f484df16ee1ddc7db47338caa1924191833f068e35ac12b825f06262caa13bc6550c922a0416c8ba1072e09dc7fb8337167a0e1c68a8323067e35ac570825706250d9630985a284ef1f64697411d8caa192408e836504ee1ccc7fb839b072e0ce41738251179a2f24473c60f220d1cce13b8293200e0d9408e88e711c634a457a8d270582081c144839b0e460c6c3e387171fe909de1b2811d0e6609da4ffc387167909de69788e905261f645d0828d1a522ca44ff831f1a4a09dc6934b29852623a469787d9051a34a432a8649167a2ca412b83348fb319543248387167a0cd412b825f06261a44570834d179d1cce32a86491fee0cdc59e83b317420e1c68a833f068e0c8c5708bcf1ad60c4c12d869086cb04747d583651fee195432483b1066e2e8459e8387222236321b2c11d1f5634bc69583b105ef0e8c5d0429b85ae1864306411d8caa19241b2811d1fee0e6c19c8af51f5509de328869f04420a542b8825f1a55047614990071a520bdc3a287e90fb20db408e829b04ed0d4e33885310d6509de64f869c823b0a4c1b290071a5209dc64f811d05ee1d143f4873306da3494889839b072e0cb469380611fea1c6c3c886d51f56098c6918cb7031203641a9806f05e600ec18751138caa19241cd833904ae3eaa1b2c3651a5e3f7c1b2811d1a5e3fdc68a805f05261bac6bf8277222635ac7fa871b0f221be417b874d0eae1fcc07981011a0205cc0a8815503da19c435951139fee1954324833715ea36341d88b4f22230eac6a44af58ca21a7c4d4c257164904761b289a915ea444408e4af586360e6c7fb83231a291bb66d084611b5d1bae04586ea823b3fdc18d839b1a2a017c04582930c9235ac57a8d5d04b2083412d825719860a3c3488d8d221205ec6bf80db052e01bc67286cf039e1f5c68086ed01ea047419f834318212bd67ef865504420c4c18d839b01160a4c324802f02020a3c6808d7f061a0a5457a8d8d068e097c595c6911655444618d910f87360eca4d4c31b06ca0e6c697436587160d92375c28f005e3f7a1b2c36506fa1954324838513523fdc375510b84020a3a17bc36d05ee0df41b2836705ea0bcc4d48ff701161954324833715a20c5408081ba93530a4c8038d2886cb0df44d4838b070a0d927eec03f00e50d9659486550c923f7412b833506c93f761d88bde9653195432886490d3e349414a8d2b06ca0cd4592c25f0ae127fe1be83b104ae0c7c69349a987160df41c28ff70caa1924375c33706cb0ecc5a742f786da0d8c1b282f705ea0bcc13b8b290dd62c9465b89a92216335c14c82971a4a098c69549a985263f7435086551352075418a909719e627fa886c2951a4926a632a864907360e5c1db825d04c60ce418981911351442e02480e500ca41da375cd2f19863fdc68a910b19ca073c6808d4902de3fdc68a8d4903be073c680805f02a21bc437b87d50f621bac38c811d1fea01146b582591ab9442e14c82971aba098c6c64b29965234bc6a48ff71a2a03640ba910900ba01bc36686cf0faa1f5c38986ed1fea35ac08e8ce505320a5c6ae82571b19047604581cf1a0204740de81b6839f022c0e75109811600e401d8ce51a02073e08081cf03712ca6592839706a701741ce83b71a4603640c483530e861d043c887b10daa1c640378ff5007a349c12b8d24964b0e5c7fb90ef0caa19241db82e707360c5419c82511652183c59291078bf60b7a882c2f507160d8a881c17502e233d2880c7d90d3943fe31586128fcf1fa43f38fcea1fb34a42e78d349f1f3e3c65b50fb81f2435287cc6510c92185c30985bb0b4943de15c82bb1acd43d630c8612a1e70b347d550f181ca425a877c1011fbd33ce8778cf319a606fc66b4cf3838a070467950ef99ea348c0e18cd899ef33dc0b78d0ca18b431468481dd1a15437e0638ff90e411c7e3ea871ea187437c8618cdea1db360c7ce8d80a1d7023414682910526080481750e9840e161c12550e780c23fd412485871b01439606390511fe9438e3e38716a1c305c40a850df853e0a5c6ac50dd8e0e1b463e386d0a183018486050db8b9e35ba86cc17503ed435e23084651ade3e746b650d580be031c8298158a1a712d425e85411ae9434607180c6a19f17e416b50cd8fd21d126dfc57d0b0e36fa865c323171910f60478f9d0842339c21e8db8a193037c06d8cb8a18f080c12250c583be079469150c3852a336a5c8cb910bf62e32860c03b00dd42fe32a8649202542f66b785871b6d42ee3eb86daa1733fbc16a4f799a4e34d42c38f9d1a651f06323869d1ef21f0285bd0b30d6542d632f8fcf21671a747bc87e6a16336e48388dca8fbf1f7c34e50af81d242b602980aca157406484b50a9810a0184103907f050a1c54853c7d70e41429606780cca0a3414438b50a380c241fa850c5c10c6d41ae2fc906aa13f07740e080c7013a427636f87d50db1426e34f909984620ac284bc089009202b284ac5f91791406603386a120321a84024804b03b11ade01c86c300e6091436680130d6e1d741fa504588c2)) (q (ReplayFast.packedGroup 6 0xcb46b791d9858243928ebc067205e471c6c191d5811e108430991cd88f60332817c0670d421a7c817808f0842473c2128d7f0792114c06680e71f5540be0418d831b42370c0468215051a0e5c06e82911ade0a4c100902f05b236428e2c5130356020c34f835d238a46640468215051a0a44100820f239e47348e9c613019a18bc8e8c0e9056d473e0468291006610928e6c05d1b8635bc06e8459058e472e30b91c98af23fea8e2c35d0356427a8c8c05d1b06370c046821501ba464284fc46307da144c041805d238a11a48e38d831a8a46dc047842101b200e4213909f057a46d430951c78ca2192404682150c26185c31585a4a38b118c28980830d421a7c8e2808f08421094213803307720f242298091238e3ffc14891b69fff020c06e8ffea38f0af4066829101ce35ea8e2c05d1a9a360c06c808d042a46461488d6f041e0b1c6b080c7007a46428e1c613225e363c3178db8a383375425e8d20a37f35fc8ded14d1b1146ee67690051b9546e667790051b9d45ae6d48da319ca144c8b551b79b12337c6c28513200a360a8dacd7b0c5e36128d9cd211b5e03e48d8c35d036946be6e08d4b208a116c0e0843ca35b345468c91aba2ee460a896c6ad225946a637480c6a30f0d742e785130a2a45dc1438289082e32b4354837b230d469e68f85131a3146966ea85131fc5468e69084611a3146868568d81225e46728cfd19f05860b146cf912f1b5d467e8568d7f1b0244bc895519da1da11846c55197a256465a8cdcd9f1b523e742898da0a33343b42898d88a32f35fc1628daea30310948c083c91b3946563568d88a327031c8c8c6df0faa1b34039518f884e10828c6c17100e1462e0b88152a31301740ba8152a30f082c10485e70f81461608e90fd1a7d460e2e7841aa2570b0c89551818dbe1f54366805d1fb945fe3b987750f8e1d4c3af86e907ea031c1dc83bf058645f62128d8289b7152426d517b8382284a8bcc37b0f8145de161835d0022004c0da8413051145d63568d96a11f017484751739f3a371a833c17501f21f1c833517182ea327a8b7c1751fd541168228dc108ba37228b6c6df018d45ae8028da094eb0e9c1ae8a74a2d344c415e8d7ea2cf031c85c86df0faa1ca48938d7f052a35728b2c0c70dbe1f5439483ab05ad458e8218d2922c3081c7fd506588be118c8324fed818e0e9c7f682d69b3336642c68d8ea2bf0d745e0515d88be118c6d08f9d1b3d456e8ad82c9059635aa8adcd79058e36ba834d0691b8d456614882010489455e3568d7ea2ab161c83f51538b9e2f127fdcffb048945463c8871b0489453e22a80c6a29b1ab46c5514b82f6403288fc46108ca447a7cdcf9b049145262e78d7e9f373e6c16b47c38fba191e3e18646a28f05ec7f55121870e44828a2cb4907162e728a1c2e70c2544e602e9138a2830d741c8513f8da21caa81cd03900e944f602e8074a27712d42a1853aa27300f4037513782ea036415d900ca26b15e430b51339b160a9c6b24af580ba2bd2898c2c305723632897c59d0c2d44b62e78dc6839f00e401d8cdd039e33e2895c2cb1b1544a6856869f0c3218dc2ce8d811b1e352c6cf82c301b6449e1d382d6a24b0c846d051238a9211d2806c05d20ba1e4438d8243001e0014806505d80ba1b5437c905c9fcb119c7f25051a0a20922890c385166d447e6a68f9d1a9544763d8874ea23735141538d40a037031c80d81fca233117c06351179b1a0c9c6894ff9802a031c7fc86b8a223444469f42a7841e0a9a88ac75f07e5444e03384c702c944461ae8d8a8ecb1d4c3b242a981120aa4146509da13a031a883c6e1018d136e063847509b61b7a881cd7b06ba3632856c08d04290a9e04682a7051d426e86e81f693ff29bc4ff43658ca219241b250818da21b727f5c0f902a13ede042828295a32b440634d519fbe04040ed4d1d8fd61d1e3ee8746993f017406c81df03ee054482b8706979f3f7c0808ff7220633c40c08d0a972712d429d8d3a96ef19543248334969f16442014b2b8112039c15690ac8d831e443604b298d3a1f2c3ee87da95eb3fac0384ae1803601240ed81b895a31ec43724a6f94de342c0c58cb494df05f40bc8cb893ff34746a88175199526a61be83b291cf18bc30946c98d921df23c4c7dd0f111f363e787cc8f0b1b9c06347799a5e3fdc68a47338f0a1e6c3f842418fba1de20dbc12f0629047608e82770e6609047fb89a91a2a35240ef805f1b1a239c35081bb036e00bc01180310202076c1488d7f13fe36bc5378461156b10946d04a6f8572021482a49ff8d3e0334309861701d216ee2dd863a93533fdc4ff89a90caa192419b49ff8caa192419b89b7873a1d144ff49a987620bda120c73304ee04744d482411a4d26a669788e7042a426c540838507622a3217bc7451741090613b873304820ec417b48e78d3e023404482b310e50bde13b8d2b0e6634bc17b87331a5e195432483350e891f660308ff50486420469447339f5609de08e86550c9209dc3998ff707360e5c19c82d905ce094455c860f220e2ad2399c11d04ee0e6c08e82770c921ccc16c82e7200e2ae469487d904be09443488d3d156a16ac55d47d99a4e0b04854857911cd1cce08e839704ef09dc32a86510c921a7c3998d2f13520b643ec874493531ccc69782770caa1944324869f0716) (ReplayFast.packedGroup 6 0x1b7c37086e30faa1f5c3e386cd0ee21c843af82832332366c6da8297079233bc21f8422a3333e746e0808f1fca2ef46e7917d81de45f42124bbd80ba023c29b852d07e611bc1dc842708451af68238f9d01463f940f480830c92194c8f08daf0d7a42b48cc8d7f07360e5c818831b065a0e7468884dd1a8a03e425e917121aa06a43028bbc8d7b1af48e79046a3d317e42fd90950352291a6d7c2df1b5d1af68f090471f3a028c7f281e9010601746c58d671afe0b2481886bd0e2e0b241cd831b21cd1d663ea875907b5479e39790051b2536d602e8fdd1b69478682380a320624784856914ca063023c06780d101ba40c48db51e181460df48ad90471fca07a4041805d018e1b7c3ea86d90d5a47828f2c039013d478604780831b160a3414882930066083c2118d65084e3e4c01e809f19dd411e05185131b9247846c182c51fca07a4041805d208e031c8f1c0d91a99411e05185131b9247846c182c503d2017437187c70dea1c5c2dd8da107360c6c82391e31add478605185131b923f940f4808323c2036c0688d91055233a28f1c32d234e45bc6a651e180ba023410a82911ade0094019820105923fec2bc84012179411e02e8ff48b771ab46e441ad863e35ba051c1ad0146023c7ce8421084a36f421383b90b76372c391c08f084a009c8ea45bb88ae037430986170c3215e42388f9123b1028e2dd81ad1b8e028c041806d0c2618bc3158d970db6362439181e7208e36a41cd832d04e11c8e15c80db0c2e15e402e90eb1b7a44bc6ba820720fe3fec38b84110f8e1c8c14450eb81b6117484745bb835a372c2dd8d8921d6477e0ee8d52a1d7185c2bc81ad1b8e115406e808300ba477c6d4839b21d641f46de912f1aea0b048b0507d88aa017483e51df8c2e15e422a80dd0106017416180c70dc21b8c3eb87c70df61c843af871722ee47646de912f20fe35d28ecc05d07e916ee30986170d3e02341468291004a033417185baa1d70c6c6e3845501ba020c02e875f0ec21f1c3d886e30dee031c1608d75065a354c8b791a68e5f036c0688ce08dbb01743af83f48d77031c36f87d504fb1dc423841ad8a2607a4041805d035a09f430986170c3218bc2bc86db238a36846c18d91072e036c15c839d05ae1cac39787c70f221c5c373907f018e35bc231912f1b6d09f6350869f0c26185c35d808f084209f421246bb8c2e184c05181ad0dba144c0f480830d42368435d8dc3072e43ac7ff85591a9a47462a488dca1d71a7c31d858f217d3ffe80a8fb28dbb144c0f480830d3e184c30b86dd011e10848e78425084e36146bf90ed004e0ee41cb8fb31ffe18ec6bd858f21ed1b766d08dc31b060e5c06e8459011a08541468d6f05c243ac6c841ad8a26028c0d684690c26185c31785790db61b748e291cd8c2618bc36d91df239a0334034806b21f147366c8869f23c11b7628981e9010643b48db91b508c6034415e908e8db70234148802523a106b6350869f035a023c36e842084fb009c1e486db019906b60d682c3239a144c0f4808300ba469c6e180dd08b2031c36f86e30faa1f1c3b8875f0e2e184c30b86190af2475c6db912f1ade0c9c103824a835b144c0f48083035a09f404780270849473628980a30d3e019c8ec86130c5e47448e68d831b22477c06691e1811233a4159829710b9477e6c88d8306fa1a7c0748d4d076a477667482b323b70a5c53a51cd811e473421051d18d3e02341468291019a083c8e851d980ce1a8434f827d058647640478421084a0334309861707921b6e36d8452a3b3144c0f4808300ba370c06e8459018e1b7c37187d50f8e1dc43af87170c26185c30c857923ae36dc897907f1add475e22c80dd00ba11d429583f8a13f0fcc03882eb896a05b40b2427d8a2607a404181ad239e427c87641ad9b8611648c840a3835606a40d680a305d6347c13e8da907360e5c18d839d22e2354a8e9c613205f186416b427d86ba09f46c4802500420a42175d02f0c260bac8e2c08f0842109423d917d804e0332817c69f05d6023c21086a10dbb10941e48453004e184c30b80cd0db7039c2dd42eb85d6144c05181ad0352469c6d0839b072e0c6c1ce91711a990bae289835d238a00940108027052245f2051c1ab00ba019c051827d1b520e6c1cb831b065a0e746ba82eb0c26185c30c862f0af21b6c6cb42eb87360c6c1cb805d1b96037436e82eb1b8d1b766e5808308aa1b748ec8d888dbb372c22a8083011a0a3487582d91b2d09f6041869f06ba36240468215051a473c1488d751b8e080410782c704fa474c6e5427d80ba037422a91ca8147019c02e8513238a028c8cd839b072e0c6c196839d04fa28c430986171f3a186431785791ade364436dc0db05763e6a13ec067238a028c8cd83970a2606ac041827d0d760bae04780cd0c260bac7d546bb9b8611648ed427d8146019c8e28513035640bc8cc8459239e370a051c067238a144c0d681a90356020c02e83ed08c6475c0518469146245ac6d080d10072023c2108425084e0ee404e86dd0db61f1c3eb86bb0dc2005413e80c69463194432490ff0736185c19685a4814706ac2898067238a0fb423191d70d3e020c0d5851308c6476c04784210d4210941e484530772109c03380cd01ce028c5188fab1b4528c60d48fff04fe28c28edc05d1b42370c06e839b0636))) (q (q (ReplayFast.packedGroup 6 0x353489b840d1b21026e84482cb03ce028c041805d018e1b8c3e3875f0dea026c8568d8319b636048388d110a8203e425a84c302a605f46c34cdb877e1c3e02e90468137422416581e7014645bc04d8cdb0146079c041870e9ae701746b690711a1e150407c84b50986054c0be8d728e1f0b2c02e870f018d365602e91171b2a344c0be81568e1f0234350828d05220a4c100820f0e1e150429e86db087d1c3e36f87d50e1e357c01e822499b70b2c0f3808300ba031c66d8d60a08f150425a83f29ac3023436f87d50d9a0174148820f1aae00f40394cdb811a01742c38291034f08047fd409b811a020c02e80c701460a9c154828d05220a4c0128201013610340d38db6881b1a842a0853d019a130c077855c834f1b843eb86b90dbe1f5436c808300ba357c673803d0819026e041805d018e1b843eb86b90dbe1f5436c81a7007a336c6b78cdd077e026a66dc05d208d069e37087d70d721b7c3ea86d9010601746b08cdb077e00e404dc1a7013545be165808303ce017406386e30f8e1d7c6c18d6723ca3604838916f1a21479602e83bf0b0e420e84183faa113028c872837d0caa19246c58dc9011a08546bc9089208a1044838833d1a4226dc07c83271aaa2cf40d49170a113362c046821506fa456c0f3808300ba031c36f87d50d9a42228b7c54101f20c9c25a90d4a113023402e8073007200f467790891ac944ce37187c70e2e1b7c3ea86cd1b16023410a8d7906fa456c02e9133040644e4148824302da0094017831b064e058c69050e583ce020c02e853d0a8645bc856912f0c2636048dd861921ca1d743af87d50f8e1dc43718475018e0af48da516f8a82079c818918722de46ec83884c322d6359c6c38d11238b05f4193900ca37746446db8d8108aa471c6dc519187da117422b8d83238e370a8c3c2bd058e35a28b7d03103ce020c02e80c70dc61f1c3af871721ca45bc8acd13522b145be2a084b503ce020c838916b1ace0e84688516b8d3e184c30b858d0db618ea8acc05d1ada36040469158a1cb150425a805d21ca0efc1f950e587da360c8e39190a063150429e8bbd8d42194432486130c2e18bc31685a5087f130c2ae43a181f20c9c86a40a3814610fc1d08f9d1b7a2ef481884231b52477c824cdd5058a1194041805d018e1b8c3e386f5209235d41cd831b065a418e6a9916f1a3d412616284650106017410390478b0e3fea211d0310106079c1ae8422a063034406e91ba884737541628f9d1b7a1194047805d018e1b7c3ea86d90846365c84788df1b9640148f38cec91bf1a7c234861f0c7218045e644239f3a37546de8465058a017406386df0faa1b3437187c70ebe1c5c46f86e10fae1c843b8917d1b96108c8ec857b04be374a211c2c5011e0ee400984230512109c2fc847091bf37541628dbd08ca017432886491aea169c10385870496237c1fa83f906360c9c00384b51a3e01c40b68168977b028c21f8dd507423e746de8465011e020c6c482151aea0b242c390310b0236a40f38bbca06340c41d04bbd9f3a423c6de43a1887e0e8406c8d528d7b161c5e443a1814610fc6ea8dc708c2020c0d1805d074236a42c08d89058a1af46ba839b06360cb46a981892092418c8d346bd814610fc6ea85811b120b142c2c08300ba0e6c6a9831b03ba43922c0c08300ba023410a8d7505220e6c16482010636090c38d87910dce477c06343a1814610fc6ea8461010601740f382cb018e1b843eb86fb0e421d9c1d090ad1b12173c1ae91870512003c0d743a1814610fc6ea84610106079c02e82cb018e1b843eb87211aea0e846c485cf06ba081c14443a1887e35d40518dd508c2020c0f3805d0596031c28a86bd1b2e0a8430f86db1b950c962e687c08543023416580c70dc61f1c38b86df0faa1ca465682d721720e84149828f0402083c7fd82431ac616142c0832505421f0235ec08d0dc21f5c35c86df0faa1b6421f808300ba0aa4146829119da0a4c1008039081b479404d840d034f069c00a443f8146411c35e91c5087e036406880dd22d61b747d5443f8d7a028c82391c51b5e0b140478fe503d2020c02e80c70dbe1b8c3ea87c70db21dc43af843f1f5636348cd8bbd23ce45aa21fc0a31fca020c0f486bd208e10fc8e28daf058a017406386e30f8e1bd43af86df0faa1dc4381917d23e2368c1cd86dd06360cb48f0c1891fd6346a8e2c1e90106471416191e10d5a3f94161805d018e1b8c3e3875f0dbe1f543b886d91f3a37046cd8bbd011e46e48f3c297231e47928f0c6ad22fa3f9402e80c70dc61f1c3af86df0faa1dc47ce8dc1177a373a8e2c0d101ba1ab48dc443fa08e10fc648c0d901b603748f386dda2fa353a21fc6bd014610fc6d782c5208e3e747f281e90106017406386df0dc61f543e3877123da47cc38b875f011e14b45de91e1238a108421280270772033436e84790c0217ec64851f39f56367a8f6c0a31fca020c0f486bd087e36bc162805d018e1b8c3e387170ebe1b7c3ea87710e06411c7ce917d23da47c67ce852d177a367c1cb839d1a9647be0c481fca3db47846dc51eb9ad60e5c1ce8d43031207da8bec08f22f94786162805d1ae2368c103858707360c6c125443f8146411c35e81e901060d74356843ea3330f240738452887f10fc06880dd237110fe6bc82070586023c7f2805d018e) (ReplayFast.packedGroup 6 0xefc25a805d0dc61f1c88a4f9189ea0faa6d8d0ad0a7a150432486531b0a35fc5d7c55307360cb426c4a1b8d42184c3178da31a9e15741cb84fd1ffe062440845ff813a028c29e8409215a150c2a084b50136020c02e84570dba36bc2ff8da11b060e6c1628d4d06360cb40ee90fb1a3117fe04d805d0146150425a853d0a861b746d7845701060efc1f9875d0ebe1f543e387710dc611d4237840f0bfe031c0d58bae8dbb115c30986170c3206962bc8f90813b0fb404d80a3010601741e08daf08ca45ec8f5870f0ebe1f1c37180c703ba027436e8d4c813b026c1f683c11b5e1194041917b23d60174051870f0ebe1f1c37180c7034a06ac0ee875d0faa1b640d186a1080e36c467580910072027420781d714351c3e23283ed0a8212d402e870f07720efc80190bd07f147ae16282c922b6359c6b8808d01de408a387c4650e1d45ee04d83ed078236bc23280a30a7a150c2a084b5010601748bd841d23d6161c8fb82c5018e07746a151eb80ba028c2a084b50a7a150c04d83ed078236bc8bd841d08ca192432885a701060fe48fa875d035606a43ea80c70e0647aa8fbc3ed217a161c04784251ace00cc14851f588ca42547c8c3f91f2211d220ec46507da1b7c37187d50f8e1dc43af846f07e60fe421383b9083a42f28bdc09b07da0f046d784650c9219442d380a30a7a150c2a084b5010601741df83f30eba1d7c3ea87c70e061dc4371847522f606ac0d480c723d70b248f5517b8c3217ec8bd51eda2f617ec5e651cb8dc61f1c3af86df0faa1dc402e83bf20fa0fcc2c384b51ad214ec30f91f2a373161c46f8d68a2f742545e54f93857e0b246b4409b81461954324837d0136033c06c80db01a203746a38ceb06ba33640448f93209a10f46a68d4b1a8601ac8389047067a342c6aa9089864e173c59e4f938136036406880dd19b2022406d8d4719d60d7406786510c920fb482683c11b6246e42d390051ae2161c5d64db187da194432483c10b4e35346aa8d430b9e1af2675cd45055233625dccceb055236123adcd8b055233ba1e0c6510c9247b2104c6fb0e421d9c104409b8782026c3ad48e58d3e11a422d8dc51fc51d6e047842507923e746d883b90842109c01f805d00e61b3c1edc7d70eb60f6a04dc8e501460f0429e809b06ba0b0c34f846508ae2ee46d984090e4637168fb86129b67023c21283c9004e14f4210835d04ea0df434f90471b66401423b82b3076a37145d88a7705a22e5a6e2c6a10346075c670917b1a8d36ce161805d1ae236cc01f80730d9a1f5438991f49773023c210808303461a847c991b91aaa075c8bd48e581460f0429e85430a8212d4047842507920ee421084271f3a026c16181e70106017406386df0dc61f543e386d90ee21d7c8448db1007e10246c7846f087a0a5c04f4409811e10941e4802708421a7c8be80cd01ce3e521e0c09b06ba079c051808300ba0f042a0853d096a150c89484091b6e01ac83884c31a32371407c817d02a61bc437a87d50f8e1c0c37e81af1a9a07f40e083a719d23644044840c8813028c04d83c1225214f41ae846108aa10242088bb911ca23a48fc91cb1b9e11e623c80cca397470c16691caa3f323a4472837d0caa19248fc9047208a32746bc9071064e0cf459e51f986fa195432491f920e20cf44db83b5174147e61be8d8f1a960ed48f8c3a71741472e34f86130c2e11dc6dc858d0c75411e32886490c26185c2069046a2530d741f6845d08ae41148e68dc288e701d486e81fc8783026c16181e70146020c02e80c70dc21b8c3eb87c70df61c843b386f5078211cc1048db720e234642a080f9096a130c0a9817d1b8911ce1e0809b0586020c0f3805d018e1b8c3e386f50dbe1f543b8872906fa028c2a084b517323dec6b98473074236dc8388d189ef714f42a186130c2e17242c791289733150425a805d1b82327426180f902a605f46e845c9859a470c309861908e911ce051853d0a86150425a809b0586020c0f3805d018e1b8c3e387170dea1b843eb87210dbe1f543b8835d06fa14a46b982070512103c1d08c9d0b92328c306861908e632ac23b83b517320e1c7fa4caba162346a651c05d239132766e090711a410e860f38083074117261be86550c92105c6e0806b20e2103419e8d21064e229a20bc05d23950f0604d82c30106079c02e80c70dc61f1c3af86e10fae1d9c39086fb06ba028c29491f1041232ac2a084b507e61c8437d80830022004c1e081af05120a0c1bd85c91ef50a1e02e820b800e01ca104c35d0586079c041851522ee173c20b828911d20a1c21385e7001e0814105820905261aa40d781bd06f602643e08c9d1946014c05a5161a17a45828fbc6170b1e18ea8fac31f1fe947c604d82c30106079c02e80c70dbe1f543b8835d014647c46e48613239a14f430c8dc323e7150c23a51f181360b0c04181e700ba031c37187c70ebe1b843eb87210df6028c8bb870ea3db184c30b90478c5a169204dc1e70146020c04d808f084a00cc823829123c94206840809ea3cb101c876846508ae362c3918d84a08f023c21280330522411a844c05d07e5411e29e8543011e10941dc8421084e101c02e90ed0e1e1d743af87d50f8e1dc4371846f018e3614391912a8137079c05190e52112026c232904508c246740359071011a08548d190d7064e)) (q (ReplayFast.packedGroup 6 0x150c2a084b50a5201b432a8649074232ac2a986ab20e20cf468589ff224207f2355cd4b1b76062c0fc9139037a07046af8b2b19cd172e2a084b500ba28c45cc458383ce106c04185cb2396079c041805d0836172c8ad80c70136160c1f68f9d0d56369c1ae912d1789369e03586ad1b963624657c0ef240d1aae0f3808300ba031c37087d70ece1c8437d809b1b9e44cc7f180ef06ba081c8bb841511b606cc1418427013206f414980b319dd160e8ad809b0ca219242d38d990b06161c4b78c8317860d7435685f91b1247f464245838dc21f5c39086fb03ce026c0418dd5195e44cc1ae8207178a06cc0da828317861aac07e80fb06f617842c187c08b970f04309806b0c5e47f46b88d85058e105e1038416883b081c5e281b3036a0a0c2e585d10d5603f407d91788837106c90491c91ad6106c04d808300ba150429e841d096a150c8ad8daf1b4e194432483ed22be161c2d3875d19061f54906c5f90ee211d2905c7d70ecd472620d91c92413115c22d845520623f8a8e4c41b08d21a842a0853d2062456c21f91c8a40f023406651c98a8212d4818808303ce017406386e30f8e1d7c8af86e10fae1d9c36f87d50ee21b3429e85431b8211bc21391c91b6e48160478420a393026c0418287085a460c67382a91b01457e02e8a308837026c041805d083648048af8da91ad6367c0f4806b1f3a3684902915b1b5e031c37087d70ece47ec1dc801323921002902c6130c2e47f42bc8d7f058247fa900c45908aa41a28afc41b2402456c6cc808303ce01748af80c6a3ef0c7c125515f8dc21f5c37d86df0faa1b340f3809b010601748af91f706ba480e0da800300e547de7ce86e10fae1d9c04d808323ee44ca900c09b0782184c30b806b0af247f49008bbd1acd48060f38083058e47fe02e80c70dbe1f543668073000a3fea8fec08d051a0b8c06651fba30610546bf842d055233928fbc6ad1b8e362420a82a9085a33b28e5cd750d5a35e28afc6df0faa1b341434d999b7a1ab46e0441b8136020c02e86510c920fb422b83c122b6169c20d8da91ad636bc0f48587018e320c36f86e30bf21f543e387710ebe11d42988a3088370fb41e0915b08ae020c02e81e70836031a5dec35d1751106e02e845707da0f0437187c70ebe28c437087d70ece1bec36f87d50ee21b340f386490ca2169c63d841b011e10842128427077211c42fd91d8883711a4350855908ae0fb404d8083177a476485e8587083635d46a185f7224531ee23486a10ab2026c6ea8d55226615248af4bbd8136020c02e800700220efc1f78071036235340f98c7a94630fb41f983f907720efc80190bd1b91027667282a91afd026e04d809d019e03640688d49014733640449022813b028c7d580a3177a42b404e809b1b3e36347ce912f22d21bb451840a3977a366404e80a30a7a15040d1806d0d42472c1cd832d23ee154c07789ff033e4134044880b03ae06a43fd51f78d4210fc6dc51cb859a02745de8d992386028c29e840901361bb48fb4bbd977a472c7d551f98e0607f28e5cbbd013a028c29e854103461a8432a86492372154c077839b202a0ce406684d102be02246a58dbb19ce075c0c581c10ff52ef65de85f5013a026c6cf91cb1f3a1bb25dec0a30a7a150404d8daf177a3eac051809b0a8214f46cc8bbd013a150c25a808300da35ac6cf8d8d11be35247ce907122d643dc53781dd1b4234546bf8a31082203e410391890de21bdc3ea87b10e061c940fc81a90511366604d80a30a8214f404e8d9923ea36bc22d90ad08d212d404186a123f20e6c18d832d23d643ee2ae84c31b02345c16290faa3f3026c04e8d9923ea36bc22d91f7a33e28c28fac4690d3e44bc30986171b3e163c1cb82e70c75366623480a3013636646d7845b2372472e8ad8a30a37314f42a086a10caa19241cd855d098e0ce26d3cd9f20e2130c68a8da701f207940be8f9b818e414c0a94d9988d20274051869f083a3e6c30986170c7616a42c68d99057635b27cdc0a301361074234809d1f26367c5188f9d08aa36827c9c05d0d3e0e5c1cd86130c2e0e7418d86190c7615e42d4858d1b323e6c6b64a31813a028c2a0809b010601746cf9071098634546d381e502fa40e220ec4690a7a1504350843f078102760518541096a14f404d808300ba027420e8f93146236bc7d584651b1a237c6a482bf03ba062c88ac0c70dbe1b8c3ea87c70d9a1d7c038800707e528c61f680a30a7a150404d80830c921a7c32986130c2e36c42bc858f0c761c8c2a991eb09b228c46c6913121d636827c9c09d0136028c041805d0dd236bc232870f1f261d7c3e386e3018e07747d58d48975f194432486130c2e16943158d710576364a50dc3b9077e400c6e148df9b46154c6d346e987da43e2105c0c70dbe1b8c3ea87c70d9a1d7c10583f2883b0274051853d0a86150425a809b0106017422b841d215a1b746d78fab1afe3634162861f08ea1dcc3ba87c70ea61d7c37483f9018e06ac46f441d88ae0274051853d0a86150425a809b0106017450d8daf1f262ebc0d580c7239610725d7c64907da19442d391b923e9286e02e86dc8bff18642bc860c813b0fb4051853d0a82026c041805d0c92194c04e84090bfe286c6d790451b620b148f580c7222a36845d78dc2a3d7068c0ee90c51a9245ee196839aa22b) (ReplayFast.packedGroup 6 0x1f5439486cd0136359c6bf91ff00e615e400180050c1a06d4121861906fe0b5a5ddcda10b9e3222537c09b010601749014a1ba206366c5e286058bf22f1a2e4cd97097a344a20dcc890c0232121c6c2c11ad10d7e04d82cd083601a4856835f071a16048d091c31fca17246d78461081203bc066860312e917267f2809b18f60d7451888db081916061c683ed08ba118c204917d11ce4112204cdcb1b86102429e438d88ae116c22a92011fc614f489784091b6d0d7e20d838d06be106c8568069059a026c04181a300ba1a842c085c9072e0e6c1ce831b065a470c16f8a1b058a031c37187c70dea1814077917d019a02244ba81d70b9e21346a681c119d1286e6c28d451a2203bc0ba80f9019a327c04481c119bd181602e91e11a9d17262c0835f083642b403482cd0136020c02e91c3233e031c37187c70dea181466d8bbb0b9118166d18daf01de45f453745c9a2ae362a2c1c6ad18f516061af841b215a026c04183ed0b020df41cd831b065a31fc16f860501f217242c185411b6212d416290d48b930fb432486530a5213742e446058b02106c1cd832d06be42b404d808300ba346c688917d058a346406386a724161b822e4c08301f212f4635860521a916061af841b215a026c041805d1436465c06386e10fae1d9c2e48c7d0106017420d90ad06be286c8cb80c700d2026c2c08bbb86ba236c35680cd01de373a50dc2cd00ba184c30b88e7236a15e46d18a1b058642322e4cd7f1b4636bc8be86a71b4110ae2e685c70f810d7e20d835f071b079c8f5435f88d2106c85680830d420d7c1be839b06360cb41c6842b23ea0b7c2e485410a7a12d487d45c9810601746c48bbb058a4162215c38d06be106c1cd832d06360e5c1ce837d08d242b404d86a10a5210ac2ac8daf225e184c6a58fff078b15244b6438d86be026c041805d078a0e3463f82df20920b1429e80c70a861b7c3ea920d18750e361af83c507da106c1cd832d06360e5c1ce837d08d242b404d86a10c92194c294842b0ab213746d783c30c263ffc170897504f621b21afc41b00d2026c041805d071a467c06386df0dc61f543e387290ee21bd41af85c919b636bc6d48d9f1f3a10343558da099b742b4034809b18f6150429e8b99081232a41ae8bc511b6173c2068db6995312d402e8d8109a2130c6888d8701f205f40a94c7b9b7a36246ea8f9d06ba454c6e345c9a25e3dec6de435f8106017420d838d233e031c37087d70ece1b7c3ea8771215a026c2e48c7b195235fc6d78d9f1f3a0d7c6d045c9883644bc2e485491a950e3620d90ad0136020c02e838d19b6465c06386e10fae1d9c63e8d7f1b5e36a4353853d0812368263ec6e30f8e1d7c37087d70ece1bec20d90ad0136020c02e84230a8214f425a840907e631f400891b08847026c0418dd51b12108c3538dc699b7106c85686dd19b636a236ec05d0a8214f425a85430db9336e04d8bbd1b110e3620d90ad0136020c02e838d232e031c37087d70ece31ec6bf8daf0d4e3684047918098f714a43568c7a871b106c856809b01060174309861919b60e346a44d5f885a24ea1c6c529071a136a66dc41b0c2e15e43098619215a14a4234809b01060174350855919b62ef46a24cdb8a92448c4b6917e97770174831442b810601745dd82c5018e1b7c37187d50f8e1c0c37a914708552eee02e8d5f1a8a344483387068d4f0efc8c143c588360e6c196831b06fa47ac856805d1a8a0f146884583a0923622215c5831a150f160ba8feb0de21f54366807487872f042988bba86bf173c8fd8bc508320f0c1e2835f06b21a9c21587c098fb1b8c3e3875f215a336c6c145818d5a44ca0f4c1e703d236a21c6c4690d4215242ac8bc118fa09fc1c68d7e88371954324841b07360ce42c085cb9b4e41441e090710b95414616f8fe508ca1184858917d208a41c46e34da788d2115c8dc92008b03106c80a809b0b02369c6b880ef22fa239c0668d6f05be02344ba85cf1acd369e2c0841b202a192432a839b0672026c3288c7f05be41440ee8da71a9e150426880ef1a96169c066858712e1414620d8c7f20a20b7a63fd143072d160620d839701361a8423491b90ab216046a18d750a9231f44b68fff0c2631fc2fc82de8b03369c1cb837d0b02450c6d7458580ba1612828c39b0636020c02e82c9018e1b7c37187d50f8e1b3438b911b0b0b0624037800504851606164808300ba031c37187c70e2e446c234839b06361a842ac90510b0a16046c4511b87360c6c02e82431fea080c88d505181060174164809b0a9231f43008dbba0a2031a6d3c1e923bd36661608ff49abf35142c1c54923dd106e20d85831b4603bc04d88e71b5e18bc6cf806b1f3a29be6d0896f819a1aae046914912e918be6d78d6b0ca219241f685870b4e25bc4b880cc8b07106c04d86550c92079c2c1862f0a8214f481885430d5628c47ce907109860cf48d1912114de435c1938603170929be0368b991ba21bc45378d550faa47e2518c09b03461a848228db9200a075c8d78a2a8d570fb4232904522fa373a317c5cb1fca3754232846122e636622e5c3c10c263e743178dcb08be370a2c1c1e7010601742c1903122b6031c37187c70ebe1bd42e5870f1ae6160c20d81e70106017404d903122b6031c37187c70ebe1bd42e5870f0dbe1f5438186cd0a7a)))) (q (q (q (ReplayFast.packedGroup 6 0x1f1c38b86e10fae1c8437d86df0faa1b340d2835f01360fb420e85d112ee0d746b591551b5d25de32486510b4e026c0418bc511b606d40d98bc3001e03dc0de86010506341c6da8293052e016467788e581d202b22e8c649071a19441f685a722b6105c0d2809b010601742e88d6b1afe36bc046858719063fec10085f90e1f0a3c14990b88ba30e3420b808300ba456c06385d11ac2359a2e8c09b06be03ec1c6841d0c9219441f685a7082e020c02e915b018e1b8c3e387170db60fb46c590e70b0e0e2c5e1441d8c9219441f685a70d3e35c431c8dcf0b0e25dc642438d882e0d7c041805d071a107489880c70dbe1f54366870f0ba2367c6b5820719463e2c7ee8d9c8ba3020c02e80c70dc21f5c39086fb034a026c1ae88db036a06cc00781bd05060a4c14b82950ba20a6e02e80c70dc61f1c38b86df0faa1ca47fa8ca3070e0a6a387c0fb082e020c02e835f083a44c406386e30f8e1c5c36f87d50e52069404d8d711b46081c7fa8ca306361834890902e883b105c1c6835f083a367c323d16b1afd107620b81a50136020c02e86550c920af406386df0faa1ca4309861905ae0cd4890441783ce07746a4438d871a105c1af9131034a026c041805d018e1b843eb86fb0e4210746b5835d11b606d40d9800f037a0a0c1498297052a174666e90af1aad107637187c70e2e1b7c3ea872900ba3fd483f831b0af215fc30686190c560b5c8908daa882f0d7c07d809b0caa19246d1835d066a0ec48908b9c871b0fb40d280fb06be0e348e38baf1afe079c61d438d834a03ec6b88d851b460b1c0468291051a079c1008293175106960d282eb86be3eaa0d2c35f0136020c02e8d8d03ce0bac6cd82cb018e1b8437187d70f8e1bec39087670dea06946c7906d071a42b48d58d7a871b36346cd81e7082e35a20d2c35f1b1a079c041805d05d6366c16580c70dc61f1c3af838d215a06921c6cd9b0e1e31fa175c35f1b1a079c07d82eb215a06948e142eb86be36340f38ca70136020c02e91871ad2031c37086e30fae1f1c37d87210dea0bac6c7906d22d60e346bd9103083a365a175c35f1b1a079c07d8d9307da471c0d2c2eb1af503ee1af809b0caa192423480fb018a115c22d845524023f8c4728f930ba23e748388da11ade069487245d188ae115404d8d9f1b6e473c5de91e4834b0cf468c80fd86ba0c9c59b40fb86be3eac234835f0d3e03ec31c81a50136020c02e85d101fa42b48cb8bbb03ce031c37187c70dea191c30f86ad178e31ec1ae8ca90a81191e07d80fd215a465c041805d01360694234835f0d3e18e42e88bbb03ce031c37087d70df61b7c3ea86cd034629ba07ec5d108d20d7c34f80fb0c72069404d86471436079c0f280fd03d1286e07d915b0ba211a41af869f0c72069404d808300ba286c6d78d6b1776187c64f808d0af242e47fd82932215286e07d915b0106017406386df0faa1ca42e8846906be1a7c31c809b1436187c5e38cdb870a0b5a50dca1b011a03ec8ad808300ba031c36f87d50d9a06942e88fe31af22e66039808300ba031c37087d70ece1bec04d8037000e000c0028039082a06c45d48cef084e06f414980b4943703ec8ad808300ba031c37187c70dea1b843eb87670e421bec04d81a508d20d7c34f86390ba2191c7ce8a1b0a8235cc5cc916f09a212d41d091ac977736bc6cf8d7f0c3e3e745dd4a6fa22229ba644c28d1afd31f63568d749753020c02e80c70dc61f1c38b809b1fe2090c18d9120943703ec0d2809b034631ec35691111751191e32886491b82169c64f45d188d20d7c34f80fb0c72069404d808300ba36346c78d9b1436079c165808d042a031c6b486e30f8e1bd420bd175071b150426884b50986365207dc1a508d20d7c07d8c6b06be0e347c990f7057645ac6b6438d9b1e45ac8978f93071a35ea07dc46906be31ac0d280fb03ce07940f48d9f01fb41c468a40fb834a11a407d835f010603f46cf8d6b22d60aec20b8d7e81fb03f41ae8ba881fb0d7c234808300ba069407d82bd018e1b8c3e38717187645ac8ac40fb8bea0d7c04d808300ba1a7c6c68d8f194e079c7ce916b1b2244bc6bd91031ad2461c1038bc51946031c2e8860d17861b8431d866f0fae16a42c486fb0f3a06d43ee80fd01f6191a0d2c35f1f5606924bbc5f919050696234835f0d3e31f431c809b00ba32248568a1b12ee079c0f48daf0a8214f430f8c9f096a150c0d2497798fa3224856919701360d7c234869f0c72286c041805d018e1b7c37087d50fae1dc43b38cdb1b5e35fc30f86a712ee11c48c78da099b731f464490ad232e020c02e80c70dc21f5c37d86df0faa1dc4366809b06be11a434f86391436336c1ae8a6e99b7362c30f84750d5a150c29e8d88991311a41af869f18fa18e41f6809b01060174328864922b6169c64480c703ce36bc64f8d8c99130fb432486510b4e456c234869f0c721b7c37187d50f8e1b343af871722be12d42a08c7f193e47040338c88993f187c20d4c89896a01746bc91c100e601d4002816d04860c6c0b44c7f9b1a45d46cd4c7d87da11a41af90f918d71a7c6e24ba981362ea2175c08300ba0d7c89880c70dc61f1c3af86e10fae1bec36f87d50d9a09d404d910311b206d40798011000603e41f9807105d6344a61dc08300ba031c37187c70e2e1b843eb86fb0dbe) (ReplayFast.packedGroup 6 0x438236ecd8b0b0e359a35bc09b00ba0aa435b8cd6871f026c69f838d8d5a34ea051c09b0d420e3c473809b0d420e3405188e701361c8c39786dd07821d9c035840d24011b7636e86128ecf184c30b85790146239c0d2809b00ba195432483c100d610348fe8fb301f6174419e8ff71a4e0b1c8b1472f8c260fb436e83c08e471a8434f808b0112023c66b844f1abe34d236ec2e920991b6e25e918a8d8b1954324833704a9105e1638d668147026c35080a3071f085469740a391ce026c35080a3071b34dc10ac08b202e06ec0118101071a0332051c09b0d42028c10a912f082e34ca10ac8e7034a185c2bc8215058609d404d811d00ba1a8434f83c11f3a1b1404580891a4e34d42278455081e234c1c791628d8b239c0d283c11f3a01ac05186130c2e15e410a82c3010a026c02e904701f6480406386df0faa1dc436291ff1add1b1630c88e7034a026c08e840f08e1028e47381a50c26186430b8579042a0b0c042809b00ba115c36e80fb018e028c36f86e30faa1f1c3b8875f23ae11c469d8dc7084e022c21046ab8076463210ac8e701361a8410a90ad1a52105e045901703760404826838d81ce076a1afc3f305d7407c366427d813634bc6bf808b20e5085610a809b0782185c309806b07da15e48fe90ed1b0a34a46b3808708aa022c163840d01f647fa10ac0d101ba2ee2051c09b023a103c05140fb83d607bc68f8ff71a75028e043805d0146031c2bc86df0c1e1f5430c827c8147017404386c520f9026e04d80fb01a2036406780a281370e3404d80fb01b6034406e821506be033c1758ce51b5e02248028da10b9e25cc06644099ad636bc32886490b4e367c2c38c8285d703ec067809b071a0d7446d82ea871b03ec06d80d91a8e03ec06880d919d50d7e6c98da31b9e2ee41ae86ad178a173c2044215842a239c07d80dd01b60e346c6835d0136033c397808905d72364066421581f6069606e80d91a9d03ee17581a506be026c10a8417083a03ec1ae8bc50c060ed46aa8605874e2e7207dc1a5082e03ec3768daf1f3a11945184417842a0694302841700d244bc39186ab1b3e11746d046ab8c261c8c04d835d239a2f1446d840b019a11ec5da4417842a069406180c500ba01b420b86ab22ba35ac6d48d9f0a82352426884c3096a34544ff80f923121bc437b87d50f621b3438c806f20fe00fc2bc89768d57026c1af86a796ee0ec42e844178c0a105c10a81a50136068c350845d0d4e36846a4900503ae33940e08a2a8d4f0694231845d01f60d7c04d835d0d4e36cc89446a784ea1a7c6e39005056633b414b8a7a8c0b08540d280fb06be026c32a86491b4631ac1ae8d710c0a36e47ce8dc308be32ac8588327067a2cda302c35f034a31ac07d845d08c6370c6d98dca882f069407d835f1b26105c8e1872308ba364220bc35f1b1a08540d2809b0caa192420b8d8f20da117c6cb9071076a0cf42e8d1212289105e0d280fb06be11742318d911b66365a10ac1a501f60d7c04d86550c92105c7f2841d08461194230919d011a08548348a31076a447c7ce9071067a368421ec3a72289108e32a86491b5e362c0468215076a35541d38335228910768378d9a882f06941af83bd1afe105c876840708be43946c44417a3ca46421ded1cf22d646ea1c6cd930db635ea0dac7d50e52474a0d2c35f1f56069407d835f0136020c02e8417071a42b48b480c70dc21f5c37d87210ece0ef420e8423036a368c6d78d9f1f3a368435585cf230610640088013084e06c414281bd05260a5c67280e9016506d68b4841701060d745e288db036a06cc2e8800f01ee03e40de828305260a5c14a843d0c0a46b435685cf18f641c46db4423883a0ef407d8417010601740d2835f071a42b48b480c70dc21f5c3b386df0faa1b6404d84231b4636bc3538da1011e40148f38ce4884710741de80fb082e020c02e81a506be0e348569169018e1b8c3e3875f0dc21f5c3b387210df6026c1ae8bc511b606d40d98011001e03dc0de828305260a5c14a85d10c0a1ab43009083084518166838cef1aca015c47245d1978a1a7c31c86051b9d10761de8417010601740d2835f071a42b48b480c70dbe1f54394809b083a362a2c1c069169d10766bf916907620e8c8678c02877b105c041805d034a0d7c1c690ad22d2031c37087d70e421bec1de841d0c2e44bc2bc908f1b3d1076034835f0136020c1ae88db036a003c141829718d61c8c30b80cd239a15e4074912f21d6339a1ded0ad0c2e44bc2bc908f1b010e3620b81a50136020c02e838d22b6031c36f86e10dc61f543eb87c70d9a1ca437d87210ece1c5c20e85830ba2367c6b58daf1f3a368483f91830af20ef44bbcf8b1b39174604d80fb22b6105c041835d178a06d40078283052e10f42e890db1af1174620b808301360d740da800301e6236402e8ff520fe01bc18d8a1b02da058c8d9458381f60d7c2c18da30db635fa2c1c41d082e020c02e838d22b6031c37187c70dea160c6bc8d7318f9160e20e8417010601741c6915b018e1b7c3ea8729034a026c2c1808d0ba225dc50dc6010bf6336c5e24977834a020c02e80c70dbe1f543668b991fc5160e20e838d0136362c876840722de160a2e8c08d018e1b7c3ea87291b763fec18d820122420a3c14982d2883b03ec20b808300ba0e348ad80c70dc6)) (q (ReplayFast.packedGroup 6 0x26c0e7827d00d242b41c7835f0536078450d8ff71a450a6e7ce808f01362ea4047838d0536108a212c61f08e1108e04d805d1a5634248218d3f01b6119406386e30f8e1d7c80183b907e612d425e85411a750e3604d805d1fee34ac8218d3f01b6119406386df0dc61f543e386cd0ebe400c01883b9079234c401f909e86bf01a48ea8c6a84fb073c7ce809b00ba09f405b80c301f615048018a1b096a0ee41e48ff71a6234cc01f835f00e509f60519187039e3e740478407013609f48368d331ada036c7fb81bb02022ee213ec0a3039e023c13e829b837600c4212427da30e09f4203809b00ba34fc6958d271ef2119406d91ff0d86002c122427d9f3a026c02e91cf200600c41e48fdf1a6234ac6998d27208634a401f80db00e61b343ea86df0e26031c83f84570af215fc69b860d0c5634f20e7c09b023a0a6c0e790ad14de3fdc46c829b039e42b4537808b0376040405186b91fee026c08e912b04fa01741c68fe31a3234146c1803b02e2021457a9036871b0a6c0e790ad14de022c0dd810101461ae47fb809b023a1084895805d00da021c374838d018e411422f84610822341c6ea81710a82130c1da8d5503320e9c4e2438d8136047485686e900ba1b7c3ea86cd071a173c3558cfa871b1b7c3ea86cd00ba25da0e7c27d0536028c8ad838d1fee286c051829b04fa456c1c6808b0376040435c8ff717760a6c8ad80a304fa0e347fb86550c920cf404d811d0b9209d40e7841d08c2104421141cf8dd6021c04581bb020203cc35c8ff700ba031c36f86e30faa1f1c36686f512e61b6c36c81cf1a1e463467c46d9810e017406386e30f8e1c5c36f87d50e521b64149809b023a0b547f885f722423fec124840f000a080c193809f1a1a0aac66a46db80ba344c67e872f1ad1172604581bb020203cc01880231fee2d3c5cc438d813634fc5378d2b1a6a34cc693808708c20e340f580fb20e234221c6c0db011a026c08e805d018e1b8c3e38717071a34241938dbb048617dc100870e871b026c838838c84fb0a6c051809b023a09f48568a6f1fee1ae446c8a6f011606ec0808ff722560fb4822805d0b921b6c4728d828db7022c0dd80f31fee44ac04d811d00ba021c37480c70dc61f1c37a8541096a2f3c0a945c994de022c0dd810101e63fdc1f690450136047402e85c9010e031c37187c70dea1ba436d85cf2382462c68346db80ba33ec36d8d888dd31d9c69045c980ba360c68c8d051b8e02140b884bd1f3510866c88d7b0b9e366a13ec29b0146456c2108ff71436028c14d915b084219543248ff7067a0fb4329827d0a8226f429e427d8536456c051842101163fdc35c81bb01e604041f6904500ba1d6406386e30f8e1bd45d7829b0146456c2108ff70eb2022c0dd80f30d720fb4822827d0b921bac14986e88eb3194c32483ed09ba19442d380871b9234646e390bd097a258a374c3ed0c9219442d3805d16ee3fc485c8587212a0dfc6dd45c99b22445c68985c9010e435213ec4210d720fb4822805d04fa46f43ae808522c110861f69045013634fc69a8d270842161c043809b1a56036c02e831f1b750a6e051809b0dd20a6c0348c6b225e34cc045901703760334080875885371ba4051829b01163fdc80b81bb0d72008c0808bbc97870c9c0ac4bbda30e1a7c30b8613019a1d6431d858d1ada286c5dccd171772340a3acc6a117790a6e8c3809b1a5634d46998d2701b60a6c2a084d10986342469c81eb23890a6e04d8d3322d634a410380871a56036c07d8d3b20ca0a6a374c0a30d421d6404590170376008c08086e918d603345dec0e903b52eee6b78d191a0a2ee619381712019286e0f581e11a151ae606c80db1a8d09f61df845d010e461c04581bb020203cc7fb805d018e1b7c37086e30faa1f5c3e386cd0d721bd438b827d14362ebe6878cf921a6462a50dc08b037604040798ff700ba081c00a803b19e20c9c7fa427d811606ec0808ff719f6344413e8d668eb3028c04d8d2b1a6a0af404386170af243ac210c1e11a450e3e89891691af509f60b890c08147026c08e80a3071e34bc6d7808b037600c413e85cf156909f613e838f81461a8434f838f215a085450d8a6f08d2023c2108425233241321c7c09b071e1d640478f9d17531094699803103751d661c780a3042a1d625ccc05d1a42362c6bc8dc103d60c9c10389730dee1ec438c824b0af210025a7c08b037604040798ff70136047402e808708c2173c6b38cfb1a2205c419381510dee1ec437280c701b235123aec09b01f6022c0dd810101e63fdc02e8d8b1baa25cc0428fe50dee1ec43728b4f018d1d6604d8d3314de01ac046828d05b603321c7c0a3013601741c78541096a2e64203808f08421094213803107720f247ef8d311a7e3de401f846507f61d643ae4b99871e150425a853d07da028c8ad86550c92194c5cc8ff7067a26f626c84fd179e26c41c589bc97330fb4822809b00ba34fc6938d3514de161c1df82a707f634943b1820322a10e3e0518215071d2dde04581bb01e63fdc04d80fb1a4247046bc832721aa2d3e06c8d54842b1a8410a4a6f81364612518cd1122e2351250dc09b023a34dc69f917d21f927fe356906892ef1aac683497380ba3484683872f1af1239668c8d05010a00ec0b8903a91b307ac6908d190ecf173c688472f864e) (ReplayFast.packedGroup 6 0x7a65018385140905c607780cc81fb01d466786ad199903ee049808d052200948fe861281af1a7c350844f234e346c66a842d176a0e2c5b3409f80ea331c021c075197a332465d8cb1058e010c21680d7213a027a049c6510c92024c07d918503ce07940f48da11ad635fc6d78d1520e2173c2d38d9f0812161c0d58bc881f705c469781eb01f603f4684417183ce07940f48d1501fb41c41e04093817a410c32a864902e20cf407e91850786108c0498da11ad636bc68a85cf064603e403083ed170a466c2a084b520020562049c6550c920cf405e835d012635bc68c8dc900c2081c07c8327167a1ab43008dc70496150438d84b50f221be40ac40938caa192419e80bd06ba105c0758093087f0c7c21f442b8a26469c1938d7481270d7445288a7166e2cf420885130dd2173c20980f91af237541038541096a0e840ac86f70dea1ec43e386bf0e4a1bf400a8283035e00dc0498293037a02b46774423878603f432a864902e20cf432885a7084636846b58d9f1b5e34542c385cf2195108e32480fd0ca2169c1e191850caa05c419e835d084635bc68c8dc9217a0c9c59d4423878603f48c286550c9205c419e835d082e108c32486510b4e10ac21fc3211a1d10ae1938d171a421ba435e44238c9219442d38b3d1676173c6bc8dc10afe09a46eb441780ea32f465a9089199d0f0e07e918502e202f403a8cbf1afe359c6888d8b00c203e419391950a8212d40ac86f70f621c641318d590406090a14dc2690b4509e61ad83570a2a1aa421540fd8caa19240b8833d00ea1a8434f88e701fa04746978d35196e349c6848d3700ca03ac19380cd011209e439140fd91ce05c4350829b078201ac1f680fd0a7a10fc2a040fd91ce1954324833d0d421a7c07e80eb019a022422783c31b42466c6d18d5f19c90f0e1ae88a711b623a446991a7081e0c9c6b740fd8caa192419e8075197a32d46618f8f01f90a6e47386550c920cf403a86a10d3e32fc6bf8d831ace344403280eb064e033404488c3117609e6227840f116505c60b88279230a0f0c83883ed053603ac03384171b42466c4b78dae882f41c41f69185082e27fc1ae80eb00ce173c47480cc882f0d7483883ed01d6019c8d288db01990d966ea86a106c90f1601480cc8787192432885a7053603ac1e28da11ad6367c6d7862f0b0e173c1e143c58c9219442d380eb00ce0d741e28d6f1b6e37242c388e101990f161ae86490ca2169c13483c50b9e2f246df8d6d0af635da1e2c6490ca2169c6bc8dc11bae15fc5d643658ab20d946e743c3979206a480c8a4686cb0d743568bc10a92355214dc0750ca2192465e8cc3198e333c1ae85cf178a3e3c83885a70d7a331213cc8e700ce01d4350869f04f2047469a8cb71a6e348c07583c1019a41c404487230ab234ec227840f0a9224f213cc8e702e202f482183c10c2e41c42bc82791aea371c6a98dcb00c2081c22a80e11ff509e647386a120e215641f6806700ea09e47c7919b0a2603ac1ae8dc31a9a4744066427991ce1a84838855900ce01d413c835d1986368c6a480eb0a9225b4066427991ce019c03a88db17820f0c06684c901d6332c2a28cc8842b370c0708d4c839f368c0708d48834b01d465c80e1199105c605e8075197e360c6b3806102e2362c23091bf20e215046c084b5077e1b741fd87630f22098c38d90c71ab105c64738d8500ea32fc0758d291b06019c3508d45206203342ac8d890a260f1205ec0bd05860b046b540bd882e35fa051c31b0ba206b4289831f1ae9026e1b2860e80eb028c7d58215014601d41cd832d218a02f203ac1cf017a030c05b80c10146026c32a864900ea0e6c19c8ff71a4e348c0f18d3b20e234cc1e082df14de161c35b40bd81463eac10a80bd014632440b8839b065a0c6c1cb90ad00d23e74047809b00ba34cc8218d291a1216040bd81a5018e0b1469f8fb30c25069602e905e82e302f403ac08f0146026c02e86550c920e6c18d83391fee349c691818900ea1b343ea87130fb20b048e78d28817b028c04d811d017a42b41cb839b073a0c6c1968279034a478c0b8808b202e06ec35c81bd01e6239c51885cf05bd09e605180bd072e42b414d83b7042a028c1cb809b023a29bc69482b904fe09e469586131ffe0b8442e429b81460e5c14d8215076d0a6e05180bd07360cb418d90ad013634d453790431a1205ec14d8d2b20c211748978d328537028c1cd831b072e0e7404d805d11ce348c69b8455018e1b7c37187d50f8e1c0c37a81fd02ae150c2a48b92817b028c32a8649017a05c413ecff7202505c606c809b1a4502f605186550c9205c41cd80bd1fee0ce205ec0bd013634d469382bb05820b246958d291a7e0a9c154900711ce348c6928cd7052634dc0c4803d227210b4840417182e2073e7d580a282e3028c04d805d0caa19241cd831b06723fdc69a8d271a46021c0b885cb018d05c636f86e30faa1f1c36687170b09028e04d81cf1a5e022c0dd8031156a026c0e787791a5e022c0dd81011a0205c405186b922120474043827d1ad642b46bf838f0b9e36bc1af829b071b017481d435f88ba44bc6cf427d8136073c3bc827d0537077c6a4427d8146073c6c6809b0ef234bc04581bb020234040b886b921821b343ea86f10dbe0aec04380f300ba031c0a9845f096a15046d441cf8146))) (q (q (ReplayFast.packedGroup 6 0x79c041807500a2331c6b78d911b92353403083a701be035c2dd8dc7014614f40d787090f621b9439680c70bfa449a06bcd4d00ea331c03283b501ae0a6a028c043076a009402881ad01fa028c0d983a31aaa32846a186550c92083c838833d1a16174417b83270a2a17342e38357165d083e6aa8ca11a86194432485a71a96161c6008b9f04f2302a0d9d18703ce020c03a83a701be06cc6bc8cbd21ae14f40d787090f621b94063805f210a41c468741b381be0e9c0f3808303661184030808d051a0a4c7f841b380c2037c1d381e7010601d4667853d0a8212d40d787070e121f1c3d886f50dca031c22e8c9d01f22f0a0d7c54301ca0124032907703f903f60218025035e03f40d983ed01ca012410786a703ce020c06f8061230e118406386df0faa1ca4381840d074e019428a828300fa05b40fe91270a861864242428388c201840f380831b96187c150420f881a37520d7c3b50d42075c0d781b3881a354a0d7c3a7035e10346568ced038228845088279144506be6ea8cef0a26070451041ada30e079c03a86a1198235a46cd8061081a365c051804901ca14f42a084b5036615740d681af20e2344c88b80f9202205620d7c6490ca6363c26c858720f6421c07d41ad811a0804101828f0556356a07dc06123ed028e046869f204e0a32028c043076a009402880fb00ca028c06bc0890b09028e0218025076a0144350869f0566075c0d6842301ae010c1da9187014614f42a08543050506b634f82b31b1632946a28cdf074e070451089f11422288c28a85e106da0d6c354832481f701d46678cbf1972173c1ae91f081af010c01283b501ae06b42158409230e06bc07d8d7480a3461c32a8649084235a46bd9103083a366c4718bc517421ab41c38209136e365c3eb833d0e2a41c48748d8e804b010c028869f011a0a34148820f056e00941498275077a461c0f380830b92161403a8cbd1972432403083a71fe1172603a8cc10b0b039406644239a86476c66e41ad88460fb206bc043076a359c21180d680a3010c32a864900a236446c1835d066a0ec40d683a3165d06ce03281b28537360c6c8869f23b9014614d8043230e079c0418075076a161465e8d671ad2350c03280ed06ba0e9c06f88cb17422e742088513018e35d436f853d0faa150c38181fb03fa06fc0e0816d19f23374028807c8b0b010c1da829b00c2108c2c2835d0b920e8c5cb45c980860a6c0308423076a16141ae8d47074a2e5a2c2c53d0a860ed48c38d7b1a8a0e9c06f86a7172e079c04186550c9206a40fd87090f621b94063841123761d141d0d07106790a0e25a806103ce020c350869f0566075c2e4835d040e172c2c283a119b20a5c06a8a810506104486f43a18c0a0d742c286a103ae0e9c06f8a751742284414b90c3082233cc02683a119aa06447c3460580ea32e48ed8cb08b970d746a38ce103820e9450845c983ce020c6bd8cdf1a8a070406a83a703f6288c510870908222b422c0c6e5018d108e0308043076a461c0f38083085616041ae85c90d4e144c6a983a701be2e8420880c70dca1ec43a784228b9310346cb4581812211a48db86a688571a8434f82b303ae10ac1ae85810b0a144c6a991db19d916165ce8a7b074e0a5c66c45819a8e33846cb81c10a262862215cd7b19be35146c481c1074e144c510440980ea32fc6608cb91f1e0d7430243ed881a35d214dc4091ace0d740218d690536019435083b50146350c0728049074e2e7428983ed1ae9108e18f9140882f1154868440d8a261a9a204c043053601948c386a1076a028c0728049035e0fb629e85410aba06ce27e807c835f039403081e70106035c1ae820707da1b843eb86fb0e420a0c1499097055206f40d981af01f2469a1f6c3651b26353c6e580df22310d9622a80c701c603846a342a981ca42aa06bc6a10ab235ec6a28d891b0a0e9c289854917fd028e02183b50d421954324869f089e075c06b853d0a821574263833d0145035e34f82b30d421564154835d01ae144c50c8bb517822e7453d809903ea3362154c6a10ab235ec66f8d451b12361421683a70a922f9a14dd18703ce020c03a8cbd199232fc660806101c6115406386e50f621d3c1ae81e700ea1a8465c809f074e14f42a091410aba0c9c2638cb483d309a413186510d3e15c207dc5130d5a0d92051c6a10d3e113c0eb80fb06ba024c0f483271ae2350c0518cdc83d3342c68d80a319a903ee6c28d451ace337c688842d03820c9c50440d799da354c6e580a3838210b450a409f8d42156403a8f8f199a332465c85491781024e59e8b37081e2cca021c093011a0a44012807500860f0c65b404381260234148802500ea010c1e18cc28087020c07d8093011a0a44012828d05260aa415382750caa19240f3809f07da10340b8804301460cf414d826901ae27fc6e440d78d3e18d4350844f01ae07a4204842b064e106c6b8861b1aed10262048601172107a66bc832703d10a6e3288649053507a66e7875b234a10b45b3404380ea010c66340a3812602341488025013e103401782a90d421954324833502c606440ec83b319e6028c0f4404380ea333c2308cbd00c2010a204cb83171a103c5b5409f8106079c04f435786b60d5c35487c0813f03ec8229085012602341488025051a0a4c15482a702e2027c1e1c0eb0199) (ReplayFast.packedGroup 6 0x6b4022407d802a353400a809d1b2235bc1d886550c9200947fb83371a3244946d083a3165e22ac0f5805f057a068c08e80df00fa360c375829320aa180c1de8dc880fb3fd413d9034808b299c1c28a64802b021c01281a30caa19247fb8337023a02741d881cf002a1de46a48d8d00be077c0228d6b215a09641c78d7f1aba173c14a8daf06be4152022c3ab03461de40ef805f010e047419182bb16922cbc2089055052609ec3758d7e802b009404e81cf010e068c32a86491fee0cdc08e83b10ba2104400a90ad04b20e3c0228fdf03d60e3c0d186550c923fdc19b811d076203cc080809300fa350467a83a30642410203ec1eb00be0c8403e409383d6351c6ad8cfd064206ca022c0871fee342c68981f9074e07a200ac0250caa19247fb8337013a0ec40e7801504ce011203ec0df074e3fc40638b2f0dc609ec3e38cfb0dea027a022cff7034604740499187087e06942e88411036a019404586a10ca21a7c80b81bb01e604040ed80e501561bac2b7844500fa05b402281eb02a2414c05e4045835e344200ac3b51fee1954324833d010e068c08e85d10822104c7fb81a5230e07e404581bb01e604041048d431a8233d41938203008a090c00a86c10e35082604581bb0202405c0de81eb230e3fdc0d2820901be0e9c0638ff10dbe0a4c3ea86eb0e0607dc0b78cf7052a33ea104c1a51ad233f46ad91170406404404f41f99fee342c6898d0d03c2037c1d38ff105260a543758d10839f01d46618cc1057a073a0f4d0ad00c6241c68b912f0dd1073e7fb80751982432465a8cb903d60e9c8778cb301ea05bc03a8ff7196a017c0439017037a07dc38387090f8e1ec437a86e502a6031c25a845f0a8233320d3c0df010e105c2a58fe90dbd02f60438365018e364c06f8d4e813f03d40b78150813b00940d18075013a09dc12e8cc3013a42b40128075198e32fc04f85cf199d01460288d88813f01d465c81e1010e42b40348ff7011644bc47381a70af21b1401781ba813b00947fb81a50346047403a809f0ef2330c6d08d6b1a92077c043826304d235746d58323040602f413a86eb013a0b74069809b22b636bc376857d1ff502f60438d6b017a35fc7fa85cf0e3636bc3c888e70dce368c0e7914e8127024c2e8409f804a07a404f41b58096022c3508ae083670e9482041af9a1e342c1d2831f165e09ec5334093881e06bc1908093168506be6878d0b074a0c7c5a141a580be0184687409f834604747fb808b00ea32f46638cb9196a0b1c0f083270086333c2e79073197d010e043806100ea239c66481a508aa031c37187c70e2e44d41258201040e0a4465f4025804a42b40218d35230a44bc699845d013e34ac8978d3300c634bc8568d29058601d465b90431a46078406f83a704b244347f8409f8086009403a825d196d010e01290ad2086010c04f8da11afe06bc6d785cf1b5e42b46bf8d8d00ea330c34f826104b218dc6d58d5d0562187414a8ab8835f36346a480df03ba01d466190ad071e44bc1af8d9f00c6184c30c825922cd06b612c82b08147056c087409f804a010c1da809f0ca21a7c13082590ae1027e8568075197e330465c835d074e2e5a021c02500ea028c0128075013e010c01290ad208609740f390ad232e01a403a8ccf197e11842e7835d11d22f1447182090fae1b8406381710349010e01280750146009402186170af2184c30c912f11ce42b482181e7035a360c6e182151b6e0b0c0318457018e1b7c37187d50f8e1dc43af847522760fe20d6c1e7004a185c2bc912f11ce42b4821825d034f01d465f81a519923314161845500c60efc8464043804a01d402180a384ba330a021c025008601d404fc25d198d010e01290ad00860ecc04f8d531b120d741d280a2813f45341ae86ad01460e946aa4043804a42b4473825d00ea32fc1ae809e804b009469380611a6a021c0218d2f230e34ac08e83b51a4607841d380df035a06bc8c28d3f011a118406386df0faa1ca47f89127052617dc0d3828e835f34bc693811d0caa19240d7845d082234cc1d0843c835f021c87a80df03c201847f641ad808600946958d2301be34bc1d381e1076a349c0308d35010e461c32a86491a76419406386e30f8e1c5c19a831f115a1f6207ec04f1f0d00960128d6b0086363415d80611b42020c6a481dd01be03f46d786ed018e1b7c3ea87030e5206b41d582d70c3e14f42a188df031a07f20d6cd4903ba020c6c680df1ad6018415d86ed018e1b7c3ea87291b5e0ed46d08075198636a428981ad04ce357410183ab1ff60b5c2fb8c02835b36bc6c686510c921a7c31b85a31b56187420d40fd9b1a352406f81dd076a35ac15d806101060eac0d98da901fa06d4063845d1b3e06b41038646835b01d46618da301da0aec03081ad0c3206ba0dac0df057606d436f40fd9b1a352406f83650dbe1b8c3ea87c70e521d7c07e82d68367020c22f85131fe223f45ce8c03052609ec64441af81be077403a8cc30a7a1504838854311be12d468a80f902f2054c37887d50e061ca40fc82d5037a0704149909719c906b623481dd00c2183429e857911be15048388245096a345438d80f902f21e4437c815281fb115430c86210c1a36ac2bc858d0a82367c25a907881270e1404940d78a2a1f02051cb9d1742144c028c5cf1ba900960218025230e)) (q (ReplayFast.packedGroup 6 0x122427085311f7e10f246fc4e10a620d4c2a788d988061fc2465c4e106a610f4455c77b0fd9229616c83b68fd3147435247e58a3a12aa3f1c67f0eb5052608081b88287052400d81428fc317e435847dd84760c4a3edc9a90d651f661e782148faf17c435247d58aba05c41db47cf8cc20a423e3c6610f8b1e9c23947bf8bd218ea3dac0e901611ece1e483ea8f6316fc34b47ad8cb215d23d3c3ed05411e9633e86928f471224120842a8f4308ec18b479f84760c623cdc68509b91e663428336895f12442574791846a0c623c7c5710f07194435245d985220e842ec43cb8cae15c42b7805b07960faa3bec49109591de617c83168eeb0f8c2ba476f8ace00d23b6c78b0ed71dec21e476985ce0eda3b3c46d0bc610d2387c5670e1d1d7e1af91008ebb17a435242e185c20eda3adc5bf0d210d9e88082f3219a0d9a390cb290d1d020604380810e411d663e687aa8eaf0b641d8472188da10d2021c72100860c8c786475587b215ba3a9c47d0199146e245851a8ea301843b1908b1ffa424400582448e9f149c7d880cd0e9b02240eb474580aa02ba3a1d20520060f247ca4741877e1cfe1fa873985d601ca397c0db00e50e4615e83a70f0a024c1c8472d8a42076a393c03f07ea1c9617580708e470124057472180863b0a38dc10503711c5e2f984508e270c840a8471185da18b4137470f8aca00d22ccc16302d6131c0d045938b26166432e43d38a4a1a921e8c3d307a21972384d00904891c0635383ea8dfb051437dc52503ad1bde24884aa8deb0be418946f18a4e06b2377c323051918c631886a48ddb148c35246eb8d9e0aac11241038282052408183128dd3016c1f546e78af2085236cc6d906c11b96122801307e91b8e1e38e9e8dc30c8c14586dfa01e092236ec32305151b6e2f78e988db3433488046cb878e130c74f46c5878e0faa361c6d100e51b0607f81628d7f438c3b946bda07e0a2a35cc39d07251ade368913c8d5703a422280b08d53061403846a7879a0f2c32e469d80e2402c1454647a1661aba317c4030a9918ae1e082a08c1b0134815433b82ea0a2a199c3330c9e0cea302d08707e917f63468354834b01740d245d180c23fea2e6c0611b750c4602c83108b97012c81545c980c61b0a2e3c1df207916ee22c91228b0b0af4893409f83be027a28ac06b02e112960ef91888947077c89b44a188ae4762039c05d00e501c602e8070848701841214285810a0a120d8c08303610fde03183f687eb018c1fa43f380c60fca1fdc06307f50fe603183f8848f0184123424b80c2092a122c06104890926030824882b3017c0ac415380be054a0aac05f02a9055e02f815682a3017c0a84415810e105220cc0870831028604080a0893f11b47b2430f8cc60c3a239c661094910fe33084a2887b19842504289810a0a22215c661093d108e3e787c488431f3c3c1429b8fba0a6a20ec7dd0ed5106e3e387a0882f1f1c39f44138f8e1bba208c7d522d910363ab875488131d5c3a644058eae1ce2201c79b0f3110063cd878e87db1e6c3be43c18f361dba1dec79b0e010e863df87ac871f1efc3cf43658f7e1db21afc7e90f4d0d6e3a987b486af1d4c3d2433d8ea61dd219ac7910f650c963c887a285ef1e443a142df8f621d02159c7b10e110aae3eb871085531f9434e42a18fc61a7214dc7db0d390a463f0869c80df036402e806e851f0d740f382c307210a360308d98851703e402f86ca816b022405a40b1811202c2141c0691edd0956034825484fb02341484279811a0a2a13bc08d051d0856035840082c7019c0b1416980ce05a20b5c06702d502be04480ae815b022405640b3811202ca0b3c06702cd059603381648373022c0dc420f80d6100a012c407004908261e78e9e83f301a47b3407580ea33320f4c0751995073e03a8cc6837701d466041b580ea32ca0d9c075196d06be02480e5205506b62f786a480df426c03741a58a9611ca063c7bf0e4d02f605e81c1037e391205ece5f03863a3a04ec2bd01be0e9c169409b80d61012049c7910ea1014606d914a808b0c8c8064043863e0c847594025802a1954324827d002a0e6c00a8397008a009400a86490caa0ce41cb86a10ca201440eb8043023a024c83883c10b4e0b7c173809d23da06a48f48a48812704741cb86510c920b9c13182690136168c16f80930a26027620d85fb1905024e6ba8d8919da358c6e982c1053215f485440518c92195419c82a920660052021c0150c92195419c90150d42194434f81d7008641c41e085a705be46142e78d671a8a337c6c081c10b0e21445218171081e113c51b40438d4200541cb869f0086348c69d8d29230a335c473844f1a6e15642a4842d176e09ec16c8aa6808700541cb8093008635142e7914305bd010e35081d70086144c42688db0382337c13d82d910d9010e6c48051008633b2049c015004a03ac811407d8ea61da2012c015072e0094022c2d9200d009600a8397202a0c6c01280450112039c066404580ea32e465b86a10d3e075c65881c110a605c4664844f085a28e2012c075197e32dc65c81dd0d4200942e78089199e075c65880438c26070417090211069009603a8cbd197e0b042e78043199d005603a86550c921a7c01281a31fee02741d88337023a00546638da11b22346489283a3165e01f48568d8304f6) (q (ReplayFast.packedGroup 6 0xf140b24c7d8cd21a3a63dc4910d0a1972635c5210ab118f62ee852d0c7a190431f85d30f521aba31ec52d0bba18f43154c3b8cce1a3a21cc37b08711ece2b8856f00b61eca21cc5e701320a441b2843898171a142694c0385fa04ac18b462b8a5a145a24fc62b093d30062fb85610ba52ffe1d882cd0c492f9e044808d0be210025e7c0890116074a384c70900e52f263bb878109811b6e04780890db52f1e13d8974978b045437e4bc39e0a0c8c75e4bc18cee15843e04bbd8cc20bd45db4a219d8e0c8c788452b903a14ac41248039442153a3d3c7a710052eee27d87a49207147c481496d8fd225b25dccf6b0d612ede1c5874e902f179c40b4bb58112022c37d4baf826e1e425d4c65906252e865d782a8920717ac4814b938bbe21ca157c231055d2cce28e84f50ef92ca614c82951cd92b8673082971df9240e047808908ee113a447c27b037f023448181bf0382070c74541bf920602240468e3b037e396a40bc5e11281200e277848b08791dfe3bf888f1006046c40b488f822a044c447477f8ff620e408b88488dfb1224272843c880b09ec2078f2b1d7e0c9c7844359880a1dfa14ec0890052006404586fd03a504668878b2902320d64570802902c605ac1c9829d16652e162df8694853b3f1442b8b8510ae0dbc17a829d08120d8c0d48978853b24341b78089011a0aa42ed897903520a7419f88770802228a5c2c089011619843318ce31a5a256c45181c3026e33fa14ec089011639540468ee51a5a0a741544b338052058c0b58fc511912ca608c8ae10052058c0b58b3309fe2ca2599cae1005205ac08c8b3296d70a4436386228e970e843a54b4f8f7a0a42599c7a516530e2c464411995c204641be83b31179240e044808d0116394c76a81c51d0522f61c58385115922de1bf88b28e8311743a048998ac6197241dc75f0ba91fd685986b08e9f0db410e4119a21e04621c1c8590bc222720c9c1931316179443941938bba178443a411982321a8c044808d0706220c0c98b6b10b6100611782b483272b841c183591076220c1b7865f05420aa42048193062a0bbc1b181a91131064e20083ed15c204641c9838306b220ec45688830052058c044808b0222064c09b88b70e9e147c44c88b30352122c28d87f51ca91d3e5c988bd03ea3bca1c1c3590e9e0e4c08c835915c20e0c44c474996522cca1c1c36f05ea00a40b1808f0112022c0d48e551dd20d8c3a4877b068e220c1c1851d0a3e2ed447c88f70222122c3fac42f087d0e0e044808b1caa240c76b81c51d0a064c09b8ba111f104661ac8ae10052058c0b5808901162d3c27e81931752443c1c9811907061d3c0d48b328707022c41d88ad117a06a40fa8ed68233443c5d4802902c62d3c0ca819302d613e427e84c706b22b840b6808f011201fc0458b85176e20ec3fa88b7115a06a40fa838107063a047288ed91dba37f408c845f01a240ea5dbc38b15c12ea60148163169e064c5db4b4f969e2ea45dbc8bb06861e4444b4b2996523a340e18e5c97532d3c1ac8ae117520e4c4588bb587161d3c0d4808901162cca5d4c029169e0d645708163073622c45da8ba903412ed6044808b03520e2c599cb331dad2ebe204910497530d0c41c831904c60eda5d0c0890116122c276843d1db6071472c4b4f87362d3a5cfc5a9172308d41374b6b8bc2230a5a7c08f002a00a40b186a50766176c5a7813711052d3e44c81110cbe0d645708b4f107622dc456836f0352122c15083bd0802072428c81f50a52155c45e4b4f8e9e197c1b7834711f2122c5a78b910ed52d3e2ab8529071642d244cc8bb068e23f23a7c347107d0d665b5865f0052058c5a7816b1f7a2b84010808901161d3c5c681d3022204bc44c88b7117a22cc45d848b09da10f41f683591185226632f8343111e222c44c8897091613b421e83ed113a0d66047808d0116177c2078f331dd60d641504b9d929613b44b64b998d46075a5c9c8b709da22f25c8c8f909da240a5c6c089011614840eb4883910622b41a6887a91070d1c1a18882970b240c1bf88bc970723244868b77867e228a5b5cae10052058c5a7816b1f7a022404581d3025e1e94464895b11460bd4330836b067e24341d983b706fa0b6443b821d13191b26364843c96cf0cfc43f4b4f8112022c0c981d295c30e6c5704b3b859a189a3b5c76b0fbd2cde3d3842a95c30ecc5704b339d0a071472a4b29837e070471f4ae18052058c0b58ae11f8a23b257ac52d11b52b864668347114d2b460af849109563e2c26c46d98bc2180414d87eb149108762f0827b0db1086e10d821d0cb92ad63ca854e954f161c1fc4a7b81f2286253ac08708be1042537c1330631292633786b08fcf1f9c3e44a478a4213d42488fc0948710b42148e409473189436387d08e4b1c941f9417d9c9205f4718473988ae1ce41fc4a3780ae0512518c59d04a9288e2458f7c9443100c1504a1b81ea03e47194a1980be3e6a50bc05b00692856341865c850b0ae4102829505092846232857b07e9282630f82d693ff04140b549c58986083a31ec4010fe21e341d085f90ba618f435749bd81ce02c246fc5270156076a1d4c3a911bd26de7b586ae92ef141c34b49738aae156c28f848292df14743ea4963942e0dd45cd49079352232a473c3211d69239624484e10879232e24488ca91c7) (ReplayFast.packedGroup 6 0x2d26cec64f0d21366e14883a11b2936662df86349b2f170431a4d958ac218042e94d938bc2177c52a4d91813210da528c37b06ea29426c7c09905420f0421b43d787ae0f246bcc5c10add35ce1f5857495d72bac58b8d7917e52bae6b98aea9b1b0cfc5c54d8b85ba42625b7c33f16dd36263cd8c0b02be14426c3ce891d2207047274d858ac616cc2b84d8186fa0ec26bfc4e3186135ee29888029af30cfc5bd4d77867e2e1a6bac0ef0769242e60087591acd1e5e2a787970d1d231e4638ad706d22b9a463c37106d62e5a43cc879118e242c1a188a89ae70d341a18b4496930d0c5a44d7185b20ada6b7c34715e5356e33983870d612bae5758347158d2bc66ad8af095970d1c5654d6d8c921a926b5c4fd09a535a62768c429acf16ac63e4d6589da31126b1c5630b6e16826b0c5fb0b563db26afc34d17dd3576322843c9ab70d1c5664a2586f20dc45124d5794020dd457c4d4d86fa1ac23b6cd4d091613b43b645b58b6a158c6ab4d598cde17ec3574d578cf616826aac5f90c02312a6a9c5f90c022c9a6a7c4e7183d3536245862a9a97126432e4d4989ba134c0ae8510944314dc51048c7869a0cfc4634d47823623926a2c3ed0fa630ea6a1cd05189d35062fc8f6c97f30d345fc423d87ce08f42ba4d3f8cbe198458b4d3d8bf6292269dc57f1531220627388809a730a6c3e58c3a9a6f09f401781b8965b04040a34af789da138461a4ad395ee2b4c1a38b2c9a6725641a188b49a63347435849a39356268c1a3899e86cf0dac1b348818bf614c454c4879910222841a388789a5f0dd41b489f89a5b13b45854ccb95860d1c58541a581ba0692594c66f19951d8606e876095c32ca45704a0981c6282239cc0dd0e712b4627c8ad09a57037c8144051857601422e5c0ed0b95070e1b78fd081ef03dc0e1463d8bf218f2553c465154d1c4e0f587128103178c04045bb81c216ea2c2c0df0b0933765998cdc98031774600409f80be027a693c067004e400c03490bf00292e4e2f38b929a4b161c2e44d2388da1532690c2cd07691bf608b86fc9a3f0b341db4d1b8c9a1a522dec5bd1f69346688a8001001a1c9268bc411001a0fca68ac3231a111cfe39f82469a2719642d246a981b6172205bc32302f603d401d86a902a2030405b8d118492402403846a980761be41098ffd0da6092405c86a89a1f0c8c4574d0d8cb60ce2685c0e90165027614a809c8b931cfc2e44d098406090a641c2071905287e02b814692c7258c1b4836f143d341e28e84ac830f061c6ee4d058bf617e46244d0393b234062d589d299ff33fc573834f138133fe1a68351134933f67b6883099f704347ef4cf984060b1c121472381ca1c8a67bc04b01fe06440a04cf58cba1a9c2b5c56b00692a663338a990d5d33ce2c6821499e3062406c8070839f14840e74cef841a0952676c055015933ae6f5817b1cf9257e027902a929b257c4a684e7128d257e27684e312bd32762c38c9c99cf149c0ed4ce58a4612c2215c48b0855328e1018ca299c706f40dc4ce18aaa1a9266ec06700d614f426a4cdb83da12f40a941c38082070c08f4cd98ade335e32b84b099ab008c00b81470a0604fa667c3270945333613d8f46999717ec2c44cc980d6019c32b864b09b9331e10385d0998b0b048514ad18d0a2b420e7c5ed0d49009601281ce9983009c00b85ef07d532ee2b185709973195c32584d8996f38d40ef8e3094f700341fd48218cce1aba404c1e514f51cfe00980050e7d01d666080750d0e170c65886910cf6202449288af104232ec06e8cb90c3201a465b8f1f227a1b5419285b0996f01ac30b8cb6998717a42b74cbb80d2019465d8e109953019c0328ca89983170c6588cc09977019c0328dfb1c5e0c8c65d4cc180d601a403388af19821a4433d8809124a3adc765857f1da533060a78917197f19f43484cbd822e11ca659c48908551c9e1dd8726917f01ac033849109b1202633e853e8f4b01ac03380651c5637ec25c8e2480eb01d434980750f4a032c33d867f0d2e17142428cb3101222fa3d2c7a50a7d13160bf8df080eb131403a4ca98dda32a40c18cb582ee3772654c0670dda0194652cdf102e63782376c189030a05ec73c46b38496403c0ac44c58a7e13147c44075994a019403a86b3019632a424086ed019612142f584809953019c0328cb4994b1acc0b6850b0cfa1a440658ca5195132ee2bf88be997301ac03485790c2a32dc78f8f170af63c8265bccb71ea215f47a94cb78afe161c7af4cb59d9a05ec7144cb38af2032c0358069090a185478d8f4d0b0e3d6a359c5c30d6532962df8484901301a40338ca48d67202465888af196213fc29f806900ce1acc1cc8a21070e23c2359c4df0d220ecc1be86b3123d2086035806900ce3b2c1918f168d67199431786b29013137c4108cb1100a1a4433e853f10120df4659480980d2019c510838b101132ce7e1862f8c5e1fc2658c67f0d2132b62f8823b0f5a0c4a655c06900ce0be419c4ca980ce01946548df702ee3812654c18902f63a9a653c5630b49329678d83231d991d86369876107e6001c0384ca385761742022c17b008917262e4824499430eec1f94c9f8406327616482448d871b0c3b94c918792107a644c1e1074a4072642c1e501f20562641c2c1049531fe1a68b1c8f1b0e843c643c580ce)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x406630b8634a02b481400a401d8ace007224bc685092d404e09080a2a01309f415a412783b6075c0939008854709ec151501197aa138c5eb47a9881e1ea2382c705023d06ee87981baa01f0f8424984b0a013022c01a401d8bd20072570cae11e46399c14f8ef89757023c5d54ba38cae192c2b38d8909ba04645d143d787ae400a802c38506c5400613d836099d7016c2b7418596820d244e0417399d606140b98df89647311c5918c289aa335440eb4bab879200d25d2cbab09da2e926b9c41f0aca0f242ba4a7d86ee0dac53e401d803a00cc6b94fff82a600242084f79a00600521eac3d5083d352632d83149a7f195c2ba4cc98cc634fa632c6711ef1318e1c28bb289ab137c26a8af69747192c32b8d4918c52a465d18a908d57039c3554c63999200d2528cc6314a231927fdcb5716ba13b45b24ff5890218ea7f6c6831fa619727e0cb3f1f812fce1c28b3097472e8c5f94c11878e3f8a5d1cb5317462ef46084feb8b32065a744c2f30e9d3a167448e849fd3042432e4fe78bc22cda6a5c6851a952ea65d485709fcb2a6c2768a949fc70bec17e80349fa70bfc7e94fdd80d23a62355c6170c71015602a86aa9fab1a140af8f329fa70c0401a4fd19f7e3dea763cec7139a13cc6104fc197460e2c5a94c6d8a6231b275fcebf18513efe1cb80149f67300c18b82fb00693ec63428499060219727d7c5251ed200d409484ac949334b41a68f948d6b1ad45248c870a5a323a7d4c15f06653e9e097831886cf198c1b34f9d9a5a3e547cdc34d067e2d927cacbe31ecf2f542768bda9de30e8c1d28ef09a33018c68c4b3f870e0e1459f47178a4e1c5a59cc2f305e22ce274cc067072e0cca5f8c34d14a52c5658a8bf089cb30a44ec84e5186935fe3a18e988f1735fc61245178cf2123420785371ece1e2c28b4f9382c613627c7c377150d3e1e1a18b549efb27fc0ea4d958a6e39e24d1c68713460d446ca4f7b8a421a927bcc66f18e93dc61e3809a9edf09c4306826c9ecf14dc7b34b15869a2c5251cc5f9147230ea7b3c48d1f5d2de65f8834716f13c4678891008d5f19c439986ae9ecb347c3124f618a0e1a4a67ac387216634f2673c7eb0d61318e245848d18c51e363c68f7088670f642194c09869226922b5c6810cba15a42b54c0787ba12c2399c733098119163408cf48a33191428c4bed81c21aea5b7c2bd01c63fc256ac9c915a92c465888bec96931a147e944538bd6114a591c8cb18692bbe6048b2295972bbc1a68aca95df2d245774b1196de2c42590cc0716412ee65dc87b6814f029c673442385e219e42114eeb8ce23baa7afc48d08453d6e098850509592fd62968bf49ea701ac0664f5186ee370a7a6c3d101353cce29e84d6979312245e44dbf8bc236fa203c4071fcd367e3ca87eb1b3d3c861ec8f1f846a15ca24bc4970cb93c6e333837310063c5e1d290b69e231e1c28c4f0d8d221a5c33e850a9b3f19c42988d9e9e1314c46ac4f058cde30ba77ec2d10c493bae2fc86469dbb14a473c4bfd867e2ff276bc5630ae5364e2f48d84961b17a42bb4a5f9b262c3452f4ed3803a00cc1f54ecd8c7e2cda50ac56314293b2e2e082370aed35de1ef857495f335dc57c837314c53afe75f89d89d8f13b427889d096eb19b43348b749d87159c11485749d7f13bc6234d2d960634b457e4d4f99fe2c2c4ec834b17c5268e4e489a295ef3afc57b8d4f18513afe6108c4709c630b275ac46d15f53ace32f829a9d4f139c57f4e918ac217dc2ea4ad593562b541a28af89d1f294c1b98ae69b1b12ac6c684b0963314c42968b18999314f46644e8d93fe065a586c5e716193a2627984e7139d3a164e884eb18593a0e045808903b13a060ed80e5033137f62b3821e939327241ce8dfd067e0d2c4dc49c99bfa2d4c1a089c89cfb400c2284d798bd235e273cc5f9104118f6207863c98b7141434b4aab8b523ed2554caa90bbe17842ee8aaa9577316c2f085dd15792ab655d85df0bc22ab255dcabb0bce3172736c5310ce2191a538c5e10bba29c2317c53109ce18bc4104e618cce17ec2d58fa89cbb04c40ed45a38d0609442b185b70b452fd62988bf4876b2cec1da4e598a6e208272ac5fb0b56188a717cc0906860d345a54e299d3e1692712c53109ce2a6221ac46d013210d262dcc9b0bca2aea55cc5311fa92aa65548c5b0bce2ae24dbd1010cde17ec29889b69553178c2f28aa88f1710843c54e118cd21c826c6c1310a1d35de1b88377152130266c68c0898e314dc2968c70980f35dc6034e05868e3d826fec34d06860d3c4d74df7826233626f8c4df0e43197c390496f8a0625ba6f0c567045215c26ebc5e90ac616cc2b74dd58d0219726cac34915810f5e2f483d68f5318046ca87a9149136e62f48db89ba73e9c61d4dcb85ba0ada528c48918d927ee52889ed06e627ea4f8c37106f20ddc4f84dc9822e10f26cfc6af1b3e15326e3c2a10f820fb4184843c9b8b180433786ae9b87122c59b4dc186121f026dfc373054136f61a18a689b7713b43b54db987ae107a6aec4df1ab936de29886ae9b3336647da86168edf15dc2b883e70edd36d62e0863a9b671a0c19c4db18b7e32fa5c2c67d17092cde3308b369b57045c4c94d5d9aba0c3a6d4c68502be135a6d3cfb3076d368e1a68a669b430ba40664d9f88d217d431a40b580a6) (ReplayFast.packedGroup 6 0x4140b24f43879e026a78ec75107ea174600680130ba13bde2f285e10c152d0e233845b0a991fbe2f487ee8f4b158c3d24ae9835e09aa562cae916860d345624ae9868e0d0c5744eb7859a18a274cc15f033d39fe09b83189b3b11542384d45846a36741894d3b846a17a45d44d219fc600d4091831497ff16a465845a58ad20ff42d24b6f8912138c4aecd4508790f362f482351bc23e342b88317079a016409180349153196c32784d691430df43dc8bfe912b193c1894891906e1f8243ec45903de2dba41bc37d1a411fbe17390a08f4b16dc2b8473385ce364c2e08fd88d5307e413644158bf2199c1d9837d0fc21fbc3638f6481430aec354407d877e1174031808703ca46a4883807d214e42ec20a8fb703520282212c0e308491b8602e91928d2716447c5424781da019406640b788ba0efc1f94075922e02dc03a8879110e01a41a68343048e3a644544247923e0d0c457853109be01ac034806706663bcc1be87e70b52169481a40b7816e25a443c8f88816f3f0c7bd40758a7e21e448f806700ca091c0ce80b70d261b844188f9d00e91b8627481728d271a4c4b440b780ce01940ce80b7103213cc0b940b780ce01940ce806b00d2139c0b98f9d0f4a3d3c78e8ecf1cfe34ec05b449f8bc6127a34ec0d100721a72123c023002e091c0a284bb80ce01940cf424792ba01d4123889112d2019c032834f033e2062123c95d00ea14fc49a87a50ce2247c035806900ce008c00b84e71e9e3c747678d3b09761ccc41b81bd027e06e40b68eed05161be47fe86e1048e02e4002869c906f20dc338891f09ce01a478e80671d9e01ac7a784bb0e661e9443e817503be0d348b8800300dd21f648f84e71ded20de3d28075123e019c45084e71d9e21f441b81311d6d21f644a8023037a06e477681a910f921e67e88f4300ea21e2247c0f5091e1302302c465040618127a1cf431fa2221c7b08343115e1a0c80e837d0fce16a481ac06900ca24946b0827105ce24ba7a1c91f1ec23d0c2738916a03b01a40338332900b0d0c1a788049fa33d0c4ae4fc38a62247a75bc17b100134ee2c38d3a8e673adc7e783230e653eb686e807092bb257448f4f9d8a6220627b0cf431ec13dee03a89349ec324d448f807512bb14c4296895c9d6f01a40338321063e3ada79bcf37110d3d0e33e8f4312693d6e08d84729e87221c3428f37868622ba655c68519553cd629487e69de701a40338ef18cb2192c19c4d5785f23f824c0c5c319611b2624486c90d1d256625a894d12b213844c0421b843609f2512ca251aad282615f8a0880a30c8c0284df78cfa37da38bc0ab0e2d3b2e2928f5a93f717a476549f193e227ea11ec5f304791dd62f78774845717c4115467f8cfe3d82226c05f209d0e460f0839088971134351844a8c0b161c3028c9c9d0300fc03847618e321b4c038800504891c960ba87610426129400880030e49202604188089cfb08c465d4df789f61a526e5c5e90c6d36e602c83ea9b5317a42e085709b0b140c68343ad86e60b441d64d6986de0a6a6a5c5030aad30966b48c2498bb352c64d85e318b9352e2ee85df18bd1f9e3f38c3a946f14b47e140278bd2170401383d7846a2ea2013c5e9004e0f5c05582311b950f5e0138a3710f217a42e0802707ae11dc31d82e912060332228c089011e1142640c161042a13625d1c68304a22a460b0833893473f4c6a543d7804e28dc6a780270a4e17042f483d707c637da1ebc027146e21e42f485c107ae15bc2b286590cae378413b8027146e2fd42938e7d011200d40908c811746043c0ad815d0a7614241ca8a9115e2268c79a8eed1e860d7481a8b96974704842f485c10ade2fd40828ba30a12066a5d1c5651bae085429e8ba29903192c32b84df15ee0574799474d82b60ce21ebc0270a4e1d341eb4b3f82be36a432d87988e9b022c3a643d7804e2fd42f485c11bc20f7c01a81210a4e0f5c0ea4a9198da2a4459f8f4298e3095413843d7804e2fd42f485c11bc20f7c01a81210a4e04141eb85091d0203321ebc02717ea17a42e08de107be00d40858105146e0f5c6408527072a00543524bf58bd20f9c7654a378a4e17042f482e71f5a18ec2b784451aa1009e2f485c1004e08c416e8d851fb1009e0138db9146d2c8e2b189c8946f17a43b48fd093931a0c1288e28934728dc5fa40e581ca02c243ccfdd10f1009e2f485c1004e14944d18db91f7e1a924d1c2e718e119162b283e10add009e2f485c11bc20f2c5918dd71b0a158c36282370f66009c3b48395002a3dea013c3eb005a009c7d18769072a0c0c00a86450a123e741ca89a31c5e40f45f149a393460ba413180b11d1a04444e44e2f9de23cdc1d58ef2964717a42e08b231fb636e47e84b238bd217045918fd895e338bc5784b238bd20ba42e0901c95ab15dc2b8856507d5272681e8fc11645268e56a89c9134540f681b8347069a2b0a81bcae706862d0281ac34d070a2b5a819cbdd0c022f7a818c5e907d23b2a817c92309e62042746ce8d03a540a632c864b066d31963338c64a04f166c32e4027802e009c1f549ad870a26b2362c5c10bd236142b18251163208dc3625023872e3ea2810c15f19030e5c3cc4c719fea18ec0748d5096331a0c2d2422b8ace08ac2b84a37869a2c62080c1db03ae040451b4c6d98e231b4640501d8902)) (q (ReplayFast.packedGroup 6 0x1f74887887712e224341bf898d04f6399c01c80d1011e023479587411e510abe32786590b410a0603e8d5717ce2324476910f10ee24341b685f5131a09ec2168d1d1ab509fe16c8850836b0b74157411f84a209c204bc0390b6206d41ab86d680fb01f404b88a31192443c6f3409797fe16a413f811f0b523ed42d4827f17fe0e6404b802b0116095414082cf070a37ba167cee70afe3b82140c2811135025e2d4827f012e23d208fc8cd072e00ac08c88ad0d220e2c33d867d04aa150447d8a2111f9025e44485a9196216a413f8397011e023401586910cf619f412a86170a820a0404b811f1bea0cfc79f851311750a0619f88c084ff32c4887426d811a06fc7458e7b02ea1fea0d8cbc711b5035e13d88db081e234a04bc0970afa15ec78340d58bd21cca04bcf310afe3c2a021c04300fb16a46588936808716a4021807d221e158c3da80c905da364c11a8fb5170501f64b8804300fa185c06b82cf0b6901f6044808d00fa17c411882b480fb00ac12a808d0b52098c03e8d451192263443b88ed023225c4887827b121a0dfc5e1407d819216a488782ed0bd215c432586911705010e4b8808f011201fc046808b221e010c1c187f711922634486811911da09b41bf8dff1c2a376c70e8e191be609fc13d828101aa11741df81e501f201f42c08ff9081e1bfc04b81b08707010c88785a907063ed406b89048707010c2d48fb50c2e035c6e5838281af185c015825501ae377a1c1c617130e23044c285f9070e3882167cde901ae2612136c08d0116385c6f28e0081af15fc6f6404384da16a44c788a706d20464047808d01160e145b38293059e0bd43398d4510f6096419f8691008622741c1867b04f6225c44d8ee51afa158406b487b8112023457042cfa21e023c044807f011a022c461827b1cce3ca47958ee51e463af414f80d508ba0b3c0f280f91df2113411a816d1c1621ea5b3c98f0b522d9c157885a96cf3514157833f10b1229e4c785a9114e35145b3498fa21e233488788ad0b520abc484885f04f6242404686910cf60e2c6fc890484db2634464808d0056443c48682af10ee09b412a82591b26263c16888ed06fe09ec791426da21e23242d4826d121a08d45bb42af811202341574971a21e0e4a49fc64f1a2510160158255011e02344b888e1118224fc4c2840510e1382e70588ad06822032705c33f0696201a4bdc98712f626144b8863d127d37e630b86011e5d37b630b8dec9beb0d744668def870e229a6f6c02b04aa023c707808d1bde384c2bd89849bd304640158255011a185c6f48ded1bde15fc460838b11c137be70585cf1c2537b670a85cf1c4137a60158255011e38746fa8e0f023e0c9c4604de7867e24324c5c875131609ec4754de586ba386a6efce270afa38322dac08d1c2e023c7118e270b9e26342da89848edf17bc3b74303806600c41814ddd8bde15ba3d5c22f1f4d108e2ef8663091a103c21187ab0ba5335e29183e319ae1dd26cbc5df0535349615a80e7015d32d61bd829a992315240f181fc8e8b2bf41a68bd4888b11143a24a3d84aa09aa515c049034125a61a68afe929b25344b449e789da13c44f34117947a045c500416f81c605ba514c67307160dbc3fa49a389860822151c36d0545214611885f1056d1ed611885f10ae11c3629183e309551c164d180348d9717a46cb41c1838244e2318c49101cb1a140af84d88093012407244ad80a61ed224ecf7907920052221cb330a3a13d402c84aa885b0e2c17a8360882717c473e42d38bde15da0ffc525096107ee2bf8f1c838f119469241b581a201ca0c0c25104d90526330829a823f047c78a857b1e31047e2bf857d1e9503de42b88551cc22142069c25d1ef501060768e9f005a0332012c7050082129c01280d301eb05dc0c4818d1bf1034e0128041094e1c140cf81490a3a0104048899302523f7c0eb402580821c1428e84a70aba009428e84a7036a1572012cf85002a45ec01283b68083071c0c180d30e0a0524048872d038e010424e8543073a03d40c08fb7166607fc3838413023e03dc0798165037237ba0c0c543073a034c0e38041029206047d681fe838f1c147db8b33029214740e385590aba0244396839d0a86264c0c48de9196a1b2c6f2845701a63d3c6ef81dd03f61c3419e846f084e10b46488de6838f1c140a480910e5a3edc0e381891325071e1698553038e37ac6ee817913250b4e5998ded0dc628a46f284bd1bba3d3c6ef8f851456144c6f341c7966614742a984ad092a05920e0d13f05a506d61db86a5088606d20a4c1c70292110c34f851d076e06d631881b381de120a0a4c51d0e0a07040da81bd029206cc35241b5838a1c1428e81b50d4a071c3828fb71666110c7ce85f1139602644cc4fb78a060682775ceeb18a5071e28e87050aba129c7db85f10e0a14742ae84a709ea140428181c71f3a0f8c7e14f9d838207147ce4fb7838a3eda7e1c9e3013226727dbc1b50d493e760c48cb51e9e377a0e3c51d0aba129c2ac8529038a071c3828f9d135242d27cec1b51f993e260c18cb58dda32d27bdc32d075d05be15f8fef141103d607a816e92bf00cc0188f7a8e0b257c07583b682df077c0b781c500821c140fe4f7b86061a9a7b0c08505720a547f8495f8a3a257c281855d07c63d827b2c2b905ad3d863b484829e9f) (ReplayFast.packedGroup 6 0x31c880835f1256103c2d585a9004a07640f881f3059a01fc13d82a30bae1764110861b0abe10cc2b9407f80fe21c20f9c1f304f6218a0f8c04306fe0b3c2d5892b053a00940ec81930cbe44041af80c905da07cc13d81f083e7246c207808f011a175c30e8f2483b3238443f81f300ff0b44887402591a20abc2d4802112360dfc1678427008616ac49580250326197c14e91010f0e103c0e2816d01920bb407c83831aae146c4b88119035201fc41a40258112022c0978fcb03b225c408c86a3004a101214ec37f00420e0414e812f179d0e06216887f06da2162167c2cf12550d5e1ec8ddc859f0b3c49942d18c26168a167c37f0326218c167890f11a216a402185ab06ae088432f836d04f64404148835f018e0a8c166861d0baa190c6c0821c859f010c1bf88630b56064c32f85a911ea0b441b982cf22020a4446890cd018e09ec1518f4704420d5c6ab88b286af17bc65d8928859f0d5c44441c586fe07144998bb51256246c0e9890f081e218c02182cf0cbe072c148836510860084021808f0112026421a89230d1a140c739437f808616a449985ab082624a20e2c1d3123600840b680c9011e022c5f381370802355c1768393023224ac468809501f201fc549885b106a103c1bf81a91dd103e60e2885e812b1494741407f811e023413d807f12862314207837f1e5501fe13d808f011201fc046808b05a2025445b8f22812b09ec7928ee31d763994791840b03ca03e404a838106fe11321c1c0c905da022404689571272212447c88d710ce254c04c82d104f6399214ec5b5107a0db441a41f3869a23320f8c04310b20d3442f41cd869a22220e5c1cb06f21fda0e5c83906f621620e4c1c909c613b44b041c99292139c4a741c388da15420d8c3770132046c0e641278912138c21e40bd8236361a010c91b11a200841c18888804300843c84025846a32ea010c0bd0706022404585a9004a008444f8855046a2e645d44021804a02f41c18043004202240168029003200ac04585a90b5606c40a081451732049c5f38521032608d465d857712a221c44f383d906da370a0d8c8890276210a012c111017a010c32f8029003206f41b781a9027e05045f3819303a6060c2d582a1077a070c0e58025102602643ff402583a6010c2d481c903e6009415781b0804b2f9c438886f10be158c0128f1e830721d44c581831285074e2f784508393197c0f882a1077a07220dfc0890116074c42a898b037d02f62898975008602f400c808900560084016829d024e1484289897d0a4e022c0e9813b0222197c5f388e912a620ac167887306da1e9a289c0bd003202240158021005a0a7409385270a42022c0e9813b0222010c28988d711b6237431588d28a2702f400c808900560084016829d024e149c5f385210116074c09d81110086144c4368a9310de219c315c40f0ed9144e05e8019011200ac010802d053a049c2938be7059e148404581d3027604445cc80430cbe16a41b6862b0a26204c49c87a7127918ae32f894b173a1f141ec8f8c8a2709ec1b680bd003202240158021005a0a74093852717ce0b3c021865f0ebe022405e801900560084016829d024e149c290808b173203242d485d70bea120431a429d853a02f2200cfc9221d071641f81b1921223f447b88cd023b09ec0c140d78112023420040bd8a260e0c0148019017a04fc37d40bd817a17a428980430cbe2f9c16780d7023a20f44228853106a09ec207836d0362213c88085d90f0e190431541b1811a023c5f3883510a620f413d8d830bd21fa208ec08f0116047454988730ffe217420781a91a6a3b640f987e910dd047604780890362071404c811d101623a42078e5f19d207cc3f488dc823b022404581a904f60474728882b03e61fa44be41c591a609ec4a041b1811a022c0c188d3102606a46948ed503e61fa449e4183811e0224046808b013239a4729840f035223a206bc089011a2074426893b10da02640d88e5b19be07cc4b640bd8a260e0c014801902821bec5f380bd109a21b40d881be817b144c00c80290282023c04680bd0ff620f44228853106a103c13d8e9303063bba05ec089011606fc05e81c501ae254c4a088e910e6045404c81a91c65035e06b840f15251bee44b88391116227420780bc8b6b0dec1b78be710b9144e48d80431206248c81785eb0d0e022c408884311a207cc0d48edb08a214421c1c513060a00a400c83830df606f409f80bd0b6a07142f58450838b2074409840f105502f60478089011602f437f8ed9038a395a37dc38300860224045834f0df61fea1c1c305003200a40a285130086022404581d307060d3c17087fb10561ffc447880a8dff023c044808b017a3a1a289c305008600a400c85a90a2616ac3998145069e1bfa3fbc37710691bfe044808b03a61bfc3fd47338b52010c28985ab0112022c37d8305003200a409f88430dff06fc1a7882b1052202c2b1827b0f6a1ffa228c52307c611422dac34f0085144e021834f105d10b61b5837710b90e0e1a6834f10190d5e1a68042859f205c5c98a92855f355c8874281805a3a7a021c937008600b4555821484db022404581d3011a09b46f140d185ba18da03ec5f31efd010e03e8d5700fa03440158255008601b45cf40d18b523ed42bc807d0086022404685a911da355c4648281055e))) (q (q (ReplayFast.packedGroup 6 0xf1c720400f83d6017c193800b21224354871800f0495002e004800b0d650b560ef81e1044b38c41968e3e840b02142ce8e4300c6163c72680cf019208146ec80ed0786391c71a8e3d08ae188415c829521720b540f187311c960cf43c3835f1c91081610280cf007a01cc36686cf064a0aac71e829504490c960778e47064a115c22d8e430b3a393a192ce3501de391c067903f203e00f42bc808519a60c9472187390942114425a80110da60acc2d680c105860b1471f8e4f0b2a166c2e38e3102ea12f40a88e4b06360e6429f839d0a8607f22e3c32d02d6041c7f445ad80ba171c2088e3103ba07847198e3f065a27fa192c0ef1c8e00f422885790d9a1b548128325070638e42ce85911c9e393430d85ac870708141608244806703ac6ec803d1c6a03bc72380cf03be05d44388e390066115422b88731c8a390c12a8f43063612d4038900b070500ce06780eb1bb238d44388e3902ea077c01e808519a621d4721803304aa0c6c03885c70d9a0b0c81f8e3f02ae0ca419784b51e9921d671a80eb1bb205d40ef808500ba03bc72380cf0e4a12f489c84b51c961b3436b8411067a0b1472786150c3247cc29f403380660852439ccd308aa115c22c8e451c86392c10b8f4290e3077c160804490df05b40ba81631c6121b615c82950d720702433d01f207e217418d832d1c6205ec0ab485d850607e4721857907f1136e22c84da90b333ec1cd8cd306520cbc1e8c3d10cba165c10a41a780d6481c06781a71c7a03ac6ec827905b7011471c427985b609e20d3c1a7239e39120d3c1a71c92130c74f803304f9069e02f8179034e06f469b457d896a0b2442e88590afa39341338d151c6d217638c82130646055a42cc2c90646092242ac00f0489214e3b9877120ae3ffa428c5790afe213e30a862d1c990f0e03283c28e371cb438d406f810600047198ce300dd0bae0368197105e057c0b680cf109a1b8c72183bf05d521360778e471c6a033c7208a431d021b5c19e846f0a861524424c5391c950bae1fa82eb227921161968e3f105e056c033816d0636023c06680cf1c6a20f441fd0ad1c7520f61d281e1010a0b0c2c08c89223a06f414781b91c6520d62c78610905f1fdc0d087f71bb202ec062815f02da0c6c4178e4708ae115422d8e431c8a393c3718f431c8215e42ce8e811c721b348128248905f1fdc6ec80bb018a057c0b6882b1c86118c2198e4a90570c6c66986e3041e3a7c72085790d060f4401f832b1a2238e23fbc1950fed205e15d82c11c7a32bc71d47f7902e1fdc723481782be115c22a8e431027082472247f78fee03b40d047f78342057c03380411c861f1622e87afa0b639123d3c6a7142d00de0348cd3227201c471b8037041a00fc01a86a71c811e1e0ef81dd1c6238cc0ca84c71e9d0e26070806308aa021c1348e3d0e120e243b9909103c6077c0ee8e4b1c6238cc082878706be1e66724819522251e1e30c861f0edb184c727475f865a38e2399c6190c3e1ca630a8e4e87131c2484580b7096a438c1c481e103be077471f8e311c6627fc18d832d1c723424394438987121ca61338e3687131c24031808708aa03842088729077e1c2413083891c72393c1d58ca30bfe0b5a384c2bb0d691bfe1d581fc8ddb328472080b71f0a3912218c4310b0e1d8c7fe8c9e8d8709a471e46b584c238e2228c0dd00e5038e071862108e90e2622883888d5b0a5416a4643810a331a31ac4c70a7d18ae04285d9a40e38ea2ebc58708ca422c87183f5002632722dac0e30592071a2d7cf851c81154607680cc8a6b01940768533819a008428dd0ff1c99091e22e84571c8a391c04782468a2709f471d44cf884e107a265c00100161c22028c0511c610e262658dd8866b144c504857b0c3e115c19a83f5099e1d8a19ac61f057e038c28982d506e615ec22b8063001a146c1fc876321160c9419a8773212216bc77b8475071214d485a451b801a187c15f80e30a260b541b9857b08ae018c668851b0ee61ebc84884751dee14cc3388389216d146e30f857b083616b2289c4570e561cc4845833d142210941dc83bf084e107c72242879c7a187c07184cb1c9a144c3b186d5050e2842289c57b099f0c942d644cb857e038c0e38e390c3e096c71b803d00e61b5482582d5098b0a4c14a82791c75114613082671c72181471b443d85ae10d61d58e348867154c29f44318b0e0eec23283fa885f13443568e4a885b3b1c75f442b8d62199c35a421d86da0bd410e42178996133c10b44298852381c0bd8ea88853063c262441381b24362205ccef04e510167e9879887af1674107439386e23e3a1c2c3851d3610bc7234385886210a472241f381ba1b0c0f9438382ea055a1bfc3bb14210d7e22b854b08e90b3e0af8508853b01640a341f3885236720f8c9ad135d07661c38bf2838b0dd41b48a12836b19c4782409586e60dd44f94043915610aa012c6ed1f123292010c0250bd216a41eb802100860254441418389223752010c095004200b42d481830ac6094481189c88307010c04a80250d0e009c0da89f111ea060c1c288d08307197c1a68859113a1b6444d40958ed2009203fc13b0129009648d80430cbe07141bf8193059e109c012895710ea122c0c188eb10aa0db45e78b8d022236ec4bf40259236010c1bf8193059e197c14e829106ca) (ReplayFast.packedGroup 6 0x38cc233880882ab079c71e80df00623a7c24c83ff0126135c0be81550497084c369913c83cf037472380290a29037601882150af23a7c0498e31040a223c0f38e4b098639240bc8dd9085e05540be8e3d0df2084c06e8ffd0da638e40388005049505e60d381791c6910be0188e9f03ce392c261809302aa084c0be86d30211079e4478031042a15e474f8499096a024c718820501e6334c0f6845921aa020c0058e331c72042c2cf410981be44f206ec02903ce413406e810887e31cbc002824282ab024c71880f3096a130c0be81548493132c2e641e7812638c410280f3004600a406683c3019e376471a817503be0544226821300021b4c03841099c9e167431a410781261b7a082c25501360c6c25a8c8481f747fc3708579007e07aa049ce35020e393c1f881051c6607740848e4300621b9c0498e39020a38cc04182050052008c06680cf01f6079c71f4109820e393c0148023019a033c0498e39020a38cc102858708ca10ba083c0290046033406780fb1c7e024c71c8109020e08140188cd30c2e184c2bc85930c32390c2cb8e45083e109c23d839b1c8e0c6c22b84710d7e09222cbc0290046033406780931c720414719820508ba10be4538f1c83cf3fcc2e640fb81f60a3c0828e33012638e40848107005e334c21785790b26390c28981e7040a00c4321845d20063912217c61701f50a3e0118029214903ee0118029214a393c0828e3303ce024c71c8061010608142cb86030f0a42447fe908b051e12d42178e430b0e0fec00980fa851f04147198083040a079c0498e3900c2180c3c28ffd00620a3c2c3809b1c850a3e0498e39005e09f471d8c8306360a3a301c107020a119c23284611c96390c7228fa11e85165e72785790b2e1a0c147c1051c66024c71c8205005e09f471d831f051d165e084810719a622621f8c107020a00c423384651c96390c7d08e9e851f079c030808306ba320c59e90e30c064242049c8b304a2008c01490a50b2e390c03181051c6622cc1968e3f03ce0c6c041820507e2391c22b878501260a3c1d18e3d04ae097471b8dd9007a1b82147c02f051e144a1f8c1051c6622cc1968e3f0b2e390c03181e702b605840418205004600a471a80cd074a03bc0768f7b1bb206244e389c307e240e245bc465066a3764143825f211e15ec72645979166041c0848cd3066219740b080310b2e026a459c109020e00bc66982551166390c2cfc5970b3e1972459ccd30212041c01782550b2a393c0118029019a22cc6ec833501da391a459c029004603340678cd30212041c01782550b2a393c2328579020a38cc0418205114e423a456ce4d1157096c71b48a783ba38d20a9ccdb02a6392c25a84b90a7e39242a980f105ca1c4a03dc25d01da01ec71a8e3d1c8e05dc31089d68ebf21d40a845519c8e03b471a8dd902ea44f2160c02300521542102c2c1040a393c162883e840b0b040118029005e033413e8e3b057238f431a8205114d18d617486108b2b165481342c19c720b0471d802f04f9069602f80610ebe38c206ec45b08ca11847238e431c8a023c28a4011807a223c12f8e4d004201cc82686cd0da60ba4172901f207e0acc71a818901ba38c438980111156185206ece350312223c4568e3f03c20e9406e81a503fa392c72485430c6922b619683988e2738d40ef871302a240b471f48ab8af216742508e42914f095c71b489f88b60b2c848444b9c6a39242a58469113638f429481e30ab61164447844b0fb215e42ce8e391242328a225c4691c8a227c71c859d042a0f1c2258a431829227e0438459111e018415d8ca314ea15e43b88215078e290c237489b8786008444d489d8042393244dc2691c991b3e367885384be38e2367c5790b0e1ca229ac0ed00ca1acc36182671c6e03b40d38e4304c238e436785351c9d1b3e71a820300ca3274871872b0b5b220c2ec447583ba0e167ef8e32834f069c1e783c71c8200b423a844b070a272c2c6c0650afb01ec066447580ca11d471884d1008111d60d3847501da007c815814b033511d62618432834f38d403282151d3e12d426184d11c9238c40d38e390b3a16447278e4d004215f423a85511c8d11d622d84748afb0afc367447583be017c447854b0c36214c23a41a7842a38d42be8e470b5a226c726858d1c9e0b240d3489b8b5a15f47238e350042069c15d86ce834f08542bc8e9f096a134471881df111e190c4048e3b034e38ca2d6ce351d3e134471881df096a08542bc80c5064616b22bece9f09a20194076857d1c9e33cc359457d9c6a38c40ef857c911f038471a488b84ca38da06fc0df1c69220e15c82951a5521ce15f887290f7036c89c41c181b60e8c15e81c090eb05dc71a46a79c96268c72244c5864238fa06ccdd91c7e0e9c15e80d90d4e38dc0e0c4c5038121ce30e82d68d4f052c71f82571c7a0ebc0cb83a7064226ba1fac6e31c8102e606280b900d200841df83f50af207e412a8cef1c7600bc71b82b9007a38f403986cd203e0fcc25a816b1c6200cc06643f5877e03141fa87650dae02e489e817b22f638c206ec0dd0312324224dc0690656197435381091ed2126a438c61b0c3e393412f8e3c866b09741308e3d066a393236fc3211c611b3e1e18e3c8d6739342d8c0210199106e3b9841b0b6116b636f8156864b1f6472241eb842a)) (q (ReplayFast.packedGroup 6 0x1c0c38482cd02be034c20880610d69034e480839b075d018e71a888f08d2001c0b284c909a23924725855b031a1164411881f2035003671a83891c8a034c72083c908ae018c0848709111e041400684110ee2133c23741099c6a001c2a4854b0f32392a082ce3507560e24722800701a63904032804f175608041e4845700c61c24082908b21c60fcc25a816b063609841218e38820b223c00387070ee642440fe846f124205b40c6842702ca3e4472440d388ae018c3848e35111e001c1dd8105032a099c0b281631c6e12d418d83f30ec6422c7fe90910756342447980d31c71041671a84570e12223c724854b031a0eac13081fd1c721c1c38585d720963c7416b85ff1c9d026e0f681ef044901ce039806d04be2272039c9c51c9201a46698e3d00e6026c25a84d1042e38c40be81090d9a1b5c81f833d04aa041418d8e3302ae022c06180cd02b21ccc72681550d263902039c3c71c8200fc1e78e45111e042c039406d80224132019ce3b1c7a09b471f83a703120b5418d80df00ba01b400383af107a094401989bb138e0d7471981b9037a07dc383870b082e412c0f9835484db0ae4042818905aa0c6c06f806d000e0cb4197832904da38c40cb9061075609dc01b8251105109de18d86cd0da640fc159815703fa12d42a1852f1091081671e83ab03120b5418d80df000e023413b8e3f065a0cbc19482051c6109de1288e3d050a249c12683ab03120b5402e806d06fa0af41d78277138e0a4c0cb882f20a90a16126818901be09b471f82bd04ee0a4c69582798d6e1caa136c3ab03120b5418d80df00da001c196832f065238c40cb905d20960bdc1aa81f304da081601b86cd0da640fc159828b0826338c71941f38756037c7b288830b5622b2037c25b1c9900ce4178196802338d40c482571c6e00f471a80ef1c8e01b4067800700de07e40088e3b00e2393c01986d710e238c419e85bb0b32392a037c0ef1c8e38d416a82571c6e01740678007227a1b440f98e31065a38fc1d2806f113e004472741f384ae38dc01982791c75079e4368e3a82b338f40ac86d305be16a403684df031e1a34205831b0bfa0e8c71f832d065e067434a89d882b3033c05d414d877218440678619099e11c20a5c2bb01be001c36890e3227a0fc40b6817d0636058a086ce41007e1ccc0f9832482171b5c19e84551f163904521803f03e6109430c872881bb00f415f80df038e01cc71c86cd00d21c7c14285d88177063c89e405180a23762049c05d03f233bc71d8e37010a0b0c01e903a8107376405d80c3018a024c04180d9805a023c0108e451c9a11746798e42812701a416d40839bb2020c71c853d1c6a37640ba814b0aa611e43a98e49033218542ce859b1c86117425c89cf1c8a0f5426c40838176030c0628044800f00a4011803101ba390c003846308ba115c7258e451c8e107c23c853c800f0a3c0498e31064e024c71880071c720c8c04983351c61001e0418e33021a042c0498e31040a03cc0178cd3051e001c06c8e4f0b2a056412a831b064e435206cc00701b20a3c06e8e43012638c40f38dd90e4a38d2003c0931c62001c0a6814f051e0cd602f820501e605642c082130ebd001e06c828f010638cc086810b012638c410280f3005e334c0038dd91c6a077c0f38e4f0b2a056412a831b0899079e06e83351c85001e06e8e43012638c425a80d9051e0814079802f03ce001c193c1df1c69079e0f38e4b0062021c0008e4500e2107c36b8539084e0cf42a1846e800f017c22691a9071a0c6c3b2800704aa15e425040d983ce392c14780dd1c86024c71880230052391c71a80cd03be03b46ec8175064e12d425c80d8864f037472182051a310b06042883e84bb097c72642478af229ea0f3c1591c6a0a3c0498e3103da037472184bd040a03cc0bb8a1882b300bc042851282a7161c083c7510ba20fea041c1071c7e056471e80831c72024c06e8e431c62054c1238dd91c6a3fcc2514153820e38fc7f981591c7a037c0a9410782b238f40418e39012638c4193810682b3020c71c80931c6207941028029051e0f0c0228dd8820f037c0418e39005e0564083851282b3037472180931c62008c0148457019a391c0768dd9199e38d2041c0290106033c82640d988663922041c083012638c40f2820500be068c06c81590b02084c079802f04aa0c6c3af415981ba390c049802f08c6392c12a8301021e12642a04153812638c40f28083040a03cc43a844c81b30364723828f012638c40f280dd1c8603cc0118029019a38d42a880ed0d9a376481f817502a5036612881591c7a036414780931c62079404180dd1c86017c1028457116e1e14727904b0b1e393431086b905ad056614780931c62079404180dd1c8608140ac8e4704ae22dc12e8e371c9e00446ec4159804600a40b84107812638c4041805f06ba0e4471a40d99c7e037472180931c62008c014828f020e115c0668e470aa203bc0768e350d9a38f46ec903f067605d418d80d8820f024c1478e3103ca020c02f820501e6160410981070ebd037606e8159020e38fa0accff301b9055601f888f03e611c472284271f3d037606e8e4702aa0b046ec415583ce38f40188e9f093212d410a80931c6203cc0aa84c31c9607b40ac821302f6037c2bc80931c62081466987611c72167c2ce810b1c9e) (q (ReplayFast.packedGroup 6 0x3c71f832d1c7244f4366902500a21cfa020c8511c9d003e0058e43000e05ac0b2882f0636003c71c804100a315e42c3857f109e393a020c00d019e00246ec82c71c6a0784124400f801a00246ec800702d6059402e80110af20bac4228e448017001c0b58165105e05b400680091bb21b8c00580f1109a204a005c00702ca05b40b5800d019e032c0048dd919a603bc4158e3d1d3e083c40b82bd0ad21a0c0058e38801b0144721800f1c720034718806b240e38ec02086cd204a1bba006c00d00a2390c035800f1c72001c0b5831b00821b34812828d0bb10106006807b1c8e014472180091bb2021c1fa400d80a2390c03580091bb200340078e3901be481c71d80610af2331481286cd00821324047c0bb1c9101060288e4300d6010471881e51c66022c066406180f6391c0288e43001237640068f8b021901060308e3b011a01440204085872e38fa030c07b1c8e01840288e43001a003c71c82bb0012376406f805d010a190c84885790da207ac043c03f08a101ee0288e4300d614cc0288e4300f615e41078087011e392c05fc1e31c69023e2688cb680f701ec7228e4f00a2390c0358087240e38ec2e7800f1c72081c030800d0576001c66287150e3a429c905835b0512182c30c8483084e10640d58384810f00340078e390576037c03d8e45010e00246ec806100a203ec721407b80a2390c03580091bb200340078e39240e38ec3ec85791f0a33147209025007e1b34397406180a2390c03580611c9e11843d7406180a2390c03580d90199014600380610186014403d84b502ca20bc0b54061801e38e40308e4700da003415d80091bb2037c2e4406d8b0e01b203dc05100ce1f140308e47001a003c71c82bb01be041c0a9806d8afe146c7274051801a003c71c800900a101860078e390012376400682bb08ae037c2e485790b6a185c727400f80d2416c7228061001e390a030c069019a00b40108e4d0b220852007c00f1c8e01a490380cd1c76008428d8e4f0b9e008428d8e4f1c9a00340048dd901ba22aa007c0690d66003c721800d059a096c71b80091bb200f422886d520960a1c72780df106a186403680611c7501b615c86ac80c301a4903400f8b22017a006c06d1c8e38f4030806b001e0034726826504be38dc71c807b0d9a40941c185d880f700246ec803d08a101b671e806100d6003c0068e4d0012376428d8e4f240e38ec162825f1c72081c13282451c6e409401e86cd19e238d2030c00d1c9a214c721800d1c9a0184319807b1c8a023c72083bb0a3601b4727408f8876120a03dce43001a018428d8e4f1c9a0efc036c60511150186721800f1c8e0184722806d1c76481c0048dd920fa1d9436b888f195244f2036c0611c8a390c723800d1c9a214c00780091bb241f43b18ffd19890186723806d011e413471c8e4300c21db2036c08f209a38e47238e43001a39343168e4f00c30b240048dd9111e071a007c00d1c9a00246ec800f1c72099471b807b1c86161c0368e4f0a361c440308e4680f715e402f406d801a0b9c3678e4c80c30a4c030406390de38d2030c203007a1bac228405f80d603340168214801f0974006c0091bb200840078579001a003c010857f00833d4c721400f8b6224942d8806b00d2019c2d4893f1b6616c40348e3900ce343c718400d80da38e2005c5c71c7d0026004889b1c7900260058e4700ca03b400486b280170024726802100ca15f40058e391c6a0034718817707560024726802100ca033403d87691381003671a800b1c720eac0048e4d0c42001c084800d02c60b541968e3f057a161403187311c860cf422b80e2801b042471a800b1c720eac12c8e370012393431080df02da0654724868d001a390c20d835e801b11a471a81a71c96156c22c81e30896248448e816f1c9d002e0048e4d0c4238d400382bb001638c4084800d1c86003c398833d01c616ec72584d102d61fdc0b2400f81be10f2006c2bb08ae15fc07187732116438c372400b8576037c0048e4d1c6a077c0058e4308ae07ea005ce3503be0aec03080091c9a188406f800b001a39248b2845508b21a9a006c00b1c6a077c15d80610012393431080df09b605e4725400b810e391405f8e3503be0aec06f82090fb212d42bc800b001e0c6c1cd8e3e801338d40068e3100be077c0208e47111e09a413082671c7a38e471b81770e120eac1918d090e32438c7fe821305661cac0a8810b05ae0024235878480831b0c2d4851b1c9e00347188e3501da05dc29a8e4b08ce099c71b81df00be019406f870904c238e41918d0921c618ac848400d8b52010425a800d1c8e099c28d8e371c9e034c7248195099203f472182611c8210c471c40d3801a391c02080ed01a6392c08282671c6e38d4032818d0a8e09a471e810b0e16412c2d6410b81be1bfa069ce350a6a131c06941059c6a078c72587870a6a034e0c68e48801b38d400384750019010600381650082391c0068e3503c607747258e330e3614e2020c0411c86001c0b587f7032a39240b68e350a6a392c0f18547096e09a471e80df075607f4383908b0dd901060b68e3500ca069c72581e3001a0104723400d8d86042438482cd1c6a223c2348007001a390c1d5806302da06540d381fd1c96156c381845901a608240b58e4514ea06941d788fe81a738d41d5816d03fa) (ReplayFast.packedGroup 6 0x188a0a5c14b09d613c460f414b939a138c4e7410d89b203fc7c941098b7e0422085c2f306d60c3a084c5e90ae1041e2808696820b103c3c685d281f701240cb40f586fa14a459f40f18a8a3562071c7eb0e8e1e2428c836281bf01ac60840dd84f6010206cc5d50e960d82069c70f047600fa028c23b0d460144067c7ad062d03165788aee81872f8c5b2833f161503062bd84be817f13b439040bb8e1e15ca05cc46d0c4502de2f58f7481433f8c18b409d8ae6196418b409b87ca3392049c65f169d023e2f982b6810f0f2480140858a3a1572041c4690ab501ee018801f027d000e0018e6f1cc60a54735407380e63aac0bd8e0880e706240bb8dfa80e3193432d833680df17b42f98482801701a4005406d81ea10a2031c5c107990186248870c80bb13e43be405187c20fa42548fb2808b0dec2f38d8e80831774748403f8be215d201ec27b05ea0e2c1b68360806f14946c6403386da2b72009cf7d032d004611c813d062d003e07480ac801b17c411887a4801305cc0bf818f030d001e0f88387071626ea001c0031e4e0a6477f4003853e0a5c77d4001800238c400984c5002238e40008e310012376471a8175001a033c003800304ae38dc01e80710d9a40fc7ef82e514361c4a001c0130636004471c80011c6200246ec8e3502ea000c062800d019e38f407882bf0572003c7278e3b1c86146c0fc80b90af2391439385ae8027000471880091bb238d40ba800d019e001c89e8fdf0d9a1af47194011800e0e140008e31001a00246ec8e3502ea033c12586dc801f000c15e8e3f057238ec15f8e4f057638e406280c1000238c400680cf019200246ec800719a616741418329065e3d340bd84b5006e219c366400380260024019800d01e2003c7228e350082390c0008e311bb2011471c80030d9a40fc81282090fb212d42bc88550949003e0008e310012118422f803e800738d40228e39000238c40048dd902ea003400780130082390c06780710022000c7208f8b0dc615e425a876104261292022c0011c6200246ec8175006638f400780130082390c00680cf00a238dc106825b146239347278279008901460008e31001237640ba80331c7a003c00680cf22721b5482580511c7602744368e3e80a31b5482580331c7a003c00980411c86003406781f9050616447278e4d0c3a21cc2c2839d073238fa019c01301860004718800d019e00246ec80ef1c8e014416d400f8026030c0008e31001a033c0048dd90636003c71c8e3502ea4032007c31b0082390c06180011c62003406780091bb200cc71b8e3502ea44e4007905d0d9a286c825903f02ae12d42c18e4d00ba0f5c727405d801a014472380ef1c7a38d40208e430c3a161442c8e3e80a3010472180091bb2116422d8e4b1c9e1674039403384ae38d40048dd9040a00ca022c00d019e10d44394041800238c4004845708ca118c723803f9c9e020c7254013800238c40048dd902f600fc71c82c1002500fe0008e31001a033c0048dd91c6a077c0224013800238c40068e3503be033c0048dd900ba40e2008c0091bb200fc00680cf00123764003806300e1003e0a8900b2271002e10687a68003003400082e5002238e4007902500160c6c1468e3b00020a9c71b8cf901090046005800d000200246ec82510021002e00580131c71002e003816300160024028800f203e003400080ef1c8e002c25a8457154e01041fc4013800e058c00080091bb2095c71b803d001a00246ec8001002215e40778e47001612d439c8050801f1b340068e35019e00246ec81892279000600580011c8613240048dd91c7a003c71c814b0e0e002c0008e4309a2392c2648e491c7a00246ec8e350316078c2a3810a800338f40078e390576002c25a80010d9a407c812806100da091400983f680c3002c25a80010d9a407c05b8e451c7a003c71c82bb0012376400680cf038e393c36b833d1c8e115c05083f30af20532000c0091bb238f40078e39001612d400680cf0002392c263808e80030aec23180bf001a033c0048dd900ba041c03680011c8d003e005800d019e03240048dd9000e003c0b18685065601843668037031238d2000c20b00021142030c0611c8600246ec8e3d000e003c0b1832d1c7e0af400584b5001a033c02e901f00de393403d81591c92444c72584630136345a03dc00704a2058a037c0091bb2001c0b1832d1c7e0e8c00680cf00ba096c71b806f1c92444c725846301363d8441f406f801237640c781c080c3001c00781630656002c3428cd3099a0f42007c00b0012003c028ce4309920682007c16d001a033c0048dd9001e1b3489e400fa03e002c0af816d1c7a12d40078e4b08c6014415f82b91c9e217471d40518012376471e800d019e014471f80610af2102c12d81f903ce38da030c463203e0fe2028c463203e003406780091bb201740f78411048e024a007c009000e1662005c00d019e032c06480091bb2001c669816b02ca0c6c0b6882f0016390c0078e3d00a238e41968331065638fc15e83a3006e1b4c36a82df20960d5416b80611c6e08343d38e410e4e16ac037406182da00240e08dd880a3003c0058e43001a0024028806d01e101460078e3d057600246ec800b1c86001c0b58165105e003406785c8801f002c721800702d60594417816d0636003406780091bb2))))) (q (q (q (ReplayFast.packedGroup 6 0xd7e00b8fb286bb005c7e9435b802e369a1acc0170edd0d4600b896e82e3005c0b8423f802e08fa19bc0171f05033600b80cc806b005c01a4335802e3da2199c34d19950cc608d811513490cbe1b88d2e812b025450e837b150d0cae5f18371161507960f28be0864f01d45ef429f86d20dbc50e426584ca0a5e1a78343136109966048ac284330db41b58a5283e70d34582413b86862bf2065c36d06d22a1a03ac34d160d01ae5ef8b07069a3142034c0171f01019e14f829680cb0f7410c4023804627641a28b6480470d1c1a889b0802f008c0328017101e221c1a08981115d019600b835b1f8a01d4011c209002f032c4078069002e24d4654813b069e221a00bc0cb101e24d4065806700ca008c00b8ca900da0514035850c80d324d4065880f00d20994035ccab071101a600b8023019604fc1938265019601ac03480670656200440281f31de61a1419784df09b10cae00b8023019604fc65442658196099400b8023027e32a419580170046032c132813f00ea01a4033833503e63bcc19784df1a0e0cc2197c32f00d2019c199837d070a0b9c065806b06be1a0c2d38b190bea16a467e4335900a2002195c0170046032c132813f064f032c654883084cb355c065893504ca1fe4193833706561f3419a433781960e3219ac0cb070a0cbc173882d05b21ff432f818a864f01a40328b9e84cb0e2449a424b890e3722065c335049624d406585a9070a0cbc17382d904ca0d6419b832706c60d82193c32f066a092c1ae832700e90d8e61d87cb0cbe0d8c09b807486c7255443288470bca35a446a4337866a092c19b4359870a032c132832f05b20b9c19a824b126a16a41ac8337866e01d21acc91f09da30ec3e582410f9a0d640888361863201d21acc65f11ca259c434818b10950cd606585a9126a092c25d84df18760e0c088835912221f2c1208127122d092e1b1824b123e24d406585a9070a0cbc1b082e705b209944aa88650bca0e9c4468399066a34ca1d3c24b00d6019c19b8cab0626211c45a865b0c9e0dec3368df109b10d8649a80cb0b52247c2768361066e199c34787cb0cbe0e14197884105ce0b6449788610bca35a4467436190f2247c49a84ed019616a4035806900ce01940cb811106c2121c26e85290fce0df41998f3686c3032c2d4893509da2572085c4890379032e49a80cb097503be11d85f11751032e065806900ca2e42065c32f1a4e032c077838306b2044466a8c6b0a420ecc294837d07363bcc3528cc11f9e1fac44387350ae6088408588ce81df0e9c28483611e6d032e1c2832f1a4e032c07782e7090617bc67040ef865e0e1417380ee874f092c03a439989da24421c8c5ef1ee90e3640784eb122d0e261a488ae870b0edc197433580d2019c199833506fa3cd21c1c06700ca065a1b1c4fd0975092e27c824b19b90d8629e833486bf20c44168d61104d0cae195868e86bb25644a6433780ce019419b435b8a0e12ea1acc50309750cc6198881909c6205219ec65b1a0d08e62fb8238811f02ac047433b8bc22f02125c13704950cde0978196866b01ac034806703e61e6a198c4f109d6251a197cfdd065e23c449a8347115d0cbe7ee88f1115e0cfc104888686430c8418f8eb885670acc789432d8bba17dc311432b8cd619b445c4329826e1e7a193c137080103ee4ff80fa864b17bc1f1852319b109261bc824885ef149425942eb9e923d042e78f2c85b7186c3108f3c85af0d0c5b142d589fe3e5a164c099000109267ad811b04910b1e0af849a858b1a1426c8cb90ca6196c15e42c387b61bca160cf6909610af624b870485773ab476483a71d8107e623e863883cb0d3458441df83f209aa0eec1df1d5e077475141df83ca077c76f42b99ace1d6402042b386463b22153c32d04a90a967ac861d1e710a8e5398a6306822672077c0ef09090a7e25a8e85188e13a44ec429d8d46157214cc51f08ee18ec22780e705290a5e7428c34852b113c6768448851f1c3432b8774851b11b4314428b8bbe1f1a074c23105ba2c3411280e9056d0a262ee85df161d0a1e10a8cb8850b2afc501811b16690a0e7d1829c84f312443f2411784f2045c08a8113162d09e64f28995023626aa13bc4770c7509b62e187b484bb07d43cb425b958a2c42125c879117d09261ac830e8437193c32a865b0435091e1a18b06848b25a45eb4243824a04d401a42398bca3bf20b1c66f02c503462e280d0844b17a46da42178ce236da109c5e1054508462918c06841f13e4318420d8d021692105c491088508262e18d4481d303a422242078cbe34e206dc0db0e8108161b490048297052c27242038be2362a100cc2b0a6230da0fecacb164107ee02b821083ef147c2ae41f38c9a343202ec13700b907c676680be83df17c41e941ed8a0a346c76541eb87b210e20f3c2e5076d071e17387be8173178c05c41c18ac6184c2d041bd8cc21daa0dcc5210fa906ae2818fba834f06a478841a58a4215720c7c3a30f79063634d8eb7076d062e1bd85e50fbd061e27d8b8482ff1b146eb417d8d0e009a0bcc51d1a9505d62f882d9213105ce2ee8a3882df2b4c0b78b51069a2e520b7c33f0686304a0b2c1651932180464d41658bf217ec64b41638ac218042c5415983c607843f3415786f602647bb82a482ab08c46c9861682a7179c65a414d9772) (ReplayFast.packedGroup 6 0x2a0a021c043045208dc118823502be002c168865f004216a412284fd03d20b147c5856f1bba1a7c0b882bd115214a40f285ab189230e46118c170196288a122c043046a002c16882990bb617bc212837d1f52095c1d882448533002c0218231046a057c16885a905320f642b7865920522d241be8399080a16ac620852d18710a661e785ab160a310461c8c23153a0a642768f50879f30f46228c271612313c550848b09da0ddc7f34399873216ac5828a9d05320ddc85a43998cbe106c32f8b27192a2adc33383770bc242da021c15f00160b4434280210b52010c34f85ef079e13f40f485731da60e6403c870106ba10a61e382c4884b10946258c3d189e1ea460d43cf80861bd42f885ef00160b441e784258b56310460b8c490c7a30e21e7c00b05a2197c6258b09187a313c60d83cf083109160f285ab03e5010e02182450ef2048c16340438b5215c400582d102be40a40f484df09fa15dc32c868706fa2d241ec84050b5634146118c39008610aa202c00b05a2197c0f290ad02ea101420dc21915421b646274405964e32545e58e89156d100611b822900690fde01085a90f4a378411b803482ff0cd40bf41718d460edc0b8855c873313f474c41fb804216a42b9809d0aca159c1f9417f84863612005c17f00160fdc2d485e9203217a428e81fb004216a46f083350ed219141cc41fb80360fa40fd835887ef0be400543998042158c1fb8398853331242f08a9c83f716a432280210ade195c328864b03f505fe34380270bd216a4074800b0d0e009c0bf85e90b520a647ec43898536365c2f08a92821f297c1a6810e85330ba4200417f9bae05fc1ef8d930b5217a417c863b1656158c212874305310be6010847d0199047e73b8e2b1d9e1a74776400b8bd2047c00582458b52378401082f9046a3e342b883170aca0fcc6dc400b8016101467f410f97a6177c5ef406b8d0a3202005c687004e16a42f48de1001619140109031006a056c19a824306ba405c087400b87121a1c005811f0bd216a41e58431048a2bdc035424582be03940f48433042901ae005811f08361a1c013824507120cbc333816d06361a1c1a68afd15f62c0c2148aff03c2177c03544298712057c21442458cce0e2432f85a9085e28745ea8bdb17ba2b9c0af80c1048910ce1e38cc2871300842d482f9071110c6343800b023e106c01386870a12057c26f84298cce17a42d483cb0d0e197c197842f069a2bec5818b050852330c3da842514a60f1c2f38d890a523c6a214d029160e0df43008428885f0cbc5e98a1d17aa2b9c08d842f19861ed41ec8a870bce1f1a217d02920662f7c1be84299b2e339a212c5e919861ba42b8441b8bd216a41ffc2e703ce3fd21fec491042a03921acc0210b5215dc2b883e907190c4601085a906210ce630b87ee862300d41c683df19850b1e01085a90aee0f7c1ac428797e22a1a129c0210b5219141f183250ade159c121406189f201820f4c565050d047e0058021023e185c365411f88f60332005c687004e17a401085a90d06375c6c9856300b6002c08f82c70a1e3a1418886451c52094c12c81e907fd0c4608f817e858f016c2b18683004216a416386451c520d741298035066a028e121901701450b1e02d85630d0600842d48ed307d6142457b83c7194e09640f48311058e067208fc3fd00171a1c2028dd71b26016c2b185e9004216a4005811f06721914248841b0731002e2028dd71b26016c01083df06ba002c20dc3970939002e2b18683004216a400543fd9bae158c2d483df13910fe6220875c86731a0c1f583cb0a220ff429e84d2801728547d8800b07f20ce20f9c1f317b910662ef840f1b35030629880c0882f0d3458d4413874a153a208c6670fe9102e6ba8480880b00841ad4401804203321ffc33507310dfe3d187ea83c314c432f9101054242dc4018f6b0f020fb40f0837f042d0fee1ec8cb286ff049c2448cb3091e12fc26081511f320dfa1f9c13d07e50fe632b84cd163107ee0fd84b0823f09447d483970b520b9c08f80210b190fde1cb8f7887eb31fc5fd41578bce055a1f9c12b00690fc6180874c81831a24346811b091223943bb8f6b0f020304410432f865e28741bc8ae687cb2d041b88ac287270e4c74743dd9a5a0d0c7fd40838a52020a1edca2f06f62a721ebca2f06f22c12071c36f071628dc29681a901c50f566288bbd1545073e17e81ce84ef17ac13b43d38a3a0f4a13cc4f504f10f4e27a855683ef11dc0fb41cf8a421cb40e780b7095a01247f5855884030804296853718590f4616c8ae91ae104ee09d8b56866706a45d041b9971a06e20ecc1d9168207641c58b9684330f3c10c8ad6853f36f45294185869e275a011c023030a2f8a0e2c1c5053e2e5a061c33301850f3e1b5837714ed0f3609885250a06076c2ae805505ed0f261e4833f069626c21e4cac3068a2692199c333206d0f0e1a18ae6877f0b3404740cb81962e5c1b98a7687770cc46d542c186f20dec52940b381ce02ca00bc01705810b1600b82c4857b005c15e41fb802e07ea121c017048506e600b81b88773005c6d04051802e014205dc0170175028600b80a081a7005c0694063802e018a1d5c0170ad50e9e00b84048733005c7f6438d802e1c3a1c4c01707990e1600b8d208707005c5d54363802e3eba1b0c0171fc5)) (q (ReplayFast.packedGroup 6 0x5c60b881ce84cb3a340f380b08467303c5f58c0508323032116c2ad1379069e2468537034d068e1198a6e827704ec27684f31365067e56684ed158d03fe0d080ff033d0616334822c827726d42788b7281df03bc1a18d6e81df2d341a68ace81470b9c1398cef04e10246048837306d22992048cb2f06da299a02ac34d168d01166d18a4c808716a405180ef0086099402a80a30d0e01141fe8184808b099402181a3012216ac1638265014604ec60d80a304ca16a47f086591e420112048c04304ca0bcc32f8c49153a0f6c1548409012106161a482c48123015432f809105ea33343a789a917b904ee11a813b0309099605185a91a75093e3438022845b19ac3368b7e82770bf47f040a3808608b409d80a282bb05740f440e98bda03a2116c00b0d0e1da406141a3945e16ac51940d98716036209dc04306860152048cbb10b562eb202ac00b16be16ac5b14043801a0154021813a80ab0c1409d83d700aa093c09d800b079a099202ac22d05e6197c10c82910d8e44047b58055027616a41ff82f680ab093c2d4813b001608b41ff82f316c62d54561809100aa0992048c65f14d20ddc15083c116c214945ae8b3104f60d9c0d181d716b602442078766849f04ec1eb865f045a0bcc14291011ed60be409d824f00160d0c1328b0716123b740bc42f98b5204ec11683ff0cbe0a1417982910d8e44047b5824f05ef19b41a18b0716062c2457d85f90fc20df41cc424f8b5204ec005822d07fe0bcc32f8b6114d22d8c5038b5506f60e2415087eb07820f5c1278b5d1cf214a40bc8264849f02643b3840f16b508b609d8dd707d200846c9824f045a16a42f486450761093e343800b01860be41a841ab83562a4c2ef8a9e835717842f38c1880ab16a402a81ab0c8a12541fb40438ac6008411a804307d20f841af836107e6087e1279007043d0156281813100aa0bda1ffc563006d0ff611a8fa687af00840218791079f3f841dac3e105f60fca07dc5251f7a04c40ed80fb03a90be62d482e705f21efa1d8c36107e60c521cdc39b08150d4609d85a90ac600dc14fc5e907fd070633386b08277003414f8235053e16a476b813b00420c4c18c889500b2037c0e04045989e197c022840f1879015614e80550e590a7e14f830485e70bcc62785e115410bce2ee85e5153d0a7e10c813b00160a7c1a88b071612178433382f286a3002c1a18b6116c617841a1866716c20bce32f829b0fd626a43f04285858227cc1bb89fc848f0d0c5ad41cf94c20db4571413b9b2608d409d41bb968e0d34564413b801640f46c9800b05c206ec11a813a83771a346c982351bae16a417387bf08d21fbc2fa822107b21a1c013800b0376091c00581cf06862bfc3178b02848f09dc0e782f3050a091a179c34314bd06ee1708d930442375c1ec8687004e002c11a87ef05ce17d40dd81cf048e0a142f0834314b6296452780e313d90a1632f82f3050a0d441b7836b13d90d461a18dc314b10bce17983510686293a1a8c37b06ee27e2179c3431b862b6a0e7c1cf05e506ee2d486811b26375c02d827707d608344af8259037612720e7c65f039d0bce59e8b0705e628320e7c3510bc2073a1a8c35114c9073e0e7828506a329344f782f385e60922142c36d04f62cdc320883a839f2afc532828506ee1f1a0dbc1b7025e3e9c32a81ce860b002c81e406f80de1562163c5ab15410b1668189d6857b0f7c6ee428985122c1a12bc563194e0f1c71441fb893201aa0c2c5ef058d00de1f18ddc801700dc0058d5705a2028e58485ab1609010e11a81fa806f0d3c0c280a30b56010c2d4803707c60f845918c2f182e095c1b58bac84af178c32f91011ed616ac6828e59187100de0c280a30b560c14021800b0d0e197c01083b104ae0af44e982c506a200da12bc02105a230bc4e98d0507ae095c73682c5188208dc114851d0a060cd425543b18b5217bc1298ddd0ac6340a0c2c0a30b56010c00582d10b520d3c0c289d281470d3c05143518926078624a840081470af40f0800b13ae002c18280430762313c61980a307c6306c0f285df00161804021865f00420d4462282170fd60a6c1b58bb08147002c1d88c4f00861a1c32f8021058a08c411b822915420cd41bb8037014617bc60d841918790ec600582bd189500de0d5803681470b141148021046e0cd42d4864506ba028c20042c5804216a42b985770cae15942b386a3048612c20f0c043001616a44eb818589f22b441fe86a30c89010e02182bd058a002c0c28043808607841b585ab060a2eb4006821883c3010c15e81e0873311b41da41e18b56199c6828c490bba197c1a6829b17ba1fac6a683b281832fac2f38a8e80870d3c021837706e2002c55088a517c1010e00582bd00860304613800b03c2138c61941e18732002c3338c33189e12242b083b11836177c0f043b1801617bc28f85a90762178455087830f690ec624484e303c22cdc2af87548183002c0608c2683c3197c6e340c18016010c63782bd0732002c3338305063631146198c4f03c203042f085df14662a8460d80ab04fe07921ccc00b18950af600582d08087002c1688043057a0b162d58d5716090af60058043030b355c5844043869e002c1688185008634020c2c00b0086061214cca5d06da2b7a12bc5dd0bc63162122c37706d629fa0b8c37706d6) (ReplayFast.packedGroup 6 0xc6418983d90172044417787df22021dec8668095087e122c5ad4063849e005481e88b100c50116022824f042240f2057c5dd06a102565a28a0b166a2dc40d482048123074c66b8775024a04d41c6404581f200541278687008a02547fd80af049e03e402280a1002a024402180cf0e42031433480031711033e2f08a7110b6018a062c5ef03e21c841ec863f037a044411a80ce815f093c07c8045014200540488095008629b409985e1025e1c82022c0f9002a010c34380d3018a0ae45758123015e03bc2f0804481df1c840f8866907b203bc2b185b71bb902be34380af001a05bc07785dd1c21048e00a83e481a703e400a824f00861a1c03080d3018a06ec33584e70e4217842ee816f015e0112069c3e30a46034c1c981310e2e403c80140f9802a1a1c0918ffb01f104ce3438ffa81f3005407c903d02660be402187210cd200540018b5e8267005409180f9207a08ec656831907b204440998b7305162da2099ccad07b22f9c00a824f026617742ef806316d904ce021872103e204be0018b7481f3005412780f9012302e43d5809081f3048c00a8043072604bc0998ac5001a03e407787bb0f9a31f2099c12f033e13b41b88b44825f2d2c1b88acc8247093c5d7903c81f31a1c057800d02de0d7c07740d381360ca41ba8ac106f2281205cc2db0305026e163821e812b074c09b809a802b0d1c00a8bde80bb11b42f180b90386348c3148b43057e078c7dc4015868e0052028c08d01120ad200ad03d01a6030c00a83990006197c5f08d05143a28a45cb40158186034c04a824f00a2005481e805d0cda010c07c8f670e4217841b040f989fa07da069c24f002a40f4050cbe704760284099812301a60f7c1d840a1847617cc18b80a10cb235da050c23b17ce0c5c050865904790176291805c815f0034118807f85ba080c2e086a8802b0d1c021807f01f200543368aa9015e197c8808f6b05220e3c00182330fc20c7c0b18bdc815f0144057807f049e005404a84fd0a4204bc39681d500923fdc0cc40f9868e093c057801500fe06dc07c806280ff0d1c1e14015868e0054028824f015e197c0e2903d17ce08ec03f837305361fac656833706260c645f08db90c9e0f1c76e8d6a80ff02bc127903d07fa01fa0e2c1c5049e1eac81e4015815e014413c85f107c2107c3f48395002902be1a380af0d0e3e5417182fd049e014405780950712137c32f834305220d945738137095e0f6415b8a1c85fb0d1c057824f00a23ef47b342e3868e40f405786871f2a0ca412742b98d0e03142768aea815f0d1c3368043015e0e2415c80950e410ae612783fd015e0e243368043055b0e4c39040af849e0ab419480af0cda010c32f868f05fa1f2a156c66d00861a1c156832f015f093c3d5866d00861a1c34787cb118e02bc75942ad8e4202be2ef825a80a30d1c028407f80fe02ba11fcaff09c62bf20a4c5e114c1014633680c300a20ab481e823f049e404400180430cbe1a3c3e582fd07320ae404a8148847f093c281851d026e0044683900f0966196c24a83e301f208fc18b42ad855a093c02883c3046a018c17b8019005a240c1f542ad855a0f0a15bca8717b22f4c2078d90816f17041dc8276815f17b43cf822f05ba1f7405b8133056e0b8c05742ad80a208441274051818619b41278043207a01447b1865f0d1e1f2c17e8095055a17841cc836190be018a17ec24117ce08ec656831306320f6417e82fb022204cc01a847307be258c6cb8be480a340f4061866d049e010c09b801100a20254156406380c608d432c8da880a300442f0838910be026a008c05117ce08ec00887a1201e0fa41b042b986ce2de415c8bee8187093c34383fd0185026e04d831487630d841894139827204a41c642e38bda0b8c10d82b086eb0dd41b889f6875717742fc81731a8239e443e8622873317842ee8a8e871317842ef8a8886e717741b4c5df17d50d9e5cd827b15150d7e2fb80b884732d7c534823916c50cc619883bb13f90d462ef8b6c860b0a6c17cc5e10bbe29aa17bc5c116190b6e1ba836914050b1e1ba837313dd004660180d3007e196400840e98b8203a20f4c56303d106de7e581b684a717bc12940d18bda0342162c6a11aa10af62b282bc83e313b40f841058bbe041215dcfe5154501465f3805081a72f9c06940cb8b6e0ffa02cc79100b2040a001c003001a032a152c5b71dad087e502837b14cd060e597836f1409059e2f7857081bf09041fd4003801a000a03fc6550fb9000e2db8563046a3c7c65d85ef000639fc44a83191b720f1c6b18d930c25000e6ab910f0b6e08d465d85ef1b26158c78f88950632000c6dc83c70c26358a001c5b7046a32ec6ab85ef1b26158c78f804318060f841f4807f01be00ac04680c905da000a06fc361043e00d203fc5b70ac63c7c1f483e1046a32ec6ab869f0bb6197c0c180df06c240bc086400398060f841f48167006a02244b8807f000603e442d87ff054a21aa156c2ad0e410436021820681bf1a0452384f509222ccc10587e5025604348878395093a037c0648119205601b43fd880710160ccc40e40df81be0eaa108c1371a92361204dc65b0422026a156ce051ec5026e17d83f301360d82154c5f90f721fac448862480d3124c03442a5829e0aea132c36d06ee2b8a0e7c2db0549004e009852704c9))) (q (q (ReplayFast.packedGroup 6 0x1c67f40158cd619a420b801480771a1c524401d80760df4019800713e2010c00e8aa9040e04cc3458aa90cbe1fd200ec2f7000e0a0c01d85e9003a01bc2e0804f04de0a9c0cb403b8066001c02c80430d0e00ec072805f149201c2094c9f1040d039606b80718cce2aa44f8872080bf1a140af84fd1fae01c402f84d880770bdc019800713e2016402183d902522aa401d815f00e2039426f8206825304a4003828300b21a1c2f4806f009e04ba094c00707b200cc02c8043025200ec0af84fd00e2039209cc15f09fa0672094c033000e01640218da9020a199c4f881ab01ae1c8201dc0d70cce1a3c3e5824113e200ec390409b8cae04e40ff40698ac20312019c3b705b200cc26f83b702de1a1c013817100b2010c554900702f614940a0902f1d0a01a43be83e907c204a41ae836301360e346fe869f164905ee0578415184905c60d981a482df0edc16c816e81370fa41f0809a82df0edc172811d019904d6248820f02be08540f483e10269058e2fc8092828304c451580e38a4a3972019c3b705b21a1c0a0802700b20b443438141004e2aa4003804300661a1c0138aa90cce081c1d9837d0d1e1f9c7b687d10a521b1c6358469031a038c132906a82830edc16c8007050a010c3b48aa9040d04be0d082cf032d04ae2db8180823315040bc407b892213e47ea406b9666082c24884f500f601ac09f40338cbe30ec3e587d10d8e0a6c019817081cb3e2c072410d84fa0ac2082c15f09fa07a2081c4fd02be066a077c65f0821030e0568fbd1349016602c910f0185038e583836b179900ce019836b06ee29f41228a8106be29e2019cb070066038c1af829881cf0b647d540e394aa0db456c40338066296a041c08314c2179c58740d39d6a2c0a041c5e30bca295202cc003010617c46b88175001a0b6402c40838006035406980070d0e039c1ee800701c6039c5548007008603bc14284df0cbe0d0c14d8b610fd617e473c808316d503be5548003000e010c5838667050a197c14d82a881cf2aa400382850219034e00180d5000e034c071c2d71611034e00380e7000e2aa4069828501c5034e142865f01de034c1a1829b0fd62d6c73c8d950a520f4c5ac40ef8cbe2c1c14d87eb160239e46ca852907a62bfa073cf8715f5038e00380e3000e197c14883650742039c2078c0101de0a941ec849f086e2a6c04c8a2c81df2c141a18b5e81cf091c58040e3960e034e1a18b60815b3a9c581403b815a034c659803a81af40441a6823e807700ec62b40d38bca11cc65989f50236295a01dc0ad0bce00ea067c4e9157102e6029822c815b02b462a85e7155d02b62f285e3154902860d4848d0209027604e8b810cea2e3a04ec6770cf231d2042c5011f8d001e6ab800680e702b4073807280ef0cb4203890a80e7185c0fc406f8b822b52036c5050f6100963068263004901a626f86f700cd009623e863a80473f7c0ea40058446001411340078412001c1fe8022800f001c01281a3045e02842f880690fba0bec13e40699a4a0ac202cc72303bd00961048024809709541374025804a012c5b28c2907aa2eca025c2af000500965d780068023323c2988c74800f001c0b1807700960044003816301da0214003816300ee0094025c23501dd00ae28e8558800f00441578395009600640148007028214740158501177615042ab402b80960abc08c802b00da20344038347106500ae008804b003200a415783950192001c0a0851d09ea1504015806f01ad00ae157804b072a0324003801900520504253802b046a0a9417b819880971e44104804b055e0e5411a83130206016432c89fb054a15d430785db00063f040b28dad1dea38840c480ce80970044012804b067a0c52025c02500221474095804b079e12aa025c65b00d10096008850100470abc0114011855e0044064839702c6046429e802502f601cc45e8af511b90096403882510161fec071881c800f0464044808b004a001c3a487fa8023012c05c804b0fba08bc3cf81a70022012e04e81b70f220abc1ca80030376058c0258cf70b9603ac081826704b2034c3d8842d1c5e04bc5a940d38006184c786842d01a605ba0ddc2af072a000c360806d000e0824216899d137e26e44f48da5043906de04e82090a21027611a8319062602740d3c6590cb60ed409a409d8632129c60182af013a170c011417b82f606240bb8df282f73a940bd8e02833f142c6d8851083330bb451e4185992614c463b41838392256c4c184e112d505be55e8c9b17a22e545de8c6882c71834815804b063104f66298c1d08da311a09bc04316dd02ee4eb89cb08da274204ec09d027a02ea09ac4ab0d4615d2099cd551a850476495890f11a2218c421811d123504be0978323063e3b12097c8e71e1d04963c58c508247061439040f986de069a077c103063100ee6598ab0807300ec01c800081a7073c7ae8f3b0c3e3d5a067c995137228a44df40c584f620ea008ccad094e004205cccad04760162057cd65184d026e1c6835d18f502562b086011b8a12dc2c440158cd219ac5fb4003802a000c5b040638cd6139c390404587461892001c01500c6093c32f903d01860114050809b14e20a6c0014045818640f400a865f008a026c18280038f72018c00a8043000608e45a04045802a018c05780c3207a011432f823b195a) (ReplayFast.packedGroup 6 0x17bc03c8035057a0f7c133857480c703140e780c500c600ec4c08163016e2c2c0138af9199230a455180dd189a2f8c62883a50db103766648be31546307451a8c5103620ef46df40c585a2018c0b1898118a626046268981186a26046648af90ce203142f28be30bf6318c3fa40c593022a8a05dc163010b26046a7406382c600ec04280630b8217a48188de10c8a05fc6a740818a1a045c0a58143010102d687880b3016a09ca057c2910c8e1fd4363852906fa15641d78469167502060b2860f1d41018e03189811575018e4c08b0b130206741688c5313023194331829107422a8c0b2864700c631d429b8c8680c72ecc06e8c508077018c01d80c516060d340f18bda80c700ec0628c4515362c0c1bb85e5069e27441688c410cd2018c2fd865f015e03bc32384df01e9018e1688c41188a2a6c1bb8c2d15361794005865f040e0a6c0758561188500ee0628063010207540e8800b1302009c6a7828703e601ec334803b00e21784193408180c603144c081e10102002c013818115fe2b9c4fe86670a620972040c0c5069a260403181e10cce1864005865f004e06040e7828717ae23cc4778bdd143a30ec2988e250f961e5c6e986070c12054c0ad406380c603144c080811612294c2f280af09e634b403d89a4815f002c10c82068103018c16880c513020d3c04089d7154201ec1bb80af01c1020632f80bb0432038427682bb174a308c2f2808101e1038600582f3040d02ee005807b1332274c1bb85e50175018e06282d10cce002c0c682190cbe018c6198c2f0bca081c14d80f080c7139c29880630fce2a643cb8dd30bca179c165815901c2116c49689310d7506365508a9711022a720adc15917d903164c08c4702b603140ea898115462c2c6268c5106ee198c33785e10c02191c0c2c52d187d056e4c08b0b018a260455181e11a9e2f8c2e08377186a198c0138a3502b606240c685e7048230740ef8d471851056e26f815b15ed03164c08b0b05a226046298aa3189a31445d985610bf60ddc2f28663018900460b28abb05360a443f583a118ca191c10b8011030a31e455980dd177d078e0e881e1839e0ce20e2c5e90b8237845fa82bd006905260e28075069a05220e8c0d50b820ce411b81d083bf07342878064839b07342b3803683ab375c2d98d9300b60746128820d06ba2e8c20041cf8d06375c2d9825104ad056e2f485c11bc240c432280350486056c0cd41cd857a090c19240bb8cbe1864103819709be019405d41c98b6e158c15e89c880eb01d40e2406580ca0a3c0f0870c806314c401841618cc2198c57e40318a9a23646ac401b803600c40b08397074d07161cc8a8d0bca303a0dac1b50fe9070e1ef83e706b906f66288213176506ee46583a511c506ce27081b2836f06ac1858906836706241cf83a8831f0dc40c741ab8a6219c44d490b683530c0454841a78bf231420d2c53b18da11fc09e80670a1e3d52035c4f5037201aa052c00709fa06e4052412d82be13f409641a3986a3bac628419d833a298c1b68ae4833b0ddc1b58a8483330dfc10b418d8f2a1fac0c6410b89123704085418f8cde17ec148818f0fe9065e2fd8b6a831b14c42098352831319c42988f171af503e60c4834f107221fc44b80f91125062640d881d101603e43fd4171839a23d20b1c1e70199030e06184f31605041617f810482bb354c583412d9fae0332075c79d0fd603aa095cc6118ce36041a940a7825a029a040c36b053501763e984030fa21b1c3e5841d01020172082c24d16910156082834300a904165768347159103c63f587b901e23952081c099081e39d2075cd59096e2ca2052c4fd02063a640528079028d029601881fa80cb124c032406f8bba105202cc56302b9007600e800d007f0164019801d1b2616dc095825104de03ac176401d803a00fc037803302c501be019800719fe00fc00e8fbd0066001c03783cd030101be0038033007e00747de80150086043c156403f8066001c67f8171007e01bc0198059000e035c082803a807f00cc003803f19fd014632583f1071900fe037801d00b2062401f86570cb2159c2f886510fae402402880a503a2404a0c4c0070066010c087817b8726081a082c15f020a13f47eb857509060a72037c033000e33fc037803300b2001c06b817b007501be00e8033000e010c343802700de231c103417d9abe2c4a0bdced309fa057c74c819b009e36e4016842882e305f400e41638be207bc6b98fbe814b17c401f8567071a029480440958bca178c544401d800e00cc67f801d006601640038171012a01bc0038043026a00540c08070812b00cc0b8800700b2007402f804302f60cbc03780150cbe0a44880838f1ed602541a68b071612058c1d187e0812b2f5c5ef809517b905ee019817100b2001c037801d00be0054021807082e300740198059000e010c09a817b065e05c40c0cf63069a02b20bdc01d0a3a17a42e0878e82e3005439080e9021d05be335866912c9050669f87e4826b13e409a405f8a3a2b44035401d800e00cc00e806f00be04e600a804301ae01c2097cbf9160d01c61978720803b03a400e405f803a001c0198043065e03a40378207007600740198059000e017c67f406f85120d340378369181d01be2f185dd17d1017e2f88105007e3b4c14181390e46402200ec01d0066)) (q (ReplayFast.packedGroup 6 0x6427e861303ee0472011c01104a216f434180050042168c2fa801902be2d247d48f7305de0df4309807b01aa375c013822107b23ccc26f8f6d0059006600882510d0616dc6538281000900460028011171a006402f80a48033001400888a5171a072c4c0861702321fbc0c9801902de03242a0802309be25ca011c0210e4100660148019028e185c044808b1146256c0b280bd10ad00464c0800500460042016c8a312b6092442b402382be02340ba807b0c2e1fbc1c08cc90046064c0168215004214f426a82068047064c4c488ed131a21dc0b28068802300144c0808d02ea0e0401086170fde064c0118cc9030600440b78720802300444c14023811a05d404481d301c60472004c007010a002400280c904a216dc2d191431edd00261578005011a05d44c0861700121fbc011806b171a04745c6877f0052006409f86db0a3e00bc2ab84690326185c044808b0a5203dc0998d86805f11a46648029003204fc0c983810042137c0df8207032600840cb89888047001404681750c2e1fbc0c989810702008401680290032008c0a284910a7a085460584df040e24da011c981000a185c3f7808d02ea064c1c0802d042a008c664842d0a7a0a846c483ed102222241258912804700a4016821503a6124429e8c0b09be00bc2928022805f25ec0c98381004206fc37d8663053624ac3dc87cb065a30ec09e4009800a26040468175070200a400c861700121fbc0a2813f0326074c5c68021034a019c1034009800a02340ba86170fde064c4c0831b00122e340178cc901f20202017c0050636260401780098032032481583c50112022c287853f00ce002408f852b103500be5c6808d02ea074c08e4005800e001200dceb51611002e2fd8198800b002c01d801b000a00bc2f884fd02be07a402287b4805f001400d8bbb0105006e031803b000a08c400e802f19fe041411885f100364024054838d1aee00d2017c2310be20b6413f80a900e20f44017826b020a0e3403c406380760014118800d00c602ec7e2813500ea04f46648be30656059462e829b018a1ee43f58627074610aa03ac231020a057c2f880750aea15dc778825f021901d603181c32041018e0ba8063020a09f2038c24d00e9011674c826904ce0984158821b169100be34281a8802b023c00e4005800a002e01d87e3004e03a2002c03b0462003405d8005114a00bc00e80910a3e035c00a801d001617c4022812f07ea17740b983bf00e101160f2800b18761f247b587cb0482007432f804502fa32cc093848907b215d42af87c3061205745798b0703820e8c0b94045801630ec3e886c70f9609043a28cb307b201dc193402f8176001433f8c530176001433f802f007622942f8800d046202dc62e8c35199201142bb85a917c6025462640b78176001433f802f007622942f8800d046230d46328cc9008a15d4169855f0b5203940928be3189a177404ac18f16150116307816518ca33241ec8f71016e049462685dd0ac230a42448b0b0656068c3e084b7060e3c02017c03b001a08c42f880050176140c0a0867f18ca00bc3318b0a805f00ec33f800d02ca038462e88a50be208c41f480ef005e0d64195829b0fea2f8c3dc8044800b260401d800d046202ec0608af7000a03ac63c8c6118e62c74005801d07ea31f404a87cb147e09047ad83d901b903ae075800b000a26040608af700760a4c61d87d10f921b1c7b5891512322bfc618834d075503ae0028981186900164c080c1007600142848231003a04f457b847f001a05943078f5881cb33245858c29065631442ee810a816f30a462884890bba0cac59b40059302030457b803b001a0014629800b18ca1a3c3e48f6b0f96090405b83d903ca03762f88ec300e902de6598b1505b204aa002c9810076003463280c10a122bdc002800b0d1e1f247b580b706fa03743ab81f281bb002c34787c91ed602dc30785fb1e12374406e807d00e2177462140dd86fa1d5a002c03b001a183c4c080c1046205940028af70a123c0c6148b0b17c6311c18681ba800b26040608af70a1200ec1188f03017605b4149831b073a0b6413f809506aa3cf4054873d0e760b7c155903f0da6001443d830d1c5a3a840c88147165a3b440ee80f302a103064c080bb007608c4048801d18a62604060803b001a319405d82310122007409e847f18ba183c0b28dcf1b9a07bc512829b0fea2f8c3dc83a30c4d030605d803b130208c404880dd003a030462940dd82ea08ac13e40c1801a319416c82310122007409e85a918ba05946c0814c816f19c41a98d3d0fc2323204ac5270156237c0eb81211fbd020e01d8d4f007f17c401f407584fa05d2031c2310be205d41e8824d04f900fe1188175215a0f4201dc03b01ba04b401d807502c6037403186870b8217a40e780271bc202dc01f823701de043c09c407582c6018c03a80e501060d3404a80c081cb018c0b1803b01ba03941e6800b01ae05ea03ac16300c601d40b180630076037407283cd01ae07240058015055903960b180dd00c6002c01d80eb003a08dc11480e501df1474281817f066a0f8425540eb82c60374031800b0076038407580758292177403a40eb81ae04a2070c50300c903760b18cff00c5024e32f829b0fd617ec69e88370125018e01d8063025a02ea062cc991916317c20c8c9a80f3) (q (ReplayFast.packedGroup 6 0x6424e80e7072d00ce05582c500f900c680a86a4803719cc01e40198aea1a7c32e4017800a0d045bd4013800a015458f8bfd1701002e19082b28013011400280190016004c33180150012005c1a1803316aa088411885e314d20ddc1db82cd0172055c50380fb16ae1f3c3ef86c70e6e1dec00d8b5d0e5a06e40888d5c8037178c021828c802f005c1d98018802f002c00c8017114a2a8a00bc00900163074022837d0bc6004c0028b650cc60ddc14d87eb0ce61f846284009800a004c00483430032011400b806f16c1005e02180098032002c0098663000a01145b280170a4e002455185e506ee0a4414d8673018e1fac01883b7188e002455185ef059a006c62687a5044206f2018c1a7015d006e0c28d58802f002c0098045146a0de400b8aa300361774628401b808a002c009801902ea09d40068c4d0cc60a441d0804118a1005e00b800b185228d4009811b06f200145b282f10bde198c022818b0e6e0c3c11087a5189a314417883790cc60cec2458c3e802f0064157800b002600543318005008a074c048825300c200ec00b80cb00ca08c426f82f3050a006c5b2809d1546314461f8a35189a0bc40c585611ebd006e0028122802f02440e983e30a46029c0988229002d00560028297000a2d941a089d88027002c00c82af000a01145618b0b069219b40098b050b56006c4fe801514a600d42f7852700ba2c0c023803107c6030c03b8b0680bb0064157801b008a00140058b0b15860d240098b05006a0ecc1c8837d1a0a183c6d74047855e2bf452985e5161616ac02f8b02806b0abc58589fd002a16ac4d28ac30cda22141ce8afb006603ec57e8035160634b402e8d66806b0edc29081b90172076c26f84fd02221b2401d401b80320abc022800b1616004c58285ab055e229452982c10bca024a009c005001600641578b0b15860d244d280450cbe003452985e500362c0c00989fd050a2b5c1998b0080270abc01a8237111208a40778afd001a0edc0dc826309fa00ec0098111026d006e00c82af00162c2c0028ac30692011400d8043055e003452985e5134a2b0c336865f0d1e1f2c65a89fd008e2bf402fc219017d011e00685b70ac600dc07d401b8a860064157800b16160014561800d14a616dc2b18349134a197c44484df1a5a02b403284911f763e9457d801b03d627f2018c5430bca2c2c32f87b90f7632d43e689fd0d1e030c696400b8b86001402286970d22137c325867d0076002c01880470fd61fc4120840300be0d0403181070dfa2d5a031c00506823c345ae85311a4600dc5aa405f8cc61a4433e803b0cca192c34b84df1f6a26c44e982f100be041c4e885311a4600dc4e5405f939a12243e1856113a9011e018800b00323ed4022805f008e274a02fcfb5000a0d045af8047935234f2018c00b00321a4433e803b0c961a5c7da82af000a01145618b05134a17ec0a78031008e017c7b58d3d07162b5a02fc229046e0abc348864b0f6a294c2f28fb5160a17ec4d2867d007619243db805f13fa079c378860d016231c4166862701a6041c290810080bf1e4c3bb80cf178a2c0c0838afc808f001430781691d6100c600c82af000a2b0c4d2803b09be08842b88b070bde2bec28b8b0080170064348867d0076192c34b84df1f6a0abc0228c5b12ee002c5828afd160617ec018819906ae006a005c6910c961ed400c82af18b605844bb86910cfa00ec3328fb5008a002c6118c21152a17ec29885e506ee191a005c9770d2219f401d864b0d2e137c7da80470bb617942b78a9d15360f6400540479f6a1a4433e803b12ee0abc62d8161008e06dc62040478d2219f401d848912ee0abc62d8161000a06dc54d837718862d7459c8bc080330114003801900be019c2e1800516820d044e0897717b619cc17886631f8a00ec298804717ba17ec78487eb00d2018c3da83930c8d018e2af864b0f861a54244806280d317745ef404780be16f4033401980be019c2e18663000a0f241b8833f12ee2d747e2803b00322d7c023800d0bca29a200cc5fb0032178c4db401991622d5400c81cd16ad019e0028f9b000a2d041a18be280c714145ea405f95ce0014561834716160f242e1805f12ee2c0a02fcae7000a2b0c1a38b0b07923f1401d85c300be1a6434d832f036607b457e405f870e3f1401d83530fe6103429885c30ce6017c529800d0f6a2c1c582864b0bba33d434a850502c1017e2f283ad216e07d40b081ed13f9011e7cb82d509be062401d4045800a011c5b18b09008a0abc5f04047808e314c00282d6808f00145b1804517c20abc58486630b861a4432587b515420ddc02389d71f8a00ec34b82f30a0e06ac6224047808e001c5844047800a0d045b14045800e0cfc584403b8076001c57f401585b208c400a403b8cc600ec617800516b20d0c61a85c30d22192c3da8a9706ee011461985fb0bca06d41c58ba6808b01143b48bd6808b001419f8b58807b00f41c58d308077001c57f800516b20d0c2de8c34806b158c2db8167003900be4c8899702ae269a008c01102762dec2778b8a805b001c6a74023800a000a00cc4890cde14c4270821703321abc3f587ed0fe20904210840311ca12fc2a78047013e0fbc1614011827626e2004c2d90462023a002c007001200144c08171126d002600480050022008c5c688a50b46) (ReplayFast.packedGroup 6 0x6007400080448007001c0058009000a006400182af0fde003c5298b070bea006c56b400b801a0022003c01900dd000600380011b6214fa003c5bf00021a5c00384ff0021001e003801305ce1f8c1ca40078bd216fc6f080130fc616e412a82e70d22192c0108d79000e00541c18017038a0c44046861702d6076400582eb1185005e2f480010b7e004c348864b0042042413182e9002e1a1c30c80b10046080400f402380260b9c3f181d8800f16fc34b8505000e008a00ac5bf0d22192c6bc8fa3002616fc348864b0212098c6bc87e305ce1a1c0008619002a111c10081d9003d004e2df80010bd218ec00980ed1fea1a44324864b07f235e2009c5bf0b7a09c40098272803f39c470f80971e8900562f48060802313dc786400f80322b0a003c007001e0d041a48011001216e4582800f068200540048b0705c2294c00f8ad6802b0194007c027002a00a41a7816d001e16dc6264015804e0014014834f02da003c2e08b950cde00b401f80150bca0ddc33185a90bf60092014c0051585009e0b685c3001d00963fa829b1141008e00380191349007e1b6804a803b186400440198032001400488b1003a0d6c033401d801217040078001000a2d742f4875b0f6201b47e2864b09be2d5c01d8d7901be367a00cc33f001217a400085c1003200743ad87b10c9619f426f8d7900760f6465982410ed2367c5ed401d801200341a182f10cc62ecc5518bb718a1006600485c106820d0c0008005003224dc4ec80671852071c0e6839a803300242e08341067e17a42de80191fb6270200cc00900da1da45ea401782aa034200ac005054500062e08000802732c467740018002001400b84fd0a0600542f480130c9615c42b787690006141c1188aad000e2be452883d909be0072009c7690bd2004c00a80170a061ecc7df8017002a17a428183cb002615bc003802107d61974002830280271da400985670aca008c00b850700ce005c2838937070a2c2a009c9fb0ac6016c2b380130079005e00c8017003e155c28e8013002a00945868db90341009600c801300ae0682010cceb0ae1006600b85570a42005428e85e915aa004c07f81a1000e287a009c017002a17a400c85c1002615c458686510cb2192c02781790e01004e2f485c104c618ec23e8231002a012400c8977240a009c1db80250026066c00280030042424a009c04d0bd217041318007003225dc00b80250aae147401383b7002a18dc2fa8259143e0a0c0148d790abe01640288003005607f412d801300ce2c1c0508ae48057292c5208a01148a28ec2118a0e804b17a42e082630c76096400c80150aaa06546709075006100662e08017002a17a40128571161a159402780fd00560faa00bc541002e089423e80cd002a061c01380e9002e089468585c1240a008400283b70005005e2e08015030e009c074920505ce0ee4059802e802b11dc023802708ee147c2f480171b261a946b686530ca2195401a8019010e005200bc4770a3e17a43528d7f006a2cac00b863a805f008c010c02110ee215c4c68945020625e200ecb371851005e23b85eb0ada16cc229805300e500562f5844f0d560a52006c231001a001403f401182da001c03b400f801e00140008b5c801f00bc157800f005e000414f8008801f00bc00b80090bde0054000800500be0b8403587ef05ce2fd431d847b001e40ac7b780a30b3a15e41ff8dd702860044038819f08763a5c6f58e951d3a00e406d4017800a2b0c00a85ef0a4e010c00e834f002e00541a78005006600dc2968b87197e2df201bc01509de149c01785ef069e00dc3bb8f6b0fb619943488076806f32f41ec87830add00ce27785310ce21bf4019824102ee2ad2019cbc90df900be00a8005005e0d2c0038ac2805f00145a0401d806e0f8c0e9809a802b00144d84001800a01a44d8806900c6264c0348001002a37dc08386910cf600744ef89dd13b61984244802f13360dec4f086d9063a0cea017c0550029007600a851f0d2219240d64015805a0abc03480150002278c016807513560bc41bc8033137e27ac4ce8673071627a48008d1d0fc10006000801d007e00b200ec055000301a44cc8001002a01a44ec400180c6109c05a80070132041c0a1804100010056343802d055e00743438014803b01a400e8033000a267c4d082f5132e197c1c5805c803b01a4031801d0d0e08c4110802d0cbe347c0174077802a2c2a00bc017162d01d6173827680d3001403a800700d20d3c561406980d200145b2807580d20d241a0806f800e2c2a035c06b06820d240038a0080d70014507834f000e27da034c063000a01ac503806b020e01a47da806e80e304540898ac680df018c1578143000a002402082e114d20b9c0518277035e0b245aa406b80c6041c03482af02863ed40028341001201044fe82e705c2028c13b8a53035e0b2457d4069800e001403283c9168101961a0834515cd018e03286910c9214840314065800a443c01640638eba0022030c5bf0085017e2df86910d2e192c33e80370a1501763a78b0680ab1a44325826c8097158430085e104f60bd406c40478bd216fc6cc40439ada1a42020c331139a289c0898afc807b00140254033806603a400440358ca6192432886550462)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34142 : (runProg 6 (evenMask 217) (s34142,get4 s34142 0) p34142).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1.H1 := by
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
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
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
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
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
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
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3914 := (m.poolC true [26] [2, 4] 0 1 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4021 := (m.poolC true [11, 47] [2] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4265 := (m.poolC true [25, 35] [2] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4479 := (m.poolC true [35, 42] [4] 0 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4501 := (m.poolC true [35, 55] [2] 0 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5894 := (m.poolC false [15] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 30] [57] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6133 := (m.poolC false [9, 30] [57] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6257 := (m.poolC false [12, 30] [57] 0 0 (by decide))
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
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6457 := (m.poolC false [20, 30] [57] 0 0 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6585 := (m.poolC false [30, 43] [57] 0 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6597 := (m.poolC false [30, 54] [57] 0 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6685 := (m.poolC false [39, 54] [57] 0 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h36 h46 h63 h64 h79 h80 h84 h87 h93 h94 h100 h103 h109 h114 h117 h127 h128
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u92 := (R u28 Z1394 28)
  have u50 := (R u114 Z2560 114)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u114 Z2996 114) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s34142 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3986,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z811,Z4950,Z811,Z811⟩,⟨(R (R Z1814 u100 100) u103 103),(R Z5627 u109 109),(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R u63 Z2836 63),Z6772,(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4262,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1041,(R (R Z5231 u93 93) u117 117),Z1041,Z1041⟩,⟨(R (R Z2078 u100 100) u103 103),(R Z5821 u109 109),(R (R Z2078 u100 100) u103 103),(R (R Z2078 u100 100) u103 103)⟩,⟨(R u121 Z3058 121),(R Z7053 u80 80),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u65 Z418 65),Z4443,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u121 Z1277 121),(R (R (R Z5355 u36 36) u100 100) u109 109),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2280,Z6136,Z2280,Z2280⟩,⟨Z3456,Z7551,Z3456,Z3456⟩⟩,⟨⟨Z557,Z4666,Z557,Z557⟩,⟨Z1555,Z5479,Z1555,Z1555⟩,⟨Z2626,Z6468,Z2626,Z2626⟩,Z3716⟩⟩,⟨⟨⟨(R u65 Z24 65),Z4022,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z864,(R Z4983 u109 109),Z864,Z864⟩,⟨(R (R (R Z1921 u103 103) u109 109) u117 117),(R (R Z5665 u36 36) u100 100),(R (R (R Z1921 u103 103) u109 109) u117 117),(R (R (R Z1921 u103 103) u109 109) u117 117)⟩,⟨Z2897,Z6855,Z2897,Z2897⟩⟩,⟨⟨Z271,Z4306,Z271,Z271⟩,⟨Z1089,(R (R Z5255 u36 36) u100 100),Z1089,Z1089⟩,⟨(R Z2159 u46 46),(R Z5894 u80 80),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u126 Z3198 126),Z7169,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z467,(R (R Z4487 u36 36) u100 100),Z467,Z467⟩,⟨(R u28 Z1347 28),(R Z5395 u109 109),(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨(R u126 Z2390 126),Z6232,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3519,Z7631,Z3519,Z3519⟩⟩,⟨⟨(R (R Z598 u80 80) u92 92),(R Z4785 u93 93),(R (R Z598 u80 80) u92 92),(R (R Z598 u80 80) u92 92)⟩,⟨Z1608,(R (R Z5517 u93 93) u117 117),Z1608,Z1608⟩,⟨Z2660,Z6580,Z2660,Z2660⟩,Z3795⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4074 u36 36) u100 100),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z917,Z5027,Z917,Z917⟩,⟨Z1961,(R (R Z5688 u36 36) u100 100),Z1961,Z1961⟩,⟨(R u57 Z2945 57),Z6893,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z314 7),Z4352,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u7 Z1141 7),Z5314,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2212,Z5988,Z2212,Z2212⟩,⟨Z3325,Z7246,Z3325,Z3325⟩⟩,⟨⟨Z488,(R Z4540 u117 117),Z488,Z488⟩,⟨(R u28 Z1397 28),(R (R Z5431 u36 36) u100 100),(R u28 Z1397 28),(R u28 Z1397 28)⟩,⟨(R (R (R (R Z2453 u79 79) u103 103) u109 109) u127 127),(R Z6296 u80 80),(R (R (R (R Z2453 u79 79) u103 103) u109 109) u127 127),(R (R (R (R Z2453 u79 79) u103 103) u109 109) u127 127)⟩,⟨Z3585,Z7785,Z3585,Z3585⟩⟩,⟨⟨Z654,(R (R Z4826 u36 36) u100 100),Z654,Z654⟩,⟨(R u1 Z1674 1),(R (R Z5559 u93 93) u109 109),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u114 (R u84 Z2705 84) 114),Z6652,(R u114 (R u84 Z2705 84) 114),(R u114 (R u84 Z2705 84) 114)⟩,Z3833⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4206 u36 36) u100 100),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z1006 84),Z5205,(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨(R u7 Z1993 7),Z5758,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6950,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4404 u93 93),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1223,(R (R Z5336 u93 93) u117 117),Z1223,Z1223⟩,⟨Z2243,Z6060,Z2243,Z2243⟩,⟨Z3384,Z7323,Z3384,Z3384⟩⟩,⟨⟨Z535,Z4596,Z535,Z535⟩,⟨(R Z1469 u61 61),(R (R (R Z5450 u36 36) u100 100) u117 117),(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨(R u57 Z2518 57),Z6380,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3647⟩,⟨⟨(R u7 Z713 7),(R Z4855 u117 117),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u114 Z1746 114),(R (R Z5595 u36 36) u100 100),(R u114 Z1746 114),(R u114 Z1746 114)⟩,⟨(R u62 Z2781 62),(R Z6733 u80 80),(R u62 Z2781 62),(R u62 Z2781 62)⟩,Z3877⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z3994 u93 93),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u1 Z828 1),Z4955,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1873,Z5636,Z1873,Z1873⟩,⟨(R u63 Z2843 63),(R Z6790 u80 80),(R u63 Z2843 63),(R u63 Z2843 63)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4268 u36 36) u100 100),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1049,Z5236,Z1049,Z1049⟩,⟨(R u57 Z2086 57),(R (R Z5832 u109 109) u117 117),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u28 Z3080 28),Z7067,(R u28 Z3080 28),(R u28 Z3080 28)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4456 u117 117),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u28 Z1291 28),(R (R Z5360 u36 36) u100 100),(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨(R Z2289 u100 100),Z6172,(R Z2289 u100 100),(R Z2289 u100 100)⟩,⟨Z3472,Z7572,Z3472,Z3472⟩⟩,⟨⟨(R u28 Z563 28),Z4704,(R u28 Z563 28),(R u28 Z563 28)⟩,⟨(R u63 Z1563 63),Z5489,(R u63 Z1563 63),(R u63 Z1563 63)⟩,⟨Z2634,Z6484,Z2634,Z2634⟩,Z3735⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4032,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u114 (R u84 Z894 84) 114),(R (R Z4993 u36 36) u100 100),(R u114 (R u84 Z894 84) 114),(R u114 (R u84 Z894 84) 114)⟩,⟨Z1925,(R (R Z5670 u36 36) u100 100),Z1925,Z1925⟩,⟨(R Z2904 u64 64),Z6875,(R Z2904 u64 64),(R Z2904 u64 64)⟩⟩,⟨⟨Z292,Z4318,Z292,Z292⟩,⟨Z1105,(R Z5264 u117 117),Z1105,Z1105⟩,⟨Z2180,Z5918,Z2180,Z2180⟩,⟨(R u63 Z3229 63),(R Z7198 u80 80),(R u63 Z3229 63),(R u63 Z3229 63)⟩⟩,⟨⟨Z473,(R (R Z4496 u36 36) u100 100),Z473,Z473⟩,⟨Z1378,(R Z5412 u117 117),Z1378,Z1378⟩,⟨Z2401,Z6248,Z2401,Z2401⟩,⟨Z3545,Z7653,Z3545,Z3545⟩⟩,⟨⟨Z609,(R Z4795 u117 117),Z609,Z609⟩,⟨(R u28 Z1618 28),(R (R (R (R Z5524 u36 36) u93 93) u100 100) u109 109),(R u28 Z1618 28),(R u28 Z1618 28)⟩,⟨Z2666,Z6592,Z2666,Z2666⟩,Z3803⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4084,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z942 u20 20),(R Z5051 u117 117),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1971,(R (R (R Z5698 u36 36) u100 100) u117 117),Z1971,Z1971⟩,⟨(R u121 Z2954 121),Z6897,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u71 Z318 71),Z4364,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u7 Z1148 7),Z5318,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2224,Z6012,Z2224,Z2224⟩,⟨Z3337,Z7263,Z3337,Z3337⟩⟩,⟨⟨Z492,Z4556,Z492,Z492⟩,⟨(R u28 Z1404 28),(R Z5435 u109 109),(R u28 Z1404 28),(R u28 Z1404 28)⟩,⟨Z2463,(R Z6316 u80 80),Z2463,Z2463⟩,⟨Z3593,Z7796,Z3593,Z3593⟩⟩,⟨⟨(R Z675 u46 46),Z4836,(R Z675 u46 46),(R Z675 u46 46)⟩,⟨(R u65 Z1692 65),(R (R Z5577 u93 93) u117 117),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2723,Z6672,Z2723,Z2723⟩,Z3858⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4218,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z1015 84),(R (R Z5210 u36 36) u100 100),(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨Z2030,Z5786,Z2030,Z2030⟩,⟨(R u57 Z3020 57),Z6976,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4408 u93 93) u117 117),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u84 Z1227 84),Z5341,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2249,Z6080,Z2249,Z2249⟩,⟨Z3390,Z7364,Z3390,Z3390⟩⟩,⟨⟨(R Z544 u79 79),Z4614,(R Z544 u79 79),(R Z544 u79 79)⟩,⟨(R u62 Z1504 62),Z5457,(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨(R u121 Z2547 121),Z6408,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3670⟩,⟨⟨(R u7 Z720 7),(R Z4899 u117 117),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u114 Z1758 114),(R Z5604 u117 117),(R u114 Z1758 114),(R u114 Z1758 114)⟩,⟨(R u126 (R u114 Z2809 114) 126),Z6743,(R u126 (R u114 Z2809 114) 126),(R u126 (R u114 Z2809 114) 126)⟩,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4004 u36 36) u100 100),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z845 65),(R Z4966 u93 93),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1885,(R Z5648 u117 117),Z1885,Z1885⟩,⟨(R (R (R Z2874 u87 87) u103 103) u117 117),Z6815,(R (R (R Z2874 u87 87) u103 103) u117 117),(R (R (R Z2874 u87 87) u103 103) u117 117)⟩⟩,⟨⟨Z247,Z4278,Z247,Z247⟩,⟨(R (R (R Z1075 u87 87) u93 93) u117 117),Z5245,(R (R (R Z1075 u87 87) u93 93) u117 117),(R (R (R Z1075 u87 87) u93 93) u117 117)⟩,⟨(R u121 Z2112 121),(R Z5847 u117 117),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R (R (R Z3119 u92 92) u122 122) u128 128),(R Z7081 u80 80),(R (R (R Z3119 u92 92) u122 122) u128 128),(R (R (R Z3119 u92 92) u122 122) u128 128)⟩⟩,⟨⟨Z440,(R (R Z4474 u36 36) u100 100),Z440,Z440⟩,⟨Z1322,Z5371,Z1322,Z1322⟩,⟨(R Z2294 u100 100),Z6188,(R Z2294 u100 100),(R Z2294 u100 100)⟩,⟨Z3489,Z7602,Z3489,Z3489⟩⟩,⟨⟨Z574,Z4735,Z574,Z574⟩,⟨Z1574,(R Z5503 u117 117),Z1574,Z1574⟩,⟨Z2649,Z6512,Z2649,Z2649⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4042,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u114 (R u84 Z903 84) 114),(R (R (R Z4998 u36 36) u100 100) u117 117),(R u114 (R u84 Z903 84) 114),(R u114 (R u84 Z903 84) 114)⟩,⟨Z1937,(R (R (R Z5676 u36 36) u100 100) u117 117),Z1937,Z1937⟩,⟨Z2920,Z6884,Z2920,Z2920⟩⟩,⟨⟨Z296,(R (R Z4324 u36 36) u100 100),Z296,Z296⟩,⟨(R Z1124 u94 94),Z5282,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R Z2187 u122 122),Z5956,(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),Z7214,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨Z479,(R (R Z4503 u36 36) u100 100),Z479,Z479⟩,⟨Z1387,(R (R (R Z5419 u36 36) u93 93) u100 100),Z1387,Z1387⟩,⟨(R u63 Z2407 63),Z6264,(R u63 Z2407 63),(R u63 Z2407 63)⟩,⟨Z3551,Z7672,Z3551,Z3551⟩⟩,⟨⟨Z621,(R (R Z4801 u36 36) u100 100),Z621,Z621⟩,⟨(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R (R Z5529 u36 36) u93 93) u100 100),(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R (R Z1654 u92 92) u94 94) u128 128)⟩,⟨(R (R (R Z2692 u20 20) u36 36) u50 50),Z6604,(R (R (R Z2692 u20 20) u36 36) u50 50),(R (R (R Z2692 u20 20) u36 36) u50 50)⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4104,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z952 84),Z5195,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1975,(R (R (R Z5703 u36 36) u100 100) u117 117),Z1975,Z1975⟩,⟨(R u121 Z2958 121),(R Z6917 u80 80),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u7 Z335 7),(R (R (R Z4376 u36 36) u93 93) u100 100),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1197,(R Z5323 u117 117),Z1197,Z1197⟩,⟨Z2233,Z6029,Z2233,Z2233⟩,⟨Z3353,Z7289,Z3353,Z3353⟩⟩,⟨⟨Z514,Z4572,Z514,Z514⟩,⟨(R u28 Z1413 28),Z5440,(R u28 Z1413 28),(R u28 Z1413 28)⟩,⟨(R (R Z2480 u46 46) u64 64),(R Z6336 u80 80),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3611,Z7830,Z3611,Z3611⟩⟩,⟨⟨Z687,(R (R Z4842 u36 36) u100 100),Z687,Z687⟩,⟨(R u65 Z1700 65),(R Z5584 u93 93),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2738,Z6700,Z2738,Z2738⟩,Z3862⟩⟩,⟨⟨⟨(R Z163 u36 36),Z4236,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R (R u84 Z1021 84) u92 92),Z5219,(R (R u84 Z1021 84) u92 92),(R (R u84 Z1021 84) u92 92)⟩,⟨(R Z2053 u36 36),Z5800,(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨(R u63 (R u57 Z3030 57) 63),Z7006,(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨(R Z386 u80 80),(R (R Z4422 u36 36) u100 100),(R Z386 u80 80),(R Z386 u80 80)⟩,⟨(R u57 Z1239 57),Z5345,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2258,Z6104,Z2258,Z2258⟩,⟨Z3422,(R Z7440 u80 80),Z3422,Z3422⟩⟩,⟨⟨Z548,(R Z4632 u109 109),Z548,Z548⟩,⟨(R u62 Z1513 62),(R Z5465 u109 109),(R u62 Z1513 62),(R u62 Z1513 62)⟩,⟨(R (R u114 Z2608 114) u122 122),Z6432,(R (R u114 Z2608 114) u122 122),(R (R u114 Z2608 114) u122 122)⟩,Z3689⟩,⟨⟨Z770,Z4924,Z770,Z770⟩,⟨Z1782,Z5614,Z1782,Z1782⟩,⟨(R u126 (R u114 Z2816 114) 126),(R Z6749 u80 80),(R u126 (R u114 Z2816 114) 126),(R u126 (R u114 Z2816 114) 126)⟩,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4014,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u65 Z853 65),(R (R Z4971 u93 93) u109 109),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1895,(R (R (R Z5659 u36 36) u100 100) u117 117),Z1895,Z1895⟩,⟨Z2878,Z6830,Z2878,Z2878⟩⟩,⟨⟨Z267,Z4288,Z267,Z267⟩,⟨Z1082,(R (R (R Z5250 u36 36) u100 100) u109 109),Z1082,Z1082⟩,⟨(R u121 Z2125 121),Z5866,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u62 Z3190 62),Z7155,(R u62 Z3190 62),(R u62 Z3190 62)⟩⟩,⟨⟨Z458,(R (R Z4479 u36 36) u100 100),Z458,Z458⟩,⟨(R (R (R Z1340 u92 92) u94 94) u122 122),(R Z5382 u109 109),(R (R (R Z1340 u92 92) u94 94) u122 122),(R (R (R Z1340 u92 92) u94 94) u122 122)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6212,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3503,Z7622,Z3503,Z3503⟩⟩,⟨⟨(R Z594 u80 80),(R (R Z4772 u36 36) u100 100),(R Z594 u80 80),(R Z594 u80 80)⟩,⟨(R (R (R Z1604 u79 79) u87 87) u127 127),(R Z5510 u93 93),(R (R (R Z1604 u79 79) u87 87) u127 127),(R (R (R Z1604 u79 79) u87 87) u127 127)⟩,⟨Z2656,Z6528,Z2656,Z2656⟩,Z3762⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4060,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z907,(R Z5008 u117 117),Z907,Z907⟩,⟨(R Z1950 u46 46),(R (R (R Z5682 u36 36) u100 100) u109 109),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R Z2928 u128 128),Z6888,(R Z2928 u128 128),(R Z2928 u128 128)⟩⟩,⟨⟨(R u7 Z305 7),Z4334,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u7 Z1132 7),(R Z5307 u117 117),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2198,(R Z5972 u80 80),Z2198,Z2198⟩,⟨Z3319,Z7225,Z3319,Z3319⟩⟩,⟨⟨Z484,Z4516,Z484,Z484⟩,⟨(R Z1391 u92 92),(R Z5424 u93 93),(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨(R (R (R Z2449 u79 79) u103 103) u109 109),Z6280,(R (R (R Z2449 u79 79) u103 103) u109 109),(R (R (R Z2449 u79 79) u103 103) u109 109)⟩,⟨Z3570,Z7723,Z3570,Z3570⟩⟩,⟨⟨(R (R Z650 u93 93) u109 109),Z4811,(R (R Z650 u93 93) u109 109),(R (R Z650 u93 93) u109 109)⟩,⟨Z1659,(R (R Z5538 u93 93) u117 117),Z1659,Z1659⟩,⟨Z2697,Z6636,Z2697,Z2697⟩,Z3827⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4192,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z999 84),(R Z5200 u109 109),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u7 Z1986 7),(R Z5743 u117 117),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2962 121),Z6928,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4390 u93 93) u109 109),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u84 Z1219 84),(R Z5329 u93 93),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2239,(R Z6044 u80 80),Z2239,Z2239⟩,⟨Z3372,(R Z7301 u80 80),Z3372,Z3372⟩⟩,⟨⟨Z519,Z4582,Z519,Z519⟩,⟨Z1455,(R (R Z5445 u36 36) u100 100),Z1455,Z1455⟩,⟨(R (R Z2504 u80 80) u128 128),Z6356,(R (R Z2504 u80 80) u128 128),(R (R Z2504 u80 80) u128 128)⟩,⟨Z3632,Z7845,Z3632,Z3632⟩⟩,⟨⟨(R Z703 u94 94),(R (R Z4847 u36 36) u100 100),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1712,(R (R (R Z5590 u36 36) u100 100) u109 109),Z1712,Z1712⟩,⟨(R Z2744 u61 61),Z6713,(R Z2744 u61 61),(R Z2744 u61 61)⟩,Z3873⟩⟩,⟨⟨⟨(R u84 Z181 84),Z4254,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z1027,(R Z5224 u93 93),Z1027,Z1027⟩,⟨Z2071,Z5814,Z2071,Z2071⟩,⟨(R u57 Z3034 57),(R Z7038 u80 80),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u1 Z398 1),Z4432,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 Z1265 121),Z5350,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2272,Z6120,Z2272,Z2272⟩,⟨Z3428,Z7503,Z3428,Z3428⟩⟩,⟨⟨Z553,(R Z4644 u109 109),Z553,Z553⟩,⟨(R u62 Z1519 62),Z5470,(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨Z2613,Z6448,Z2613,Z2613⟩,Z3708⟩,⟨⟨Z780,(R Z4938 u93 93),Z780,Z780⟩,⟨(R Z1790 u36 36),(R Z5621 u117 117),(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨(R u63 Z2827 63),Z6760,(R u63 Z2827 63),(R u63 Z2827 63)⟩,Z3974⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3988,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u1 Z814 1),(R Z4952 u93 93),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R Z1816 u100 100) u103 103),(R (R Z5628 u109 109) u117 117),(R (R Z1816 u100 100) u103 103),(R (R Z1816 u100 100) u103 103)⟩,⟨(R u63 Z2839 63),(R Z6784 u80 80),(R u63 Z2839 63),(R u63 Z2839 63)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4264,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1044,(R Z5232 u93 93),Z1044,Z1044⟩,⟨(R (R Z2079 u100 100) u103 103),(R (R Z5828 u109 109) u117 117),(R (R Z2079 u100 100) u103 103),(R (R Z2079 u100 100) u103 103)⟩,⟨(R u121 Z3059 121),Z7056,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u65 Z421 65),Z4444,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1282 u93 93),(R (R Z5356 u36 36) u100 100),(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨Z2281,Z6144,Z2281,Z2281⟩,⟨Z3469,Z7563,Z3469,Z3469⟩⟩,⟨⟨(R u28 Z558 28),Z4668,(R u28 Z558 28),(R u28 Z558 28)⟩,⟨Z1556,(R Z5483 u109 109),Z1556,Z1556⟩,⟨Z2629,Z6472,Z2629,Z2629⟩,Z3719⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4023,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z886 u20 20) u50 50),(R Z4987 u117 117),(R (R Z886 u20 20) u50 50),(R (R Z886 u20 20) u50 50)⟩,⟨(R (R Z1922 u109 109) u117 117),(R (R Z5667 u36 36) u100 100),(R (R Z1922 u109 109) u117 117),(R (R Z1922 u109 109) u117 117)⟩,⟨(R Z2899 u64 64),Z6863,(R Z2899 u64 64),(R Z2899 u64 64)⟩⟩,⟨⟨Z288,Z4308,Z288,Z288⟩,⟨Z1098,(R (R Z5256 u36 36) u100 100),Z1098,Z1098⟩,⟨(R Z2161 u46 46),Z5898,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u126 Z3207 126),Z7187,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z469,(R (R Z4488 u36 36) u100 100),Z469,Z469⟩,⟨(R u28 Z1349 28),Z5401,(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨(R u126 Z2391 126),(R Z6236 u80 80),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3521,Z7634,Z3521,Z3521⟩⟩,⟨⟨Z599,Z4786,Z599,Z599⟩,⟨(R u28 Z1611 28),(R Z5519 u93 93),(R u28 Z1611 28),(R u28 Z1611 28)⟩,⟨Z2661,Z6584,Z2661,Z2661⟩,Z3799⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4076 u36 36) u100 100),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z938 u20 20),(R Z5031 u109 109),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1962,(R (R (R Z5689 u36 36) u100 100) u117 117),Z1962,Z1962⟩,⟨(R u57 Z2946 57),Z6894,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4356 u117 117),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u7 Z1143 7),(R (R Z5315 u36 36) u100 100),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2220,Z5996,Z2220,Z2220⟩,⟨Z3326,Z7259,Z3326,Z3326⟩⟩,⟨⟨Z489,Z4544,Z489,Z489⟩,⟨(R u28 Z1398 28),Z5432,(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨Z2454,(R Z6300 u80 80),Z2454,Z2454⟩,⟨Z3586,Z7791,Z3586,Z3586⟩⟩,⟨⟨Z657,Z4829,Z657,Z657⟩,⟨(R u1 Z1677 1),(R (R Z5561 u93 93) u109 109),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R u114 (R u84 Z2707 84) 114),Z6656,(R u114 (R u84 Z2707 84) 114),(R u114 (R u84 Z2707 84) 114)⟩,Z3835⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4208 u36 36) u100 100),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z1008 84),Z5206,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u7 Z1995 7),Z5759,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6957,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4405 u93 93) u117 117),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1224,(R Z5337 u93 93),Z1224,Z1224⟩,⟨Z2245,Z6065,Z2245,Z2245⟩,⟨Z3385,Z7332,Z3385,Z3385⟩⟩,⟨⟨(R Z540 u79 79),Z4603,(R Z540 u79 79),(R Z540 u79 79)⟩,⟨(R Z1470 u61 61),(R (R Z5451 u36 36) u100 100),(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨(R u121 (R u114 Z2535 114) 121),Z6392,(R u121 (R u114 Z2535 114) 121),(R u121 (R u114 Z2535 114) 121)⟩,Z3649⟩,⟨⟨(R u7 Z714 7),Z4857,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u114 Z1755 114),(R (R Z5596 u36 36) u100 100),(R u114 Z1755 114),(R u114 Z1755 114)⟩,⟨(R u62 Z2786 62),Z6736,(R u62 Z2786 62),(R u62 Z2786 62)⟩,Z3878⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z3996 u93 93),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u1 Z830 1),Z4956,(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1874,(R Z5643 u117 117),Z1874,Z1874⟩,⟨Z2848,Z6806,Z2848,Z2848⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4272,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R Z1070 u87 87) u93 93),Z5237,(R (R Z1070 u87 87) u93 93),(R (R Z1070 u87 87) u93 93)⟩,⟨(R u57 Z2089 57),(R Z5835 u109 109),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u28 Z3081 28),(R Z7070 u80 80),(R u28 Z3081 28),(R u28 Z3081 28)⟩⟩,⟨⟨(R u65 Z430 65),Z4462,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u28 Z1300 28),(R (R Z5361 u36 36) u100 100),(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨(R Z2290 u100 100),(R Z6176 u80 80),(R Z2290 u100 100),(R Z2290 u100 100)⟩,⟨Z3473,Z7577,Z3473,Z3473⟩⟩,⟨⟨Z564,(R Z4712 u117 117),Z564,Z564⟩,⟨(R u63 Z1566 63),Z5492,(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨Z2635,Z6492,Z2635,Z2635⟩,Z3737⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4036 u117 117),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u114 Z897 114),(R (R (R Z4994 u36 36) u100 100) u109 109),(R u114 Z897 114),(R u114 Z897 114)⟩,⟨Z1927,(R (R (R Z5672 u36 36) u100 100) u109 109),Z1927,Z1927⟩,⟨Z2910,Z6878,Z2910,Z2910⟩⟩,⟨⟨Z293,Z4319,Z293,Z293⟩,⟨Z1108,Z5265,Z1108,Z1108⟩,⟨(R Z2183 u122 122),Z5930,(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨(R u63 Z3230 63),(R Z7199 u80 80),(R u63 Z3230 63),(R u63 Z3230 63)⟩⟩,⟨⟨Z476,(R (R (R Z4500 u36 36) u100 100) u117 117),Z476,Z476⟩,⟨Z1381,(R Z5413 u117 117),Z1381,Z1381⟩,⟨Z2402,Z6252,Z2402,Z2402⟩,⟨Z3547,Z7654,Z3547,Z3547⟩⟩,⟨⟨Z615,Z4797,Z615,Z615⟩,⟨(R u28 Z1623 28),(R (R (R Z5525 u36 36) u93 93) u100 100),(R u28 Z1623 28),(R u28 Z1623 28)⟩,⟨Z2671,Z6596,Z2671,Z2671⟩,Z3805⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4086,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z943,(R Z5052 u117 117),Z943,Z943⟩,⟨Z1972,(R (R Z5699 u36 36) u100 100),Z1972,Z1972⟩,⟨(R u121 Z2955 121),Z6898,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4369 u93 93),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u7 Z1149 7),(R Z5319 u109 109),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2226,Z6016,Z2226,Z2226⟩,⟨Z3341,Z7275,Z3341,Z3341⟩⟩,⟨⟨Z493,(R Z4560 u109 109),Z493,Z493⟩,⟨(R u28 Z1406 28),Z5436,(R u28 Z1406 28),(R u28 Z1406 28)⟩,⟨Z2472,(R Z6324 u80 80),Z2472,Z2472⟩,⟨Z3594,Z7822,Z3594,Z3594⟩⟩,⟨⟨(R Z677 u46 46),(R (R Z4838 u36 36) u100 100),(R Z677 u46 46),(R Z677 u46 46)⟩,⟨(R u65 Z1694 65),(R Z5578 u93 93),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2729,Z6680,Z2729,Z2729⟩,Z3859⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4220,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R u84 Z1017 84) u92 92),Z5211,(R (R u84 Z1017 84) u92 92),(R (R u84 Z1017 84) u92 92)⟩,⟨Z2038,(R (R Z5792 u109 109) u117 117),Z2038,Z2038⟩,⟨(R u57 Z3021 57),Z6980,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4412 u93 93),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1228,Z5342,Z1228,Z1228⟩,⟨Z2252,Z6084,Z2252,Z2252⟩,⟨Z3412,Z7384,Z3412,Z3412⟩⟩,⟨⟨(R Z545 u79 79),Z4616,(R Z545 u79 79),(R Z545 u79 79)⟩,⟨(R u62 Z1507 62),Z5459,(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨(R u121 Z2548 121),Z6416,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3672⟩,⟨⟨(R u7 Z722 7),Z4901,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1760 u100 100),Z5605,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u126 Z2812 126),Z6744,(R u126 Z2812 126),(R u126 Z2812 126)⟩,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4008,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z847 65),(R (R (R Z4967 u36 36) u93 93) u100 100),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1888,Z5650,Z1888,Z1888⟩,⟨(R (R (R (R Z2875 u87 87) u103 103) u117 117) u127 127),Z6817,(R (R (R (R Z2875 u87 87) u103 103) u117 117) u127 127),(R (R (R (R Z2875 u87 87) u103 103) u117 117) u127 127)⟩⟩,⟨⟨Z259,Z4280,Z259,Z259⟩,⟨Z1076,(R (R Z5247 u36 36) u100 100),Z1076,Z1076⟩,⟨(R u121 Z2117 121),(R Z5848 u117 117),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R (R Z3120 u92 92) u122 122) u128 128),Z7112,(R (R (R Z3120 u92 92) u122 122) u128 128),(R (R (R Z3120 u92 92) u122 122) u128 128)⟩⟩,⟨⟨Z452,(R (R Z4476 u36 36) u100 100),Z452,Z452⟩,⟨(R (R (R Z1336 u92 92) u94 94) u122 122),Z5377,(R (R (R Z1336 u92 92) u94 94) u122 122),(R (R (R Z1336 u92 92) u94 94) u122 122)⟩,⟨Z2310,Z6192,Z2310,Z2310⟩,⟨Z3498,Z7603,Z3498,Z3498⟩⟩,⟨⟨Z576,(R (R Z4739 u36 36) u100 100),Z576,Z576⟩,⟨(R (R (R Z1600 u79 79) u87 87) u93 93),(R Z5504 u117 117),(R (R (R Z1600 u79 79) u87 87) u93 93),(R (R (R Z1600 u79 79) u87 87) u93 93)⟩,⟨Z2651,Z6516,Z2651,Z2651⟩,Z3758⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4044,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u84 Z904 84),(R (R Z4999 u36 36) u100 100),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R Z1945 u46 46),(R (R Z5677 u36 36) u100 100),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨Z2923,Z6885,Z2923,Z2923⟩⟩,⟨⟨Z297,Z4328,Z297,Z297⟩,⟨(R Z1126 u94 94),Z5283,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R Z2188 u122 122),Z5960,(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z7221,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨Z480,(R (R Z4504 u36 36) u100 100),Z480,Z480⟩,⟨(R Z1388 u92 92),(R Z5420 u93 93),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2408,Z6268,Z2408,Z2408⟩,⟨Z3563,Z7674,Z3563,Z3563⟩⟩,⟨⟨Z623,Z4803,Z623,Z623⟩,⟨(R (R (R (R Z1655 u80 80) u92 92) u94 94) u128 128),(R (R (R Z5530 u36 36) u93 93) u100 100),(R (R (R (R Z1655 u80 80) u92 92) u94 94) u128 128),(R (R (R (R Z1655 u80 80) u92 92) u94 94) u128 128)⟩,⟨(R u114 Z2693 114),Z6612,(R u114 Z2693 114),(R u114 Z2693 114)⟩,Z3824⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4108 u117 117),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z958,(R (R Z5196 u36 36) u100 100),Z958,Z958⟩,⟨Z1976,(R (R Z5705 u36 36) u100 100),Z1976,Z1976⟩,⟨(R u121 Z2959 121),Z6920,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4380 u93 93),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1203 u20 20),Z5324,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2236,Z6032,Z2236,Z2236⟩,⟨Z3355,Z7290,Z3355,Z3355⟩⟩,⟨⟨Z515,(R Z4576 u117 117),Z515,Z515⟩,⟨(R u28 (R Z1415 u20 20) 28),Z5441,(R u28 (R Z1415 u20 20) 28),(R u28 (R Z1415 u20 20) 28)⟩,⟨Z2485,(R Z6340 u80 80),Z2485,Z2485⟩,⟨Z3613,Z7831,Z3613,Z3613⟩⟩,⟨⟨(R (R Z699 u80 80) u94 94),(R (R Z4844 u36 36) u100 100),(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,⟨(R u65 Z1701 65),(R (R Z5587 u36 36) u100 100),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2740 u61 61),Z6704,(R Z2740 u61 61),(R Z2740 u61 61)⟩,Z3863⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),(R Z4240 u117 117),(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨(R (R u84 Z1022 84) u92 92),Z5220,(R (R u84 Z1022 84) u92 92),(R (R u84 Z1022 84) u92 92)⟩,⟨Z2054,Z5808,Z2054,Z2054⟩,⟨(R u63 (R u57 Z3031 57) 63),Z7023,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨Z387,(R (R Z4423 u36 36) u100 100),Z387,Z387⟩,⟨(R u57 Z1242 57),Z5347,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2261,Z6108,Z2261,Z2261⟩,⟨Z3424,(R Z7457 u80 80),Z3424,Z3424⟩⟩,⟨⟨(R u28 Z549 28),(R (R Z4634 u109 109) u117 117),(R u28 Z549 28),(R u28 Z549 28)⟩,⟨(R u62 Z1515 62),Z5466,(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R (R u114 Z2610 114) u122 122),Z6436,(R (R u114 Z2610 114) u122 122),(R (R u114 Z2610 114) u122 122)⟩,Z3691⟩,⟨⟨Z771,(R (R Z4925 u36 36) u100 100),Z771,Z771⟩,⟨(R Z1787 u36 36),Z5615,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u126 Z2818 126),Z6755,(R u126 Z2818 126),(R u126 Z2818 126)⟩,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4016,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z854 65),(R (R Z4975 u93 93) u117 117),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1897,(R (R Z5660 u36 36) u100 100),Z1897,Z1897⟩,⟨Z2884,Z6849,Z2884,Z2884⟩⟩,⟨⟨Z268,Z4296,Z268,Z268⟩,⟨Z1083,(R (R Z5251 u36 36) u100 100),Z1083,Z1083⟩,⟨(R Z2131 u109 109),(R Z5869 u117 117),(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨(R u62 Z3192 62),Z7158,(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨Z459,(R (R (R Z4484 u36 36) u100 100) u109 109),Z459,Z459⟩,⟨Z1341,Z5385,Z1341,Z1341⟩,⟨(R (R Z2320 u46 46) u61 61),Z6216,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3505,Z7624,Z3505,Z3505⟩⟩,⟨⟨(R (R Z595 u80 80) u92 92),Z4773,(R (R Z595 u80 80) u92 92),(R (R Z595 u80 80) u92 92)⟩,⟨(R (R (R (R Z1605 u79 79) u87 87) u93 93) u127 127),(R Z5511 u93 93),(R (R (R (R Z1605 u79 79) u87 87) u93 93) u127 127),(R (R (R (R Z1605 u79 79) u87 87) u93 93) u127 127)⟩,⟨Z2657,Z6532,Z2657,Z2657⟩,Z3763⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4064,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u114 Z908 114),Z5010,(R u114 Z908 114),(R u114 Z908 114)⟩,⟨Z1951,(R (R (R (R Z5683 u36 36) u100 100) u109 109) u117 117),Z1951,Z1951⟩,⟨(R Z2930 u128 128),Z6889,(R Z2930 u128 128),(R Z2930 u128 128)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4340 u109 109),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u7 Z1135 7),(R Z5308 u117 117),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2204,Z5976,Z2204,Z2204⟩,⟨Z3321,Z7227,Z3321,Z3321⟩⟩,⟨⟨Z485,(R Z4524 u109 109),Z485,Z485⟩,⟨(R Z1392 u92 92),(R Z5426 u93 93),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R (R (R Z2450 u79 79) u109 109) u127 127),Z6284,(R (R (R Z2450 u79 79) u109 109) u127 127),(R (R (R Z2450 u79 79) u109 109) u127 127)⟩,⟨Z3581,Z7728,Z3581,Z3581⟩⟩,⟨⟨(R (R (R Z651 u79 79) u93 93) u109 109),(R Z4813 u93 93),(R (R (R Z651 u79 79) u93 93) u109 109),(R (R (R Z651 u79 79) u93 93) u109 109)⟩,⟨(R u1 Z1663 1),(R (R Z5551 u93 93) u109 109),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u84 Z2699 84),Z6640,(R u84 Z2699 84),(R u84 Z2699 84)⟩,Z3828⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4196,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z1000 84),Z5201,(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨(R u7 Z1987 7),(R Z5747 u117 117),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2963 121),(R Z6934 u80 80),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4392 u93 93) u109 109),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u84 Z1220 84),(R (R Z5332 u93 93) u109 109),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2240,Z6048,Z2240,Z2240⟩,⟨Z3373,(R Z7303 u80 80),Z3373,Z3373⟩⟩,⟨⟨Z522,Z4584,Z522,Z522⟩,⟨Z1459,(R (R (R Z5446 u36 36) u100 100) u109 109),Z1459,Z1459⟩,⟨(R (R Z2505 u80 80) u128 128),Z6360,(R (R Z2505 u80 80) u128 128),(R (R Z2505 u80 80) u128 128)⟩,⟨Z3633,Z7847,Z3633,Z3633⟩⟩,⟨⟨(R (R Z704 u80 80) u94 94),Z4849,(R (R Z704 u80 80) u94 94),(R (R Z704 u80 80) u94 94)⟩,⟨(R (R Z1735 u36 36) u50 50),(R (R Z5591 u36 36) u100 100),(R (R Z1735 u36 36) u50 50),(R (R Z1735 u36 36) u50 50)⟩,⟨Z2772,Z6722,Z2772,Z2772⟩,Z3874⟩⟩,⟨⟨⟨(R u84 Z184 84),Z4256,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨Z1032,(R (R Z5227 u93 93) u109 109),Z1032,Z1032⟩,⟨Z2072,(R Z5818 u109 109),Z2072,Z2072⟩,⟨(R u121 Z3046 121),Z7041,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u1 Z404 1),Z4436,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R u121 Z1270 121),(R (R Z5352 u36 36) u100 100),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2274,Z6124,Z2274,Z2274⟩,⟨Z3443,Z7510,Z3443,Z3443⟩⟩,⟨⟨(R u28 Z554 28),Z4656,(R u28 Z554 28),(R u28 Z554 28)⟩,⟨(R u62 Z1520 62),Z5471,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2619,Z6452,Z2619,Z2619⟩,Z3710⟩,⟨⟨Z782,Z4939,Z782,Z782⟩,⟨Z1791,Z5622,Z1791,Z1791⟩,⟨(R u63 Z2830 63),Z6761,(R u63 Z2830 63),(R u63 Z2830 63)⟩,Z3976⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3990,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u1 Z817 1),Z4953,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1817 u103 103),(R Z5629 u109 109),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u63 Z2840 63),(R Z6788 u80 80),(R u63 Z2840 63),(R u63 Z2840 63)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4265 u36 36) u100 100),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1046,(R Z5233 u93 93),Z1046,Z1046⟩,⟨(R (R Z2081 u100 100) u103 103),(R Z5829 u109 109),(R (R Z2081 u100 100) u103 103),(R (R Z2081 u100 100) u103 103)⟩,⟨(R u121 Z3060 121),Z7059,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u65 Z424 65),Z4452,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1288,(R (R Z5358 u36 36) u100 100),Z1288,Z1288⟩,⟨Z2284,Z6148,Z2284,Z2284⟩,⟨Z3470,Z7569,Z3470,Z3470⟩⟩,⟨⟨(R u28 Z560 28),(R Z4696 u117 117),(R u28 Z560 28),(R u28 Z560 28)⟩,⟨(R u63 Z1557 63),(R (R Z5484 u109 109) u117 117),(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨Z2631,Z6476,Z2631,Z2631⟩,Z3722⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4024,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z887 u20 20) u50 50),Z4989,(R (R Z887 u20 20) u50 50),(R (R Z887 u20 20) u50 50)⟩,⟨(R (R (R Z1923 u103 103) u109 109) u117 117),(R (R (R Z5668 u36 36) u100 100) u117 117),(R (R (R Z1923 u103 103) u109 109) u117 117),(R (R (R Z1923 u103 103) u109 109) u117 117)⟩,⟨(R Z2900 u64 64),Z6866,(R Z2900 u64 64),(R Z2900 u64 64)⟩⟩,⟨⟨Z290,(R Z4313 u93 93),Z290,Z290⟩,⟨Z1102,Z5258,Z1102,Z1102⟩,⟨(R Z2162 u46 46),Z5906,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R (R u126 (R (R Z3210 u94 94) u122 122) 126) u128 128),(R Z7193 u80 80),(R (R u126 (R (R Z3210 u94 94) u122 122) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u122 122) 126) u128 128)⟩⟩,⟨⟨Z470,(R (R Z4494 u36 36) u100 100),Z470,Z470⟩,⟨Z1352,(R Z5408 u117 117),Z1352,Z1352⟩,⟨(R u126 Z2393 126),Z6240,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3522,Z7637,Z3522,Z3522⟩⟩,⟨⟨Z603,(R (R Z4787 u36 36) u100 100),Z603,Z603⟩,⟨(R u28 Z1612 28),(R (R (R Z5522 u36 36) u93 93) u100 100),(R u28 Z1612 28),(R u28 Z1612 28)⟩,⟨Z2663,Z6585,Z2663,Z2663⟩,Z3800⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4080,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z940 u20 20),(R Z5034 u109 109),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1963,(R (R Z5690 u36 36) u100 100),Z1963,Z1963⟩,⟨(R u57 Z2947 57),Z6895,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z316 7),Z4360,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u7 Z1145 7),Z5316,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2221,Z6004,Z2221,Z2221⟩,⟨Z3328,Z7261,Z3328,Z3328⟩⟩,⟨⟨Z490,Z4548,Z490,Z490⟩,⟨(R u28 Z1400 28),Z5433,(R u28 Z1400 28),(R u28 Z1400 28)⟩,⟨Z2459,(R Z6304 u80 80),Z2459,Z2459⟩,⟨Z3589,Z7794,Z3589,Z3589⟩⟩,⟨⟨Z663,(R Z4830 u109 109),Z663,Z663⟩,⟨(R u1 Z1678 1),(R (R (R Z5562 u93 93) u109 109) u117 117),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R u84 Z2710 84),Z6660,(R u84 Z2710 84),(R u84 Z2710 84)⟩,Z3837⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4214,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z1009 84),(R Z5208 u93 93),(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨(R u7 Z1996 7),(R Z5766 u109 109),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3018,Z6971,Z3018,Z3018⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4406 u93 93) u117 117),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u84 Z1225 84),(R Z5338 u93 93),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2246,Z6068,Z2246,Z2246⟩,⟨Z3386,Z7334,Z3386,Z3386⟩⟩,⟨⟨(R Z541 u79 79),Z4604,(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R Z1471 u61 61),(R (R Z5452 u36 36) u100 100),(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨(R u121 (R u114 Z2541 114) 121),Z6400,(R u121 (R u114 Z2541 114) 121),(R u121 (R u114 Z2541 114) 121)⟩,Z3651⟩,⟨⟨(R u7 Z716 7),Z4866,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1756,Z5598,Z1756,Z1756⟩,⟨(R u62 Z2787 62),Z6741,(R u62 Z2787 62),(R u62 Z2787 62)⟩,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4000,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u65 Z840 65),(R Z4962 u117 117),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1876,Z5644,Z1876,Z1876⟩,⟨(R (R (R Z2872 u103 103) u117 117) u127 127),Z6811,(R (R (R Z2872 u103 103) u117 117) u127 127),(R (R (R Z2872 u103 103) u117 117) u127 127)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4274,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R (R Z1073 u87 87) u93 93) u117 117),(R Z5243 u117 117),(R (R (R Z1073 u87 87) u93 93) u117 117),(R (R (R Z1073 u87 87) u93 93) u117 117)⟩,⟨(R u57 Z2095 57),(R Z5843 u117 117),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u28 Z3091 28),(R Z7073 u80 80),(R u28 Z3091 28),(R u28 Z3091 28)⟩⟩,⟨⟨(R u65 Z431 65),Z4464,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u28 Z1302 28),(R Z5369 u117 117),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨(R Z2292 u100 100),Z6180,(R Z2292 u100 100),(R Z2292 u100 100)⟩,⟨Z3475,Z7599,Z3475,Z3475⟩⟩,⟨⟨(R u28 Z565 28),(R Z4716 u117 117),(R u28 Z565 28),(R u28 Z565 28)⟩,⟨(R u63 Z1568 63),(R Z5499 u117 117),(R u63 Z1568 63),(R u63 Z1568 63)⟩,⟨Z2645,Z6500,Z2645,Z2645⟩,Z3738⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4038,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u114 Z899 114),(R (R Z4995 u36 36) u100 100),(R u114 Z899 114),(R u114 Z899 114)⟩,⟨Z1928,(R (R Z5673 u36 36) u100 100),Z1928,Z1928⟩,⟨Z2911,Z6880,Z2911,Z2911⟩⟩,⟨⟨Z294,Z4320,Z294,Z294⟩,⟨Z1114,Z5266,Z1114,Z1114⟩,⟨(R Z2185 u122 122),Z5942,(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨(R u63 Z3231 63),(R Z7200 u80 80),(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨Z477,(R (R Z4501 u36 36) u100 100),Z477,Z477⟩,⟨Z1384,Z5415,Z1384,Z1384⟩,⟨(R u63 Z2404 63),Z6257,(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3548,Z7658,Z3548,Z3548⟩⟩,⟨⟨Z618,(R Z4799 u93 93),Z618,Z618⟩,⟨(R Z1630 u64 64),(R (R (R Z5527 u36 36) u93 93) u100 100),(R Z1630 u64 64),(R Z1630 u64 64)⟩,⟨(R (R (R Z2689 u20 20) u36 36) u50 50),Z6597,(R (R (R Z2689 u20 20) u36 36) u50 50),(R (R (R Z2689 u20 20) u36 36) u50 50)⟩,Z3806⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4092 u109 109),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z945 84),Z5193,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1973,(R (R Z5700 u36 36) u100 100),Z1973,Z1973⟩,⟨(R u121 Z2956 121),Z6899,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R (R (R (R u71 Z333 71) u79 79) u87 87) u103 103),(R Z4372 u93 93),(R (R (R (R u71 Z333 71) u79 79) u87 87) u103 103),(R (R (R (R u71 Z333 71) u79 79) u87 87) u103 103)⟩,⟨Z1182,Z5320,Z1182,Z1182⟩,⟨Z2230,Z6020,Z2230,Z2230⟩,⟨Z3351,Z7284,Z3351,Z3351⟩⟩,⟨⟨Z500,Z4562,Z500,Z500⟩,⟨(R u28 Z1407 28),Z5438,(R u28 Z1407 28),(R u28 Z1407 28)⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z6328 u80 80),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3596,Z7824,Z3596,Z3596⟩⟩,⟨⟨(R Z678 u46 46),(R (R Z4839 u36 36) u100 100),(R Z678 u46 46),(R Z678 u46 46)⟩,⟨(R u65 Z1695 65),(R (R Z5581 u93 93) u117 117),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2731,Z6685,Z2731,Z2731⟩,Z3860⟩⟩,⟨⟨⟨Z141,(R Z4224 u109 109),Z141,Z141⟩,⟨(R (R u84 Z1018 84) u92 92),Z5212,(R (R u84 Z1018 84) u92 92),(R (R u84 Z1018 84) u92 92)⟩,⟨Z2044,(R Z5794 u109 109),Z2044,Z2044⟩,⟨(R u57 Z3022 57),Z6983,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4416 u93 93),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R Z1232 u87 87),Z5343,(R Z1232 u87 87),(R Z1232 u87 87)⟩,⟨Z2254,Z6092,Z2254,Z2254⟩,⟨Z3413,Z7392,Z3413,Z3413⟩⟩,⟨⟨Z546,(R Z4624 u109 109),Z546,Z546⟩,⟨(R u62 Z1509 62),Z5461,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R u114 Z2602 114),Z6424,(R u114 Z2602 114),(R u114 Z2602 114)⟩,Z3675⟩,⟨⟨(R u7 Z723 7),Z4921,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1765,Z5606,Z1765,Z1765⟩,⟨(R u126 Z2813 126),Z6745,(R u126 Z2813 126),(R u126 Z2813 126)⟩,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4010,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u65 Z849 65),(R Z4968 u93 93),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1893,(R (R Z5656 u36 36) u100 100),Z1893,Z1893⟩,⟨(R (R (R Z2876 u87 87) u103 103) u127 127),Z6820,(R (R (R Z2876 u87 87) u103 103) u127 127),(R (R (R Z2876 u87 87) u103 103) u127 127)⟩⟩,⟨⟨Z263,(R Z4282 u109 109),Z263,Z263⟩,⟨Z1077,(R (R Z5248 u36 36) u100 100),Z1077,Z1077⟩,⟨(R u121 Z2119 121),(R Z5863 u117 117),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R Z3121 u92 92) u122 122),Z7124,(R (R Z3121 u92 92) u122 122),(R (R Z3121 u92 92) u122 122)⟩⟩,⟨⟨Z453,(R (R Z4477 u36 36) u100 100),Z453,Z453⟩,⟨(R (R (R Z1337 u92 92) u94 94) u122 122),Z5379,(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R (R Z1337 u92 92) u94 94) u122 122)⟩,⟨Z2313,Z6200,Z2313,Z2313⟩,⟨Z3500,Z7612,Z3500,Z3500⟩⟩,⟨⟨Z581,Z4749,Z581,Z581⟩,⟨(R (R (R Z1602 u79 79) u93 93) u127 127),Z5506,(R (R (R Z1602 u79 79) u93 93) u127 127),(R (R (R Z1602 u79 79) u93 93) u127 127)⟩,⟨Z2652,Z6520,Z2652,Z2652⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4056,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u114 (R u84 Z905 84) 114),(R (R Z5000 u36 36) u100 100),(R u114 (R u84 Z905 84) 114),(R u114 (R u84 Z905 84) 114)⟩,⟨(R Z1948 u46 46),(R (R Z5678 u36 36) u100 100),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R Z2925 u128 128),(R Z6886 u80 80),(R Z2925 u128 128),(R Z2925 u128 128)⟩⟩,⟨⟨Z298,Z4330,Z298,Z298⟩,⟨(R Z1127 u94 94),(R Z5303 u117 117),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2189,Z5964,Z2189,Z2189⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),Z7223,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨Z481,(R (R Z4506 u36 36) u100 100),Z481,Z481⟩,⟨(R Z1389 u92 92),(R Z5421 u93 93),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R u63 Z2411 63),Z6272,(R u63 Z2411 63),(R u63 Z2411 63)⟩,⟨Z3564,Z7682,Z3564,Z3564⟩⟩,⟨⟨Z625,Z4806,Z625,Z625⟩,⟨(R (R (R Z1656 u80 80) u94 94) u128 128),(R (R Z5534 u93 93) u109 109),(R (R (R Z1656 u80 80) u94 94) u128 128),(R (R (R Z1656 u80 80) u94 94) u128 128)⟩,⟨(R u114 Z2694 114),Z6628,(R u114 Z2694 114),(R u114 Z2694 114)⟩,Z3825⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4112,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z969 u87 87),Z5197,(R Z969 u87 87),(R Z969 u87 87)⟩,⟨(R u7 Z1981 7),Z5714,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2960 121),Z6923,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4382 u93 93),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1205 u20 20),Z5325,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2237,Z6036,Z2237,Z2237⟩,⟨Z3357,(R Z7295 u80 80),Z3357,Z3357⟩⟩,⟨⟨Z517,Z4578,Z517,Z517⟩,⟨(R u28 (R Z1419 u20 20) 28),(R (R Z5443 u36 36) u100 100),(R u28 (R Z1419 u20 20) 28),(R u28 (R Z1419 u20 20) 28)⟩,⟨Z2491,(R Z6348 u80 80),Z2491,Z2491⟩,⟨Z3619,Z7843,Z3619,Z3619⟩⟩,⟨⟨(R (R Z701 u80 80) u94 94),(R (R (R Z4845 u36 36) u100 100) u117 117),(R (R Z701 u80 80) u94 94),(R (R Z701 u80 80) u94 94)⟩,⟨(R u65 Z1703 65),(R (R Z5588 u36 36) u100 100),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2741 u61 61),Z6708,(R Z2741 u61 61),(R Z2741 u61 61)⟩,Z3866⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),Z4244,(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨Z1023,(R Z5222 u93 93),Z1023,Z1023⟩,⟨(R Z2055 u36 36),Z5809,(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R u57 Z3032 57),Z7025,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4424 u36 36) u100 100),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u57 Z1248 57),(R Z5348 u117 117),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2269,(R Z6112 u80 80),Z2269,Z2269⟩,⟨Z3425,(R Z7460 u80 80),Z3425,Z3425⟩⟩,⟨⟨Z551,(R (R Z4636 u109 109) u117 117),Z551,Z551⟩,⟨(R u62 Z1516 62),Z5468,(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨(R (R u114 Z2611 114) u122 122),Z6440,(R (R u114 Z2611 114) u122 122),(R (R u114 Z2611 114) u122 122)⟩,Z3696⟩,⟨⟨Z774,Z4928,Z774,Z774⟩,⟨(R Z1788 u36 36),(R Z5617 u109 109),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2825,Z6758,Z2825,Z2825⟩,Z3914⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4020 u109 109),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z856 65),(R (R Z4979 u36 36) u100 100),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R (R Z1918 u103 103) u109 109) u117 117),(R (R Z5661 u36 36) u100 100),(R (R (R Z1918 u103 103) u109 109) u117 117),(R (R (R Z1918 u103 103) u109 109) u117 117)⟩,⟨Z2885,Z6850,Z2885,Z2885⟩⟩,⟨⟨Z269,(R Z4300 u117 117),Z269,Z269⟩,⟨Z1086,(R (R Z5253 u36 36) u100 100),Z1086,Z1086⟩,⟨Z2136,Z5878,Z2136,Z2136⟩,⟨(R (R u62 (R (R Z3194 u46 46) u61 61) 62) u64 64),Z7159,(R (R u62 (R (R Z3194 u46 46) u61 61) 62) u64 64),(R (R u62 (R (R Z3194 u46 46) u61 61) 62) u64 64)⟩⟩,⟨⟨Z461,(R (R Z4485 u36 36) u100 100),Z461,Z461⟩,⟨(R u28 Z1342 28),Z5387,(R u28 Z1342 28),(R u28 Z1342 28)⟩,⟨(R u126 Z2386 126),Z6220,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3506,Z7627,Z3506,Z3506⟩⟩,⟨⟨(R Z596 u92 92),Z4782,(R Z596 u92 92),(R Z596 u92 92)⟩,⟨Z1606,(R (R Z5513 u93 93) u109 109),Z1606,Z1606⟩,⟨Z2658,Z6572,Z2658,Z2658⟩,Z3786⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4068 u93 93),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u114 Z909 114),Z5019,(R u114 Z909 114),(R u114 Z909 114)⟩,⟨Z1954,(R (R (R Z5684 u36 36) u100 100) u109 109),Z1954,Z1954⟩,⟨(R u57 Z2939 57),Z6890,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z309 7),Z4344,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u7 Z1137 7),Z5310,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2207,Z5980,Z2207,Z2207⟩,⟨Z3322,Z7229,Z3322,Z3322⟩⟩,⟨⟨Z486,Z4528,Z486,Z486⟩,⟨Z1393,(R (R Z5427 u93 93) u117 117),Z1393,Z1393⟩,⟨(R (R (R (R Z2451 u79 79) u103 103) u109 109) u127 127),Z6288,(R (R (R (R Z2451 u79 79) u103 103) u109 109) u127 127),(R (R (R (R Z2451 u79 79) u103 103) u109 109) u127 127)⟩,⟨Z3582,Z7729,Z3582,Z3582⟩⟩,⟨⟨Z652,(R (R (R Z4814 u36 36) u93 93) u100 100),Z652,Z652⟩,⟨(R u1 Z1666 1),(R (R Z5555 u93 93) u117 117),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u84 Z2701 84),Z6644,(R u84 Z2701 84),(R u84 Z2701 84)⟩,Z3829⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4200 u93 93),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z1002 84),Z5203,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u7 Z1990 7),(R Z5748 u117 117),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R u121 Z2964 121) u122 122),(R Z6937 u80 80),(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4396 u93 93),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u84 Z1221 84),(R Z5333 u93 93),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2241,Z6052,Z2241,Z2241⟩,⟨Z3375,(R Z7304 u80 80),Z3375,Z3375⟩⟩,⟨⟨Z523,(R Z4590 u109 109),Z523,Z523⟩,⟨Z1461,(R (R Z5447 u36 36) u100 100),Z1461,Z1461⟩,⟨(R (R Z2506 u80 80) u128 128),Z6368,(R (R Z2506 u80 80) u128 128),(R (R Z2506 u80 80) u128 128)⟩,⟨Z3642,Z7851,Z3642,Z3642⟩⟩,⟨⟨(R u7 Z707 7),Z4850,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1743,(R (R Z5593 u36 36) u100 100),Z1743,Z1743⟩,⟨(R u62 Z2774 62),Z6731,(R u62 Z2774 62),(R u62 Z2774 62)⟩,Z3875⟩⟩,⟨⟨⟨(R Z189 u100 100),(R Z4258 u93 93),(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z1034,(R Z5228 u93 93),Z1034,Z1034⟩,⟨Z2076,(R (R Z5819 u109 109) u117 117),Z2076,Z2076⟩,⟨(R u121 Z3047 121),Z7049,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u1 Z405 1),(R Z4440 u109 109),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u121 Z1271 121),(R (R Z5353 u36 36) u100 100),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2275,Z6128,Z2275,Z2275⟩,⟨Z3445,Z7513,Z3445,Z3445⟩⟩,⟨⟨Z555,(R Z4660 u117 117),Z555,Z555⟩,⟨Z1553,(R Z5473 u109 109),Z1553,Z1553⟩,⟨Z2620,Z6457,Z2620,Z2620⟩,Z3713⟩,⟨⟨Z783,(R (R Z4940 u36 36) u100 100),Z783,Z783⟩,⟨Z1805,Z5623,Z1805,Z1805⟩,⟨(R u63 Z2833 63),(R Z6764 u80 80),(R u63 Z2833 63),(R u63 Z2833 63)⟩,Z3982⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3992,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u1 Z823 1),(R (R Z4954 u36 36) u100 100),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1871,(R Z5630 u109 109),Z1871,Z1871⟩,⟨(R u63 Z2842 63),(R Z6789 u80 80),(R u63 Z2842 63),(R u63 Z2842 63)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4266 u36 36) u100 100),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1047,(R (R Z5235 u36 36) u100 100),Z1047,Z1047⟩,⟨Z2083,(R Z5830 u109 109),Z2083,Z2083⟩,⟨Z3071,Z7062,Z3071,Z3071⟩⟩,⟨⟨(R u65 Z427 65),(R Z4453 u117 117),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u28 Z1290 28),(R (R (R Z5359 u36 36) u100 100) u117 117),(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨Z2287,Z6168,Z2287,Z2287⟩,⟨Z3471,Z7571,Z3471,Z3471⟩⟩,⟨⟨(R u28 Z562 28),Z4700,(R u28 Z562 28),(R u28 Z562 28)⟩,⟨(R u63 Z1560 63),(R Z5486 u109 109),(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨Z2632,Z6480,Z2632,Z2632⟩,Z3733⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4030,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z890 u20 20) u50 50),(R (R Z4992 u36 36) u100 100),(R (R Z890 u20 20) u50 50),(R (R Z890 u20 20) u50 50)⟩,⟨Z1924,(R (R Z5669 u36 36) u100 100),Z1924,Z1924⟩,⟨(R Z2902 u64 64),Z6868,(R Z2902 u64 64),(R Z2902 u64 64)⟩⟩,⟨⟨Z291,(R Z4316 u93 93),Z291,Z291⟩,⟨Z1103,Z5261,Z1103,Z1103⟩,⟨Z2177,Z5910,Z2177,Z2177⟩,⟨(R u63 Z3228 63),(R Z7197 u80 80),(R u63 Z3228 63),(R u63 Z3228 63)⟩⟩,⟨⟨Z472,(R (R Z4495 u36 36) u100 100),Z472,Z472⟩,⟨Z1358,Z5409,Z1358,Z1358⟩,⟨(R u126 Z2394 126),Z6244,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3531,Z7641,Z3531,Z3531⟩⟩,⟨⟨Z606,Z4788,Z606,Z606⟩,⟨Z1614,(R (R (R Z5523 u36 36) u93 93) u100 100),Z1614,Z1614⟩,⟨Z2665,Z6588,Z2665,Z2665⟩,Z3801⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4082,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z941 u20 20),(R Z5047 u117 117),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1968,(R (R Z5691 u36 36) u100 100),Z1968,Z1968⟩,⟨(R (R u57 Z2948 57) u61 61),Z6896,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨(R u7 Z317 7),Z4362,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u7 Z1146 7),Z5317,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2222,Z6008,Z2222,Z2222⟩,⟨Z3335,Z7262,Z3335,Z3335⟩⟩,⟨⟨Z491,Z4554,Z491,Z491⟩,⟨(R u28 Z1401 28),Z5434,(R u28 Z1401 28),(R u28 Z1401 28)⟩,⟨Z2461,(R Z6308 u80 80),Z2461,Z2461⟩,⟨Z3591,Z7795,Z3591,Z3591⟩⟩,⟨⟨Z666,Z4833,Z666,Z666⟩,⟨(R u65 Z1689 65),(R (R Z5563 u93 93) u109 109),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2722,Z6664,Z2722,Z2722⟩,Z3854⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4216,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z1012 84),Z5209,(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨(R u7 Z1997 7),Z5771,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u63 (R u57 Z3019 57) 63),Z6973,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4407 u93 93) u117 117),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u84 Z1226 84),(R (R Z5340 u36 36) u100 100),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2248,Z6076,Z2248,Z2248⟩,⟨Z3388,Z7363,Z3388,Z3388⟩⟩,⟨⟨Z543,Z4610,Z543,Z543⟩,⟨(R Z1472 u61 61),(R Z5456 u109 109),(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨(R u121 (R u114 Z2542 114) 121),Z6404,(R u121 (R u114 Z2542 114) 121),(R u121 (R u114 Z2542 114) 121)⟩,Z3663⟩,⟨⟨(R u7 Z719 7),Z4884,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u114 Z1757 114),Z5601,(R u114 Z1757 114),(R u114 Z1757 114)⟩,⟨(R u62 Z2792 62),Z6742,(R u62 Z2792 62),(R u62 Z2792 62)⟩,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4002 u36 36) u100 100),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z843 65),Z4964,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1879,(R Z5647 u117 117),Z1879,Z1879⟩,⟨(R (R (R Z2873 u87 87) u117 117) u127 127),Z6812,(R (R (R Z2873 u87 87) u117 117) u127 127),(R (R (R Z2873 u87 87) u117 117) u127 127)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4276,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R Z1074 u93 93) u117 117),Z5244,(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R u57 Z2099 57),Z5845,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R Z3092 u64 64),(R Z7076 u80 80),(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨Z436,(R (R Z4472 u36 36) u100 100),Z436,Z436⟩,⟨Z1313,Z5370,Z1313,Z1313⟩,⟨(R Z2293 u100 100),Z6184,(R Z2293 u100 100),(R Z2293 u100 100)⟩,⟨Z3488,Z7601,Z3488,Z3488⟩⟩,⟨⟨(R u28 Z566 28),Z4724,(R u28 Z566 28),(R u28 Z566 28)⟩,⟨(R u63 Z1569 63),Z5501,(R u63 Z1569 63),(R u63 Z1569 63)⟩,⟨Z2646,Z6508,Z2646,Z2646⟩,Z3739⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4040,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z901 84),(R (R Z4997 u36 36) u100 100),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1931,(R (R Z5675 u36 36) u100 100),Z1931,Z1931⟩,⟨Z2914,Z6881,Z2914,Z2914⟩⟩,⟨⟨Z295,(R (R Z4322 u36 36) u100 100),Z295,Z295⟩,⟨(R Z1123 u94 94),Z5274,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R Z2186 u122 122),Z5950,(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z7201 u80 80),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨Z478,(R (R Z4502 u36 36) u100 100),Z478,Z478⟩,⟨Z1385,(R Z5418 u93 93),Z1385,Z1385⟩,⟨Z2406,Z6260,Z2406,Z2406⟩,⟨Z3550,Z7659,Z3550,Z3550⟩⟩,⟨⟨Z620,Z4800,Z620,Z620⟩,⟨(R (R (R Z1653 u80 80) u92 92) u94 94),(R (R (R (R Z5528 u36 36) u93 93) u100 100) u117 117),(R (R (R Z1653 u80 80) u92 92) u94 94),(R (R (R Z1653 u80 80) u92 92) u94 94)⟩,⟨(R (R Z2691 u20 20) u36 36),Z6600,(R (R Z2691 u20 20) u36 36),(R (R Z2691 u20 20) u36 36)⟩,Z3821⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4096,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z947 84),(R Z5194 u93 93),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1974,(R (R (R Z5702 u36 36) u100 100) u117 117),Z1974,Z1974⟩,⟨(R u121 Z2957 121),Z6900,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z334,(R (R (R Z4374 u36 36) u93 93) u100 100),Z334,Z334⟩,⟨Z1184,Z5322,Z1184,Z1184⟩,⟨Z2232,Z6028,Z2232,Z2232⟩,⟨Z3352,Z7287,Z3352,Z3352⟩⟩,⟨⟨Z503,Z4564,Z503,Z503⟩,⟨(R u28 Z1410 28),(R Z5439 u117 117),(R u28 Z1410 28),(R u28 Z1410 28)⟩,⟨(R (R Z2477 u46 46) u64 64),(R Z6332 u80 80),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3610,Z7827,Z3610,Z3610⟩⟩,⟨⟨Z683,(R (R Z4840 u36 36) u100 100),Z683,Z683⟩,⟨(R u65 Z1698 65),(R (R Z5582 u93 93) u117 117),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2735,Z6688,Z2735,Z2735⟩,Z3861⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4228,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R (R u84 Z1020 84) u92 92),(R Z5218 u117 117),(R (R u84 Z1020 84) u92 92),(R (R u84 Z1020 84) u92 92)⟩,⟨(R Z2052 u36 36),Z5799,(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R u63 (R u57 Z3029 57) 63),Z6990,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4421 u36 36) u100 100),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1235,(R Z5344 u109 109),Z1235,Z1235⟩,⟨Z2255,Z6100,Z2255,Z2255⟩,⟨Z3415,(R Z7428 u80 80),Z3415,Z3415⟩⟩,⟨⟨Z547,(R Z4630 u109 109),Z547,Z547⟩,⟨(R u62 Z1510 62),Z5462,(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R (R u114 Z2607 114) u122 122),Z6428,(R (R u114 Z2607 114) u122 122),(R (R u114 Z2607 114) u122 122)⟩,Z3677⟩,⟨⟨(R u7 Z725 7),Z4922,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1779,Z5612,Z1779,Z1779⟩,⟨(R u126 (R u114 Z2815 114) 126),Z6748,(R u126 (R u114 Z2815 114) 126),(R u126 (R u114 Z2815 114) 126)⟩,Z3884⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4012,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u65 Z851 65),(R Z4969 u93 93),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1894,(R (R Z5658 u36 36) u100 100),Z1894,Z1894⟩,⟨(R (R (R (R Z2877 u87 87) u103 103) u117 117) u127 127),Z6822,(R (R (R (R Z2877 u87 87) u103 103) u117 117) u127 127),(R (R (R (R Z2877 u87 87) u103 103) u117 117) u127 127)⟩⟩,⟨⟨Z265,(R Z4284 u109 109),Z265,Z265⟩,⟨Z1079,(R (R Z5249 u36 36) u100 100),Z1079,Z1079⟩,⟨(R u121 Z2123 121),(R Z5864 u117 117),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R (R (R Z3123 u92 92) u122 122) u128 128),Z7154,(R (R (R Z3123 u92 92) u122 122) u128 128),(R (R (R Z3123 u92 92) u122 122) u128 128)⟩⟩,⟨⟨Z456,(R (R Z4478 u36 36) u100 100),Z456,Z456⟩,⟨(R (R Z1339 u94 94) u122 122),Z5380,(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,⟨(R (R Z2316 u46 46) u61 61),Z6208,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3501,Z7615,Z3501,Z3501⟩⟩,⟨⟨(R (R Z593 u80 80) u92 92),Z4768,(R (R Z593 u80 80) u92 92),(R (R Z593 u80 80) u92 92)⟩,⟨(R (R (R (R Z1603 u79 79) u87 87) u93 93) u127 127),(R (R (R Z5509 u36 36) u93 93) u100 100),(R (R (R (R Z1603 u79 79) u87 87) u93 93) u127 127),(R (R (R (R Z1603 u79 79) u87 87) u93 93) u127 127)⟩,⟨Z2655,Z6524,Z2655,Z2655⟩,Z3760⟩⟩,⟨⟨⟨Z35,Z4058,Z35,Z35⟩,⟨(R u114 (R u84 Z906 84) 114),Z5007,(R u114 (R u84 Z906 84) 114),(R u114 (R u84 Z906 84) 114)⟩,⟨(R Z1949 u46 46),(R (R (R Z5680 u36 36) u100 100) u109 109),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R Z2926 u128 128),Z6887,(R Z2926 u128 128),(R Z2926 u128 128)⟩⟩,⟨⟨(R u7 Z304 7),Z4332,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R Z1128 u94 94),Z5304,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2194,Z5968,Z2194,Z2194⟩,⟨Z3318,Z7224,Z3318,Z3318⟩⟩,⟨⟨Z482,(R (R Z4508 u36 36) u100 100),Z482,Z482⟩,⟨(R Z1390 u92 92),(R (R Z5423 u93 93) u109 109),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u63 Z2413 63),Z6276,(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3566,Z7701,Z3566,Z3566⟩⟩,⟨⟨(R (R (R Z649 u79 79) u93 93) u109 109),(R Z4809 u117 117),(R (R (R Z649 u79 79) u93 93) u109 109),(R (R (R Z649 u79 79) u93 93) u109 109)⟩,⟨(R (R (R (R Z1658 u80 80) u92 92) u94 94) u128 128),(R Z5535 u93 93),(R (R (R (R Z1658 u80 80) u92 92) u94 94) u128 128),(R (R (R (R Z1658 u80 80) u92 92) u94 94) u128 128)⟩,⟨(R u114 (R u84 Z2696 84) 114),Z6632,(R u114 (R u84 Z2696 84) 114),(R u114 (R u84 Z2696 84) 114)⟩,Z3826⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4116,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z997 84),Z5199,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u7 Z1984 7),Z5722,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2961 121),Z6926,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4384 u93 93),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1207 u20 20),(R (R (R Z5328 u36 36) u93 93) u100 100),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2238,Z6040,Z2238,Z2238⟩,⟨Z3359,(R Z7298 u80 80),Z3359,Z3359⟩⟩,⟨⟨Z518,Z4580,Z518,Z518⟩,⟨Z1450,(R (R Z5444 u36 36) u100 100),Z1450,Z1450⟩,⟨(R (R Z2503 u80 80) u128 128),Z6352,(R (R Z2503 u80 80) u128 128),(R (R Z2503 u80 80) u128 128)⟩,⟨Z3620,Z7844,Z3620,Z3620⟩⟩,⟨⟨(R (R Z702 u80 80) u94 94),(R (R Z4846 u36 36) u100 100),(R (R Z702 u80 80) u94 94),(R (R Z702 u80 80) u94 94)⟩,⟨(R u65 Z1704 65),(R (R Z5589 u36 36) u100 100),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2743 u61 61),Z6712,(R Z2743 u61 61),(R Z2743 u61 61)⟩,Z3868⟩⟩,⟨⟨⟨(R u84 Z179 84),Z4248,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨Z1025,(R (R (R Z5223 u36 36) u93 93) u100 100),Z1025,Z1025⟩,⟨Z2070,(R Z5812 u117 117),Z2070,Z2070⟩,⟨(R u57 Z3033 57),Z7031,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u1 Z392 1),Z4428,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u57 Z1254 57),Z5349,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2271,Z6116,Z2271,Z2271⟩,⟨Z3427,(R Z7483 u80 80),Z3427,Z3427⟩⟩,⟨⟨(R u28 Z552 28),(R Z4640 u109 109),(R u28 Z552 28),(R u28 Z552 28)⟩,⟨(R u62 Z1518 62),(R Z5469 u117 117),(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨(R (R u114 Z2612 114) u122 122),Z6444,(R (R u114 Z2612 114) u122 122),(R (R u114 Z2612 114) u122 122)⟩,Z3707⟩,⟨⟨Z779,Z4937,Z779,Z779⟩,⟨(R Z1789 u36 36),Z5620,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2826,Z6759,Z2826,Z2826⟩,Z3966⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4021,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z859,Z4981,Z859,Z859⟩,⟨(R (R Z1919 u103 103) u109 109),(R (R Z5663 u36 36) u100 100),(R (R Z1919 u103 103) u109 109),(R (R Z1919 u103 103) u109 109)⟩,⟨Z2888,Z6853,Z2888,Z2888⟩⟩,⟨⟨Z270,Z4304,Z270,Z270⟩,⟨Z1088,(R (R (R Z5254 u36 36) u100 100) u117 117),Z1088,Z1088⟩,⟨(R Z2157 u46 46),Z5890,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u126 Z3197 126),Z7167,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z462,(R (R Z4486 u36 36) u100 100),Z462,Z462⟩,⟨(R u28 Z1346 28),Z5388,(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨(R u126 Z2388 126),Z6224,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3517,Z7630,Z3517,Z3517⟩⟩,⟨⟨(R (R Z597 u80 80) u92 92),Z4784,(R (R Z597 u80 80) u92 92),(R (R Z597 u80 80) u92 92)⟩,⟨(R u28 Z1607 28),(R Z5516 u93 93),(R u28 Z1607 28),(R u28 Z1607 28)⟩,⟨Z2659,Z6576,Z2659,Z2659⟩,Z3789⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4072,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u114 Z910 114),Z5026,(R u114 Z910 114),(R u114 Z910 114)⟩,⟨Z1957,(R (R (R Z5685 u36 36) u100 100) u109 109),Z1957,Z1957⟩,⟨(R u57 Z2940 57),Z6892,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 Z310 7),Z4350,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u7 Z1139 7),(R Z5313 u93 93),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2210,Z5984,Z2210,Z2210⟩,⟨Z3323,Z7232,Z3323,Z3323⟩⟩,⟨⟨Z487,Z4536,Z487,Z487⟩,⟨(R u28 Z1395 28),(R Z5429 u93 93),(R u28 Z1395 28),(R u28 Z1395 28)⟩,⟨(R (R (R Z2452 u79 79) u103 103) u127 127),Z6292,(R (R (R Z2452 u79 79) u103 103) u127 127),(R (R (R Z2452 u79 79) u103 103) u127 127)⟩,⟨Z3583,Z7779,Z3583,Z3583⟩⟩,⟨⟨Z653,(R Z4824 u93 93),Z653,Z653⟩,⟨(R u1 Z1672 1),(R Z5557 u93 93),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u114 Z2703 114),Z6648,(R u114 Z2703 114),(R u114 Z2703 114)⟩,Z3830⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4204,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z1003 84),(R Z5204 u117 117),(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨(R u7 Z1992 7),Z5750,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z6940 u80 80),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4402 u93 93),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1222,(R Z5335 u93 93),Z1222,Z1222⟩,⟨Z2242,Z6056,Z2242,Z2242⟩,⟨Z3382,(R Z7306 u80 80),Z3382,Z3382⟩⟩,⟨⟨Z529,Z4594,Z529,Z529⟩,⟨Z1464,(R (R Z5449 u36 36) u100 100),Z1464,Z1464⟩,⟨Z2507,Z6376,Z2507,Z2507⟩,⟨Z3645,Z7852,Z3645,Z3645⟩⟩,⟨⟨(R u7 Z710 7),Z4854,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u114 Z1744 114),(R (R (R Z5594 u36 36) u100 100) u117 117),(R u114 Z1744 114),(R u114 Z1744 114)⟩,⟨(R u62 Z2780 62),Z6732,(R u62 Z2780 62),(R u62 Z2780 62)⟩,Z3876⟩⟩,⟨⟨⟨Z194,(R Z4260 u93 93),Z194,Z194⟩,⟨Z1038,(R Z5230 u93 93),Z1038,Z1038⟩,⟨(R (R Z2077 u100 100) u103 103),(R Z5820 u109 109),(R (R Z2077 u100 100) u103 103),(R (R Z2077 u100 100) u103 103)⟩,⟨(R u121 Z3048 121),Z7050,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u65 Z415 65),Z4441,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u121 Z1276 121),(R (R Z5354 u36 36) u100 100),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2278,Z6133,Z2278,Z2278⟩,⟨Z3446,Z7520,Z3446,Z3446⟩⟩,⟨⟨(R u28 Z556 28),Z4664,(R u28 Z556 28),(R u28 Z556 28)⟩,⟨Z1554,Z5476,Z1554,Z1554⟩,⟨Z2623,Z6460,Z2623,Z2623⟩,Z3715⟩,⟨⟨Z784,(R Z4948 u117 117),Z784,Z784⟩,⟨(R (R Z1813 u100 100) u103 103),(R Z5625 u109 109),(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨(R u63 Z2834 63),Z6770,(R u63 Z2834 63),(R u63 Z2834 63)⟩,Z3984⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34142 ok34142)
