import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s29478 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 981884784794615836) (lf 155653) (lf 155653)) (node (lf 11068532865973856059404) (lf 119853881704532) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 6510288969) (lf 999907975236206600) (lf 6510288969) (lf 6510288969)) (node (lf 210014640652382) (lf 891820490170613828) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 95118293082253) (lf 1035930180420157484) (lf 95118293082253) (lf 95118293082253)) (node (lf 15235342531) (lf 138003205521416) (lf 15235342531) (lf 15235342531)) (node (lf 53332690018337) (lf 909823891147931660) (lf 53332690018337) (lf 53332690018337)) (lf 3457353)) (node (node (lf 819742003734659206) (lf 1035940076695896140) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1044953874296258756) (lf 1130534359360454692) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 13208400242012121219110) (lf 828750302432985110) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3187075)) (node (node (lf 794657) (lf 8265060189303468556360) (lf 794657) (lf 794657)) (node (lf 14966972619) (lf 101165002031112) (lf 14966972619) (lf 14966972619)) (node (lf 202317522370640) (lf 792724804620042272) (lf 202317522370640) (lf 202317522370640)) (lf 12483387498))) (node (node (node (lf 1204363) (lf 8412616103305648078876) (lf 1204363) (lf 1204363)) (node (lf 1062946280693858444) (lf 1026943867054456918) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 12765570287955624935450) (lf 6124985642184786214924) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 3260687) (lf 1071975470382039128) (lf 3260687) (lf 3260687))) (node (node (lf 1433745) (lf 981879282807242796) (lf 1433745) (lf 1433745)) (node (lf 112713432342661) (lf 1130517865075179532) (lf 112713432342661) (lf 112713432342661)) (node (lf 123709890961617) (lf 8781650055176219508748) (lf 123709890961617) (lf 123709890961617)) (lf 3408215)) (node (node (lf 1270064574820999178) (lf 1026940574022533210) (lf 1270064574820999178) (lf 1270064574820999178)) (node (lf 981896882577490058) (lf 16845832368) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 9076870068535266164902) (lf 891809493309505558) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 774704900767711243)) (node (node (lf 11208532131) (lf 1117002666804428872) (lf 11208532131) (lf 11208532131)) (node (lf 114912724066449) (lf 720660604922314760) (lf 114912724066449) (lf 114912724066449)) (node (lf 991349) (lf 8191237162221244547104) (lf 991349) (lf 991349)) (lf 123154362794068))) (node (node (node (lf 13221601413) (lf 1026906483659030556) (lf 13221601413) (lf 13221601413)) (node (lf 12349374612) (lf 9150621008329054142554) (lf 12349374612) (lf 12349374612)) (node (lf 6241869853) (lf 7231799293808627335180) (lf 6241869853) (lf 6241869853)) (node (lf 3522845) (lf 127557308973136) (lf 3522845) (lf 3522845))) (node (node (lf 2214731785) (lf 8412724198492798189612) (lf 2214731785) (lf 2214731785)) (node (lf 113812943986883) (lf 1130496975025029142) (lf 113812943986883) (lf 113812943986883)) (node (lf 6778806339) (lf 7305631310497920057364) (lf 6778806339) (lf 6778806339)) (lf 3375461)) (node (node (lf 15944730714125) (lf 1035937877941076040) (lf 15944730714125) (lf 15944730714125)) (node (lf 121509793849541) (lf 1130534361507938372) (lf 121509793849541) (lf 121509793849541)) (node (lf 13355938164705535475754) (lf 8191246163922941165590) (lf 13355938164705535475754) (lf 13355938164705535475754)) (lf 102266125213740)) (node (node (lf 1026915284114751620) (lf 1035940071327039564) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 48933972369477) (lf 96768163627016) (lf 48933972369477) (lf 48933972369477)) (node (lf 206716307144792) (lf 7969885242734605287460) (lf 206716307144792) (lf 206716307144792)) (lf 1035947767908483083))) (node (node (node (lf 598025) (lf 9150620974244193681436) (lf 598025) (lf 598025)) (node (lf 137451504222362) (lf 138004682154094) (lf 137451504222362) (lf 137451504222362)) (node (lf 6510338139) (lf 7453205258689818394636) (lf 6510338139) (lf 6510338139)) (node (lf 3457325) (lf 7969930297422576746566) (lf 3457325) (lf 3457325))) (node (node (lf 14161191059) (lf 126456320933990) (lf 14161191059) (lf 14161191059)) (node (lf 44535120437257) (lf 1130517866014703642) (lf 44535120437257) (lf 44535120437257)) (node (lf 130307497681061) (lf 127555698065428) (lf 130307497681061) (lf 130307497681061)) (lf 3375473)) (node (node (lf 720662262378037388) (lf 1026940574290968666) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1695823) (lf 1130534363252768862) (lf 1695823) (lf 1695823)) (node (lf 15906676909) (lf 7231889373497756303386) (lf 15906676909) (lf 15906676909)) (lf 119858982346842)) (node (node (lf 1342096881098178570) (lf 9150593979034708475980) (lf 1342096881098178570) (lf 1342096881098178570)) (node (lf 48934106603593) (lf 15570698248) (lf 48934106603593) (lf 48934106603593)) (node (lf 2056411) (lf 1044953871946547238) (lf 2056411) (lf 2056411)) (lf 136347495776267)))) (node (node (node (node (lf 286739) (lf 900822190525055004) (lf 286739) (lf 286739)) (node (lf 130304007577771) (lf 123152416637012) (lf 130304007577771) (lf 130304007577771)) (node (lf 15034163400) (lf 999913472794427400) (lf 15034163400) (lf 15034163400)) (node (lf 3195139) (lf 936857585956028486) (lf 3195139) (lf 3195139))) (node (node (lf 112711552835717) (lf 900814489111822380) (lf 112711552835717) (lf 112711552835717)) (node (lf 1613893) (lf 138004682096648) (lf 1613893) (lf 1613893)) (node (lf 12986944728738600517712) (lf 127555697999884) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3375437)) (node (node (lf 2214780937) (lf 123157516910676) (lf 2214780937) (lf 2214780937)) (node (lf 50032947060803) (lf 1130514568285077542) (lf 50032947060803) (lf 50032947060803)) (node (lf 135805726957799) (lf 7969714098252183502870) (lf 135805726957799) (lf 135805726957799)) (lf 3416479)) (node (node (lf 1008894837821505680) (lf 109956934828104) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 16040845519) (lf 972858889278226440) (lf 16040845519) (lf 16040845519)) (node (lf 958547) (lf 7453250305681208459296) (lf 958547) (lf 958547)) (lf 918844280247222283))) (node (node (node (lf 1597587) (lf 8043699236229295472668) (lf 1597587) (lf 1597587)) (node (lf 11745452199) (lf 125351439925334) (lf 11745452199) (lf 11745452199)) (node (lf 122610245066955) (lf 7231790286609372577804) (lf 122610245066955) (lf 122610245066955)) (node (lf 3227927) (lf 891820490707484740) (lf 3227927) (lf 3227927))) (node (node (lf 1695883) (lf 1116987273641623596) (lf 1695883) (lf 1695883)) (node (lf 918844288368394372) (lf 1130488178797658132) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 123709622460577) (lf 792716007721582612) (lf 123709622460577) (lf 123709622460577)) (lf 3440987)) (node (node (lf 120407060603027) (lf 1026943872557416544) (lf 120407060603027) (lf 120407060603027)) (node (lf 44535388921869) (lf 138002266718282) (lf 44535388921869) (lf 44535388921869)) (node (lf 136904835915977) (lf 127555161210902) (lf 136904835915977) (lf 136904835915977)) (lf 85767544340491)) (node (node (lf 15235080355) (lf 9150566955237920948296) (lf 15235080355) (lf 15235080355)) (node (lf 8265082710607389065360) (lf 96767760924680) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 8121147495) (lf 1044946174962384928) (lf 8121147495) (lf 8121147495)) (lf 7114227723))) (node (node (node (lf 882795696851353733) (lf 8412697168098940895260) (lf 882795696851353733) (lf 882795696851353733)) (node (lf 135802102669479) (lf 1035951066711900256) (lf 135802102669479) (lf 135802102669479)) (node (lf 6241820749) (lf 8781325796003048243212) (lf 6241820749) (lf 6241820749)) (node (lf 3309863) (lf 1071978769453793374) (lf 3309863) (lf 3309863))) (node (node (lf 11879456909) (lf 1026915280154820652) (lf 11879456909) (lf 11879456909)) (node (lf 8486430125394151096454) (lf 1130514567211335702) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15369789603) (lf 792723704303091732) (lf 15369789603) (lf 15369789603)) (lf 3506533)) (node (node (lf 85837127663781805736280084) (lf 1008918479200059468) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 121510062301381) (lf 1130525565549002822) (lf 121510062301381) (lf 121510062301381)) (node (lf 1941613) (lf 1044949472826228758) (lf 1941613) (lf 1941613)) (lf 94563771711499)) (node (node (lf 100617059360931) (lf 1008918473160179788) (lf 100617059360931) (lf 100617059360931)) (node (lf 102762974708232082422267924) (lf 936839987327189000) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 136905775456473) (lf 8781623046772594769956) (lf 136905775456473) (lf 136905775456473)) (lf 1026943869403299936))) (node (node (node (lf 352267) (lf 918834391085056044) (lf 352267) (lf 352267)) (node (lf 499745) (lf 137999044263944) (lf 499745) (lf 499745)) (node (lf 12913153249393756520526) (lf 1044926382410612748) (lf 12913153249393756520526) (lf 12913153249393756520526)) (node (lf 3408193) (lf 1044953874094030918) (lf 3408193) (lf 3408193))) (node (node (lf 945840594210685075) (lf 109963377279048) (lf 945840594210685075) (lf 945840594210685075)) (node (lf 114912455614661) (lf 1130494776672829472) (lf 114912455614661) (lf 114912455614661)) (node (lf 128108474179749) (lf 7969876226739257507860) (lf 128108474179749) (lf 128108474179749)) (lf 3482023)) (node (node (lf 990879889489035404) (lf 1026943872825852000) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 7449747535) (lf 720652908340805640) (lf 7449747535) (lf 7449747535)) (node (lf 7449960551) (lf 7969759136447480545306) (lf 7449960551) (lf 7449960551)) (lf 126456052113510)) (node (node (lf 102816082665643) (lf 1035940071595622476) (lf 102816082665643) (lf 102816082665643)) (node (lf 66526963769431) (lf 114361557975048) (lf 66526963769431) (lf 66526963769431)) (node (lf 761917) (lf 972874287944499242) (lf 761917) (lf 761917)) (lf 7527046286976412385308)))) (node (node (node (node (lf 1106053) (lf 1008908581582143516) (lf 1106053) (lf 1106053)) (node (lf 97318390243469) (lf 1117018059967332436) (lf 97318390243469) (lf 97318390243469)) (node (lf 136354476007624) (lf 1071975465952673800) (lf 136354476007624) (lf 136354476007624)) (node (lf 3482023) (lf 1071965574777389126) (lf 3482023) (lf 3482023))) (node (node (lf 7527046280383705464964) (lf 900814490588217388) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 55531042054213) (lf 1130491476795719692) (lf 55531042054213) (lf 55531042054213)) (node (lf 12986944727638820388896) (lf 8191246158425383026700) (lf 12986944727638820388896) (lf 12986944727638820388896)) (lf 3211601)) (node (node (lf 5972959253) (lf 136351656640596) (lf 5972959253) (lf 5972959253)) (node (lf 99740291179273090748661770) (lf 1130534359494672422) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 128108608413863) (lf 7674584207470803320854) (lf 128108608413863) (lf 128108608413863)) (lf 3539325)) (node (node (lf 1335331) (lf 1035937872303784008) (lf 1335331) (lf 1335331)) (node (lf 6510223437) (lf 96767089754120) (lf 6510223437) (lf 6510223437)) (node (lf 13651122103079349665842) (lf 972874287273410592) (lf 13651122103079349665842) (lf 13651122103079349665842)) (lf 1008916276754251848))) (node (node (node (lf 872488965) (lf 9150503880653881835548) (lf 872488965) (lf 872488965)) (node (lf 11879694508) (lf 8412724223781565628506) (lf 11879694508) (lf 11879694508)) (node (lf 9224371956933029675210) (lf 7969660049559096819724) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3522841) (lf 936857586492899398) (lf 3522841) (lf 3522841))) (node (node (lf 1433759) (lf 1035922479141011500) (lf 1433759) (lf 1433759)) (node (lf 1026932878649892996) (lf 1130512368053829652) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 8302034753247350751392) (lf 1044917586854330388) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 3277151)) (node (node (lf 6862900449933387776138) (lf 126456051875942) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 44535388872717) (lf 15570698357) (lf 44535388872717) (lf 44535388872717)) (node (lf 128108541542600) (lf 127555698081814) (lf 128108541542600) (lf 128108541542600)) (lf 1008892084880637963)) (node (node (lf 6778363941) (lf 1026930673317609544) (lf 6778363941) (lf 6778363941)) (node (lf 1008921229187940496) (lf 936836688792256520) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 7986798679) (lf 1044957170078826528) (lf 7986798679) (lf 7986798679)) (lf 123151745466379))) (node (node (node (lf 319495) (lf 8412724189696705167388) (lf 319495) (lf 319495)) (node (lf 135252279746726) (lf 9150621013826612281444) (lf 135252279746726) (lf 135252279746726)) (node (lf 15101305051) (lf 7231817308207136849932) (lf 15101305051) (lf 15101305051)) (node (lf 3457321) (lf 8191246189211708604484) (lf 3457321) (lf 3457321))) (node (node (lf 14027202705) (lf 1116987273641803820) (lf 14027202705) (lf 14027202705)) (node (lf 1646665) (lf 1130491477735243802) (lf 1646665) (lf 1646665)) (node (lf 1876069) (lf 7305658332095684329492) (lf 1876069) (lf 1876069)) (lf 3457383)) (node (node (lf 88521223397517) (lf 12482953300) (lf 88521223397517) (lf 88521223397517)) (node (lf 130306155323533) (lf 1130534361910591562) (lf 130306155323533) (lf 130306155323533)) (node (lf 7315742765) (lf 8781650060673777647638) (lf 7315742765) (lf 7315742765)) (lf 1116987273641295883)) (node (node (lf 1035923583015338118) (lf 8265123241897275113548) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 52232775720983) (lf 909820588183601160) (lf 52232775720983) (lf 52232775720983)) (node (lf 141303956185273) (lf 127555161341990) (lf 141303956185273) (lf 141303956185273)) (lf 1117015861950873696))) (node (node (node (lf 1400971) (lf 1008906383632629804) (lf 1400971) (lf 1400971)) (node (lf 5033730115) (lf 138000118136840) (lf 5033730115) (lf 5033730115)) (node (lf 1008928926708908190) (lf 7453250294686092181516) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3522881) (lf 1044953874765119568) (lf 3522881) (lf 3522881))) (node (node (lf 10537312389) (lf 1026930678417883208) (lf 10537312389) (lf 10537312389)) (node (lf 128107132035271) (lf 1130514567882424352) (lf 128107132035271) (lf 128107132035271)) (node (lf 1044961022799544484) (lf 7674755343157132083220) (lf 1044961022799544484) (lf 1044961022799544484)) (lf 3252619)) (node (node (lf 10671579287) (lf 125356808683620) (lf 10671579287) (lf 10671579287)) (node (lf 6375989319) (lf 909804095508938760) (lf 6375989319) (lf 6375989319)) (node (lf 7449960551) (lf 8191246166121964421146) (lf 7449960551) (lf 7449960551)) (lf 112162668904459)) (node (node (lf 783720904639398026) (lf 123151745466452) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 8120901719) (lf 130854232637448) (lf 8120901719) (lf 8120901719)) (node (lf 2056413) (lf 7969903260431649685546) (lf 2056413) (lf 2056413)) (lf 8264916049926136627228)))) (node (node (node (node (lf 1597573) (lf 7527172387765978988572) (lf 1597573) (lf 1597573)) (node (lf 792728653582860428) (lf 1026940568519524438) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 52232909840411) (lf 5534689831825006821388) (lf 52232909840411) (lf 52232909840411)) (node (lf 3326221) (lf 127557308907600) (lf 3326221) (lf 3326221))) (node (node (lf 1216014781417340934) (lf 8412634126500250615852) (lf 1216014781417340934) (lf 1216014781417340934)) (node (lf 112713432342723) (lf 96766419443724) (lf 112713432342723) (lf 112713432342723)) (node (lf 141302345490649) (lf 8191264172823892541452) (lf 141302345490649) (lf 141302345490649)) (lf 3424597)) (node (node (lf 1269787) (lf 126456051843158) (lf 1269787) (lf 1269787)) (node (lf 120410282221763) (lf 1130517867088445482) (lf 120410282221763) (lf 120410282221763)) (node (lf 9076870068535266394310) (lf 7674593214670058078230) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3441023)) (node (node (lf 3422871587) (lf 1008916274136924232) (lf 3422871587) (lf 3422871587)) (node (lf 114912858317001) (lf 936831191234035720) (lf 114912858317001) (lf 114912858317001)) (node (lf 2056419) (lf 127555698163744) (lf 2056419) (lf 2056419)) (lf 981896874993221643))) (node (node (node (lf 4630618117) (lf 1026906483659014172) (lf 4630618117) (lf 4630618117)) (node (lf 11879678096) (lf 8486529214475047567450) (lf 11879678096) (lf 11879678096)) (node (lf 1810525) (lf 5682272791614206427148) (lf 1810525) (lf 1810525)) (node (lf 3391773) (lf 999910180299456586) (lf 3391773) (lf 3391773))) (node (node (lf 1187857) (lf 8412697176895033917484) (lf 1187857) (lf 1187857)) (node (lf 98530627489893313900199942) (lf 1130488178931875862) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 9445746396616225063072) (lf 7453178241490100633620) (lf 9445746396616225063072) (lf 9445746396616225063072)) (lf 3440993)) (node (node (lf 8043618172539877081226) (lf 109963645730888) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 114912724082885) (lf 16846225592) (lf 114912724082885) (lf 114912724082885)) (node (lf 59930564976683) (lf 7969876227838769135638) (lf 59930564976683) (lf 59930564976683)) (lf 1116978477548142603)) (node (node (lf 11611185285) (lf 112155958083660) (lf 11611185285) (lf 11611185285)) (node (lf 6107619411) (lf 96768029392904) (lf 6107619411) (lf 6107619411)) (node (lf 2039929) (lf 127555161325604) (lf 2039929) (lf 2039929)) (lf 136348502523990))) (node (node (node (lf 1630343) (lf 8486529180390187106332) (lf 1630343) (lf 1630343)) (node (lf 16711622839) (lf 137999716098084) (lf 16711622839) (lf 16711622839)) (node (lf 15101304989) (lf 8191048000041778364428) (lf 15101304989) (lf 15101304989)) (node (lf 3309867) (lf 8191291225207982391364) (lf 3309867) (lf 3309867))) (node (node (lf 3422773267) (lf 12483739734) (lf 3422773267) (lf 3422773267)) (node (lf 48933703852103) (lf 138000521707546) (lf 48933703852103) (lf 48933703852103)) (node (lf 13134604257418382180388) (lf 972874286468104212) (lf 13134604257418382180388) (lf 13134604257418382180388)) (lf 3457387)) (node (node (lf 88521223348365) (lf 12483117140) (lf 88521223348365) (lf 88521223348365)) (node (lf 8707800064226900869260) (lf 999917872384557144) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7315693645) (lf 7305631313796454940698) (lf 7315693645) (lf 7315693645)) (lf 112162400952396)) (node (node (lf 19864535076) (lf 9150566957436944203852) (lf 19864535076) (lf 19864535076)) (node (lf 103367511432038939215151174) (lf 111062486171656) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1153058410315186360) (lf 7674737338654227218470) (lf 1153058410315186360) (lf 1153058410315186360)) (lf 126452897759334))) (node (node (node (lf 80999653353768227677749252) (lf 918836590108311596) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 14161584323) (lf 138001863180296) (lf 14161584323) (lf 14161584323)) (node (lf 122610177917086) (lf 8781415867995595816972) (lf 122610177917086) (lf 122610177917086)) (node (lf 3211591) (lf 1071984269159415896) (lf 3211591) (lf 3211591))) (node (node (lf 819742003734659206) (lf 112162400534604) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 128107668906181) (lf 1130512369127571492) (lf 128107668906181) (lf 128107668906181)) (node (lf 56631493189671) (lf 1044953870738587668) (lf 56631493189671) (lf 56631493189671)) (lf 3449251)) (node (node (lf 270365) (lf 136351925076074) (lf 270365) (lf 270365)) (node (lf 14027448519) (lf 693635708220506120) (lf 14027448519) (lf 14027448519)) (node (lf 131407076245678) (lf 792723705108398112) (lf 131407076245678) (lf 131407076245678)) (lf 119859250815066)) (node (node (lf 1417261) (lf 136347495612500) (lf 1417261) (lf 1417261)) (node (lf 66526426865737) (lf 972885277557686280) (lf 66526426865737) (lf 66526426865737)) (node (lf 140754267504860) (lf 118759605272664) (lf 140754267504860) (lf 140754267504860)) (lf 102266796474396))))) (node (node (node (node (node (lf 548869) (lf 1008906382558887964) (lf 548869) (lf 548869)) (node (lf 11068532865973856010252) (lf 1117012562409111636) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 8120967257) (lf 127556636950536) (lf 8120967257) (lf 8120967257)) (node (lf 17249018081) (lf 936856486444400708) (lf 17249018081) (lf 17249018081))) (node (node (lf 112710479126669) (lf 102266124976172) (lf 112710479126669) (lf 112710479126669)) (node (lf 14161633475) (lf 138003608223752) (lf 14161633475) (lf 14161633475)) (node (lf 53332689952801) (lf 972874285931233292) (lf 53332689952801) (lf 53332689952801)) (lf 3162443)) (node (node (lf 2214780949) (lf 1117004869988712524) (lf 2214780949) (lf 2214780949)) (node (lf 1044953874766045382) (lf 1130496976098770982) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 131407277777123) (lf 7231844335302459260950) (lf 131407277777123) (lf 131407277777123)) (lf 3219847)) (node (node (lf 123705863954589) (lf 8486421118188385828936) (lf 123705863954589) (lf 123705863954589)) (node (lf 16040714443) (lf 882786895388639240) (lf 16040714443) (lf 16040714443)) (node (lf 24696946768) (lf 7674593220167616217120) (lf 24696946768) (lf 24696946768)) (lf 136351925198968))) (node (node (node (lf 1335435) (lf 900805694495195164) (lf 1335435) (lf 1335435)) (node (lf 11879702699) (lf 123152416637014) (lf 11879702699) (lf 11879702699)) (node (lf 12765561280206010400794) (lf 6272559594774731063308) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 3293455) (lf 127558248431710) (lf 3293455) (lf 3293455))) (node (node (lf 1695889) (lf 1008900880974118956) (lf 1695889) (lf 1695889)) (node (lf 125907571875973) (lf 1130525561656688652) (lf 125907571875973) (lf 125907571875973)) (node (lf 123709890961569) (lf 5903633724897170210836) (lf 123709890961569) (lf 123709890961569)) (lf 3490135)) (node (node (lf 1270064574753816586) (lf 1035947773277290586) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 981897982089117834) (lf 138001864065092) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 9076870067985174806694) (lf 936845489583292438) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 100066027339787)) (node (node (lf 11476967587) (lf 8265123239698251857992) (lf 11476967587) (lf 11476967587)) (node (lf 123709085556881) (lf 765696601867108360) (lf 123709085556881) (lf 123709085556881)) (node (lf 958565) (lf 1044942876427452448) (lf 958565) (lf 958565)) (lf 125351037141003))) (node (node (node (lf 11074183301) (lf 1035913683047989276) (lf 11074183301) (lf 11074183301)) (node (lf 1343636) (lf 1117012562409242714) (lf 1343636) (lf 1343636)) (node (lf 6510321749) (lf 7305586270103599759372) (lf 6510321749) (lf 6510321749)) (node (lf 3211559) (lf 1071971072872398928) (lf 3211559) (lf 3211559))) (node (node (lf 5435957257) (lf 1008900881645305900) (lf 5435957257) (lf 5435957257)) (node (lf 127007083520195) (lf 138000521674774) (lf 127007083520195) (lf 127007083520195)) (node (lf 7181492323) (lf 7674566191972782178324) (lf 7181492323) (lf 7181492323)) (lf 3391845)) (node (node (lf 51129237069837) (lf 109963645894728) (lf 51129237069837) (lf 51129237069837)) (node (lf 130305886871749) (lf 1130514570432561222) (lf 130305886871749) (lf 130305886871749)) (node (lf 13355938164705535279146) (lf 7674755344256643710998) (lf 13355938164705535279146) (lf 13355938164705535279146)) (lf 900814488306286603)) (node (node (lf 1368103) (lf 112157300260940) (lf 1368103) (lf 1368103)) (node (lf 48933972254741) (lf 101166210138120) (lf 48933972254741) (lf 48933972254741)) (node (lf 141303956300009) (lf 7969930278730879074340) (lf 141303956300009) (lf 141303956300009)) (lf 119853881704459))) (node (node (node (lf 1138699) (lf 1116978477548781596) (lf 1138699) (lf 1138699)) (node (lf 499757) (lf 137998104625160) (lf 499757) (lf 499757)) (node (lf 6510338135) (lf 1044923083875680268) (lf 6510338135) (lf 6510338135)) (node (lf 3506477) (lf 8191291226307494019142) (lf 3506477) (lf 3506477))) (node (node (lf 10403111059) (lf 12483739754) (lf 10403111059) (lf 10403111059)) (node (lf 48933166948361) (lf 1130525562596212762) (lf 48933166948361) (lf 48933166948361)) (node (lf 125909316706469) (lf 7305793440084505690132) (lf 125909316706469) (lf 125909316706469)) (lf 3408241)) (node (node (lf 990879889489084564) (lf 1035947773545726042) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 5436465227) (lf 138004683096174) (lf 5436465227) (lf 5436465227)) (node (lf 15906480301) (lf 7305676349792728727578) (lf 15906480301) (lf 15906480301)) (lf 119858981978123)) (node (node (lf 10994736873683535806474) (lf 8486529206778466173004) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 66526426882133) (lf 130853695766536) (lf 66526426882133) (lf 66526426882133)) (node (lf 2056379) (lf 8781623047872106397734) (lf 2056379) (lf 2056379)) (lf 136348770959466)))) (node (node (node (node (lf 548883) (lf 918836589034569756) (lf 548883) (lf 548883)) (node (lf 95119232770189) (lf 1117015860944044116) (lf 95119232770189) (lf 95119232770189)) (node (lf 16644833497) (lf 127557308121096) (lf 16644833497) (lf 16644833497)) (node (lf 3252619) (lf 972886382975057990) (lf 3252619) (lf 3252619))) (node (node (lf 112711552966797) (lf 900814489246040108) (lf 112711552966797) (lf 112711552966797)) (node (lf 55530236715075) (lf 666609718516678668) (lf 55530236715075) (lf 55530236715075)) (node (lf 12986944728738600517664) (lf 1044942875085275148) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3391821)) (node (node (lf 5972959255) (lf 125356540198996) (lf 5972959255) (lf 5972959255)) (node (lf 58829979623499) (lf 1130517866820010022) (lf 58829979623499) (lf 58829979623499)) (node (lf 131407277777095) (lf 8191075027137100775446) (lf 131407277777095) (lf 131407277777095)) (lf 3441021)) (node (node (lf 123156108132508) (lf 981894675970031688) (lf 123156108132508) (lf 123156108132508)) (node (lf 1712209) (lf 127553281097736) (lf 1712209) (lf 1712209)) (node (lf 974947) (lf 101166882226208) (lf 974947) (lf 974947)) (lf 109956800512011))) (node (node (node (lf 1597603) (lf 8265060165114212745244) (lf 1597603) (lf 1597603)) (node (lf 16040452267) (lf 1117018059967332438) (lf 16040452267) (lf 16040452267)) (node (lf 122610245066907) (lf 7305577262904345001996) (lf 122610245066907) (lf 122610245066907)) (node (lf 3277079) (lf 936856486981271620) (lf 3277079) (lf 3277079))) (node (node (lf 1302663) (lf 981879282807259180) (lf 1302663) (lf 1302663)) (node (lf 8412634141899923931268) (lf 1130491477332590612) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 141302345441441) (lf 828744804740546580) (lf 141302345441441) (lf 141302345441441)) (lf 3473755)) (node (node (lf 120409073885339) (lf 1035951071812173920) (lf 120409073885339) (lf 120409073885339)) (node (lf 42336231399437) (lf 138002669371472) (lf 42336231399437) (lf 42336231399437)) (node (lf 136904835899593) (lf 1071953478404653078) (lf 136904835899593) (lf 136904835899593)) (lf 85767678558219)) (node (node (lf 15235113123) (lf 1008916274808094792) (lf 15235113123) (lf 15235113123)) (node (lf 941365585509941392) (lf 101165807435784) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 8121147479) (lf 8191291205416773091360) (lf 8121147479) (lf 8121147479)) (lf 136347495596043))) (node (node (node (lf 1105927) (lf 8486484144393913319452) (lf 1105927) (lf 1105927)) (node (lf 135802102669463) (lf 9150621011627589025888) (lf 135802102669463) (lf 135802102669463)) (node (lf 6241820701) (lf 6272586616372495335436) (lf 6241820701) (lf 6241820701)) (node (lf 3375401) (lf 130857454469230) (lf 3375401) (lf 3375401))) (node (node (lf 14026940557) (lf 9150611975841031946284) (lf 14026940557) (lf 14026940557)) (node (lf 1035937878814244998) (lf 1130517865746268182) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 15504007363) (lf 7305649324896429572116) (lf 15504007363) (lf 15504007363)) (lf 3539301)) (node (node (lf 85837127663781805736280076) (lf 1035940076964331596) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 130306155323589) (lf 1130534361642156102) (lf 130306155323589) (lf 130306155323589)) (node (lf 893035) (lf 8191327228716233981974) (lf 893035) (lf 893035)) (lf 1008900880973791243)) (node (node (lf 127005875298467) (lf 1035940071327055948) (lf 127005875298467) (lf 127005875298467)) (node (lf 102762974726246480931749908) (lf 127554489204744) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 136905775456441) (lf 1071984265669754916) (lf 136905775456441) (lf 136905775456441)) (lf 1035951068658057312))) (node (node (node (lf 614411) (lf 100067101540396) (lf 614411) (lf 614411)) (node (lf 21475328032) (lf 137999446966280) (lf 21475328032) (lf 21475328032)) (node (lf 123710025195727) (lf 828755799320117260) (lf 123710025195727) (lf 123710025195727)) (node (lf 3440961) (lf 1044957172628963398) (lf 3440961) (lf 3440961))) (node (node (lf 1220629) (lf 109963377295432) (lf 1220629) (lf 1220629)) (node (lf 119310502125765) (lf 1130496975696117792) (lf 119310502125765) (lf 119310502125765)) (node (lf 130307497435301) (lf 7674737328758622568468) (lf 130307497435301) (lf 130307497435301)) (lf 3506545)) (node (node (lf 10805829787) (lf 1035951072080609376) (lf 10805829787) (lf 10805829787)) (node (lf 5302214727) (lf 96766418583560) (lf 5302214727) (lf 5302214727)) (node (lf 909419) (lf 8781415875692177211418) (lf 909419) (lf 909419)) (lf 12214681611)) (node (node (lf 102815948431523) (lf 9150621000632472748108) (lf 102815948431523) (lf 102815948431523)) (node (lf 6510288983) (lf 118759604551688) (lf 6510288983) (lf 6510288983)) (node (lf 1711431637323710524) (lf 127555161374762) (lf 1711431637323710524) (lf 1711431637323710524)) (lf 774704903452196892)))) (node (node (node (node (lf 1138821) (lf 1035930179346415644) (lf 1138821) (lf 1138821)) (node (lf 130304007577765) (lf 126450951569492) (lf 130304007577765) (lf 130304007577765)) (node (lf 1794139) (lf 127558247759880) (lf 1794139) (lf 1794139)) (node (lf 3514795) (lf 1071967773800644682) (lf 3514795) (lf 3514795))) (node (node (lf 7527046286980976582794) (lf 918828887621337132) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 55531042086981) (lf 1130493675819008012) (lf 55531042086981) (lf 55531042086981)) (node (lf 123710025212121) (lf 8781541968785162420236) (lf 123710025212121) (lf 123710025212121)) (lf 3342673)) (node (node (lf 5972860937) (lf 119858981978198) (lf 5972860937) (lf 5972860937)) (node (lf 99740291233317385788735498) (lf 138000521838634) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 131407143526599) (lf 7969732112650693017622) (lf 131407143526599) (lf 131407143526599)) (lf 3359103)) (node (node (lf 2617548835) (lf 109958277005384) (lf 2617548835) (lf 2617548835)) (node (lf 5436448785) (lf 101165136265224) (lf 5436448785) (lf 5436448785)) (node (lf 2056439) (lf 127555161292832) (lf 2056439) (lf 2056439)) (lf 1026930672914726923))) (node (node (node (lf 2483101701) (lf 85767679016988) (lf 2483101701) (lf 2483101701)) (node (lf 97318457409680) (lf 8486511200076538052698) (lf 97318457409680) (lf 97318457409680)) (node (lf 9224371956933029675162) (lf 8191020978444014092300) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3195163) (lf 972886383511928902) (lf 3195163) (lf 3195163))) (node (node (lf 1695903) (lf 94565114232876) (lf 1695903) (lf 1695903)) (node (lf 1630279) (lf 1130514567077117972) (lf 1630279) (lf 1630279)) (node (lf 9445746397716005191840) (lf 6272586620770541846548) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 3318163)) (node (node (lf 8043492070650799079562) (lf 1117019163639873638) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 51132727140365) (lf 16846225584) (lf 51132727140365) (lf 51132727140365)) (node (lf 1117020816129425608) (lf 7305793441184017317910) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 1026906483658555403)) (node (node (lf 11611185315) (lf 9150611991234194735176) (lf 11611185315) (lf 11611185315)) (node (lf 1728595) (lf 972865486348091400) (lf 1728595) (lf 1728595)) (node (lf 16712130791) (lf 891809494249029668) (lf 16712130791) (lf 16712130791)) (lf 125353386082390))) (node (node (node (lf 581639) (lf 8486511165991677591580) (lf 581639) (lf 581639)) (node (lf 135252279746710) (lf 1117018059967381604) (lf 135252279746710) (lf 135252279746710)) (node (lf 14832853197) (lf 7305604284502109274124) (lf 14832853197) (lf 14832853197)) (node (lf 3522857) (lf 1044943978355015748) (lf 3522857) (lf 3522857))) (node (node (lf 1204243) (lf 109963646517320) (lf 1204243) (lf 1204243)) (node (lf 44535120453701) (lf 1130493676758532122) (lf 44535120453701) (lf 44535120453701)) (node (lf 13134604257418382426180) (lf 7674593213570546450452) (lf 13134604257418382426180) (lf 13134604257418382426180)) (lf 3359083)) (node (node (lf 121506840682651) (lf 119859250413652) (lf 121506840682651) (lf 121506840682651)) (node (lf 130305886822541) (lf 1130522267685158992) (lf 130305886822541) (lf 130305886822541)) (node (lf 893029) (lf 1071984264730230806) (lf 893029) (lf 893029)) (lf 12483739783)) (node (node (lf 1035927981061849222) (lf 8412697194487219961932) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 48934106488855) (lf 12349472776) (lf 48934106488855) (lf 48934106488855)) (node (lf 141303956054201) (lf 1071953479478394918) (lf 141303956054201) (lf 141303956054201)) (lf 1117015860944044043))) (node (node (node (lf 1663115) (lf 1026920782142144556) (lf 1663115) (lf 1663115)) (node (lf 5033746499) (lf 11812118536) (lf 5033746499) (lf 5033746499)) (node (lf 123160269373598) (lf 7674611223571009454092) (lf 123160269373598) (lf 123160269373598)) (node (lf 3547567) (lf 1044957173300052048) (lf 3547567) (lf 3547567))) (node (node (lf 85771907383428) (lf 1035937877672640584) (lf 85771907383428) (lf 85771907383428)) (node (lf 128107668906183) (lf 1130517866417356832) (lf 128107668906183) (lf 128107668906183)) (node (lf 1062975421309026468) (lf 7969930269934786052116) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3375481)) (node (node (lf 14966579355) (lf 1117018064396681316) (lf 14966579355) (lf 14966579355)) (node (lf 7449731143) (lf 936825693675814920) (lf 7449731143) (lf 7449731143)) (node (lf 16040902862) (lf 7969903251635556663322) (lf 16040902862) (lf 16040902862)) (lf 12482953227)) (node (node (lf 837765199746654346) (lf 125351037157460) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 53332287332425) (lf 891820483057057800) (lf 53332287332425) (lf 53332287332425)) (node (lf 2105581) (lf 107764488994884) (lf 2105581) (lf 2105581)) (lf 8486276978811053899804)))) (node (node (node (node (lf 1204359) (lf 900805693018800156) (lf 1204359) (lf 1204359)) (node (lf 1062946280693907620) (lf 1035947767908483158) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 50033349713947) (lf 5682263784414951669772) (lf 50033349713947) (lf 50033349713947)) (node (lf 3162383) (lf 1071971072335528016) (lf 3162383) (lf 3162383))) (node (node (lf 1187979) (lf 918828889097732140) (lf 1187979) (lf 1187979)) (node (lf 125907571876035) (lf 138000521592844) (lf 125907571876035) (lf 125907571876035)) (node (lf 123710025179297) (lf 1044946173620207628) (lf 123710025179297) (lf 123710025179297)) (lf 3473749)) (node (node (lf 50029725442067) (lf 12214681686) (lf 50029725442067) (lf 50029725442067)) (node (lf 8043708269824413548682) (lf 1130525563669954602) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 9076870068535266394278) (lf 7969741119849947774998) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3473791)) (node (node (lf 6644097059) (lf 1026930672914841672) (lf 6644097059) (lf 6644097059)) (node (lf 123709085573325) (lf 972859988789870600) (lf 123709085573325) (lf 123709085573325)) (node (lf 2056403) (lf 7305793446681575456800) (lf 2056403) (lf 2056403)) (lf 1008918473160097803))) (node (node (node (lf 4630814725) (lf 1035913683047972892) (lf 4630814725) (lf 4630814725)) (node (lf 12416491669) (lf 1026940568922259546) (lf 12416491669) (lf 12416491669)) (node (lf 6510321755) (lf 6124994649384040972300) (lf 6510321755) (lf 6510321755)) (node (lf 3440925) (lf 127556906319946) (lf 3440925) (lf 3440925))) (node (node (lf 1140957193) (lf 8486484153190006341676) (lf 1140957193) (lf 1140957193)) (node (lf 98531217785703672605851654) (lf 1130491477466808342) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1859683) (lf 792721505279803412) (lf 1859683) (lf 1859683)) (lf 3490145)) (node (node (lf 1286173) (lf 981894682412531784) (lf 1286173) (lf 1286173)) (node (lf 121510062301387) (lf 1130512371275055172) (lf 121510062301387) (lf 121510062301387)) (node (lf 61030076604459) (lf 8191237156723686408214) (lf 61030076604459) (lf 61030076604459)) (lf 100067101958188)) (node (node (lf 15369347237) (lf 981896874993287244) (lf 15369347237) (lf 15369347237)) (node (lf 14698569923) (lf 882795691481792520) (lf 14698569923) (lf 14698569923)) (node (lf 1693419988264583256) (lf 891813892295540772) (lf 1693419988264583256) (lf 1693419988264583256)) (lf 136347495612427))) (node (node (node (lf 73733) (lf 1026906484061798428) (lf 73733) (lf 73733)) (node (lf 16644513974) (lf 137999850315814) (lf 16644513974) (lf 16644513974)) (node (lf 14832738461) (lf 8781343810401557757964) (lf 14832738461) (lf 14832738461)) (node (lf 3375405) (lf 1044949475913236548) (lf 3375405) (lf 3375405))) (node (node (lf 5570256915) (lf 119859251167322) (lf 5570256915) (lf 5570256915)) (node (lf 44535120453641) (lf 138001058578458) (lf 44535120453641) (lf 44535120453641)) (node (lf 130307766132963) (lf 127555161194516) (lf 130307766132963) (lf 130307766132963)) (lf 3506539)) (node (node (lf 121506840682645) (lf 136351925076052) (lf 121506840682645) (lf 121506840682645)) (node (lf 8707854109071898132620) (lf 138004280311896) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7315693613) (lf 8191102050933888303130) (lf 7315693613) (lf 7315693613)) (lf 12214919252)) (node (node (lf 19864535048) (lf 8412724216084984234060) (lf 19864535048) (lf 19864535048)) (node (lf 103367511432038939215151126) (lf 114361021104136) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1153058410315055288) (lf 7969885243834116915238) (lf 1153058410315055288) (lf 1153058410315055288)) (lf 126450951569419))) (node (node (node (lf 81000833945388945089052676) (lf 102266124795948) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 15235326147) (lf 138001997414408) (lf 15235326147) (lf 15235326147)) (node (lf 1843297) (lf 101166882062348) (lf 1843297) (lf 1843297)) (lf 3227975)) (node (node (lf 86871553228934) (lf 112162400550988) (lf 86871553228934) (lf 86871553228934)) (node (lf 128107668971721) (lf 1130514568150859812) (lf 128107668971721) (lf 128107668971721)) (node (lf 65428391780423) (lf 8781650059574266019860) (lf 65428391780423) (lf 65428391780423)) (lf 3473785)) (node (node (lf 6509830173) (lf 918844280784126024) (lf 6509830173) (lf 6509830173)) (node (lf 14966989007) (lf 720657306387382280) (lf 14966989007) (lf 14966989007)) (node (lf 131407076245678) (lf 7674584212968361459744) (lf 131407076245678) (lf 131407076245678)) (lf 126456320278539)) (node (node (lf 33538124898341) (lf 1008926169741606996) (lf 33538124898341) (lf 33538124898341)) (node (lf 5973385289) (lf 127556502716424) (lf 5973385289) (lf 5973385289)) (node (lf 974959) (lf 122058140155998) (lf 974959) (lf 974959)) (lf 900819991501799452))))) (node (node (node (node (node (lf 155659) (lf 100066027978780) (lf 155659) (lf 155659)) (node (lf 97318390292645) (lf 1026943867054456916) (lf 97318390292645) (lf 97318390292645)) (node (lf 8120901705) (lf 936859778536783880) (lf 8120901705) (lf 8120901705)) (node (lf 17249009888) (lf 972885283463430212) (lf 17249009888) (lf 17249009888))) (node (node (lf 95118293049477) (lf 1116994973712973868) (lf 95118293049477) (lf 95118293049477)) (node (lf 15235375299) (lf 16846225416) (lf 15235375299) (lf 15235375299)) (node (lf 53332555735073) (lf 127555161128972) (lf 53332555735073) (lf 53332555735073)) (lf 3195211)) (node (node (lf 1543675913) (lf 12214517844) (lf 1543675913) (lf 1543675913)) (node (lf 1044953874766045380) (lf 138000521805862) (lf 1044953874766045380) (lf 1044953874766045380)) (node (lf 128108608643271) (lf 7305631311597431685142) (lf 128108608643271) (lf 128108608643271)) (lf 3375485)) (node (node (lf 123705863938193) (lf 918844282260521032) (lf 123705863938193) (lf 123705863938193)) (node (lf 14966972615) (lf 891794094777597960) (lf 14966972615) (lf 14966972615)) (node (lf 974965) (lf 7969741125347505913888) (lf 974965) (lf 974965)) (lf 136351925075979))) (node (node (node (lf 1597579) (lf 918820091528314908) (lf 1597579) (lf 1597579)) (node (lf 11879702695) (lf 1117015860944044118) (lf 11879702695) (lf 11879702695)) (node (lf 12765570287405265141786) (lf 792714907673067532) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3326223) (lf 1071978768916922462) (lf 3326223) (lf 3326223))) (node (node (lf 1302667) (lf 1026915279752036396) (lf 1302667) (lf 1302667)) (node (lf 125907840311429) (lf 1130534357749841932) (lf 125907840311429) (lf 125907840311429)) (node (lf 123709890896033) (lf 6051207677487115059220) (lf 123709890896033) (lf 123709890896033)) (lf 3359067)) (node (node (lf 102815008792731) (lf 119858982109274) (lf 102815008792731) (lf 102815008792731)) (node (lf 1679437) (lf 108863463268422) (lf 1679437) (lf 1679437)) (node (lf 136904835916005) (lf 972874286602321942) (lf 136904835916005) (lf 136904835916005)) (lf 102265050595339)) (node (node (lf 15235063971) (lf 8412697192288196706376) (lf 15235063971) (lf 15235063971)) (node (lf 123709085524113) (lf 96767358222344) (lf 123709085524113) (lf 123709085524113)) (node (lf 958549) (lf 7969885240535582031904) (lf 958549) (lf 958549)) (lf 126450682986507))) (node (node (node (lf 13221666949) (lf 85769021210652) (lf 13221666949) (lf 13221666949)) (node (lf 12349374612) (lf 1026943867457142880) (lf 12349374612) (lf 12349374612)) (node (lf 6510321741) (lf 7453160222693544607756) (lf 6510321741) (lf 6510321741)) (node (lf 3227943) (lf 999917876880851032) (lf 3227943) (lf 3227943))) (node (node (lf 5436088337) (lf 9150593961442522431532) (lf 5436088337) (lf 5436088337)) (node (lf 127007486189767) (lf 1130511268676403222) (lf 127007486189767) (lf 127007486189767)) (node (lf 15504023779) (lf 7969714097152671875092) (lf 15504023779) (lf 15504023779)) (lf 3424613)) (node (node (lf 18143888187405) (lf 1117002671233892424) (lf 18143888187405) (lf 18143888187405)) (node (lf 112713566560397) (lf 1130517868967493702) (lf 112713566560397) (lf 112713566560397)) (node (lf 13355929156955920744490) (lf 7969930271034297679894) (lf 13355929156955920744490) (lf 13355929156955920744490)) (lf 94563637493771)) (node (node (lf 6912532515) (lf 1117004865827668044) (lf 6912532515) (lf 6912532515)) (node (lf 102762974726248130400632900) (lf 882796790993436680) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 141303956299993) (lf 1044949473765752868) (lf 141303956299993) (lf 141303956299993)) (lf 1117012562409111563))) (node (node (node (lf 106507) (lf 102266796605484) (lf 106507) (lf 106507)) (node (lf 499741) (lf 137998641561608) (lf 499741) (lf 499741)) (node (lf 6376087639) (lf 7969741114352389636108) (lf 6376087639) (lf 6376087639)) (node (lf 3522861) (lf 1044949476047454278) (lf 3522861) (lf 3522861))) (node (node (lf 14161207443) (lf 136351925583992) (lf 14161207443) (lf 14161207443)) (node (lf 48933703852041) (lf 138004279803930) (lf 48933703852041) (lf 48933703852041)) (node (lf 130307766132933) (lf 7453367392674450538516) (lf 130307766132933) (lf 130307766132933)) (lf 3441009)) (node (node (lf 990879889489084556) (lf 119859250544730) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 5436465223) (lf 666609712007053320) (lf 5436465223) (lf 5436465223)) (node (lf 130307430383788) (lf 7453250302382673575962) (lf 130307430383788) (lf 130307430383788)) (lf 123157517230176)) (node (node (lf 1342130966025822218) (lf 1026932872340865100) (lf 1342130966025822218) (lf 1342130966025822218)) (node (lf 5973401685) (lf 107764488110088) (lf 5973401685) (lf 5973401685)) (node (lf 893021) (lf 1071984265803972646) (lf 893021) (lf 893021)) (lf 819749700650762268)))) (node (node (node (node (lf 548899) (lf 102265051054108) (lf 548899) (lf 548899)) (node (lf 130303739125925) (lf 1035953265466703956) (lf 130303739125925) (lf 130303739125925)) (node (lf 16644776136) (lf 999917870841004040) (lf 16644776136) (lf 16644776136)) (node (lf 3318163) (lf 999907980739330118) (lf 3318163) (lf 3318163))) (node (node (lf 6346382602072256233604) (lf 8043681230626878980140) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 46734412161093) (lf 1130484879725854732) (lf 46734412161093) (lf 46734412161093)) (node (lf 12986944728738600452128) (lf 7453376395475658784780) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 3457357)) (node (node (lf 5972877321) (lf 126456051843156) (lf 5972877321) (lf 5972877321)) (node (lf 58829979607107) (lf 1130525563401519142) (lf 58829979607107) (lf 58829979607107)) (node (lf 131407277777063) (lf 1044923084546768918) (lf 131407277777063) (lf 131407277777063)) (lf 3473789)) (node (node (lf 123156108132496) (lf 1008916274136907848) (lf 123156108132496) (lf 123156108132496)) (node (lf 53331750395977) (lf 720658405899026440) (lf 53331750395977) (lf 53331750395977)) (node (lf 974931) (lf 891809493980594208) (lf 974931) (lf 974931)) (lf 109960223178824))) (node (node (node (lf 7158066364012550996100) (lf 8412634117704157593628) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 16040452263) (lf 1117019159478976598) (lf 16040452263) (lf 16040452263)) (node (lf 122610245001371) (lf 7453151215494289850380) (lf 122610245001371) (lf 122610245001371)) (node (lf 3293463) (lf 972885284000301124) (lf 3293463) (lf 3293463))) (node (node (lf 1433735) (lf 1008900880974135340) (lf 1433735) (lf 1433735)) (node (lf 1026930679425286276) (lf 1130496974890811412) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 141302345375905) (lf 7674521155976508391444) (lf 141302345375905) (lf 141302345375905)) (lf 3490139)) (node (node (lf 120409073901723) (lf 123157516992608) (lf 120409073901723) (lf 120409073901723)) (node (lf 51132727140421) (lf 118759067918424) (lf 51132727140421) (lf 51132727140421)) (node (lf 1117020816129425608) (lf 936849887629803542) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 981870486713761803)) (node (node (lf 1017906985415508131) (lf 9150593976835685220424) (lf 1017906985415508131) (lf 1017906985415508131)) (node (lf 1008921229322190992) (lf 882793492458504200) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 974951) (lf 8191327234213792120864) (lf 974951) (lf 974951)) (lf 119855827861590))) (node (node (node (lf 73735) (lf 981870487788011548) (lf 73735) (lf 73735)) (node (lf 135801968320663) (lf 1117015860944126048) (lf 135801968320663) (lf 135801968320663)) (node (lf 6241755165) (lf 792718206208000012) (lf 6241755165) (lf 6241755165)) (node (lf 3408169) (lf 7674737355146901635140) (lf 3408169) (lf 3408169))) (node (node (lf 11879587985) (lf 1035922479409578028) (lf 11879587985) (lf 11879587985)) (node (lf 1035941177416278150) (lf 1130525562327777302) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 15504007331) (lf 7674584206371291693076) (lf 15504007331) (lf 15504007331)) (lf 3359079)) (node (node (lf 85837127663780156267462668) (lf 112162669150284) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 114912724033677) (lf 1130517869235929162) (lf 114912724033677) (lf 114912724033677)) (node (lf 7315742821) (lf 1044953870872805398) (lf 7315742821) (lf 7315742821)) (lf 1026915279751708683)) (node (node (lf 127005875364007) (lf 112157300277324) (lf 127005875364007) (lf 127005875364007)) (node (lf 102762974726248130400518164) (lf 96768432095240) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 136905775325369) (lf 891809494383247398) (lf 136905775325369) (lf 136905775325369)) (lf 123154362876000))) (node (node (node (lf 1155211) (lf 100067101556780) (lf 1155211) (lf 1155211)) (node (lf 1597507) (lf 137999715434504) (lf 1597507) (lf 1597507)) (node (lf 123710025195679) (lf 7231889365801174908940) (lf 123710025195679) (lf 123710025195679)) (node (lf 3473729) (lf 1071984267951456326) (lf 3473729) (lf 3473729))) (node (node (lf 5704491029) (lf 981894682144096328) (lf 5704491029) (lf 5704491029)) (node (lf 128106595147973) (lf 138000521756704) (lf 128106595147973) (lf 128106595147973)) (node (lf 1062977070778040516) (lf 7969885233938512265236) (lf 1062977070778040516) (lf 1062977070778040516)) (lf 3539313)) (node (node (lf 10805829783) (lf 123157785428064) (lf 10805829783) (lf 10805829783)) (node (lf 6375989323) (lf 101164465094664) (lf 6375989323) (lf 6375989323)) (node (lf 909415) (lf 909828290133966874) (lf 909415) (lf 909415)) (lf 136351656763512)) (node (node (lf 102816082649251) (lf 1117004865827848268) (lf 102816082649251) (lf 102816082649251)) (node (lf 66526426882121) (lf 122058139484168) (lf 66526426882121) (lf 66526426882121)) (node (lf 2105595) (lf 999900283755282474) (lf 2105595) (lf 2105595)) (lf 774704903586414620)))) (node (node (node (node (lf 1204357) (lf 102265051234332) (lf 1204357) (lf 1204357)) (node (lf 130304007577741) (lf 1117019159478976596) (lf 130304007577741) (lf 130304007577741)) (node (lf 52233044189259) (lf 1071978764487606280) (lf 52233044189259) (lf 52233044189259)) (node (lf 3178765) (lf 972891880533196880) (lf 3178765) (lf 3178765))) (node (node (lf 7527046286980775231620) (lf 8043699245025388494892) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 97926090784102505085681668) (lf 1130494775330652172) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 123710025212113) (lf 7674755338759085572108) (lf 123710025212113) (lf 123710025212113)) (lf 3375445)) (node (node (lf 5972959241) (lf 123157516910678) (lf 5972959241) (lf 5972959241)) (node (lf 113813212455107) (lf 1130512369530224682) (lf 113813212455107) (lf 113813212455107)) (node (lf 135805726941383) (lf 1044925283570057238) (lf 135805726941383) (lf 135805726941383)) (lf 3383707)) (node (node (lf 2885984291) (lf 1117002666804412488) (lf 2885984291) (lf 2885984291)) (node (lf 6510223433) (lf 882787994900283400) (lf 6510223433) (lf 6510223433)) (node (lf 2023651) (lf 1071953479075741728) (lf 2023651) (lf 2023651)) (lf 112159246434380))) (node (node (node (lf 4630585349) (lf 981870486714220572) (lf 4630585349) (lf 4630585349)) (node (lf 97318457409680) (lf 1008926170412744794) (lf 97318457409680) (lf 97318457409680)) (node (lf 9224371956933029609626) (lf 1044916486805815308) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3277083) (lf 127556637884486) (lf 3277083) (lf 3277083))) (node (node (lf 1695919) (lf 1116987273641639980) (lf 1695919) (lf 1695919)) (node (lf 56630687899719) (lf 1130517865612050452) (lf 56630687899719) (lf 56630687899719)) (node (lf 9445746397716005126304) (lf 7231817312605183361044) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 3375457)) (node (node (lf 8043618172539944263818) (lf 136351656640618) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 100344827939109294114947084) (lf 130853695823982) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 136355080093896) (lf 7453367393773962166294) (lf 136355080093896) (lf 136355080093896)) (lf 1035913683047514123)) (node (node (lf 125905692565667) (lf 1035937872572366920) (lf 125905692565667) (lf 125905692565667)) (node (lf 5839167571) (lf 999887084514967560) (lf 5839167571) (lf 5839167571)) (node (lf 16712130743) (lf 909823892758544420) (lf 16712130743) (lf 16712130743)) (lf 125351037157387))) (node (node (node (lf 1237127) (lf 1008892085552283676) (lf 1237127) (lf 1237127)) (node (lf 1107986675685179542) (lf 1117019159479009382) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 14832853149) (lf 7453178237092054122508) (lf 14832853149) (lf 14832853149)) (node (lf 3195179) (lf 1044946177378304068) (lf 3195179) (lf 3195179))) (node (node (lf 1812111379) (lf 112162669772876) (lf 1812111379) (lf 1812111379)) (node (lf 48933166964805) (lf 1130494776270176282) (lf 48933166964805) (lf 48933166964805)) (node (lf 13134604257418382426148) (lf 891809493175287828) (lf 13134604257418382426148) (lf 13134604257418382426148)) (lf 3391851)) (node (node (lf 86322065875085) (lf 123157785346132) (lf 86322065875085) (lf 86322065875085)) (node (lf 8707854109071898132676) (lf 1130525566220091472) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 893005) (lf 6272613645666841002010) (lf 893005) (lf 893005)) (lf 12483739659)) (node (node (lf 1035927981531652230) (lf 8486484170782192386124) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 52232641372183) (lf 107763951239176) (lf 52232641372183) (lf 52232641372183)) (node (lf 136904835801273) (lf 891813892429758502) (lf 136904835801273) (lf 136904835801273)) (lf 125351439925259))) (node (node (node (lf 1155085) (lf 100067101720620) (lf 1155085) (lf 1155085)) (node (lf 13356277955) (lf 16845766664) (lf 13356277955) (lf 13356277955)) (node (lf 1008928926708908190) (lf 7969759128750899150860) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3227973) (lf 1071984268622544976) (lf 3227973) (lf 3227973))) (node (node (lf 1237015) (lf 109963377459272) (lf 1237015) (lf 1237015)) (node (lf 119311039013061) (lf 1130525562998865952) (lf 119311039013061) (lf 119311039013061)) (node (lf 1062977070777794724) (lf 1044949472692011028) (lf 1062977070777794724) (lf 1062977070777794724)) (lf 3408249)) (node (node (lf 14966579351) (lf 126456320311398) (lf 14966579351) (lf 14966579351)) (node (lf 7449862223) (lf 127552744161288) (lf 7449862223) (lf 7449862223)) (node (lf 16040902830) (lf 1044949473094664218) (lf 16040902830) (lf 16040902830)) (lf 119859250782298)) (node (node (lf 837764100167843978) (lf 126450683002964) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 66526963769429) (lf 909834881834975240) (lf 66526963769429) (lf 66526963769429)) (node (lf 2105565) (lf 108864000622662) (lf 2105565) (lf 2105565)) (lf 774704904928591900)))) (node (node (node (node (lf 1335431) (lf 900805693153017884) (lf 1335431) (lf 1335431)) (node (lf 1062946280693907596) (lf 119853881704534) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 12765570287955625001034) (lf 5903624713299868942348) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 3211535) (lf 999917876343980120) (lf 3211535) (lf 3211535))) (node (node (lf 1187975) (lf 9150503889449974857772) (lf 1187975) (lf 1187975)) (node (lf 125907840311491) (lf 1130512367516958732) (lf 125907840311491) (lf 125907840311491)) (node (lf 141302345490641) (lf 8781559983183671934988) (lf 141302345490641) (lf 141302345490641)) (lf 3490133)) (node (node (lf 1270030489893355530) (lf 136351656640598) (lf 1270030489893355530) (lf 1270030489893355530)) (node (lf 927853687049044106) (lf 1130534359763107882) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 8781695141208057757862) (lf 792727002972241942) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3506559)) (node (node (lf 3422904355) (lf 1035937872303800392) (lf 3422904355) (lf 3422904355)) (node (lf 123709085573321) (lf 999881586956746760) (lf 123709085573321) (lf 123709085573321)) (node (lf 1859795) (lf 7674728328156437577760) (lf 1859795) (lf 1859795)) (lf 112157300195339))) (node (node (node (lf 10000375941) (lf 85769021194268) (lf 10000375941) (lf 10000375941)) (node (lf 1507492) (lf 9150612001129799385178) (lf 1507492) (lf 1507492)) (node (lf 6241869909) (lf 6272568601973985820684) (lf 6241869909) (lf 6241869909)) (node (lf 3473693) (lf 972891881070067792) (lf 3473693) (lf 3473693))) (node (node (lf 2214731789) (lf 981879283881033772) (lf 2214731789) (lf 2214731789)) (node (lf 98531217821735768226848774) (lf 1130493676490096662) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 6913040483) (lf 828750302298767380) (lf 6913040483) (lf 6913040483)) (lf 3514795)) (node (node (lf 18143888236565) (lf 1008916280176803912) (lf 18143888236565) (lf 18143888236565)) (node (lf 130306155323595) (lf 1130522266879852612) (lf 130306155323595) (lf 130306155323595)) (node (lf 58830516477995) (lf 1044942875756363798) (lf 58830516477995) (lf 58830516477995)) (lf 100067101212683)) (node (node (lf 125905692565637) (lf 1008918473160163404) (lf 125905692565637) (lf 125905692565637)) (node (lf 14698569875) (lf 972867685371379720) (lf 14698569875) (lf 14698569875)) (node (lf 206716307161204) (lf 936849888569327652) (lf 206716307161204) (lf 206716307161204)) (lf 1008926169741606923))) (node (node (node (lf 139273) (lf 9150611967044938924060) (lf 139273) (lf 139273)) (node (lf 16778748074) (lf 138002668888144) (lf 16778748074) (lf 16778748074)) (node (lf 1826911) (lf 7231844329804901122060) (lf 1826911) (lf 1826911)) (node (lf 3391789) (lf 8191327254005001420868) (lf 3391789) (lf 3391789))) (node (node (lf 10134659219) (lf 123157786050656) (lf 10134659219) (lf 10134659219)) (node (lf 48933166964745) (lf 1130512368456482842) (lf 48933166964745) (lf 48933166964745)) (node (lf 128108474425541) (lf 891813891221798932) (lf 128108474425541) (lf 128108474425541)) (lf 3539307)) (node (node (lf 121506840682637) (lf 126456320278614) (lf 121506840682637) (lf 121506840682637)) (node (lf 8707854107422429315212) (lf 1130534362850115672) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7315497005) (lf 792727003240677402) (lf 7315497005) (lf 7315497005)) (lf 12214501387)) (node (node (lf 19864518664) (lf 8486511192379956658252) (lf 19864518664) (lf 19864518664)) (node (lf 1777753) (lf 118759067680776) (lf 1777753) (lf 1777753)) (node (lf 1121531562716496056) (lf 7969930279830390702118) (lf 1121531562716496056) (lf 1121531562716496056)) (lf 1117019160485757030))) (node (node (node (lf 81000834017446539126980612) (lf 1008908582655885356) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 13624729795) (lf 138002265882632) (lf 13624729795) (lf 13624729795)) (node (lf 53332690051153) (lf 882802293383659532) (lf 53332690051153) (lf 53332690051153)) (lf 3260743)) (node (node (lf 100065692762246) (lf 981896881167351884) (lf 100065692762246) (lf 100065692762246)) (node (lf 972891882211819716) (lf 1130525563267301412) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 61029808136231) (lf 6272586621870053474326) (lf 61029808136231) (lf 61029808136231)) (lf 3506553)) (node (node (lf 6509830173) (lf 918844280918343752) (lf 6509830173) (lf 6509830173)) (node (lf 16040730831) (lf 747678904554258440) (lf 16040730831) (lf 16040730831)) (node (lf 202317522370640) (lf 7969732118148251156512) (lf 202317522370640) (lf 202317522370640)) (lf 12483117063)) (node (node (lf 24741897609229) (lf 1026940568519524436) (lf 24741897609229) (lf 24741897609229)) (node (lf 8120901717) (lf 936857579513495560) (lf 8120901717) (lf 8120901717)) (node (lf 974943) (lf 15570763952) (lf 974943) (lf 974943)) (lf 100066027798556))))) (node (node (node (node (node (lf 286731) (lf 1116992773615976476) (lf 286731) (lf 286731)) (node (lf 97318390292621) (lf 1035951066443415636) (lf 97318390292621) (lf 97318390292621)) (node (lf 136904298930377) (lf 972891874627551240) (lf 136904298930377) (lf 136904298930377)) (node (lf 3187075) (lf 127556503601220) (lf 3187075) (lf 3187075))) (node (node (lf 112710479093893) (lf 7527172396562072010796) (lf 112710479093893) (lf 112710479093893)) (node (lf 8338874188302428700867) (lf 130849736343560) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 53332287299617) (lf 909828289194442764) (lf 53332287299617) (lf 53332287299617)) (lf 3244363)) (node (node (lf 5972877333) (lf 119858981978196) (lf 5972877333) (lf 5972877333)) (node (lf 1663051) (lf 1130512369261789222) (lf 1663051) (lf 1663051)) (node (lf 128108608643239) (lf 7674566193072293806102) (lf 128108608643239) (lf 128108608643239)) (lf 3391869)) (node (node (lf 88521290514576) (lf 9150503904843137646664) (lf 88521290514576) (lf 88521290514576)) (node (lf 16040714439) (lf 936830091722391560) (lf 16040714439) (lf 16040714439)) (node (lf 958563) (lf 1044926383752790048) (lf 958563) (lf 958563)) (lf 136351925231736))) (node (node (node (lf 1335443) (lf 918820091662532636) (lf 1335443) (lf 1335443)) (node (lf 16040468655) (lf 1035953265466703958) (lf 16040468655) (lf 16040468655)) (node (lf 122610379350171) (lf 828743704692031500) (lf 122610379350171) (lf 122610379350171)) (node (lf 3211543) (lf 130857454403694) (lf 3211543) (lf 3211543))) (node (node (lf 1433739) (lf 94565114216492) (lf 1433739) (lf 1433739)) (node (lf 1026932878649893058) (lf 1130485979774369812) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 141302345441489) (lf 6124994653782087483412) (lf 141302345441489) (lf 141302345441489)) (lf 3391835)) (node (node (lf 102814874558611) (lf 1117012566570106970) (lf 102814874558611) (lf 102814874558611)) (node (lf 44535388921925) (lf 138001998282822) (lf 44535388921925) (lf 44535388921925)) (node (lf 128108608659657) (lf 999895884366594070) (lf 128108608659657) (lf 128108608659657)) (lf 918820090991050763)) (node (node (lf 11476983971) (lf 981894677043822664) (lf 11476983971) (lf 11476983971)) (node (lf 1008921229322191048) (lf 909811792090447880) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 991351) (lf 8191246169420499304480) (lf 991351) (lf 991351)) (lf 7114227719))) (node (node (node (lf 13221798021) (lf 8265123215508996046876) (lf 13221798021) (lf 13221798021)) (node (lf 101717107859607) (lf 9150612004428334268512) (lf 101717107859607) (lf 101717107859607)) (node (lf 6510321693) (lf 7674521151578461880332) (lf 6510321693) (lf 6510321693)) (node (lf 3260711) (lf 127557845844056) (lf 3260711) (lf 3260711))) (node (node (lf 10805715085) (lf 8486529189186280128556) (lf 10805715085) (lf 10805715085)) (node (lf 927851487757353094) (lf 1130512368188047382) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 15369789635) (lf 1044923084412551188) (lf 15369789635) (lf 15369789635)) (lf 3457381)) (node (node (lf 51129505521677) (lf 112162668970060) (lf 51129505521677) (lf 51129505521677)) (node (lf 130305886871693) (lf 1130522267014070342) (lf 130305886871693) (lf 130305886871693)) (node (lf 13355938164155175485482) (lf 8191291199919214952470) (lf 13355938164155175485482) (lf 13355938164155175485482)) (lf 94567060389932)) (node (node (lf 1324114368157466630) (lf 981896874993303628) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 102762974726248130400632852) (lf 891803990382395400) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 141303956299961) (lf 1044953871812329508) (lf 141303956299961) (lf 141303956299961)) (lf 1117012563684425818))) (node (node (node (lf 221195) (lf 900819992575541292) (lf 221195) (lf 221195)) (node (lf 4094009373) (lf 137998775795720) (lf 4094009373) (lf 4094009373)) (node (lf 6376054863) (lf 8191102043237306908684) (lf 6376054863) (lf 6376054863)) (node (lf 3350935) (lf 8191327255104513048646) (lf 3350935) (lf 3350935))) (node (node (lf 14161240211) (lf 918844287360794696) (lf 14161240211) (lf 14161240211)) (node (lf 12101460473106039078920) (lf 1130534358689366042) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 130307766132901) (lf 7674728321559367811092) (lf 130307766132901) (lf 130307766132901)) (lf 3457393)) (node (node (lf 990878240020267148) (lf 1117012566838542426) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 6376005711) (lf 693631310173929480) (lf 6376005711) (lf 6376005711)) (node (lf 1957999) (lf 7674611231267590848538) (lf 1957999) (lf 1957999)) (lf 123157516910603)) (node (node (lf 1342130965958639626) (lf 9150611993433217990732) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 53332287348809) (lf 108863999754248) (lf 53332287348809) (lf 53332287348809)) (node (lf 892989) (lf 101166882308138) (lf 892989) (lf 892989)) (lf 837764099160244252)))) (node (node (node (node (lf 77978150488493595035746308) (lf 981886983817871388) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 130303739125901) (lf 125351439925332) (lf 130303739125901) (lf 130303739125901)) (node (lf 136354476007624) (lf 127557845057544) (lf 136354476007624) (lf 136354476007624)) (node (lf 3350935) (lf 127556637818950) (lf 3350935) (lf 3350935))) (node (node (lf 7526974222789667537028) (lf 8265042159511796252716) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 55530505183301) (lf 1130485979237498892) (lf 55530505183301) (lf 55530505183301)) (node (lf 12986944728738332016672) (lf 7969885229540465754124) (lf 12986944728738332016672) (lf 12986944728738332016672)) (lf 3178833)) (node (node (lf 2214764553) (lf 12214681684) (lf 2214764553) (lf 2214764553)) (node (lf 99739700883462732043010058) (lf 1071947978631921702) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 135805324288199) (lf 792723704437309462) (lf 135805324288199) (lf 135805324288199)) (lf 3506557)) (node (node (lf 123156108116112) (lf 1026930672914825288) (lf 123156108116112) (lf 123156108116112)) (node (lf 5436448841) (lf 747680004065902600) (lf 5436448841) (lf 5436448841)) (node (lf 811091) (lf 936845490254381088) (lf 811091) (lf 811091)) (lf 109960491614280))) (node (node (node (lf 1089541) (lf 918820093004709916) (lf 1089541) (lf 1089541)) (node (lf 97318457409680) (lf 136347495776342) (lf 97318457409680) (lf 97318457409680)) (node (lf 120410684874907) (lf 7674512144379207122956) (lf 120410684874907) (lf 120410684874907)) (node (lf 3424537) (lf 127556503666756) (lf 3424537) (lf 3424537))) (node (node (lf 1695879) (lf 1026915279752052780) (lf 1695879) (lf 1695879)) (node (lf 1026932878448541828) (lf 138000521658388) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 9445746397716005191888) (lf 7969669061156398088212) (lf 9445746397716005191888) (lf 9445746397716005191888)) (lf 3178845)) (node (node (lf 120409073868947) (lf 125356540248164) (lf 120409073868947) (lf 120409073868947)) (node (lf 59928820162629) (lf 138003608895582) (lf 59928820162629) (lf 59928820162629)) (node (lf 136355080093924) (lf 972878684648833046) (lf 136355080093924) (lf 136355080093924)) (lf 981870490002604060)) (node (node (lf 1351717) (lf 8486529204579442917448) (lf 1351717) (lf 1351717)) (node (lf 1008921229322158224) (lf 891800691847462920) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 974935) (lf 1044953871543894048) (lf 974935) (lf 974935)) (lf 123154362794070))) (node (node (node (lf 188423) (lf 9150566931048665137180) (lf 188423) (lf 188423)) (node (lf 101167352037526) (lf 1035953265735155812) (lf 101167352037526) (lf 101167352037526)) (node (lf 105180088500219139439820828) (lf 828747003226963980) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 3424553) (lf 7969885260326791331908) (lf 3424553) (lf 3424553))) (node (node (lf 14027071633) (lf 9150620983040286703660) (lf 14027071633) (lf 14027071633)) (node (lf 1035941177349128326) (lf 1130534358420930582) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1035953273856082082) (lf 792724803814735892) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 3424615)) (node (node (lf 88521223397525) (lf 1117004870257147980) (lf 88521223397525) (lf 88521223397525)) (node (lf 121510062301325) (lf 1130525565817438282) (lf 121510062301325) (lf 121510062301325)) (node (lf 7315742797) (lf 1044957169407737878) (lf 7315742797) (lf 7315742797)) (lf 94565113888779)) (node (node (lf 819750800901554310) (lf 1117004865827684428) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 52232775721031) (lf 882798990016725000) (lf 52232775721031) (lf 52232775721031)) (node (lf 141303956185305) (lf 972874287676063782) (lf 141303956185305) (lf 141303956185305)) (lf 123152416636939))) (node (node (node (lf 1269899) (lf 981884785868357676) (lf 1269899) (lf 1269899)) (node (lf 4765294659) (lf 137999849668616) (lf 4765294659) (lf 4765294659)) (node (lf 123160269373646) (lf 7305676342096147333132) (lf 123160269373646) (lf 123160269373646)) (node (lf 3506497) (lf 8191327260602071187536) (lf 3506497) (lf 3506497))) (node (node (lf 10537312403) (lf 1008916279908368456) (lf 10537312403) (lf 10537312403)) (node (lf 119311039013063) (lf 1130512368859136032) (lf 119311039013063) (lf 119311039013063)) (node (lf 1062977070778040484) (lf 1044943975133790228) (lf 1062977070778040484) (lf 1062977070778040484)) (lf 3359091)) (node (node (lf 14966595743) (lf 1117015865373425760) (lf 14966595743) (lf 14966595743)) (node (lf 7449731147) (lf 882782497342062600) (lf 7449731147) (lf 7449731147)) (node (lf 909391) (lf 936849887898239002) (lf 909391) (lf 909391)) (lf 109963646165064)) (node (node (lf 6862972516324592599178) (lf 119852807929940) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 5973401673) (lf 15570763784) (lf 5973401673) (lf 5973401673)) (node (lf 2056429) (lf 127555698245674) (lf 2056429) (lf 2056429)) (lf 8043555121041219354652)))) (node (node (node (node (lf 1335429) (lf 1116994972639232028) (lf 1335429) (lf 1335429)) (node (lf 130303739076749) (lf 136347495776340) (lf 130303739076749) (lf 130303739076749)) (node (lf 51133398212635) (lf 130857453862920) (lf 51133398212635) (lf 51133398212635)) (node (lf 3195149) (lf 999913478297469008) (lf 3195149) (lf 3195149))) (node (node (lf 647185) (lf 8265060173910305767468) (lf 647185) (lf 647185)) (node (lf 97926681079912863791333380) (lf 1130496974353940492) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 123710025179345) (lf 7969903243938975268876) (lf 123710025179345) (lf 123710025179345)) (lf 3391829)) (node (node (lf 1261056276323008520) (lf 125356540198998) (lf 1261056276323008520) (lf 1261056276323008520)) (node (lf 120410416455883) (lf 1130514568553513002) (lf 120410416455883) (lf 120410416455883)) (node (lf 131407143297191) (lf 792724803948953622) (lf 131407143297191) (lf 131407143297191)) (lf 3408255)) (node (node (lf 2886000675) (lf 981894675970048072) (lf 2886000675) (lf 2886000675)) (node (lf 101553310987325458780586000) (lf 891795194289242120) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2023635) (lf 972878685319921696) (lf 2023635) (lf 2023635)) (lf 112155958018059))) (node (node (node (lf 2483134469) (lf 1008892084881096732) (lf 2483134469) (lf 2483134469)) (node (lf 11879694480) (lf 9150593986731289870426) (lf 11879694480) (lf 11879694480)) (node (lf 9224362949183415074970) (lf 8781316788803793485836) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3375389) (lf 936859785516154954) (lf 3375389) (lf 3375389))) (node (node (lf 7600842271574581133446) (lf 8265123224305089069100) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 56630687883331) (lf 1130534358286712852) (lf 56630687883331) (lf 56630687883331)) (node (lf 9445746397715736690848) (lf 7305604288900155785236) (lf 9445746397715736690848) (lf 9445746397715736690848)) (lf 3408225)) (node (node (lf 8043618171440365453450) (lf 109963645714504) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 100344827939107644646129676) (lf 138004682637422) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 136355080077512) (lf 7674728322658879438870) (lf 136355080077512) (lf 136355080077512)) (lf 85769020735499)) (node (node (lf 15369281699) (lf 1117002666804592712) (lf 15369281699) (lf 15369281699)) (node (lf 6107603027) (lf 127554086502408) (lf 6107603027) (lf 6107603027)) (node (lf 16577781943) (lf 972874287541846052) (lf 16577781943) (lf 16577781943)) (lf 7114244107))) (node (node (node (lf 1368199) (lf 9150593952646429409308) (lf 1368199) (lf 1368199)) (node (lf 135252212498582) (lf 137998105485324) (lf 135252212498582) (lf 135252212498582)) (node (lf 15101305037) (lf 7969687071156861091852) (lf 15101305037) (lf 15101305037)) (node (lf 3260715) (lf 7969930296323065118788) (lf 3260715) (lf 3260715))) (node (node (lf 1812127763) (lf 12483739732) (lf 1812127763) (lf 1812127763)) (node (lf 40136939708425) (lf 1130496975293464602) (lf 40136939708425) (lf 40136939708425)) (node (lf 107598678076771388835266596) (lf 936845489449074708) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3441003)) (node (node (lf 121506572230805) (lf 125356808634452) (lf 121506572230805) (lf 121506572230805)) (node (lf 8117504253868195217548) (lf 1130534362313244752) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 892973) (lf 7231844337501482516506) (lf 892973) (lf 892973)) (lf 109963377696840)) (node (node (lf 2617548809) (lf 981896876067078220) (lf 2617548809) (lf 2617548809)) (node (lf 65426780905495) (lf 108863462883336) (lf 65426780905495) (lf 65426780905495)) (node (lf 1153058410315186392) (lf 936849888703545382) (lf 1153058410315186392) (lf 1153058410315186392)) (lf 1117018059967332363))) (node (node (node (lf 42334217805837) (lf 900822191598796844) (lf 42334217805837) (lf 42334217805837)) (node (lf 13624713411) (lf 16845832200) (lf 13624713411) (lf 13624713411)) (node (lf 123160269275294) (lf 8191120057635816423436) (lf 123160269275294) (lf 123160269275294)) (node (lf 3342661) (lf 1044957173836922968) (lf 3342661) (lf 3342661))) (node (node (lf 1252047976952643590) (lf 1117002670965456968) (lf 1252047976952643590) (lf 1252047976952643590)) (node (lf 128107132035269) (lf 1130534359092019232) (lf 128107132035269) (lf 128107132035269)) (node (lf 1892455) (lf 8191327227616722354196) (lf 1892455) (lf 1892455)) (lf 3424633)) (node (node (lf 1318945) (lf 1117019163908309094) (lf 1318945) (lf 1318945)) (node (lf 14027448523) (lf 675621309442588680) (lf 14027448523) (lf 14027448523)) (node (lf 16040706222) (lf 8781650062872800903194) (lf 16040706222) (lf 16040706222)) (lf 119859250413579)) (node (node (lf 837765199679471754) (lf 7114244180) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 6510288981) (lf 936856480001851400) (lf 6510288981) (lf 6510288981)) (node (lf 1941725) (lf 111063023878218) (lf 1941725) (lf 1941725)) (lf 9150359765465805717532)))) (node (node (node (node (lf 1597575) (lf 8043681221830785957916) (lf 1597575) (lf 1597575)) (node (lf 1062944631225090188) (lf 1117012562409111638) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 12765570287955625000986) (lf 6051198665889813790732) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 3244303) (lf 127557845778520) (lf 3244303) (lf 3244303))) (node (node (lf 1302673) (lf 94563772039212) (lf 1302673) (lf 1302673)) (node (lf 125907840344261) (lf 1130514566540247052) (lf 125907840344261) (lf 125907840344261)) (node (lf 123710025113761) (lf 8781623033578455236620) (lf 123710025113761) (lf 123710025113761)) (lf 3539285)) (node (node (lf 10404368996933625331722) (lf 1008926175513018458) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 981897982156300426) (lf 12349472885) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 9076843046387410583718) (lf 101166882144278) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3539327)) (node (node (lf 6644129827) (lf 109958277021768) (lf 6644129827) (lf 6644129827)) (node (lf 123709085556937) (lf 127553415331848) (lf 123709085556937) (lf 123709085556937)) (node (lf 137455464104146) (lf 7969876233336327274528) (lf 137455464104146) (lf 137455464104146)) (lf 9060401236))) (node (node (node (lf 11074117765) (lf 1116978477548601372) (lf 11074117765) (lf 11074117765)) (node (lf 1507476) (lf 1035947768177016922) (lf 1507476) (lf 1507476)) (node (lf 6241869901) (lf 792716007184711692) (lf 6241869901) (lf 6241869901)) (node (lf 3490077) (lf 999913478834339920) (lf 3490077) (lf 3490077))) (node (node (lf 5435957261) (lf 9150566939844758159404) (lf 5435957261) (lf 5435957261)) (node (lf 98531217821735768159698950) (lf 1130494776001740822) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7181475939) (lf 7231844334202947633172) (lf 7181475939) (lf 7181475939)) (lf 3539297)) (node (node (lf 18143888236557) (lf 1026930678686318664) (lf 18143888236557) (lf 18143888236557)) (node (lf 114912724082829) (lf 1130525565414785092) (lf 114912724082829) (lf 114912724082829)) (node (lf 13355938164705535475786) (lf 7674737329858134196246) (lf 13355938164705535475786) (lf 13355938164705535475786)) (lf 102266124468231)) (node (node (lf 15369281669) (lf 1026932871938080844) (lf 15369281669) (lf 15369281669)) (node (lf 119860928987282) (lf 127554354970632) (lf 119860928987282) (lf 119860928987282)) (node (lf 1693419988264583256) (lf 7674737337554715590692) (lf 1693419988264583256) (lf 1693419988264583256)) (lf 1026940568519524363))) (node (node (node (lf 4899086345) (lf 1035913683316555804) (lf 4899086345) (lf 4899086345)) (node (lf 16778748058) (lf 138003608412254) (lf 16778748058) (lf 16778748058)) (node (lf 53332690034775) (lf 7305631306099873546252) (lf 53332690034775) (lf 53332690034775)) (node (lf 3440941) (lf 1044953873959813188) (lf 3440941) (lf 3440941))) (node (node (lf 10403094675) (lf 125356809306212) (lf 10403094675) (lf 10403094675)) (node (lf 48933703852101) (lf 1130514567479771162) (lf 48933703852101) (lf 48933703852101)) (node (lf 128108474425509) (lf 972878684514615316) (lf 128108474425509) (lf 128108474425509)) (lf 3285391)) (node (node (lf 121506572181645) (lf 1008926175781453914) (lf 121506572181645) (lf 121506572181645)) (node (lf 8707854109071898083468) (lf 127558247948382) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 15906676941) (lf 828755800259641370) (lf 15906676941) (lf 15906676941)) (lf 12214919254)) (node (node (lf 1400875) (lf 1008918473831350348) (lf 1400875) (lf 1400875)) (node (lf 53332287348821) (lf 122057602613256) (lf 53332287348821) (lf 53332287348821)) (node (lf 1153058409375531192) (lf 1044949473899970598) (lf 1153058409375531192) (lf 1153058409375531192)) (lf 1117019160754192486))) (node (node (node (lf 81000834017453136196747268) (lf 1026922981165400108) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 14161600707) (lf 138002668584968) (lf 14161600707) (lf 14161600707)) (node (lf 53332690018385) (lf 891809492638416908) (lf 53332690018385) (lf 53332690018385)) (lf 3342663)) (node (node (lf 100066162565254) (lf 1008918478931624012) (lf 100066162565254) (lf 100066162565254)) (node (lf 1044949476249747652) (lf 1071946879120293924) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 13208400242012121219142) (lf 792721505414021142) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3539321)) (node (node (lf 270353) (lf 8043699260418551283784) (lf 270353) (lf 270353)) (node (lf 13893198023) (lf 96766955520008) (lf 13893198023) (lf 13893198023)) (node (lf 24696963180) (lf 1044925284241145888) (lf 24696963180) (lf 24696963180)) (lf 12483117067)) (node (node (lf 11068532865973856059428) (lf 1035947767908483156) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 66526963769417) (lf 972886377069330440) (lf 66526963769417) (lf 66526963769417)) (node (lf 909407) (lf 130854233178222) (lf 909407) (lf 909407)) (lf 100066027814940))))))
set_option maxRecDepth 524288 in
private def p29478 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3e9658e8f6d16013e8e2f885ed00d201940358aeb152e2c5c7a58ec507aa12d458c84830f61145e28b857a9f4314ec5a74f9f85ae0aea7cec4f703a13e6e05980b10a1a15ea7b5cf6b1f2e05ac0848aec86eb0dd477e4f998bc2178c46d4f97813e02c411b4f6b81623daa7cac1f9045d3e4e2f0836d06e22b247698ac68d67037411f46598d661962789c0711e253db60d18f6c9f2302d41d74f8f8bfe15fa7c6c05502ea03ea33ac6f10ce919fe333867e9f17032411b4f8980da178c10381f29f0f089c2bb4f379e6e02627c2c61d01313ad604c83971d6a186a7bcc07115a53db62f18071040a07d27aac43b0772117c20f4aab819a3c0c2c98f8104ad193e7b08aa90c9e3d545554f678cd607647b786fa9eab3c0c03785930bde05ac78b825715a6087478cc0cd1f0119ae2d08f66826b01bc2f885e10bc60894117809f019204d4328cef501be05a2327cf1915523c0c0378f610bc2178c3288aab02ee05ac09a814f047e09644688f5b0cd61be43278f549eb7098c13546518b423c645548f031ec23d9c37d86e90ca23d562c981d90386095a557caaf020a2b0a78cc1af155201bc2f085e3155605ac09a814f04852b6e11181f695a7178c7bc4aab95523c0c7b0859304a62aa47b08f0300de17842c985ef0bc62aac0878109154e2b4c5614aab9e0601bc2f085930bde178c5768abb020a2aac569cf5501be095c09c8225013e3c64117823b043d2aa656c8a6915a62aa47b08f5b15b6164c7b64adb9ec2091c56d4f5b95723d6c08482251d6e2b427c1c6930cce18627b6c25115aa075c7b64f81844a08da7bfc0c9042208ba569ca691efa2b4c07585f1020a043c55c8ad102da2b64066818702ce084411c4f7d81d63dee0d782429ef3069c11481f69ed73c0c7b54f77959a17fc5674f75844a073a7b9c5bd1ee317ac37a87090e0d3dbe37486509edb08ec5694f6b816605cc56685ff1ed315dc56745bf8b420edc1fe843d0b7d184e309869c9ecf169c2de4f658e2e1a9e38486a68def1be437b46238c4602627b1c6a30d7a1c7234bc7090d2d3d862f188e29ebf2b9c7aec5ff15c53d6e2c985e304ae238a7acc06f0bc607d40f9802701623bd27abc16b1e2d3c0e0b88f029eab01bc2f085e301be055409b4f1b818e3c6a7a9c37d0aed3d4656b853b15bd3aae7558a689def3bdc45f4f4f871215da7a6c37d016d3bfe04f80a51dfd3d2e2f08b171da62c527a4c19709fa071a7a3c6f10c8903fe02a80fe9e8b178453e8ed314f53c7e02780991e3e03da7a1c5e100e63b4c18f8a9d067e2d127a0cb0909fa2d0a30bc7030c2d3a7e2c885eb1d3e1bba79fcb451e762d5279ec7030ca93cee1c28f269e7304fc04c807b1e6f186c38086149e6b178c2b589749d8b0ddc7624f3386de0dcc5a1460f8cfe026430786248c17182c798c61f01313cbe04c82bb0c3e3cb6378867a9e5701440298b069d8b01b42f08ec49e5309cc1ea82be9e4f178423c4f258bc20dbc1b98f2396523b4c5934f0380de3c0a790ced3169118a637886289e3f18a4378861e9e3b019c0348ad69e3701b40ac8efe8c6b1b7c31a4f198bc6069c0fb4f1782a23c3a78ac7030c653c4e0d181f69e230e0423c460786ca014c04c861b0c3e181c305868f0cf60e5c22f82b89e1f178c2f08f0180de04d2323cf01027e01b455240f981ba03e2315c62b0dbe191a762c33f063d19260398ec48c1b18343244f0d8e2e3c2e38486d49e1303241194f078c92026430686229e07178c2f08f029e0b01bc781c0e302713c0609d813d027e2adc5528eff807a023277ec5e106e20db477dcb4b1da62d4277cc71b0dcf15fc308c6110dcd3bde23288b49deb178c2f08ef380de04e2778c38508f106a60d4859e9ddf14a42eb45bf878e1a742df86138c261bf2776c44702f6122a775c5b504b2176a774c0eb1db93b9e24585a5076a1ae434c83c69dcb068c01f81c09dc71224770c6970e121ada76fc4530bf13b7612c823e8c7718ec34cc6f90d311a5634a86a58e2a1a9276dc0cd045d097e2f1825e8107116c041818502c93b660d5822b03e105fe0bf826a876308a40f843a7874e028c1d84ed78b4a0f841da83c49dab005401482a89d6309f47584ed380e60dfc13e83229da3180c29b42618bc60982767c2d918050b1e02c82c68cfb19f4766c6df0c553b2e282850f0b3d3b2605480af005906960d2859e9d8f01641bf82c69d8b0e041914ec381c20efa760c45706b53afe2d985dc891b11842464ebd81ba03ca0c7c45706bd062e0c7809f03153aee20385de9d73158c2fc4eb7819a08da75ac7010d1d3ace11385789d6301cc1bf831a895b12b425285f89d5f127424a85f89d5b0dec1d7809f08e93aae53e841915053a9e03982771d4d11ce1bc805905d209d4164446f88e602cc2374ea982de127c1bd84749d4f0ce41bb831a9d4b06fc0db802c9d47116c2fc4ea1887e0c2c2a7841d0bd61a9474fc7150e093a7611581f283df069c0f74e9b8b4216f426a8e998dea1b0e38486c29d2f10fc2ae8e9583fe3a4e2f586610dd21c32748c5631d1f115c2fc4e8d8b2e05c41294e8b887e0c2c2114e898876107a743c0e101ce058a742c39d074a02da389c7150e253a0e07381329d0316742cb851f0a3208b40e74e7f8aae160a73ec43b08be0ee420e4e7b8aae07fa2ddc5a10b75) (ReplayFast.packedGroup 6 0x2d0c58a83631f6e2d127d9c36b06ca2c5c7db8b4c95eb0e247c34a5f81ae3c7a303c6071f66297c57a8fad9f5a019c7e44fad8176030c7d64fc9965e17847698b6116920dcc02680990c3e1bc433d86451f92015c30e87030caa00041128fc316aa3f2c7ca84f703a206442b881e69f9700342b581e69f932d845a4804d1e922c3257acfb314be2c6c59780730446182a52fc6071f662d845a78a5f018202ec57a8b2f15463e2458d853b1e32030c5aa8b611f9215b42cc85930bc625d402f851b05e2250a7e4cb0d16c216642c985e316923f1e2918fc589fa25d27c4c2231f11297e7d98b4f0c0e3ecc5b0836f00ce013404c861d0e0618cc32a86851f8a3de458d853b14be079c004811c9f8b181c7d98b6106de019c02680990c3a1c0c32a8b0d1f8a2c6c29d819703cd3f167d9860716c20dbc033804d01322cbc038861d0e06182430d87010c2a3ecc033804d0bc6088c7c481f303ee2a8c0fc819100620c267df80790612046e08d800e9f83028c11b4fb39f66181c7e080730bc202d4191827704da3b4c1ba8067009a3f1404c80bb018617fc7d04fc58bfe187c378867b06ea01345a58b4105ae119415c4fc380e617847e14fc18c0e3ecc03385ff1f8202ec0618fa09f830dd402680990c36187c38086f10d1e19ec59b85e11da62d2c039837500023f045ab8fc386ee03447decfbd06453f0602682db00e61784232846105720e5c136832506413efe018807c9f67181c20c8acd8bfe2d42303c607159a3ecc7dd4acd8c0e3ecc7a98607159a3ece1138b2e959b2b342bb4f4b86c601341398f4a9f2b01347a5c2db05752b363038b4f16aa181c1c38b4905b609cc1b180c300ce013404c861f0de219ec15d8ab989ee15d2305c5e315a62ae2303c607159a089c05a80a70832019c2f08f4b1da60c7c7628339064609b47d9857309ee2c9c02683710c163e527d9c0bb15353e56026867b05760b5c5914f4b844e2ca2303cacd044e02d405384190bc22ca4769831f06460c941368b2b0c0e2c9a566cf531f763d2c7d9841900ce01345668b4d01ae030c1b380990c36187430f87010e061bc434786330caa19ec08e8577169a0d9c06180a9015e028c1c38b4305b63e747ca81e09f673d4c7a58fbb0aee019c20c8b4d018601341b380990c3e1bc433d861d0e061954319861b0e021a3c02a80010152028c1c38b4305b63e740f08f95023a034c07d4f9d809a0644006819705763e745844f95827617c42f781f91f2a0234049804106a93e565a68367153e01dc23083969e9710647d98fb91f2a3d2a7d9c5e3162e01c45698fb29f7b007c05b4ab983ee2ae45864fbb870615da7dcc5e300e208ac0fb802b0bc20e0c1914fb786fa3ed611585769f2b10642f885e10bde178c7da807307060c7c1918325005609b413b835f00ea181c7ca822b03ed181e03380c305b6181a7dac5e3162e01c4569822b1f6707dc58481a303ae2bea7d7cb6107aa2b3a7d6caa31d8a2d527d0caa51d8a2d5a7cfcefd16a13e5658d8a97163210647628b169e872d2c5778a8f06d204fc7a14f938bfe3e82323caf70c8e07e4091800903c1189631280989dfb17fc5a74a5f888214ec20c841b061a07940f3831114be17ec1338efc959b2b3420c8ac89eef2d2c2ff8b489df7178477d4f6b9e3a048c06b8f7695a32b4458e4f69864a0e5a000cf9700013d4604f80b1045d3cce02680990c3e1bc433d861d0e06195416b826f057613dc0e881911f2a0782790c01703a13bf60cf819d0aba3a7a59fcf5115cd2cce29d8312960304fc4044afd84ce3a7a186c00b001a048c18681e680032ccc0008f9b166e2bf457685ff165e05d40848ac295fb05bc2ff8b2e95c70a742794ad18bfe2c6a55dced3169d2a3e7998b4b06d62d4207ac61b0131000605980b10aee2a3c07a816d1f5e02c405285e315762c4457b8b6100022c740fb81a303ae2c02000cf6b15ce019c0268efd0132187438186550c6602cc04f80a50bc2065c0f081f90c8e0474090800b000210645a88ed3063e0c8c5a5832504ee3ce45a08aa505ae3b143038b5695772a3c7d785e10bfe2c3455d836f06e62b167908b4e95772aec58d81971ed62b8c03380b3014a01342f080990c3a187c38186f10caa19ec0f3853b169e3b4c1918b4904da09dc27e8f9f167d2aee05880a50bc607dc55cc1a303ae2bf2547c0f502da3ebc7b580b10bc2178c06080bb01862b4457a8af715da2a445798f891d8a2bac55d8af081eb03d405880a50bc62afc5478ac103ee068c0eb8abc951f03d405980b11ed203d455f8faf159a3e4c7b58ab90bc2178c5478ac915771064553c53b12c92a3e7d68f6b1572019c05980a5009a17847698323158e00a400c826d04ee13f4562803505ae0aec33c867b0e061bc4304861f001e026406a80c101762a9c55d8a8f02b203ca7d7c0f50b26178c0ba82571f562b3c7d7857111c53ebe07a8175157e2b0c7d58f6b1572075c55e8f6d15823eb4033816f157603040268faf159e17842cc85930bc6079c4ba86550a461c0c769861d15920dbc04c4faf82ea03d47d5856b159d3eb605880a50bc606440cb81f7158103d608480f50b26095c7d68faf013e02c411b8b2e9f63065c0fc81e09f5f05bc04f80b1046e2bb27d6cf990bc6119446c4fab816602c42bb4fa988f611ba7d3c4f70af5)) (q (ReplayFast.packedGroup 6 0x2642f08ed30c3a1c0c34286330066019c52d860b024204ec5518001157e2bb2305c5e11da6187438186850066019c3058ad2957f03340c34aa396663bf2305c5ff169e2c6c1878f8906522a8a001c313009a00cc001836100ce02643058f76953b2c342ff8b108c171784769861d0e061a1452d860b0c3a1c0c342863306c2028c054803300ce3bec1878325064e0ca40908b41154a04ec020808e8c170d8405a80a90066019c2ff860b169e2ccc58d4a5b8c3a1c0c3198a5a80070d8405a80a900ce178c1c1838716862c1c04c861b0c3a1c0438186150c6619543428abd061e000c1868b151f1207cc54e81f900f92af605180a900ce0c94193832916762a747c48041162a3ec40484a5780ce0c3458a81d71eda2be2189ca571f0e0b6c1b2803300ce0464000804d0bc2026430e861f0e061bc4319867b157a0c4c0668abf00e60c8c00f8029016e088c07d8f6a957f187c378867b0c3a1c0c34282b306ca00cc0338abf1f2a2bbc7a084fd061e2a56599832916063e2454a4aef86ca00cc55f861d0e061a1416d80670bc2178c5b08b51079e0c3c5ae832716c624ec17c8b40957f09cc7cf4313809a0d9416d82b31f0e187c378867b157a187438186850c66164c2cc85230bc22bb41898073064609b42b68f9486270e2c2f685f1096a0d94159803300ce2afc7ca8f410ad20c4a576c38b0bda17c425a80330bc2178c5b08af715d7120c4af4abf8066019c2f0800b04e60adc08f8af102f628ca55ec2b305720af4136827312ea3d045a84a9b8a46297e27e856b147d295e1b28067009a2a6c04c861d0e0618cc52b8abd015e00cc0008a5e957b019c02680990c3a1c0c31980b5015200cc08c8f6b0c163db41ea8abd03ae2afa52bc61f0de219ec30e87030c660b6c1b2803300ce013452b82b895370d94033804d15360262574c0a303192a6e05a83650c3a187c38186f10c6619ec52d8ab91f292a460578a5f81f6019c069812294b700cc0338a578016048a4bac5e10c0f01cc19145178ada3cd202fc94d0ae2252a019c6070002178401980c10186017c28b8ea91e762bba2fdc53b11c5145e22e8f3e812f0dec1c28b4480bf181c01980c10176030c52b806d12ea025c05c80010bc216642c985e30566017c23a8a591f0e17ec7d085231d8a0c7c5798b0b068a126c27e851705fa250252cc057044a02da02fc6070702017a52bc5e115423aa454845fb856617842cc85930bc63e1c29185fb1d522bc457b8ae90a763f122fdcb4d16ae14ec2fd49758bc22bb47548b2a812f178404b8ea915d63e24548409795423e2458c405f8066030c05d80970c0e01341bd8afb169a2cac55082731f122c6408e87030cf2017c2b682ba823b18cc32a8685023917ee15985990b26178c7e38b0a89f701cc2f08381064609dc0008475063e3e1c5958ec51d520e7c27d451785ba0b5c59e44fb8be204640b285e316462a6c57682d7160100ce2f0860700023c44019441b85c20e5a0cfc0730bc20c8c13b801f063e17bc1128fc3016e03240c740338c0e00042f0803306c211e208dc22d0a2d00ce019860700ce000402685e10132187438186330caa1a1408d819f023a3bc45a1419f8236067a20bc2250aed067e2f086070002067c23c41e580ce297a0cfc38507122d2a08dc6070002178423c803300ce013404c861d0e0618cc32a86850236047427d80570c3e1bc433d8607016a0dec5a682db1f3a07840fc8b29033b028c05a8232823b019c2f1841b082e0c3429d831103ce1e040f283250aba00240ca819f033a07e42fd811d0276099c03b8e9f14ae296401f809489f7046c2b382b30066019c02680990c3a1c0c34286550c6616642c9852309f63d0479a44fb8ace164c15985990a46019c2f1841b082e0c3429d831103ce25d40f2855d0012065c0cf819d09f6047452d8afc8237181c589811b16a22c161c48fb68237181c00085e102362c12589cb1d16262ca236ac6d50e123c8638b8600963b181c58e8225160a3d3c5a84b0580ae00cc033804d0132187c378867b0c3a1c0c32a861b0e021a3c30380010bc2178c5828f4b152613dc192830b06523c843c081e508f207e4051838901222a9258ec60716262bd45a84b138066019c02680990c3a1c0c32a861b0e021a3c3038b0500021784549830b03ce11e40cb838916212c1600085e108f22bee1bd838916ad2a4e2f082db1f520e5a019c607006617840008f108067181c0008b1300663cec5474033963a181c0338001009a178404c861f0de219ec0198f79162e3f2c03cc0790613000479340799ef20dec58c856d1e9500ce58e86071f9200cc03c8607000217847788b2680f32ca403380791609046e05a847880f3013404c861f0de219ec00085e109fa3d2c23c837b165500ce0388067009a026430380010bc6088c7b68f8903e607dc0fc819100f23cec5a1861d0e06182430d87010c2a019c0268af9153a00cc184407980ce013404c861d0e06182430d87010c2a046c01981d716122a5413980788237187438186090c361c0430a8067009a2bec5498273006201e608d80789f93019c02680990c3e1bc433d80010bc22c5c5818fc91f973bc458a4fc98002178427e8f4b16323e961bd8478963b181c5898b3715a72c740388ad31622075c7d24fb7845a15da589c38915ea3ed45894fb39f66) (ReplayFast.packedGroup 6 0x7cc0fc8f891eda0c341918001023629f2191c0d106f202da08dc00115120dbc537805102350c362f1807900e2088c0fb801d1eda3e240f981f90242019c5478f2b000229f408d82b3061303441bd80b68567000454481e18bfe2a0a090c00114d201e40f083870241078611185768243019c049807900e2088c2f181f303f23e247b681df1e563ecc0008a7d0237000453f8a6d14c600dc19480bf01b33cdc03e40978002178c2fd8a8880f3025c03c80d881b72cfc55440d9800217842cc85930bc629bc53e8a890a7625947558f3b0a463f1453d407980f23e1a06ac00114d6031453f4097800229c203cc0a30007089c11b400180f2000c2f085e300de000409c80df1e062aba001c00315b101e606d8079033e00042f0811b01b211e4111812101aa17842f1806f000204e406f8f030006193c29d8096824317842f1806f000204e406f8f030241046e001800115ba2b9c79d8f5c81b7067c00085e108f201e40cf80030002178406d8073064600a477a8f5e81b701e4159819f0006193c0008a8f01b603641118ad100d23e4c2f085e300de000409c80d31e062b3c7d78f1f018202ec08d40d98be217842f180d8833f028c0a1c0b5046d03562ff80d482432b3c0828ab682372bdc78b8aa481b7000c7af4097812e2b0206cc06f1e1e04e400d80df01b202da03cc2270126036c03c857681b7000c00080c10176030c5798aa11e2e2b8203cc003070e0e0c1b080a90126089c00085e10bc6036c03c8ae11e0604e456580df020a2ad206dc003000217842f18add1e0604e456380df020a2ac203cc003000217842f1807915be3c0c09c8ac901be041455940d9819203340b44097820a2ab2049c37d1f0d01e655c8033809a01ac3078f4a801319cc338826a800701740048003012e000c004800101262c9c03c836d0065024e004809300060dac1b88b2909f62cba06ac5e11589025e7928b368127000c004836506c601e62f08f2280673cec597400980ce013400180990c3a1c0c3198033000217842f187750246034c06b80fb1585000e00080031ef20894004836100f2024c2bb83750066000440f8f3b01a9024e03c8361044a0acc1b5837101263f0c7c38a8e812717845aa8b4d033e11d203cc3610bc20d941b483630c163bec23a811b033e2d0a004c0090286000c1128f7900ae00cc00080930aee01e44b14093812e024c06c85ff103d03660498b5706f22d2a049c37d070e2d12004c003044a019c02680090aee026433d8003044a050c004857700ae00cc00080798bc2178c3bc85ff016e03445ab400980ce013400480990c3a1c0c34281430126000c7bc803300ce01e4323837b07022bec18f8b4c81270e241be8b548013050c0018f79006601341848067009a026430e87030d0a195431980a30286000c1128057006617842f1830d12ca3ccc09181210bfe17f45a0800b0012036c06c8a6116ae3a9c0f08acd04ce154429e8093061d0c2603385e10bc60e0c1be8b4d14ba2c64139809912ca187429c853d0bfa1c0c31986550d0a048c18481208287050c001841709f23edc4b1cf79006600042f08479103f17842f18b4916362d847698aa7169d105e0a18067009a13e420b80990cf71874381868500063de400085e108f2191e019806716c22c6c7d6831f169d13e627c81430006089402b8033000217842f18647019a1de405b464788ba17fc57644f98286105e20b8002863f09cc59940799ef22c6c1c0861f0de219ec7bc8ad300f22c5a186c5ff15a50c26187844d0012036c06c8afd03c1050e0518f810005024e2268e9e800700042f0800306c211e404940d58bc20d840008475006604642f88a8f168a01cc18f8ec51d4e3aa424b839f02ca2cec7a18b4705c6207a049c5e101260dd45b0837306de2aec7bb409386c23e1a001c09300060c2401985e10b32164c1bd838507122bec04b8a9b1615024e52d8f87153a019c026800314b63e1c04c80330bc2178c06a82b31da6024c0a18f9312c9050e02c80010bfe2d5458d80d114ad024e033804d0132187438186850caa18cc01985e10bc62d5c5698efb01a2065c186830f0ef204840f0832500ee04ec0fc80931549035600180330bc216642c985231eee297c30e87030caa18cc01980670bc2178c5b08a6116ae2b4c068819712ca048409181e112c617f432380d501b603640fc82670aa213e474f8ab702863c6c5524a5b8006296c5488f7706f22d542ff8b56952316642c982b30a462a7401985e10bc62a4427e89629523019c02680990c3a1c0c34286550c6600cc2f085e316c229845ab8ad306ee2b340cb830d12ca048409181e1061e14e429e85fd089a036c06c8afc94b702d4001803300ce0004026838306fa0e1c5a68b55168a026430e861f0e061bc4319867b15723ca45488aca86271c0c342400380060d841b2836906c63e1c77d4003800600042f0831308f1295e0388223016d186e039831e8627000c0198067009a0e141c483810132186c30e87010e061a3c3428313160e2c245888273152a2a4a189c067009a026430e87030d0a19543198593071216641c28523070202bc019831316862af452b830e8627019c02680990c3a1c0c3198033000217842f1812312c6034c06b84fd01f62b3a001c3130006182e2f0836706c62b12001c00306263e1c7bb8067009a))) (q (q (ReplayFast.packedGroup 6 0x1bd42dd4acd8dee0f1c2c685ba866b0e442aa833495971324263802c9573111c55c4ac98d9a1bba559c43d15652b1e0c28183016d2b167b885ba9587068c0f84abb80d6019455d4abf80d601a455a4abd8dee1b5a55dc39106692ae6033806504ca05f40a54ab78dee16ea55ac4bf0a892ace1db84228d1b1a3431e4ab188a610da557c27505d60b1a556c041011d2aae30d860704ee063a1b6c04f07aa0db433e80f6955311640b44aa7954a382c1718e00954b0b5c16e8e04954705c407181309543158c1ae4a9d88561a1225bc0a3014215da258c4b70bea12c254dc0df02d6053c0984a9582623c0407384309527129c2fc4a9185f61c12547c0d1046514561bd84768a27144c28a859e9513037407d4a85882611e2541c4cf0b3d2a06036816685030a0413f859e94ff12b40c54a7d84f60aa253dc3b7083929e6068823694ef0e1409a4a7585da0b2224fc49f031929c60ba81008a73015429c4a6f8162061a536c0cd030e29ae0588eb694d309ec1564a67889217aa532c33100f5298e156855f1d8129861bc82c694bf13a42ea853694bb085c2fc4a5b84ea0aa24b1c5d5081d207e0d281c08efb0f5407b477984ea04d238ac4ad03191c462a9868a8e1f13a4156470d81960d34048470b8cb2078a384c0cf031109ee13d82790b3d1c162ea8534859f056416740d980ca0362019c36b0065106e061841a8e0711747d1431f80d60c7a380c0531e910db61b68f288df30d947ca46e980ca3efa36fc0011d551b661728ece89af168c26b407d80ca01f203fc06500fd078e03481e2823f019c08f412380ce048a15dc05305750c4603583108573014c15c42bf80a60afa15ec0530579071e02881c681ef013c07b430f80d60c3a03dc06500f50f262d283c8879b16941e643cb8b4a0f2a1e3c5a5078d079e03481e68b7b16842de45c18b4217021e2c5a507891b3e1318e7a89b3168c26c44d38b46134a26ac5a309a91b1637c86ce8c5f1be431746bd8df21b12345c7090e091a0e384868a8cbb1c2432e46398e1218e207ac70101e919ce38086828ce319cc33846658ce61992329c6730ca5190633986408c6319cc31846bb8d7a1aea356c6bd0d591a8e35e86a28d3b1af434e463f8d7a18fa369c6e90db11b4637486d08d1b1ba434646818dd21a02363c6e90d8d164638a85908d9b1c5436946938e2a1b32333c6670d2519de33386768d631b7c358400f8e06003a2f5c7110bd51c1e38785ea8e0b1c1c2f546ef8e0a17aa357c70d0bd5182638585ea8b231bbc2c8444f8d5e113a007c609001d1dd602b8f748de301c476c43b180e20ec218dc073063502560368094812301b404841cf80ae073a18ec07306390c86039832083a7015c0e941d180ae07420eac05703a907de03881f683e301c40f841f380e207ca0f7c07103dd07d603881f48867178421944358bc210d221bc5e1086d10c62f0843085930164164410180aa0402047c06d011d0236036808c81f7015407d425d8bc60972342c06f1d0504ce0378132826301bc098413780de04da165c05905950b3602c82cc86eb01c41ba467b80023d12330c27d1d8d19560008a828c9f00045404647800229fa322c00114f518ce0008a788c430004537461f800229b230ec00114cd183e0008a648c17000453145fd8abe17e207cc16d00aa03e22fdc0dd01fb015407e457b8c0a17e228bc6e90cc10b3e063818683c3158c1aa4195894604e625585f8826b0164167411d82de11e206dc0cf0755026623188aa80f3025c06d805700f201bc2f085e3013205ac09c802715563dd204cc0db044a015c03c800114fa0474544809903c203560378173061102660008f7914e214ec1b78f0314ce013c035822514fe035404c861d0e061954342813503f2078c0068195062229b41948f7f14c5047628b841681b701e403785e10bc6036c0b58139004e04741bac5e315b5047603c80db1e06164c12b816b1e2e04747b04191800229da08ec0010be217bc53e8a710a760dd4544809306b5036e03c8f030b26095c7b0806f0002178c5378a7d01b62a2429d8a71044607dc0138ef502e6078206dc06b00a200042f18227012629fc06a83630132187c378864501b6071c0c8819703ee29c206dc227157101e603c8f79023a036c11685750a1a2b9208ec097023a3c6403c453d844a08ca29cc16d016d145e112850d0ae9047608e809689f706840e042b3813e028c23c411d823a000453e411d80f23de478e82b309f63de41128057000217842f18a8914e20dbc29d878112ca1df408e87030c3a19e404c80d5061205d4533853914f6000428b8511150914e61b782730bc61df400085e10ada0aec15f82d107a63ab424b8a8089f70acc03c82251e9d105e0008a8485670acc049841689f301c474e4323845615ea090c3850a45046e310809880f301e404bc00114e901e608d800114fa13e403c85f10b26048412b832302de025c7b68f8902ca019c00085e114de2a245358a6d14c601441b78037027e02f44028f390616200204bc5930242095c04b84f99f5601e220bc5ed0be212d400085e10bc63aac5418a7f15d629aa1bac5e10bc6238c46d830b11a90c8e03c80b31f0e0aca04bc001012e29c2186c0011511048603c80b31f0e05d4159407980f2046e0008a6880f3019c09085e300f201c411181f7003a) (ReplayFast.packedGroup 6 0x40346e683dd1a260e2c02c878d0f5e0bfc3cf82890886122c77083cc9a1702ac04e818d015e015480b84771a152ed6055809d031a02bc80b84771769405e12a8ff6a01b02ac68980af08ee403280ac055173d3e262ad8f88a0270b84699501180b2404416d82e119c5404602c8b8505a62e0a65ec0551979403e16d82e11c51403602c8e6b20170b6c6094ffd8ac217e26e6cffd015602740c6900b1b9a01546a581091b59402e6e68ffd1819401e1da83c49b9b373408a810d200d09562da825904a9401e055809d031a02b402a823719fd373668980ab013a01548038259031a37345c684870ec93736055809d031a02b408582371751361602c80571b9935f602c805705b20b945e34d279a4e0f7c1f9878c9a4f1e441f087ae9a37075c5ee4d139ffa349a5decd13177a04246be4ca79722041c5bf4b8f9a3604246c24b7d80ae01545be8b8f0226329a5bec057021a041c5be4d4f9a9e1ebc200878c9a9f0fac1f787909a4f353c6938e6f015a387653c8e1c9a4f01548058d4700aa02b453c8d26a017016480583d31cc601640568e0d94f23832805c7af201602ac04e8181031a2ed2805c7af201602ac04e805503020634685500b9a9e1ebc055809d031a06040868daca013015402c80af013a0ebc7378d471cc60b741e9878ca00f02bc055847717d940165f5810b1725353e7fe8d4e997b32f48028b8100aa040c5c9500580aa2eac65eccbd0212043c6554cbd997a04146805003838e18ac07b50019732040c5c34ffd815e02ac23b4e3f820a34b26a7ce3f1ffa38fc057809d0baa3ffc6a783af1811353e6a781091b61353e02a8d4e9fff02ac04e818c9c7f02ac05784771c7e01546a780ab015e11dc71f8c1301560274084818d1b6138fe2ea82fb1c7d3ff67f18e3e9ff72cdc35a4ff98aee14827fbc1810ec93fd6084810f19593fce056809d046d3fc6102822e9fdf11542fc4fed9816377c0eb8dc49fd706ec11e425580ae015412a4fe983ae302a7f3c4c50a3d36ee02c8be703ae36ea7f2c0591be93f8e057809d075d3f860b880fa9fbf11540b4468786c60c9c18782950ceb19d434342c9870e0b22574c0b315d13f7613b831a9fb710ac7794fd98352073a7ebc41902453f5606b80f69fa70a142cf4fd182aa1dea7e7c1651552037c7794fcd958e3eda7e5c6d30d553f2607d82569f8f015c0e88023016d3f162f185f89f870a447dfc4bf09a53ede22c84b48b1b152c2308fb70b1e163436a853e9f6f11842a58b451f613ece1488b0c9f2713147c942b18aa615ac25f82b10a7d3ec621d846108393ebe2b484c30a7d3eb62b1808b04393ea614d82a300593e8e2ad82630362080a7d0c04101293e7e07582449f3b1af43724a6380e601b4012801314c60d5a7cac44b01da3d027c9c52709d93e260d884d89f0f03ac1e34f7f871e15f27bbc07300de115421a4c479eee311c1938c409eef0ca41958d3696070a245814f758152026c1d74f7396ae122a7b8c39f09713db634e83c49ed7116c1ad4f658b4e3d3a795c06d00e215847954f618bee08727afc3e315893d7605480a500e601bc23b84349e9f16847b94acd88862b327a4c6090dee1702566c5a107ea1c1c304869d15993d16185841c9e870edc1e34f41876a0f941e34f3f8042004c0794f3b8bee059279cc4bf09a93cde281859e8dcf1b9c3574f35843a3cce053809b046d3cae0dd821e9e531abc30885809e4b0ebc1ad4f2388c2107a78ec613078d2b46568860896332c641e24f198b422b1278bc229034e0742788c2251df53c3e0d5859e9dfb1a9c35b848a9df706840e84ef188ee027c1d64a7584ea29d2773c4fd05791206240848718113b6622b83430bf13b3e1c382cc9d8f0de41d54eab805203ca754c5530fb53a9e26c8e9f9d3216f226bc4bf09ad3a760238a689d070ca41938c289cf715fc700c6110df5310e618810d18312d8e7b2841e96c300c4194807a96bb13f46214b578d761c1a5aac04700592d462658b4f8b6e167a5a6c4f30abe158404a4b4b82e2038c0804b2b86fe2caa5a4c541168f077c12e4b458d5a1c7435586d30ad614fc5a1c58b0c01085610a823981920242118c239014208c25a0c21702b2090a59fc45b011605a259ec3891d652cee2b6857e966f1c4c3004b0b84ca2032579c5e907be3b9a3edc4bd09a91f061da83df078d1a4e28086930d811e962d385be8ef7037c09847358ef61cd41328b0b0db61f0431f80650ef61cd4033814d0ef61cd407687a48f831dec39a844b0f491dee3bd87c100ce01ac03487db15e21b6c3568af29667164c2fc477b95de1dea597c0cb07592cae13e82c88563134c35e86d6854f0a9c00c82b096531abc3088582964f032c0484b2380820d1413b82a8963b175c2ca84ee96331a743834b158c0617e2585c06b00d22c2a589c4610876122a55fc54d157d2c460958260961b1a5c36184d30b1e0f1219bc44905260cda212c46508492c2e3ed8af18a962bc2584c1bb04852c1e09581668a87154437786cd0a852c0e34c83c496031abc369854495fb167427784ed008e09e41544afb8d9a196a57cc6f50b812bde37b866a95e72acc3d24af18ad6150a577c12b04bd2b6e22a8ada95db18fc3834aeb8d9a1a22572c69708c62b8635b848895b704ac2194ad9899200b2569c46108412b4634c83c6959f)) (q (ReplayFast.packedGroup 6 0x2ffc5cb8c0308fe0f443d78aa5895e174420287b88cab016432a8aa505ca3822552c0591c151d1e7f980551802335416e8d251fe6300466a82dd1c3e124c66a8ff31802375416e8cd907aa0b44057809d07561d1c5524cd59fe6016402a8d2109263fcc6008dd505a202bc04e805919aa2a9c70583d11c1e1d1c1d54dd598023fcc6fc82dd1fc93006168805900aa37540c88be717262fac16a8be50b22300480f4dd59fe62f74249819b1fe62f8402c8bd7013a0b4405783ab079e0b545ea87478716164411d834d04421d1c6ac85d10f7239fc700866a9b7f0b446a74ceb80b236fc6ea8ced05ca33aa6eac2dd05b633ca6dfc05920422e12600c4ad1801301602c8c051b7e0b7416d8e3c9b7f38cc1728e309a8f125460782d91815304e72982e31cd12f7e16b82dd1cbd125616e84948c2b01545d98c071736120c290c3d50f5d120622e805900aa2ebc5ff8481172e0f443d7449585b639c2249c2d1015a14842498bdf1826185416d82d705ba12546a38dbf1d6e12e26dfc2d105b60b5c16e84951826000405780ad013a36fc1d544959812397424a8e569a8f2f7c30a85210926304c32a800105a217e42c88aa48cab0b7416d8e148c2b408c290849317be304c02c86151afa19541728d471c61195602c82d1015a39841708e4f181212e475b8e0a8b2302bc04e85908c2b2f7c29084930c2a1254609800105a202bc056809d00b20eac32a8aa71b7f3ae41194655813a0b4405783ab0a42124c5ef8615092a304c1a580010bf11856609800105a202bc04e80591cce0b8c1728e511cc6195430a4c13815a01646098dbf093a38326dfc0591fe638241728e0a982702b416d82dd182612747f98e14982738747374bdf892601645ef8c131b773fcc5eb4c139826366e7f98bdc98270b647f98bda9743007c0088ba09813007c00884570551301602c8be717d60b645f44c0182162eaa5efc2d1015e02745ef83aa97db300c16a8bfa97bf14842498bdf17da127424a8c01015a027460285f90ac608cc5ee4c05893a12546008c051d5e0164056809d0ac608cc5eb4c05815a027416a85f90ac608cc5ea4c01815e02ac7934bed86960ce4290849317be01e47574bdf815a01646068c0105b2302453c8bde8cab007c0088349055118562fc859186960eaa249c52105a2164424984970942129c5f68c130caa17545ef8ddd0bf1124e2c884931fe62f7a249d0230a4216446cd82d10936124c24c8c0505a6007c008861503222e845f24bcf9a66406a30ac01f002218545e78dbb0552369c80d4dbb8c6617e25e7c09d002234cc5fd85d50a6e157c2b084e701222eec01b8b6e8c2b36ac6998bfb175a03142ea807d86ca012c6dd8bcf00d203d430a8537015e027400f80110abe15842738091063a2eec5b78bf503fa0ca403e4dbb815a00740f885610a6d36ae2fc8da7815e007c6d0c97500f1356604b85f8980b16445f48d5918152dce602832b16e5367621e8f429b37164402c8be7180635662ea8d4185a210322c8c5212046164416b82e10512016402a8d59092e12a46a081091b4d356602c80571ab237646a3c23b03ae36fa69dc2d100b2015c16d8e351baa1c3c6dd4591a04616442904d33803e0044156855f05512e8615682a90abe406a59bc3ab0abe14da2c8c00105a2016402a801f003600442c882ad055203cc2af8ea30956129c24c8b370212350416d8d46966f36ac16d8da68b23016402a859105b63944699849b1b3516462c88e591a6e126c0848d9c8b23125c2548d3b02123682290cba10a420b4405780ab0b220b6c23b90088b2302bc055859108ee30323d0c5bb166e1bca290c5212046409c1c587650fa201643d083f92052376c6be502985a21042813d0230eca407c81345918a421d942c8502785a2016402b8e311bb22ff42088dc09bb72ffc7198dc18476075c6e04d7d80b2015c6ed8d7d1bb137066e082e51b7d409673282e51cd1332e27481d71995408e030819a8b2310143e8419b815a027411b8b7e8333066c0cc8590a0432e2416c8b86a03f0b447f1452188f61482806c4bf0a9a1352290c52105a202bc04e83af2019407626284eea037006c0088ea301e540361ca8ba10802301a715c5370a6a13142794ddd815a027429b8561046514865d0852099a70c4c3214ccd99a63772290cccd05ba1484715839505a202bc04e8057075e370e6ee823b19a7075c6e14ccd88020e5416880af013a01641d78e608a430e5416880af013a33341d78cf48a3b14842ca851c999b0e5416880af013a016466683af19d533361ca82d10eca0b5c7f18ce70a6e015c66984e903ae3332715cba1072a0b44057809d1c5601641ca82d1015e027416e83af1c6138ae1d78e3c9ab338c462fc2d71c551c3e00f80110e1d314e6298d590282317a629c145027a314a6cdc1091b353fde27285f89a0b016402a8d05020a33026e6c5a70c01344e216847497430b445d04d0b8ac6022c1af4ba18eca103a5bcc0ab00363a8c0994b6996d22dec5b2813f16f12da66858b6902822e82685c145027a2d9a5dad00f17cd1d9612a80ab013a06346e687650baa02b411b8ff71b151d96685900d176a04140848dcd07ba344c1c5805908120bfc1448765203609543ad501b876a0f2480cc6970d6e405a3b2c2550ec9405e221848aa01b2ed468581050212) (ReplayFast.packedGroup 6 0x6541a082d70942129c25480550c3a17e42c8810f1a050d060ca805500fa187430780bd02720b442c88aa4832b01f430780bd05a206541a090150baa104402580bd00fa06541a08055202a0b44604861d01d617e4768865589d2090a1a0c07d017a015416d82bf9fe6348a0cac0550f5a0b5c16d8d3680fb012c082807c831306542e0407d817a0624549804b0c1e040c03e8d4085570544047407d85a21754155807c8313012c0818a93009606241a0804b020a0b445498747031202b415f44e5887a0edc1e2434185a202bc04e8105176216441d78da702710aae3a38bb6832b1bd421e83b716d906260258103017a0b6c1688a930c1e06247ff8963176d06260c480bd05b60b44549860f18120d046d384ab055613945ba8353032913962ea8dab0823139429b42ab952612ac1688c09017a0b6c00f8011055619542088b748cab369c04e8011012215840ca441185a2007c00882ab1b4e3fda0c4c0bd15260624307434185b62e120c4c07505b60b44057801f00220aa4699818912ea0d042088655170b3fcc5d44655803e02bc4ba84ab1db11046168865483130b44699801f00220aa41c580ab013a2e14760845b082206242ea8bb6970b007c00882a91a660d6a5abcb5709212e0e24b841308e12de60eb8d8296db1a5c1e24b37877e167a549c04b020a012c0838d9a8f6709ac248879f8d7619ba3cac55f1d451b7e2cb82568c1f012c30786df020a041c5f546df8c1e02f402a8b9305ba34ba307c04b01d632f405e82d100aa183c5c982db0e8e38fa307c04b020a183c36f470f8936063236fc04b01d632f405e82d117ca0b4c3a38be88c1f012c7cf804b020a0b443878bee89270ce41d543a99c9238e429d8dec8273129c25085f8817b02f47f98fe4817b04e405e82d100b2124c36f83a91c160b9470485910c1d0ea616886df017a04e4249879514be0ea23cac49300b2383a36fc139017a012c36f810500b201548098d3e8dbf124c02c82d10e8e2a9a307c0af013a0ebc02c8645095917f672982e11cc9124e0568eb6832b06547ff4139817a012c09c80eb1a090ea602c8d8503ae36ca09cc0bd021e012a05ec059009601545cb81390179066e0348197001d04e602c80ad027102f60818bae80970b44057809d00960ebc030819b00b202f45f38be505a62fa205ec19b00c202f4025860f075102f602c8c0300fb2fec1698c0a809701840cd83a9092602b402c804b017a01f45d781399d6e2f5a03ec79f05a202ac02a86df0f2a2e0c5ca8bad07aa12a409c8bf7059e17f45fd8b6f017e01f401b8bbb09ce14da3cac7b309522edc2ea84a70dbe1e7c16885f908ba1e523d9c2d3015a2ec415fceb717b502f6025806103360ea402c8be717ca2eac16984a917d1012e59b806103360ea424982d100b21ecc0c88be717ca0dc4169826f17d2128415f804b15262db2025c04b00ca02f431242bf80b22f9c02a8b9307aa0dc405780ad0cfe0afc27b84fd0af22fc23d9c0610f6601646dd4a93894e17e4057809d06a20eaa3d9c3a900c2124c16880550f660f5420685d5173d1ece16883a9033601842fe840c8f3f006c00884a108b203cc3cf47ad80aa2e541698b988f3f40445c346df88ba02bc0558055003e006c2f0861d12ea3bd41ea86df0f591e562f985f7152612d22fec01b002217543018b8b17f6105c3cf80f305220a3422c87b30bfa1e52552c2d100aa18745ca82d317322e7c25084a70baa2a9259bc06103360ea4168805900ae2f1c5e18bc505a62f245e584a1094e175402b8621154b17e4549c0af013a2cda307c5d52051106626284ec83370b4400f8011055210641d482d1003e00440cd8d33055a08ec30784ef0f5f1754206460f8b322a4a0cdc2d10752183c0cd8b7908ae2a943d78cf4954b124c55283a90832066c5bc8b8507aa0a241ee85d517420b9c34086fb0b821ee25d0c3a9083217547f982d10a6e13a402b8ccf03ae33225c2c4570c1e0b4402a87af19592de60cd82d11fc63fcc66b419b954a0b6c0cd4aa588320ea45528059170a33bc2ea805719a20b446658536954b0164322841907520b4400f801105522a4e5e785d30819184e30985c08cab17e42e9841088331954168841903220ea4057809d075e1ebe2c88a928e8f12a47f1465585a2015c32a8be91bae390438781d71b791956249865505a210640c883a908ba0b6c5f78b810f5e1d1c25a85cf08191d1e0c88d330e8e17e232ac0590caa38c23d7c01f00220aa45e784ab0e8f173c208465580b234ec5f3441983220b4402c85f50caa10645d08cdc8cab06442fa8ba1170110660c885f705a2007c00882a90bea114c5bc83410692124c02a82db1a5a38dc6b783d508321eb2240c48117ce0b8c714448185ba0b545f243a98caa0b4400f801b00220ea422b84590552120407987468c2b16ac2dd448180360044079805909022e141718ce289030b7416a8b828753120432a82d1015e02741d483490c2a353c3a3c059171233b416b8ce88c2b19542f885f705a21204057809d075217d480d44818caa124c02c8c0519d61d1c3d78615090237046be46158e8e1ebc16886151a4e0f3c3cf461580ae185416d8dc28f5f02ac04e815b03111d1e00d801108b203ca32ac4931fe61d1c602865517ba1ebc6a3845d05a20f3c5528d4e8f5f016422e805517fa)))) (q (q (q (ReplayFast.packedGroup 6 0x275a786c30b1e192b26185843f168e2b2283ac56b0dea1bcc785871315e210546e6507388ca3732838ce7b0cd541be28f851b20db0e1c163506b8abe375a834c55f20513ec621d86ef0d4a1abc3698ad31f6204642c7854520cf077c130441d968a1072832c4650c01418e08c8422a0c316d47e4c25d04be0ec409281271f91417e32f905d968e1b3a1ffc3ff1e91416e345866904d53abe1ef8eaea0b3155c4685051940241445095057888610ec5004eed88c63bb282ac2770641414e2aa8557113541462308db4a09f155c2a988c8a09b28d42128a2299eb111c67a4e5188c23942825c15504c141262db84cd0b3d411e2328461144941162ce85970396148a510c46514410536075814ca08716847a4504183d6087a81fc9ff087e270281ec5e30b6a167a81dc9070876242281cc8a10876228a81bd0370876110441b503793f6111c41a4e9f8a9a3a7c7df4f0d9f5e3c348124f6d8ab61a2a364cfbf1eda1b2281ac3b720670ed450f502b889640aa818c43d0892274a817c43d088628d2816c293163140ae21e8443108d40a62f18ea2a04f011c15650258ae216b43005023876e2c62586c293161940860d88e9aa03f0fd480dc5a7158b098c5625019887a112422189d0a02b04641305013818e023255ac1df15693b6676c86c8a023118c300500988921aba7fbc44310053f9625e85a91d352b6627a84ef054a2b62351c18116ad0f1635d86a30d3a16bc1da846307893f8e3388f5a9633169458c469f8d3e18c408b4fe1845609727edc1791eb53f4e01f80949f9f0c747e1c2831fa53ee61f183f5144122662a688989f3f3e7c2ad855911353e7e464855d13c922662a8854f11313e761d983c69ef30e0c291475780961d5a7a1cf431ef2209422288369ef3111c22689bc9e871124221844b10553c9e01f808e9e0320fc22689c49de3032c0474ee79d32170276cc69d07993b1e1de812f08653aee1bb831c9d5f118c80c86e89cfb178c5a84e6f84fa0dfc18e4e6987c6288a733c28301ce3b243034e6386ee0eba72ec5b30a453966303837706bd394e01486069ca3118c50c4e49844607da71fc027005207dc05a86069bb702c40598dda9c731e7c1354e378d4e2b82714c5531e912c062a58b009c3b0e542be4e0f874202da00fc01f1c1d2ad62a68ab49c1f02bc3034e0d8796382634e86c89bdf0e0c1158dda99a333442c385890a8a3f2c2114cd18dde2c043528cd09bdb0a1413b84ec9bbb06ac0d184ee9bb707dc015860695ef36d438ccaf70e3137661fa83f91355375e14f8f929bab033c1d74dc385120f2a6e0c11904bd36fe29284c51b65106629284189b7b3c2c6ddc6e30af936d62d6856d0c0136ce2d985189b5715b45094d8588c2118c4f74d83876e3ec21e2c3c507b20b4c2444d7d9d86167a6a7c3b715661a5634a83c49a8f29342308a428d6b1a9435a4d45816206322a3c4c30ae2151a6a0c2911dad34fe291851b0a520b1a69dc39f080e12ba69bc29f09e534ce023835e9a5b0fcc1ef899e9a4f0a841af4d13854a06f42794d0b82d602da684c5530bd534161f983f5136d2b26578854b1591340e111823699c7168c6714cf582fa05221f3c3e713ed33be0d3822903ed338e2a68ce299d71b345784ce3897e2c0266ec55314a5335622c8fce8d0f09c43434c1386f63bc2019c0c3006517f61c585fc833701440cd4bdf97be304a2c6c56b0b19298e22b8a62999f15347e14b458a962d12664c3731dcd299605f8a6495cf0344763442587721092569c43b15a52aee2aa8aba863f0dac18f448d8876123256fc455199d15d60b9857495bb116c68544d78a9a135a3e0c0e31fc11ba622187c0817702ec3744ad78c063aea56ac0670bc201ac56f8ed315ba01a456b8f7915aa3ee457385990b26332209bc5e10bc604dc0148f010166181c03c47b982e61ee254ec173153907be11481ee99970d1c1078ccb0122005c00c81f1016a0c72668c58f0845333e09584349997028405181f100560c725eccdb503ae2f62664c4fd0a461cd2604c385155d30161c88488980301ac3db8e7d0f852fc60d081ce8f27101c3c982930f152f9e7498200979f3ebc5e5cf0b17931b8c2bf4bc78362156c3ed4bc5844a07525e1c1a103a52eee2c18e010b812ebe1c18322975b065c0e34b95887a2e525d0ce3b1c9614ec6f74b9d8a9615542a989e4972f155c4534b95889611244144b8581a203342584b6d8b6e0b2a2fec2db0bf92a962b6856b13691b662db84c50a31125624a8c0b0db2303a24ac49520492a4e50a829313d5258e7ce857e8f73039c7ed47ad834607023d0c0bf06d203623a3c4cd00591a4e2d387a08763069c1d8461d81ce10bc779460f8be63adc1188223043d15d61c08d128ae701cc02a824d0352167c142802c868315cc05a8574857f12f4754856d0d250656020808c817b0f941f583f1141501f62ac84d2809702bc04e805505a202f403e8195057e0b7416d8d45075e065403e80bd0096015415f82dd068216460878d0886830b4415f82dd00aa0b6c6a282d71a72164430e84ac857f015430e82d117360b6416a8b99172a16446df8c09057e2e741e78341162a1ee21a0c055080a2e6a15fc0550c3a3aba0cac19500aa01f405e82d106820b6c7f182be8823116c0b4434180fa01547f98b90832b01f405e804b05a2) (ReplayFast.packedGroup 6 0x1a060aa8242871b0e3445143ff8ad642e42bf43c5a10227120c4c3c50312181483443f38886169c1fa8ab70d522722173c30705120d520c4c3c505ce062450588a3141227ec1c6c9bd0b421ad20c4c2e7214e40641e2838d031229344ef89ab118637641469022871b16944d188b707e628da0c4c5a505ce429c80c83c5071a0ffc2d2828d0d020fe40c446818d6a23121ffc9e1112e0fce2d383f915890e362d2888e85cf40641e282e7216626441c688a713260ffc50b438d93021634185898285cf40641e285a505ce34141c68a4320ee406c45e438d9a0a118453986f50b8226dc77189ec85cf40641e2888720ee169435183f305ce276480d889485cf0fcc146838d15ca287c2e086f50df61bf434b86810d760f34173810f0921221e80c83c50b4a118444383f31dc629cc37a85c120f626a2539c6a71393370479149a9913a098c57e4887a102261c44385a707ea15441318f189323280c4dd88a10b42098c8674983938a224c1ffc5a107fd26064bd8889132a0c2c13185a11f612236785907e8d4716944d4901f11190ffe13183fe878b0f142f190d50d46116c834855f0ba2170c11e823f09be06dc274825f02aa167c733835c8d470f1429283410d462604504856b218126063519053203216944c089a3116e2744131838f165126061e290190d4616944c088c304c642fa4c0c3c50d46169444782310a4a0d042b5806117c5223e4d58981111e1ad61318ac88d470f141d39019046214941a086b50d46262c4dd8a01071a15ac70d46a3a0a608c423089831322270c453839104c61a8c0308a72932311842b58b49210238724c1c99312f63c344c846b584be046480c83c50a4a169435a90532196414235ac3c50a4a406412f81190d6a260c131889493070f14292901904be04642d286b513060a341c68ae51435260e4d3888d04c6432a35ad053076e1ad41f98e191e461aa435586990c220f1c77490a08d6b3c8c82986ab0da6184435a907f2102260a35ad0cd11210f161e2845b2146157c7928e37053a1a762af8ddd04b9117e0db8ed6878b117c80c83c5214e26f444b89d10b4a0edc131825f13921bbc08c84650d4a107a1e2d01908be0f148598893137625ec230840104c611bc204818116b23dca1e2d01908be169434e9077112a25fc13183f30e0e0f144e3469d88be406434e846f08121ad257ec1811ee51ad61f984611ced1a762d28887130a154413184610d160fdc35b8181202d117e12f811908de102422f869d13e2228c50489fb131a11941dc83ef04c62d64750469d864a429c80c86b5134622dc51a828d07f6098c34e46b58b4a0c9485383b70d6a0a341fd8d4f16320c2c13188c28d6b26ac4cc888f08ca098c750445f864a097c08c901915fa4244857838d08021ad422f830b13ed1ad62008d850d6942be8408992a1232bf419290191c3242442a7855d11214246192901904be046457e8e190b4a049409390c52122098c448509188c20edc1929019215e1aa435386990d6e11bc1fb840901f60f1c24581031a953b5e847909104b938662308ee295fb0c9480c90771c3228044c58181071a100424886b71e1641fc4ff8afd120d386619290772032386476b50d581e206fc1214ed78b4a22345abc3f704c606041c88b569c330c941c683a704623862572c3f315ca3b5a50dc26311551a762d2908f0bc61bbc3838b190d9a1a741d983b5079a03ac12181bf009642942cf85b320fe286a771c28d071a0fcc77184e4a18b1bbc3528f228dd71aec37550a1a18a42844734e1d8ad638744bd50c5930a43144f450d3a16243460208166a19f262c1c686a29c6f428c22d855f1c6e42942764afd898a40f42d98afd0be610242eb5051a0ae1a2c38386e30e2e1ab48288f23219a22f2865d053219526762d6899ca19b39fc2bf83951549432e34590c98dc6431e2b5857ea18b15b470e42a3854613c285fd0a7217e277a861c0090e3d43061d38231137a26341c78e1aa17f14ac594838f135542f60d0851ea1770d046ff4b498dc61b8478587130c02162c5a450b98dc63c2c5a38af09e431a2c79050b787020c726c1d07b0e0e1ab46c189cea16b13142784f5f8b563d7a855c18104d5406680c90aaa16742cc2ae854f114d42ce4e185511125360e1858d82a163058c0b380c7012142be1db8e8aa15b005c01582a8a15742ac222843b137542ae4de843f13f542a62628b4ea0ef41dc2a7855111293c8e1db8f22a14f429c2a78551112d429e4ef855d1185429626484c721192e5e2a58b96a047098c81150a388b6157c00c8087054a3962850c56b1c39184e30983c8a13f110c21e8a36a13b28dc1db8a0a9e4b01b4039809b01523c9284dc3b51631353e21e8d4e9bbb3774848509987620972848d091211938de04e8e36a12f03ec1274e37815e007c1d7835488bf3d5422f8e36a12b130c2b485408d6b10ec24486b50841424e2f984eca12302b40f84f0984463c22847c06f00e20982846c02d024e097a845c3f1080a2662540c06f1501422626481aca10f06340b2508582c6059c063818c9cb339641ae46f184ba1bc42cf50838dde1a94745508186161632829c54b20a51a8e20086a2a0ff130c2b88b48a0fb152c2ab88bca0b3152c82c507ba0f6153c2a8889ca0f723442ae89eca02b077c80a50798a4a177283bc8bd0aba)) (q (ReplayFast.packedGroup 6 0x2bbc5648551114a22bc45c83b50b4e026476b4ac98b423d24564826307e622924f9cfb907d227ca773c43d123d3a6621f90828e8f132c3a3403b8ad600ec3004ddd87721c1c3568e989bb3412401646e98dd23764461855b14121a1c2d18e691186098c5048f4915de40ba6ecc6870b4e1ba46ec8a7307fa228a6ecc6870dd23b9c2d385bb0dea1a5c2a68ddd1bb2228c0d78f0d887a0edc7c382429dcf1a1c57785a70dd23b9a774c4651d413b9e6ee88b69dc700ac0e043db9ec60f6a76bc5bb1d431bd43538e999b82107a70dc1df1e162d626eec54d03623762539c4bf0a9a4082462cee709a91ba634386e91189277e2d1855b1301207e023881e9353098c45f46e987ea2bbc1f986e9117a156c13189a88dd30fd457785a70a9a37640d7824301d61ba2462caef0d0e169c0c488c52072060420185bb1fc61bfa462c4031bba169c2d085bb1e921bf435d89df08c209a42454687831200244628a471422294c46585510886098c5778a3d0ad61a1a462c00914e629344628e1b15de427c71b4e898cba19a271bc56b03f529ce70d8443001238dc1fb818115de22fc230848b14e61ada71bc0091c3a168c22189809c3b156c2a688d09c37002450588a91bba168c5778a030876260270ccf83072d383e14483569c133c742e041fb8ab6168c373857f0dc61b0c7858f3903f62d626eec55b0a9a229a6ecc5bb1d323ce26ebc263112d2b3612d823e8dd3110c1fa85bb0dea1a5c37483c7076e286c56646b184b608f2004d0610d6200240c489289b8701840ee46b19b860024830892c88d3046c35884688b0309642948ebe89af15344b18f38807712fc2a687170e361b0c32e8f0b0c22135c101853f007616026e1c00920c221c40048aef04ba077c6e1891f087a24226e1c2630a9a168c35786d30ad62d625a1c0731f792bf65a5825e9227010c27d4009831211f4004468788c2169434586870e2e2d0a343c43b0dde1a943668f23202a1502247c1051a4911f62a5904e801300240c48aef04be0464728848f087611f44c085850b123a24356871d0c0215ac830892e891f394445c8a3b1432098c0c0856b0b5e01d68618600807701d4144830715f9002612f811915de002404c847d088610ec45588bd03020fac2d784bf0ad6180438b871d0d863c2c35d853f091e0e547df84d500761a1a23ec09908fa244c830886c922716bc7aa86ad0e3a18042b5906110e911f604c88ab117a06041f585af0ad63fec24540098b462bbc4c0843b00124184489400988fa16bc004471f9e162d1c5ac4009a0ae098c2b58b490c02160438f8485001111f621d846308fa28742b585810dda19c46c1c2632155353e22190388133118404c4d058056009c1df4b59897e15025abc25904792c66221843b13f918c631886be95fb0e2c1ab4ae5947622f426c86bd20bd2b861c084709593098c45c4ac58732383a55bc3cb1c123efa55ac30b052613946a7869b02321b4c55a826094930a4c84d489991323e7a51bc2810269278670484d893bf27f445085a313011bc62f186f0939310041f58988937b0fec1f2899883132bbc0c449b98c2219b24d4c5a508863d224c8c43d076e090c27980eb1b85260e2f58665115b2d1c0ff488d81ca03f21ffc5a513010f1605983ac871b19a47ad4189871a157c0c48dd707fe0f1424688c314921a4e2ab879e891b15ac2a59070871b0ffc85383c5071a1a8c51a438d87fe429c1e285a7071a28244ef83fd0b822eec55b86f50d521a5c272825f064e0464826438d87fe0f141c683c50b4e0ffc853848d07fa2ada246c56b0dca15fa1ffc3ff0abe06246eb83c5091a1a4c51f907d0f3f15b4838469388c20fcc509856d08061a4a246c48d20fa1a8a35ac5c10ad639ea246c55f053e116c23083f3172e15ac5a4858d060e0d54244c38b0af90ffe1e2848920a612341ff89d6891b414c1f983ff138512261e290530d45117e081848a87ff100c35a43c5878a0ffc526825d130624b21ffc3c503120ffc14f90a30abe375c22f8a551486118482c856d1df236d21ffc3c507fe290c2308a1713da415c1c883f714e62b821ffd05707fe280445e907713ae16945ab43ff831211843b28489114e270c1c881811eb61e7c24643c5878a0ffc51b825d1306247a1ffc3c503120ffc14f90a30abe375c22f88bf111a29021ffc3c507fd1bae0758242883b098c79443ffa03241dc1ff89bb072215ac2c08d8516910ffe2d2907707fe0e444c0889487ff15ac83b83f7030216043758490878b06241e283ff2146157c6eb841d118a292c446c5510ae21a762bf888d0dc510762af829f0a56097c276806f098e1a721ffc3c520320ffc4f0909d0616411c20e43ffa14e22b44de830b07fd22b6456825d11fe260e1d885b504b20942456c3b70b4a40641858ac9083a119413188ac878b06241e2829f20d2428c2af860508bf14ac27684f5098e117a4c0c2630302225e7f185ea878b225c1e285a5112e41ec230843b0b1a0c2c44e89a904c60f7c6c1489788c206243b28489112e163418583eb1371225e230843b2102224c0c0848b0f3e3d6a447c3810c35122684790d5214a0fdc230843b14e61adc244838b04be046479186a90d320edc86a852b0bc613941e3828901d613c411f845f060a0bfc2e68280910f0ddc30d46b587222eea351c56b20e1) (ReplayFast.packedGroup 6 0x15544f64cdf99be2fac0828d2e9e7301bc0368f389f7b01b4039835c9f7301bc03984369f632f7c6074adf80de01b404d80a515bd3e7e2cb80e89f0f13d427784c705513e0e087810317213dee1db83ca9ee716dc28f4f71864201e27b1c4c9036a13ba6a2c0a11a8937860b58ef29b8f371c60781d71bc13d260b4816501de3d227aac24b0b3d3d26037802c9e73026c0529086973701cc5cd4de9824e03bc0b34c839bd2320c0fe8db68a2b145421a4f2988861242117c09b014e08ba78ec0cd03193c66077812902cd3b5e2cb906e94e704a45394da7844607ca328c5f90ca20592532c03914c933160d181f4995f369c0b2816900de3a8406f804500f22e6e13b802c97130c84263827709e516462c88cc51712042465745919d6a16445cd4eb5820604145d941e38a76078a750c02b004e178477980b31b413a6e141831a9d170c641aa4b2988aa0ef40948b29216e10da594c455165210cc18e81291d9139ce4529033140539ae75280ef047d38a6201908a9c4303942cf4e1d9cd6402c7394e1b89de131c2648243159303bc016470d80ae2b22020c0410e19383e73c85ff1ced373611681d09b0b36146e64ddd837608826ebc08b1ed50fe61fc89389b9b27c423289fa93930fdc4e4415d82ba17e26ddc45916293356070859e999f05bc23b4b6388b62a82594c45508612b7e0c681608f4f0e3c3d34ac980aa093a563cac7016e020466a4a73877a10ca3d3c55516511c6638c8dcc83f72b6c56f83bb063901d623e803b03f629cc3d388a707fa01d23d3c03b14e611f45b1800908f60c941fe82630f4e1ea4202866b20e21bec37f856f0c2219c473f817f1d6929ce23e803b00122d8c539856b0b4e12fc22c8a49073e19ac74d8e9f0dea06bc1448f0b1592090a539c5a714e52d8e0fd847d00ea00ea34ac385060519ce1fe869480eb0f740048b6316920f740048b6300ea285c1f28a2e80eb0f740048b6300ea0c5666783fb07ca2682145c3151d8101d61ee8009073e2bbc5b185a30ce615ac03a81770962117414540758ad601d421e8dd680eb27e413185af08ca01d25b1c6031dd50c5655583150c9129261fe84051111227e1fe83f1113d1a561f889f68d031a041fc83e3133d1a064c983ed13ed113e19e85f883f711f401d8b6304be04641ee868115de0e2c0fd8695089e36ea34ac3fb07ca222a227c6950ad6113c52441fb95de07ec6dd83fb07ca267a6ddc9f707de264a0fdc1fb07f60f9447541fb83f61a52667c9f907de26525b1c03b07ba00241cf8681801211645b184b9096217cc364825f025611e405a838115861a047604b63801211640c18b4304be090c0958151158602d423c84af0be62aac1ad4ac3958609725a4c8a907ca22d2581c1df16052d0e0a7825e96070c1c2a24ae584ea0b2a564cab516b20c1c0ef904b06ad2ad625f853e943b0e0c5a149f384c63d3a460c43d0892275a38fc5b70a3500ee23e803b15de2874460843d0e3e27cc45e471f8ad6170438f86f491831a8c46088bd076e170475084651165287635188a713e717044f7c6f50cba269e12e81df0d9d262e73d85c09183098c2d18e288d9f06c436748b985262302233c6c31b7507ee2b5846703f5113e227857c915f15ac26b4695914208d62b581898362135a01dc03b113208d40c48aef130e22bc45285a30d2a2ad445c88d08d2b22744e782630d2922be4d488ae8313168c4fc88a904c62bbc4c38189140508d600484590bc6159458a403b846a00ea364c12504bd0f6e2d783db0c0100ee70e85a30076285c4688a2f04c61a545778a428d2b10f40c4403b9c3a00ec5778673087a15ac34a85af16c51a560fd88b48ce715ac45f8e1d124e09740ef8fc916b216dc36b8a410d7a2f1a01dc00908b227e445485af04c62bbc5018465036200ea11ac69508fa08d421e867320c2243a339c56b08cf15fc227c56b1692105485c428b969215fa11ac00915de1a5423e828b143a22f450083b5046a269c148844f01d60f2434d86c71f11113e23e8f7b15c908d611a856d0d5228fa145c00915de0a2c004844f0ad6119c4b18cce88cf4184476444f8ad608d2145c32508f604ec22789ef0ce615ac11a898b0afe1b8c5a490b90d86119c7df828b061d08d63018459080e34ec522816f030a11e405a8389046a3882354c5b31bb91a564f9847d0d92168c58183b704be04643548ac911221a544594ac98b462b24148902295932b244cf46a98d520022581c8a7159227da34ac46505221a5420f46c988fa1b244f946a9876e104c3018459073e34ec522845d02de097c23c811902a20e0420f835716061aa2564c26303111b2656483b71c36104c004825f02320494364856b148e07ec44546c98c0611641cf8d3b148a11e40a883811c1e1b2270dc2910d91377630184071ddd2d8e2328a470c02046438b8e1b04c12b2612f8119149315ac52381fb113d291e2d7846507722d8c3004a458c06101c7b849f3a0c22bbc4928aef1c6e21ba4c3c987087a10fc4e24987940611244ec48c18522261a45cca1713da098c81648af943e29244ec48a5876e0ee44fc46e987460e6c05b418988ca377204ccfcb1d1500263748099031200245238a4511821a1e2a886a28133062400486e90132294c5078aef07e628ea04cc0990dd206245778b1881331a1c374818913e6))) (q (q (ReplayFast.packedGroup 6 0x66e6158c290716089c17f819b1d6e30720cdcb65151a066c0848c191f1a3e0c0728503169d066e01a826f06ca014c15e8baf184601a47c28109183243fc7c68c2101a6066a7a6c0e51ea93b3615e838b185a33c41b183969993089c7a6471596ca03440ba8a8d18421be60eb8c1f0462084c38a400b85b60af41b9805300d2046c3128ecd0cfe1be466484fd184243fc60c83d500161df2664c06906e61be402982bd0c461834312867f05b6444c60c90ff0e02308237cc053057a188c30686250cfe0b6c0ba84f70df2444c0068c1901fe071c87e4a5f94be2cf67c08c2094bf13dc27e8b3d186d1c163068bac82eb2d9461a81751856445461b850b184e445c1798704857b030c5b241e585e630d20bad11f185e3e6c6108051016602c41b281e5183205c40ba816d183630cc60e8067018a3cc47968b6505b60af452f83cf1862332461b8fa7057609bc61a82f91851332688a8b6494bf3e6c61081e5183205c460d8067223e30bc0b68c1d018a01445b282db06ca3cc4796911914be13f46648c3694bf0aec0eb826f183e309c61a8a5f1851332605980b11f4d0af67cd8c2103ca30640b88c1b00ce447c617816d183a03140288b6505b60d947988f2d016602c415e8cc909ee43ea0f2d107223e30bc1b2816b02de2d9460d8c3301860f540f2511f816229e4612511d9e1e07da88dc51103a13e6e5b29115186e3e6c61a511996ca445e6188c43022a05b460e5115a22a042460c81751cad445660e816f1cad444e1ea82bca22329e4617510f870e04d287fc2251e22075487f8c1ea21b033429c50038bfe30da003c2251849001600280072005442e1128c21032e3f560e3862b1fa944260669107983a04245b25105985a3f046155103985e0bc461a510180d23cc287fc1d721fb309c1238c2096ab09ec5aa50fb8af230da87cc247184d3cde2168ed29caf17fc61945098a123cda6cbcd9717f20b6c72b4d9785a60b5c6034d01808603ca5d5cd97175604346804ca3821a044c08a8ca2987f343c0fe8c3e99cf3a0c6734cf1a1f233c41958c2ea1f30cc41938c2ca1ef29341fb8a16a1eb0c9c14b50f3808e0aba71cc69106260c423d9c265088e1eca005c00b057120ce71c883307f6207271cc3ef07ca206a404c2651011051e0a38fa2933b16bc4ce448b830238e424550f185b60b4c5fd4e998a9e3a62877c517040143b61da83e3078d1c1e383863f029143ae2fa8f38a1d3060475750e78bc211442fc50e58ac63a8a792c06d00de0584052809b031a11645404cb78772107a629c55f1e4a0a7c7de4bcd98a632da5dccbcd16d607f45dc4ad98abe2b62871c55f09d94386870881108862032870c44708962552098c02907762ac40988430a1bf20fc2218856a1bb111c2218838901f203c220843d1019203e407844b12a50ac61af835b05120c1c15850d9a1b2436e0f5825ca1b300b486bc12f04bd433e18b846b086143362f185e112c9432e10f80c9011d43161498fbea187154c2bf50c183861402753c5531d4d42fe806890e955b0cfc065837707550d361a68aaca17316dc12b4ded9bda0c7285bc1b1201942ce14184290c0d42be0f58260a15700f404a50a78056073a852c56103764072850c56109dd427e1c785829c0b0b84702509d82e6097a6e8cbe11ba2075c6dc467588a21164099429784e20c4433a8296a13700fc5935091841208c2845cda104ee01e27a2c3b91e89421e2b58540a10b157c27a4a2d945a0f9450a50838b2e0942802c0c50c4908ae11581f69aaf0de41664c5d895e033c2594c518b4a112c345414198a2050409e8c5c98a331440a28d56996f30ac660813f196d1f263e485829a5f401408a81091a5d41ee83d81150212349283dcb9102162f72690cd2517220b746904031806200dc5df4fdd870210b47ee507784ea0b1a830c0d10755417e139836b0575414604f80b3075504c60b981309f0705d407f4c05980a3e0c5bf504f80d2019c62546778cee1862826c56109d9412e30184b8a08f131429284eea06f069c11481cea06742140b681629f830dfc13e813486670ccc1014eb3844e3f04759502d85f21c12815cb49086e10cc278902384ee42da704c3b507c638225a4c59d086610dc14290b68d3f1a7c1e6489f913e2d22810c1c304a13b7e2f08ede9b7b36f429f501f808e2e6a597c33f165d3ffe30184070bad38460f480089c0305ac0984dd38ac608c20d4c1a903a536361b5827305713016087810919511f462228c048f9b0b5c72d47cb88c61d7a3e4ce010b791e460828103176d148629080af015a15da2d4c55720e11486290805700b2147402587910a4e1f242a985290fa241c42b587cc8a43027405682370f96374c29087d10b5216f437d86ff0c2219c46c6452180b201543b2856d1c2214846954dd38f960274056823700ae15b46e94d8d80b2015480f8bd71a423ffc0848d8ca03f015427e857f1a562f8c2f3810904d533d61328cf49a77115c69d42bf8b5a0afa78cc4551e312d8e0458b62948b115c5224ab58a9a2ad25acc54d16b1406e81590369a27158c6894fbf8a9a3efa573c2f115cd2aee2228aba94e711545394f638ac23d8a750c5e31d410d66769807886af0d642fb83569edb168c7b650158b461a2a805c43f0c113fee0228ed501e53f8e26582c69f9701141544fc98a96) (ReplayFast.packedGroup 6 0xc61b800b184213f461584f701a62cac6168b6518460354614814314e9035629d838b06de00d41708cf1052e134429840d385a230d40018c3705e20bcc1768c2f1852034c0ba805914ae308c61884f71f8230bc0ba827108f6121c07140d3870a0dfc6198c2d00d60bb461482f318620b4420d8b648017089488884f71e2e308c0ba8341186e08947e380d318562d940058a5f1865034e112804f06cd024e6128c1f00bb088c7f8405b846607e40f14005800a066a027cc350622446a024d1011845003e0498c24801b0eac22b83ae800f0344664400582ea008400d802903ca30ac0248c1b000a0d841b9837106d60d9461b8c33185a30bc216831b0aea079c374400580ba306488380051d6e3092002c005000e30840f28c2b00ba30640698c25044e088c07b8c37184618b427e8704800b001c610800518660794615805d183205d41e98c31001a0af40918c2f184a02d424b8227044611c461b8c2309fa2eb46698192801b0794615805d1832013c15c800d186e046c7c280d5056e001c610805d1832013c06981c5001e016c5b240d580ba30640278f311e8e3cb40038c2103ca0664615400d8572001c61080051866012460d81e51856017460c804f003613f41648f311e5a3d1c0e38c25001a035415d8469185d0b260028c330092306c00d802102ea01ac6168381085a0acc05b42b9984a001c61081e51856017460c804f044e088c61b8c23045313f4097c0691e0e2eb2003c007025d064e0248c1b03ca30ac209842d063e30b2097c0491836039c0138a8d039e07445a785071869048e00d802102ea02e415e80b706f630ba002c0051842009c0918c25044a0c2427b81d08247079461580d300ba30643be8629000a30841ea804f1e3e440461182290236400a002cc2503ca30ac0918c3709fa04bc02e8c1907aa034c18480051e3d04be0f28c2b00ba3064069822318460b243be4123984a089c091811b8092306c014802700d201ac611811b1859048e61282271cae017460c81e518560f540698f1e82370e0c0fb812f0c0d01266128049186e017460c801b004205d41138e570236012461b805d1832019c0f28c2b009e0d841c1838906fa18946168c33185e19fc13983d508d20ae2024cc25032602d40f28c2b0092308427e805d1832034c0ba82231846065c885850307a61c041b68c331862190c15e8f15185e2e0c091436d83ca30ac1b9805d1832019c02786250cfe188c3068049184213f40ccc1c7001a0aec0308b648327079461583730092308427e805d02323064033804f01a62a2c07483b30612188c3128f1f0c1a19fc1eb81c7001a064c0cc82bb0c96370a184c1e51856017460c80d3003600840ba80b9057a02dc617837b06ee30cc1b68c2c8093001c3488049057a30bc612822514f1012627b8c350a1a07946158c3706e6017408c8f9f1832019c02780d30036008401381750c4a3c7c33f83d507a630cc6188007184a0c243ba8c2f04a62d942ea8f4b081a30b417c804886cf0de461741e580ba3064069802906ce0d841c2837f06f230cc6168c2f00d60af478f83d1186214240f282ca8a130d9c1c28c3300ba30641b08379185e0af4069837f185a01ac78f83d118620b1461387af18690d9e01482c700ba2d940f28c42859318ac5d6411ba21202da02ec11b00ba30dc0f3c2271849038e0c68c1c80bb046c0718c1b00ce03945468c25044a079c02e8b65186a0b247658c2a8593308402883731f0a0af40608c2f0e2a307202ec1e7023630941128c2100a2038c60d80671c723e1402e8b6483cf038c60d811b184a088c61182251842065c05a80d300523cf478a81e7024614ec20986071859046e0718c1b01a6195c08d863505920e241c18c331fae30b2164c65701ca2a34164850918690b262bc86568237195c72b80e3183619f4610805100ce0394546811b05920d941b18c2b185a144c7e042c98052039432b80e31836019c33e8c2100a2395c08d8021003605d41648c33185e0c2461242c9951a0d9c1b88c2b0a26440c1644e57803600840ba80b9057a02dc1be8c2e8caf006c0108175186e195c05c82bd016e30bc1bd8e569c730dcc1b791048caf30dc0718c1b0cfa3084028806701a600a40138d8d1846065c32b81e70a7630b471c811b0c6a048c20986491cad38e6014801b004205d41b0836906e60c746178c2b158a298232bc06701a6195c79e86351f0a048c1b9836f082630ac7698c2c9b1b097c0fb467da1f219f2348c02703a119f601381ce88ff03dc33e8d8c88d30b6c5b2441b809a11fc1ee8367057a05d454680f50d1e106c7668c43064a09f41bf8eb1082604d423480ff0a0a0ef45a74469809a11fc15e817508d20f4407d8c1884e30da41c58c2d19e23b3429d82711c710c4601581351f82443c1658361070a30b461b8c33062230840d38c230a7630d417982ed18622d946148e8308fe09c471c841a86230e146198361186a0bcc1768c3116ca30a4741847f04e2106c34881d70626307c18881a30a76308a387c2f114c115ce82290488a070f5427e8fd4833705d407d404980e60e040cd8c370a0630746158c2905a205d45468b650e1e13dc27e8c211e22089452c8049178a07440139109216615cc60c470f84de0d9402982bb021219fc60c87c11836019c8024503871605d4066870f05f9)) (q (ReplayFast.packedGroup 6 0x2d461de83bb00592ca61418b509063167460d4625988e189462283311a85209e2b1818e904b20944188827172a2ca267acdf507a6347a61fca79016a30fa66fc4b902de12ba669c3bd01d1332604f80b3075d0cbe19783270a7d32be2268449103514b62968e4699573c0422584491061247665583e507fa2472655c90507e22442637c3bd01e5318e228846b0869310e621816098bb0a645464c439fbe05c261fc0d1075d26b671483eb135930de034806518dd2bb667a844715d930d622482931db201f2383c2650e0d30ce71489a108022892618c17307023bd40148974832b0d6c0ca8354985f022c2b18e58985b15543774c2b8c1a148a36ac5530da9307660e86f498530e442c14c2787ea3672612c5272039308e651811116ef042c5bb4c2183a23c5c112821886c712cc0b68c1e81b30ca41b180d8983f31740c384b2983b1a5c6ce4c1b81d21d1a60cc2370431305666387911a192ff62a589c297ef28142a68a0897eb2d2427943d9877211941ec4bf38aae15fa385c5590e152f1e2d7901082630c640984bb5887e3d1224fc16f093d2c160138b0495cf16745734bad8bc632ba03ac4d100e900ee268803a9757158c76f4b93840e3c225c1c20b1dc92e0622890ce965f0ddc5974b6587063ed259ec6031a750dfe0ac837e87a3053c1e84b2b80ca413a0b8c1711e090d36065834c965316947af441d8aae1072586c5b31a7d2c1600a8b2895cf0eec76b4ad18aae2eea55bc1071d692a362298e8a862b195c18a4335888a0cd24d1c47b1a9d265e21e8f228c9310bc73342ab932e118c4d140c7818e0aaa007c17301be055c00742d9885a1922114c2291b2e0b7416c82d517ed08a61148a8d05c60b7c5fe4a8d9c9a0b945f942298452393a545cbb51c6129d622b855f073e29be14f83548f6705f43d94a5f801229662b190288d3f03b434f4a57834608aa4dec5b31b7e3f9c80e822d17e11de618287790605263e78b825c863f155418f4989898a3f9c5828518918b06041fb90168f5f072c0d6477d8b4a2b4238ace7b0b791c2e2248b0c8573169415c47058aae3d92380c5631f891be62ab86088dab0994304422984523982365cc5d075612ba35ac54b0d691a462b5856d14a919fe229855f06320a741ae420384ce01dc2268e93040519f622a812b216119de2d185a5131d196626681f688cf154c2b584671f7d195e20283f107fa2622325c9c9137a26341f789f08c87011415641e5887e079214ad03704b9026618580990a7d01ee25e807c807300e414a867700f5024e049851a8c6b15ac36a462d853e4212315c2630fcd18a65fb832917e918966238d348c4730fc68e460d85020b1a29dc017004e03ca289c0a114dd1426013802b215a2b64156450381e203bc3a34493808a29a2243c35f08a6181c1ab44738ad62d62238c043007e059a234c293156d10865a88dd8883f2b2c0dd819a8837037c099440398c60cac6d143d7807a3bc21e8c0df02d604ca1bfc0c7011f00f4047437185020b2a1b7c9d90aba22fa1b6c43b08c23bf420f436b805607d21b3cd791752075c6c04361804e00540e043458aae15b44b18bc6863f0e442be4311850a0c82184cde51b96075c60b42ed9fd2377a03ec29300f90a8e262852705450b260dc82bd81e2090a15dc1b10ab6135446286cb0ce2194c7ad811503b90ae622580ed15a102f605e82b907fa100c4f8404f809e321215cc0bd057228920c7c39f031d0ae605e83f713f10ade0b98ef2852f337c14b8cab02262e4a14bc10d020e2e02138c59704a509be6a88c15020a33ea119c0b103a108a66cb82e117fd07f63e0825283cf158c1d541e586162d1421041e39a5e2eaa0e3c0ef161107162a59094833715842794143824e050a0ccc3b91dd1065e144830716c5064e3028ea282eb098c7b64143802a03bc858412f83664102091d0df0896111c505411b8ac60022071c5f50be60d541ae80d581960232060c5631bad024e2ca825080b70d1482a404f9bd607f46dc40498bea05a2005c45306bd00160028c1900162d940848c1d019a3092019c2050461003e21381328017309461a800f006630bc0058c21044a1444027400b806630bc612800f00b205d402d800b06d20d8c61b8c2d044e01cc05b400b984a002c0248c23006630bc15e8b65009a04ba02dc0491846065c5b28033185e0af4612800f009a02d41b0837f070e30b461b80690c46196402d404996ca075c0494033984a05d461a800f06f200cc61082f1075e00345738dd304622d9454681d7183e2c540dd8536806708942888fc6801f2cf461a8033028630ac5b280d5185a046c61482d7185630d40a1803301aa30b408d8c2904de003c61b837300162d9402682bb1e5a038c11b8c1d04460304024411b85ee124a071c03316ca05d454686f881ab30ac019800f186e0dcc0a1800b16ca09cc06a80c1183a038c15d86791e7a08dc118822303f2308c0cb81e281c72d9416882dd075e12a461840d580d600cc0078c3718560dcc5b2804d046e08c411181f91846188c29d81970e1500ce06a8c2d185630bc005803316c903566158c2f06ca2d9415e8143009a05d40398a59184203546118003045230da06ac17501a73fcc52b400b8016308427b8c35000630dc27e8c2b01a62cac06a8c2f15ce11cc1bc8231001a2a8206acd03186a) (ReplayFast.packedGroup 6 0x375c4ed4dd99bb220e2749cfc105fd1fce13282630fe523fe74988ff0892242274dc92d0886243a749c445088623e2745c0d704853a1606b823e9d07098c4324e619cc2242422387fc9d03112c224882c9a0308f411f83611a0139ee85e87cc9a1f43746878a0492832d1c4a04e6b8d9a41fa733c859089a278a10ec21d0435032e0658f269ccb3e9425948918a96155c4484e6188963fda1a5c34b054d39663a3851a9caf06ec27a4e4f974a12c24d1c9a3207210f445b4e4d853a438a710cf171c4138e666a80f297fb15545fe4c09807e010c0b449dd8a96155c46649c1938227742248a06931342d44c482f5203a17dc2f990b50972302425a4989a03a17dc2f990b5097212cc17489889bbb15846ee4e3184623742710c1d1044a086a547c225151d0eb605080b50759302660489889c3707342bb437986f20df436c4df981be097a6f5c4f51f0e01145844de59f820d5a10ecf27043937861fe83f113e9270622184451381377e2ac854d13d1070601580190381376622689be944328845184dd7889228126e5c43f1069370e131887c9b5301141214d9b80323aaa6ccc7c104bd244e11f891304791ace35980fa9b2f11dc0b9843683fb07f412f4d918a3a146c1c28fe28c570994315495f887a110c4af4d8786f21832101c55d04050ae61da82b8812716dc11380929b0315548054d7984be1f0412b4d5383963dca669c12919a535462228443137d353e044835e9a872b642104d179ee60b142bb4d0fa1ba112c4284d0384ca314267dc6f51e1633665a38472995f037c079497b865a3e223b6c76d195e25ea65ed0371ba10c7e2b5831e994b06e40164c3b88ae12e2155c2ab08c211944cc4c338116116c0b247d188c21f42615c56b0eb50036059800c9847154c7b2476188b61d8260dcf0f03e92f661c2860c8d831b043668b58978305b407f4ba5814602cc0c34b73821a04246c8405780ae2dcc193833116e1047e08f816697372c9c25c4b91a0f636425bec21b1f16087a5b7cb4b20652d761188dfc96ab027412b4b518b3a30aa588c53b04852be6099841b06c2090a008c01119f52b6e0088c1a95b300445a84831802220c220fc011083d14260088508959f00447e6474780221d1a281c0110a0510860088420959700445aa4ac98022407a003c011000d2b1e00890d8958b00445654aa18022386a54ac011173529be0088f489373004473546e980221ba24d6c011158d26560088ac49173004456c481980223ea23eec0111d4902de00880b68fb30044742402d802200b23e6c0111d011f2e13287a582f209aa3c6c70100e91e0e14988188edb112c22488188ed32a5421a4765802202cc8288fcc8e171c2c567474187fa1d023b0c08b16c6059c18390628ebf158c045821e8eb718448614759835e2d5a3a9cf1304391d063858af8812b025401e871f807e090a386c995117226ca314cf5b13722fca313c9ad186515e60f5845b0116123c13c82831541123e008908c88ff00445888adb03d62d4208fcde102d103de0b5814f030d035e00880f1159102b60668d028157072c38f409d9c4203ea02bc62916dd01565ae8c3a8097157c537401f8476164200ec3e5200d0046008870d003e17546a180110e1a007c2ea83dd003a1f7435a87d8803b1c34008801f205a1754297804b00221c3400f85d5015a00740f8825d0ada1e0c2d4874080970044386801f0baa096c02b80550376066c2ca8256803f00440568055003e012c11d85911d6e01545ee8059891e3362025c01f1b363fcc3a9401f815a15e43ad8eb70ea602b42bc8eb700aa2e4405685791d6e015c5e080ad0af202ac3ad87591d6e02740c3814f027601645eb8ba507a6035c02c8bd7009603dc23f862717b23c5408f8413003d1d66056805516fa1d7c75b87588ebf044c08681d719491d6e2bc8011015a015411d8eb70eb2044c0868ca88eb301546534579802201543ac823b184615e23accff300ae01543abd07b06cd1d4e02b8753021a36dc0eb8dce8ea7015c02a8d0f03ae345a311cbb919060434311473b9afe2edc0eb8d86828b364c0a28c848e1b004402b80ad013a08dc6e8823b015a027411b8cdb00aa2f840828d288b7715a45f94161812205822bcc05519460dce5c6810716f506361ea8d52815f022c2b18220803715846dd401180221c343ad4011831a02bc00d8011197a03cc075805700aa093c3d2875315de1d82057c0af06e50636057818d06e7015c02a824f0ed90636055809d030e08fc0ac80eb031a05dc1b980af00ae015412787cd0ebe1d6c48e85bb076a1bd437f86970ce243b41e4844905121d644138f5b0e750dce057857900aa012c05680590f1a103475b83728af30154290c40d03c50956321823e815f09543ab85210a5202b40578579013a08dc3b4856d1bfd14863ab8ad70a421f2c3b24d4380ae015485c825a9807011486847cd8b561d7a2fec5fd18161f3473245fd8bfa43c46014d3f853e438a69dc0e7216134d62eb859509e115f62b4832f865e15f2697c5551efd347626481a109dd02ee19480ba9a173664698810917dd33ee0378d0a85530ab4154855f20393156032806b18a90e0621483811d35100e2018da899eb168c2d28a10889f01a4032806b18e10dce67a8df880a7014c1b98f2e86770cec2274c4799de087260dc5e10b3e))))) (q (q (q (q (ReplayFast.packedGroup 6 0x215a7fbc25f08363fce05881f104b93fc62ab880f0d153836628866880fb0a4c706807c9983098c373400f801e097a115ccef045518960458299104d015e6608057020a18927f7c041095a2aa27f4ca6102893f7e3fc844111b52e2e132886296d304e424b833d0861232e2ab855311951e465b487911715206e13188848f07206c3c188209fab366c3214fb199be061c25c4f019f8600b2763cc150965398e731835c8123047c048809f1de536ae2b58daa850f132c14385189ce317847f74e6d9ea60bfa72fc21f02be17e2702c019005601cc56d861a9447098c13287f6851f432c10d428d851e0a3450849e79446280c220883e851b0a3414889e6851f0a3c14889c49c0711447634cf18c06176a673c44713a10c06161827b0601339688e8218997f08f40d98e84996b32d46db4c5f8be217842f7807921163f7a60bc537082d2f56274853285cb39b462f8c1685c714d46fe42df997e0b7c17182e51c050b7e5ed82df17a932fe7028bdc996b3f541564cb1897212cc0688c1586f60eaa607ccf91e02303a5efcaa5179b0d041844bbd844a3f625c7cbbd03ae2e3a5b4cc15021e04246584a5b892a296c6db414597be3ec20a0c14519b504fe5e68b6905ae05040028cbf027e32d2660ccf119ce339265fccbf05ae33026dbcdb71cbe0b8c16f8c0a9cbf2fec1728e5a9b4700a41564d3d9b462fec0848d3c9c5313c46e7c2430992131c06b4cf7981a352c0828cf69b6f397c73882e1181d36be22d82a68f231e445cf419581460652696c1d31ba1189e3e0824e8b2f165c3134a258a6e37f22cbce2914490a1e2cb828692ff11bc6d74481890234b24bec97f08ca25f26d7c2ab1c8935366d78c0f0212353268dcdcf1a3636da7f1c0451c711c2625687089c0b381470a420b841609826fac4e91dc537ce6fa8df305ae2f4a771cee305593f7e1af861a9faf397c6078fb105c2355c7384fd584ea12527e6c2431eeb097c0228cae9e5317941e68b969d4b03ac7524ec9874e3dd47c54ebda11e2b6a73dc2811d9218325f6c045008e09125efcbdf17d938b62ce85971cf532f62b28cbd0431317e16d8e7497d3191c31982d30c892ee60308bb8951739045f782e11c5d26ae54589ab18be2fa2512c40107de28926a0cbef1c820b6c71a4d2d9a8238b2511c44b087a213a4d5d00f05a62f921f3c23d047e010c75e43e187c2267c4c983df13550f861f38d2d07c2288a1f3c3e7141135065f582d71c65278614889e11a8118c62fc84e70a610e561ca817b00c203b47948631022d3ea6222843f089a211a55ac4c30ae240941e784fe8fd31fa4226843f0fdd1fa63f4844111290b9e3618f0b1f7e0b9c55a482b888210fc4154fa7815e1d7c111911c959302bc7d68add0182068c038804704ee2b242478a731c7d3e7e435844310e1200e4018441123d3bf677e8443089621527cec0711e6b01b479a4f9b8d861a5c269858f07951c2e1f1870a9e8b3674272876181d61d8274fc07100da087a58cc4bf1d3e3d148064a0591060fd46e148258bca20924a8ca05163210f451848519462110442843ed926e0fb44a84f8d888a251a697c56b1a5d3e2e6f087dd11713e1e0d982429f0b157c7159084923b20640cd4805900a16e448e490f8b721ac2402c6b511c61ad42e086ff0ce2243c3e58804921f1ad42e086f50d2e16e412d823f01d6243c6ce8aef12492a362af829d15193e060308bd29eff06dc3584f77815e02b43af4e49843e39241104f5f928e0e444aa4f5595ba2a540604f4b84c621e27a4c2d717dd3d1e795856102d93d160d7828916052a8667c8c0f021e36ba0b6d0d51541058607f8b4b0bf6027c0b681609c9b099413187e48ecb02c43b24dcb9b9620a2049c225012511fe7bb847e8f1b116c3c643d98b5e0f62284c0230a1122e66f088b8815713340554b0788aa2c1a24fc2791d8504c62298130819f033c24f4b0580522c125d6c5f1175937862638e4c98ab019c62a4cf58b4233d21bac5ef04420dd410f44698ab211a26dec54b1b7926f629289bc8133153c04c4509802e1422516cde11459107e795841e958f423c56349b9937208f279ec5530a9624ba581c75f16062d8a441c26310f51fb6131888287e3098c13283f10fd93cc613182650fe93cbe1fe83f112a13cb62cb8b509e4f099440a4f2384ca202a78fc291051e23e278ac0bd1c8d08ae115851c9e1f09ec157c045055d30ae3358c2b0df53c261be83aa9e0f09ec7e54f05974a0472780c1051a993bf6504844710793bc6342825e9dd333ec3354ee78876111c4244ee59dca112c21e88009dcb241c22087fc9dbf242c22189289daf40bc76b495f92be254c21d89549db340ec2218ee6940b2c645024ed7a0ae2822766c1df03593ad675a884d087e20ba75ac441089a275a69dc5f70bde167c66a8d3a9d57034c12e476185121d82752cf9d0b3d3a062b58bc69ca3206420f4239842208e2708c02b04fe1f32151c1bf0545214e0f581ac904b2e54412844d088226ea41dc83b0886112c429483b940e111c41d4dcb887620aa420c841107a11244174841889611344e148258bd22e546e58824907320e48768840944339445104dd984be09740928e11016d0fa61fa83e913ed375e096909d086927f612d8fea9103098c44049bfa06226fc21f89fc9aa33a046ec49db9aa2) (ReplayFast.packedGroup 6 0xbdc29385b7084229f42bc875e85ef066c29a898f10a6206216fc00b100a017c86a8f2b1b9e066c2dc81c71e8e0b7c17b85270b6e42b453e8a9500f10bde2dc800b00be201416f823d1e56373c2e086f50d2e090c075819b05123d1c816864f05ee18147fe8439079a2ff217bc5b900be002c7958dcf03363d1c402823d205a14d432782f7048603ac16f82890ac211642fc82f908ba12c40ac860f1bb90be62e086f50d2e1c646d583cd0c2611241da8af713950b7e86a8f2b1b9e066c0e3845b011602bc819875f1eee2eb40b2822314f208dc21080c1013e1872147c28f011e02840fb405f8016017c2dc819b098a13244fe82df0ac238842ca8d7885bf002c02f819b099216e426285950ac2388412189fd05be095c06e80f3007a377481d821e85bf2a8c12b405f84863dd402f41ed995e097a02fc00b048601142b0805f0b2a131469c84c901ba2014710825680bf16e400590a100be149c12189fd16223fec2db903906ea2c8c03c405f801642842dc8243008a15848198535051e0be45888caf1e2e3cbc81d8d1a8017002c02f908f0486373c0f684f109e615242af82fb0a4e15f411885c10dea1a5c1c783c908920b7c35a889a85bf11242dc8bbb0d0e0e2c4c2840d05bd0e3e2e086fb0c2210cc5dd868713860e3c4c944339112224c69788a685f7002c02f908f1b9e07b427884f30a9217cc2fb855f086608f412183fd05f510ce11e82430b821bd434b82fb07922bbc21943c981d6367482190ed15de286a17dc0091b561c6422e825f029e12d454884b283db002c02f908f1b9e090c2f181ed05f6243c2db827b01ae15f429383c885f7017c00581ed211e373c12180ef05f6149c40c890f079302ac0e58fe11a2d0bee2dc800b00be07b484782430bc61ac411885b704f6035c0e5840d1a3507b62dc800b00be423c6e7824301de0bec4c78009210a20640d681ed07fa0f748478dab0e32117412f8125029e3c0217dc2890016017c12180ef01d6423c6e785b92066263c2e086f50d2e425440c81ad03da0bec1e68d9d079211241da8aef138d0bee005800908b217043798713211e373c1218dab0b4e180422e825f024a053c3ec84b5096217cc17c84ee80bf16e402f84c5100a16dc121857b216a13cc29385ef0abe0c542e086f50d2e0bec752844910f21a1c4a6457b8af60ff417d457d8d021a1c524457b8512201412180eb00be08c417d86130766025c85442fb90f61a1c4ac405f8b720bec005824301d615ec797805e8af7116c2af90331f7a373a02fc57b0afa11242e086fb0c2221e402f8bf28afb414c2e086fb0c221bd47858697079a0f1c821858f0fda3d2c2be888085f73cbc17d4433891a230217dd095053e0bec2f0905500f10bee144800b100a090c075823d0b821bd434b857b07920ecc84a90d501de08c4219859f04920bea2bdc5c10df6184480f443389ba410456242fb85f620640528fc7205a346a17dcda705f23742005c00b098a20142db82fb20f6309217dc2310b720bec1f8c40d062a426468d42fb8b7218ac32b82fb1f0a413a17dc805001642f4144862b0b6e16842e086f50d2e090c07590391e5217847f89042801716e421985e304863f347fb825f195e00f484a800b05f6157c2bd42fb87e242ca005c43304863f3412f8caf131e42541188dd10b72178c7fb803d211a346c17d87f30abe002a3f9c5c10dea3c2c3f990b288673cbc21985c10c5640447b24433a196425485e85c10dea1a5c2dc90330b3216744ee8b9715ee11741218f0d20fa114c84684331dfe3f42865cf2f212a0a7c85ec62b209f413c82990429b4f346c6d381aca12b16e41188535212942ce82790531ec9425620683151c3d42362a490530af7114c0c7857a9e63123479847f38fe641fc7985085846214d46e8507b854617bc71c8242a0c711442194eed87d63bb282bc9c500ee22a2827c48d1081411607781b301ae2b2c5948b629e6b01c479c85f71e690f1604f83c481233b9c08f803f01213d7e53c842f01812ff65fe8f5f177541060528fc78136029c0548fc71ba140fe5628adaa077088c6c650398abe13147f184f2a06b02840474c1980e201b404d80a7183140ce2af8d3709dd40062a5885a855f09ec15743ad875a29e269bcd370a691b06360900c95f32be412f4f4984be3fcc34240cb819617f257ccff315f13c063ec84b0950706945414ee788e242c2734cf87005908e601f8238855f0abc87982429aff149c8524d159f2a28a2504ce6914112efe6bf8d1502122efa428cee710a130be22d8c2e9983155c6604cdd8a9633723bccfc306b90f2e81a83ca81c717cc0718fbd1e010cfe19f82fc8e1b38d47a48e2e8d2b1a543bc428d851a1c327fbc53b1fed3fd66ab81449f633fd48004d399e562b1267fc10f020a367c5e08d389977099440b47b387221eca5d4cc0519762ea40828cfe982b40c41598c151f612cde13d8b36a0631b2c0598c1ea05f00f40794d7d899e35f2313c62704bd3c562058f14857f408415f47f183021fc280bd03f087a11244ea50118df6184480f844b2021140625e8500a023405c409856d17e53fc63158ff12021407e6d58bf310f5405e3f3844b10f54046808844b0882228243fc5530aae21fa808c7eb087a1fba807c44312d1400e2248954829305e40a447f182f21fc242bc1790302)) (q (ReplayFast.packedGroup 6 0x96c04885d3023a2c24006809104b6174c2e685d5081203540df8ce714f9035611880d4823b3fec6738408818f192c68d409181222c24048800d04b608c406381b709d213ac70f823115ca192c3018ce721ce3b547d0811d11a6125425681410ff104767f9813304bd03562848d2c818f090c048c341001a2b9412d823b008a031c2b0853b195e03cc0e980e101222c7430185c706122a9424a8aa3069a29e46728d8d04b902460228090818f08c411d800d04b6031c2f985d10b8e13bc2ce81a8818f011411d825b1ff6157c58e80918b96137471c400d84b60d3c584800d01aa17542e985cd081238a43ca8dbb08b206fc0db81611dce138469d83710eca0d0456d859f0122192456180a1016a0eac23c85fd154a031c4be826e81ab00341a78b0904b61b2c06a8d57023a180c2e88009028a234a08ecb090f2a0e9c84d8dbb08b205a427380db028a02d456188d281ab2c2412d8ccd01aa180c26d40d5837e2c243ca88d3001219f45618459097212bc05a811c801b0d3c12d800d0baa174c2e68371048606dc0df8b09177617f406a84090272339c25484e120a2167c56d82b50d0a04fc3fc4bbb9612090c0db81bf08122ff409c84e117752ff64698b090486339c7e981b7037e2bf456180b5056a131c18e8b84856b167c56d8f48801b0d3c36581bf036e096c5fe8ccd1aae05142e585d109be139c2cf8adb0bf20ad4778809f001933366db82290b960dc25fec34f16121b2c4698afd17d72b0c28983729777167c56d8f4911a51b2e1a78242856b1fe447088d711b20ad407683fb19d90dee3258bba869f096c11d85fb17d60d3c3ca80ef1c5203c46e785cb0baa107c279859f06e208c42fb84f1164e0dec3658aef11c2235c46c82b507f6382a365d051074e34147d286cb096602d40a78d1686f70dec57788d286f734140e9837b09eb08c43ab44f1845210ac26dc00911a510ae825837b829e33321a7c23b04b60d3c2ea85cd09ea13c42b0859d046206a60d48dd0869f096c11d8beb06f6136c1d38cc90abe14ec2fc834f08a6106c12f8a4908552fae2f985d109e9136e1bd823b04b634d42e58371068208a4552842b1412192c0e98c111b92075c6f1442b8a76192c0e98bea86f717ec11d825b0c0634d42e58bfd19ce0dec1eb85611bba087c1118a7886f7180c69a8ce70a7608c48558cf108a2439c81884db06f6167c1d5842b0142345e12f81f10c4533c66cd8ec31fee306c311c62310c9339e2af8e8e999b097c4694bfd84b608ec3018d9b0a760b2c1148bfd0ac23ff4748828f001e097425881e906fe3adc6ee4bfd97fa096a613cf1b187642aa5fec53b17fa1144825851303e2307612e88d297fb3fdc4694beb8462346a1b9c591194620cc0bc837296ff2dfc0838d209777062c2c84b89999a301a063c057018e1e425c2c05711cd14e66618bb1020a341a138c53904e10e262da8cf082430e24090407180e22e843f14b7d8a4a17625a8ca791f5908ce2da823f046606dc11e4b238b6a224a589c81903d6422257bc1eb0af12bb610f80ad04412a8e05080b5075e1252524c5611c91286e7b1802d037a22e2504c561099206d427949f793ee2c4a4fdc16b1e3927de7708d9c93e316d430185d893bb41ac1cf8a75053e3a4a4e3c03f20251b9e2ab856d0dcd27062ab86e6932f116c2af8650931314bc11883411311264e2db825093131a4471349858a0606cc56d457b839615ea449c893047e08cc0d9823c832f119c0cb8dbc921f1d7c0578289044629e456e42798b6a17642f6823f0a0632fc2cf8251050609e416181cd1cda0a1a449c89b112609041b088a784a23bec12980b101f5226e11e823f01e213ec12848938a7608ce129825104662a22444ce63074d16c67e183208af716d412843b98b6215b42318f2086db0ee41b644779f5215ec23b8ce690a717846a14839896e3962416c5b707ce094a413c0890542209a415c0ef1ea9203667782509017004c01282ad1f79200e15f89c0810f116c0438d328fe7116c0438d2687d30fa4504401f803e078a179c52305e6146a3ecce531de5001e7d580071f7603023b2c1730ec91ebe0d88e948e170224156468183d202da21dc803088e10ec400413d984e265c09e8b128afb002c2be8681105a183e132860f0cd51a06340800b0afa17a412185a701d616f437a869704ca20e2340c00b0afa35442c7c5551ec915f6340857d1e4609942c7866a8d0315f413286811dd21d0441e428f851e3922340c7411615195e2d5870a8c2730742e0460f8dfe19c43d2458f99f620ba2bec57d0c1e184c2c7866b1eca33ec4204613905e19ac67d880a8c1f002c5ce458f9eca112c4a3457d8b1e15f477488408b1f15f42268449101915f62ac8f648af73ea46e54579899a1eba23bc43b105511a60dd8f468867099457642b987ca0ae21fcc44908d10fb684e847687c706644fb432f81de090a196c56b065d030e4fd819913e100e619680c300710ace11b82b317090f361f683e307f10f2605184b716a10be617c8e20851f00f414740d9809a030c06c438f8b6e0ec40f984f9183602d45a84375971201e217dc46f1c8a38cc71e8beb05b60aaa17bc52713110b7e29390b480bf236446982b511c1002e2dc800b00be201417b8f2f05bd0be678b81c916f90bde86a8f2b1b9e066c0e38f470bc6) (ReplayFast.packedGroup 6 0x234a090c45914c630ec2578cdf0a06056409084790b3e10a41ab411d8b6604740d4cd871b7606a42b241f18f723cea0d4c5b31832140c2cf852307923c2208ec4590855004e7da8b0c8007003c12d800d0b66149424985d10462067c872860d000641841144003801e0034799850304b603542d9859f033e183472e83c90005003e2fd823b04b6003c011809b014a029c0c381cf00261754054cf331ba1004e01180a7039e026c11b8756801f08ec12d800d001e17542e980a91faa2c446cd8409002604740f88a61092e128409c87cd03520d3c5b4835115f207d45dc8864835316cc5888d9b14c21f3482883d70aca06a410c84310456106c12f41f19b362c442fe82c7016a073c6e8411d833e0b1c2fe808f027102a611d811d2169004e2048d9b1622004c53084a102721f34054834f16d22be446940a9811e0f5c65e408f846229e406886ca802710240548013069e035471840139622004c6e89037039e028404780ad84321592009c4090bf2128c0098d9281533f542048d9b162216cc3ba823120de13841a780a90bee12d457a8d90815308c4873828f062209740098b930806239a009c1790ff5003e007800d04b616cc2eb8603002500867f48db68027192c0c585fb1a99003e12d85d1001a14942fd823b0b66366c24980130042192c00780a9187e0a5468d400f8c96062c006825b0a4a16cc249823b162217442fd80ad001e08c45c8400f9d722eac00782ab1b5a30340848d4a815b192c0c580ad171e1dd45c840ad97f22ecc0bc87828043096c006823b0bf6174400980ad002614942d98493162207c422b834f1fe6008412f86e9183e144c54e859f0a0e13d20f8c4931b3607c4828825f01be19d481880cf153a32c41b341f1845204cc2888505058e048481840ad84762c4412d85d1001a17ec2d980ad03e2115c1a783a304623fcc0c3825f183e2a741b3c59f0a0e1d5a0f8d05104be037c33a9031019e2a74658859f0a0e346c1b38179106502b612d823b16221744099904b0a260974056870103e102b6006825b0a4a04cc825825f023208ec5888513039e05dc2e885f90a9219dc075876d015a346c38388328267114400784b107a2097a056c25b0ba202b45368cb0815b003c12e80ad0961004e29285b30926366c009818b0c96234c0548a6103aa1fe40bd88dc815308a428882c7033e346a009c5250b66124c58888d30026115c75c85f9046207d4010805f86a2188a010c229184e19841ab40138926366c0098c15206211ac1638229019e236465883ef1721004e6cd8b110bee11440098ec31d9608a41eb828f19e1004e11885f7051d003600685e300f20c1c02f867a801b096c00680131e4a08ec79990410baa003412d80131e4a08ec05380250596008c0e980a90136174411b8c190a62346c09987950c960eac22c84f08027003412d809b014a061c01080fd002603cc1b985d50f2110465c1825c83ab367c6d282d7176506a67e18eba81230fbc46c400d801a096c04881a903aa104402382a721ca171c5344411808e3b8a0eac091001a07540d442b582d227ec0b341d5848636bc298825b09260a9c28485c71666074c15a41a981220034298825b03aa08ec20881a90b9a0dc42fe84091b7612a426d82171551136e6dd84a915520d4484d441189b6024400681d5047613bc12d8411081236ec1068c1c882314c4324864b0822007c342ca6b1e3919262988dbb04261042277c00d0122075411d853104b608c41b080fd0822173446981c106c22bbc1df8a828823336c1bdc411181d0756121825b0a620dec3428dbb0bf613bc0d4834f0b9a0dc42fe84a90c92075405086cb816a079a324c5310c92237c78f8d3c8d0b192c2048fd689df0dec298825b0bf606a42e6840906e217f425484ef206e097446b88df052234f21bdc53106822a9418480d5a06e3072048c00d0a62096c0488ae501aa0dec02382a71dc629a42b185c70b9a2ccc1a4849486f70034048853104b60a9c28481d31ba208c41a7864b0812371a1a7c6031d2109be00a8da281ab0244006825b054e3f5406a8047204e3b8c014827b01fa171c2e68e9106f50356298850906822a940e9830881230034298825b01aa174c2e68409012208ec1b8826f0bfa0d3c07e80ff06c23a44828434f881214c433e426f8476096c2e685d309b609bc1a784091d2212a42518ba514ba3f3c5c2426f84de0d3a048c00d01aa0244121467d8bfa12a43c840918812096c2e685d30a62366c29d837103a602442fe8497094204e42778e9120a2133c75d859f1d861da4324cdd121220972277c5311c6113862898eb71ba10d3e2988790856b374c6e840d5801a14c412d80d503520ad430184dc856b096c298824303520ad41a784dd83160dcc26dcd9911a50d3e748834f11a510460838113173d0d3e57e837315fa2e9406d825d17060834873861b17090ad62988361038203f4165814506e609be4698513158506a67fa8ccc81ab003411d85311b360b2c0a2853b03a602462988bde801b003412d809101aa17542e985cd08d21e5411890ad1daa074c5658dd081ab035458480d501220034572825b0caa090c2758dbb0012234c24a8041074e10440b0cae91ba90356048800d04b608ec099846901a905060048aef1fe6097c0a78e65209504ce02285cb0ba21e5453e4091801a))) (q (q (ReplayFast.packedGroup 6 0x8de2d98b7c84570fdc4fb421d8376002a0c6c341031906a60eb8500831b2a940c68533136626dc4a2898f04ba077c36081af061106362998aa5032a16bc2de87190dea1bec3798f0b0da21c4c0d48195043a26c44a184bd1b32063427f421d832a2ad42068e78835326bc4da84bf0a9a25042a04195832a06a4475893904ba3c5c3134195835226740018259134216f437d86ff1ede19c40ca800b035e06ec11d888b1eb607743e58177030224e40878109103a09744cc8d9919522e4c5544195800609640ca421584b2000a109c98f1af106b62b8907f0dae094436290c0835324e40d6899b0aa606a42b3825d133e077c0f9cbcb08e506b60d485670f1e23ac0d6888b03e216a44d041f18b6e13142928259046208f45908b7d036e06fc85485f315b613b424f8edc83a716dc2f18a7c835b06ec8528525001626820d4c8eb133e06b40d48525133607062b5875909ad06a64d081a90d0e222a0d6c99f035a26840ca85b7098a002c28d81af03863d9a0d6c2590ad6392a0d4c5b9035206ec0ca41a98b72002c29b41959342266c33586fb0c22430c2b5899e830f06f40da802c8027096400941418be608c47cb80d3043d04fe00481f2826b01b4039835a8267042c0868bb6823b15a43ad40cf87be118c22183b5178e0f6c38b871d0d2e1aec22f8f40818f1694804405f8b22328c02f8ab702222e3202fcca316ee2dea009c0130bf608ec2ea85d10b96000c295852900be031c08e8b43019d031e6cd853b018e062c067c2950ead031e118819f146e031c5d58d7c80bf004c2ea85d10006017c22c8b43209612cc1ce909d15de11e202fc0130baa17442e580030a5614a402f80030bf604d202fc133019e14ec6cd805e826b0a5411d85d5074a00843ab8231046e04860f4825c804303dc12f4013804217ec11d85d50ba2004c001411d8462067c8728a37018f3c3c1d682fc802714a42958013018e235c06d8b90818f056406380911a3640dc641886481b70f9446c40c7a1ca031a067c2fd095e0e1451b401381d608c48728012818f03ac009400d91c2237c46b84bd0019024646c83e511ad00862fd823b0baa172c001852b0a5214ec6cd802100bf133c7f14021804214ec0e9818b0ff2236446b88dd02f60f945c78bb28043366c0108a77026a1c3c727402181d60bf41cf801391c2237c46c88d7097a003e1f2800d986a2352001c25b001a16cc001859900f2198400785d51b66147c1c1822d214e25d2007c0030bc6193c04888d28007096c0068003001e131429280c70485003e001825b001e3c9400685b300423a7402f80cf052a004c26684cb0b3a123c1648ac3016a1834378851c819f096c00685b300423a7402f80cf11a5017e12d85d50ba200340108003001e017c6cc85b301b62bbc3258a5f074e0474114860d15d2164208ec46f0c960aac67b40db8b6636ec22c80db023a361c06a806117ba01845bf40db9b760974106856500ea23c202fc05f11a503561098230819f237c46b806105222fea065c3510971015e02b88d480bf237c46b809105222fe467f8ce8801f096c006800f0baa008406384c500bd031e2d9859f002638b45f880b50c19017e010825b001a16cc74e800f04b61754001800d0b66017c30680b3174a03fc3c8405f801a096c2d98003001e1754010805f1b320a5428e84b71f5602b60c3879080bf234c20485fd0ff2017c063813906a202b2063c4090ff2017c06580ad827e2d2c33e405f974a12a430685fc801f096c00685b3001e175c30185f50be60084001805f09ba3a74054cdb71b0e051202fc5b3161210644de81bf14fa19843068d870329003e007818b04b60034292800309ba0dcc07e80ff111a09bc6648ecb0451003e12d85d1001a0084001800f1b322fac29285b3069e10440dc8a6904ba08342fc90e70b6202a402f837281530dcc2568b84801f096c2e8800d0a4a00840d780030b66003c1b081c101fa409c05484570bf211f44698373023a3804067833d086a236446f88d71fbe2782007c25b0ba200342928021000616cc0dc834f14d202a45a58f8301fe003c44690630162027c2fb859f0566196410e40a991a60dcc5d2805f01b6047202fcba5094a183411440218006090a007cf8306c5000e12d800d0476003c00185d50ba603c42d980210152167c70882a9081242d42d980210152017c6c38db3045a3d4a02fc5b301e236ec010829500be124c054859f1c223b0c06a8db3018e08b47dd8577015a0d5a06ac6610c1a0e146318a9b1f6d031e7088ec30b6602a481b8dbb1b6608b42b282191f7615dc056c15518c502a62ce8503014e3f6202fcf331ba62ef41128215046e028c0c280d103e22b3a010c0130152140a009c59f1c2241ba001c00f0476096c00685b30006175c2f985f50c06407479c84930a06167c708906f052a0084469400384b6003400785fb047616cc29285d10926000c06a8013206e144411480ad074e43947518a5f00bd02b62d98493045240dc6dd80ad21ca0d4481b82950c45004e06a8525018e16cc2498dbb08b20474090839b06a24394009814103ea188a090c5b3092611640d4811d84522f6425740d58a4a035408e40ad815a159422c821902b2020476340ad88b2412c0ac80ac823b031c2d9849308b204748728121073608ac009c02b099a004c0d6422b8282) (ReplayFast.packedGroup 6 0xfa487b42798b6a3fac061820704f20bec44942799fd62c8c11f83cf0a5209e41f3818b1a150f3e79a8f3e85f708f40dc81b3047e20b40778f35208a214c2108e85074e09fc4e4840905f5030e1e788a31212030c12c823d0832081412e895483b3154c80a864d2042076220cc0c3083609640618dfd0a52106220dc41b140e030c2b689090b6a255412e8f17068209442e88e26883724240618259018616d42ec84190a56061a20ccf811319030e4aa83cf1146282c091821d17ee19ac7b28265106e2bbc06143cf921225541e78123082309641a843cf8aae282c13183ad82463d921a8c26303f208f411881af163e082a1a4c54b0aae230a19ec23d047e37e43ee4331969e3f62159c00b0d222f32158ca1701da218a14ec3f711ad088e6cb846e843f0d2415341bd81e6010c11e40d39ea2034a0d6c3cf0329066e1988e1914c9065e2d185530ddd062625f808b05620e2c0cb41238312048c0cd81f900120a720c4c189033607e4091800912bd06260de8123033607e40048231056612342b5821f031206b4292834104b237fa0dec19b03f208c4159819b024606f40fc800908723d74246856b043e06240d682230682389a186c525044506f680c81bd02450ace091819b03f200244ac844312d90a7646b844311b9098618c80d6835b403c4ab419b8246066c80c8aef053a066e0cd81ad04c2158c0ff812284c3066c0d6895f0bc2158c0c98122844f158c0c9421f92b6110c4b741ad824600240d6419b83363e7c10f8123087216d479c8b571dba096407880ef114e09642bd88528337087c091819b08723d74130806f1dbe048c0cd84391eba09841138e9a84c3022c78c85e10b6a2d5c12c81b3159632fc18c8b62844f048c0cd85e5097e089c36190c8844f135426981af121d06f6577829c833723fc11389db0872048c7ae85b503360c341598129037a098481f430d94123d8c29590ac837b06d40de903e856716d415981b508e22d2456d42b38b6a066c2b085e105662fd453e852b1ec62b6481542b3802e09860428a48833704ac1308b05169207ac81f81bd1806066a113c8ff0b6a10e47ae812316ae096411381af10050a7614e900312910a762218f8c844f16d45ab8edd008626120b7c16f1e39087e0919019134601bc4a88ed903823b5a003c21f044e001a10fc0af14ae3eb2103c259032106b643d844310f9048e73081ad024617943518efc835b09641038d0f105a16d441d90e10b5a12f42f281ad1df9081e21c901b1e86314c103822304b2087a111c55f0b6a178420c906b098a0a942cf8adb1a3a2b9a10fc83b0ada392c7598dfc840f10e480d85e11e86157c2fc85b50b9e174487082b304a1061e2da82591125016e07286de806f016c01b8205012d00de2f1805b19de17842cc85930b360c940fc83ad0c3e188402881870c1601e401b83391bde191c3d0830c830f081c04b405b8b32344c2f0806f0ac206ec10f8b4d00b601e2037c08b082230cc0378a5921ca265c75080b10166317c0fb8b5080df106c19e85ed08222cfc61980df00de088c0c3829d1f862d8a111c411167e30cc06f806f015e088c8518ac503360a7401681eb084d088e0578223082230cc19e85ed02563d7c88e433d88222cfc61980df00de0d4445c85c30679109e7cb8ef286a3106c2088b3f1866037c037808b030e0a7433f8b6306a2376c779435188222cfc61980df00de061c6f085c3011619fc20d812506a2181220dc411167e30cc06f806f01161d7c7d681871f2e19fc12e8ef2882306ec7bb43d78bc6376c77a433d811615840dd8b09038e11a46ee875f1b9e13cc078829f053a14d40168f77033e3dfc0d38fb5175a3cb45a7416d82da218450a844b0b4a099452a832b8a960fba105c557130505b61058a5102da25dc302878d152605b4525820b14a225dc302878d13d60e442338a54841705b44bb87df0012082c0f581c708d243547288534841725dc0b680090ac2178c58481bb0c0a397a0ffc5e3032507ce0938de904160cba0b6c9770fbe07cc86a816d038e11a40dd841f0a6a263c589416d92ee07cc3ef88cf0462098c2ab832b13d6106c0ef8f1702da06bc0ff851704be24cc3368127024a425c7ad8d99047630120b6c55f1b9e34dc0b6432b92ee2d1c4bb841104be290408c83d7087e155c131900b1d2e17ac3778699035e19943528243040203ac50a832b1ef507ce528833d13d6156420d81df14a2295434881f2883709744bb433d92ee29443ef8aef04ba097c52081df0836049c0928a15087a109c46782c903d20cf2213c5530b46098c3d7441b83d601d2208caef12ed100e0dd8dea87df17ac1efc6710f950f6e2b189950fe63d52115c995018105ee0bd822a86570cac55943d78b4a28521b6c3eb06d90f262d7856b20c90eb627985ef0b3d0e968358dec874713a4153422d8a1a08b477d439b876e10f430a86f50d2e1a9c8768761200d03a62ce80e8870b2ffc6d2810f19d90dce2038b3d073e1a52071c02d04f6038a1b3c42708dd0d8e0c885e106c63eac25b8079143a089c04b436386ce0d8c03c85e10b32164c00c802900560c1c7698a950cf6148c5f4863305aa105c548864e86cf00ac3ba809686c7178c46943338bd20cca1b0c55f158a2b8c247435183d207ac851833d8dd23d52188c2590b6a07f2159d079131d)) (q (ReplayFast.packedGroup 6 0x12cc1eb8173085a3e921bfc37f1735109e033806502ca315c5b380f9021a30e21ebc06b00ca325c630811516e10e6e035806500d21d343ea84cb15f62bc2184ce891eb50aee71f83d6826f04dc56a41dd888e1114393414780d60194034833515d62bc201cc03902da16d412c898f04a100e60a38039091a233201cc1470072002c0d7866b0dea197482e4147828e087433586ff0ce207743e5885883bb051c33586ff0ce2187a0a3c14715de19ac31181dd091a284a0eec6f5087a0ff41844147843a0e6c513821d0736272c3a089f4807300e45778427116219ac37f8671028e3f6c42c41478cd61bfc33886f5028e210a01cc427116219ac37b858f0c2a1bd41318f6d087a110437d86111ede1bd432e86c305763e240d88fa31cfe130401c81dc8c2b16844638263141a10f437c44278cd60e6c30a84270b1e405c0cc44278c2a0e6c33586ff0ce21bdc37a84270ad21882213c5a1118e278c2138aef10b11886361803b0afa06bc80686268c2b0e6c33586ff0ce21bd431086151dd2189e466814710bd18861cd80750c29163e37a865d1176269c51c439b8cd616e42c7862115de28b41cd8623891a28fa1cdc6f30e260e6c6d590728c4319ac37f86710c2a187e77487cb10bd18562468a4e8b1f185430f885913c6399c132858e8c3f19ac31081af0dea1b0c30f46158cd62bbc80b819913fe275432b86148c43090c2be80eb15de405c0cc8e0913fd187e6ef900d09b227a41498a128c2b2bbc51c460d84c6048c2ad8f64828f051c7ad460b873e30ea2fec0d1074e158c44445399f6214e22bdd0af005914ce299841682673534099857a8b77436c00445af99ba3f2403790588b3714ac58e42f185e2379210dd037178a086a19fc2990052116c18c833f023d16460508f908af72e7c08a8d0c8ae313a474e4569891a19ca2aecd25020a2f722a0c2591ffe000a29dc0df029e06f228fc233030d0fbe13283ee828f098c2ad865d028e405228bc22f1c3d14362d98eee8a13168c38845018a5611a227fc097006e08c227ac4490f4d13762ac86c308920a4c26e44f183660882277c1bb16ad0d662f0835884f3096413c44e18d8613767cd8f7d09b1136e295837289af435456240498be62bb402444d38c0623721ebc5e107ad0dce354837282f703b40bd40bf817e2d82265c2630995100621e8a7a865b13346a942e18a960cb201cc2e100710e562008394899f1554614414984ca0522265c557040101f6224807c896f011c6fa44b5a11e3762252c5d904b21aa400143638bc20d8c7b844a38aa6100a250c54d1631127e847848e892f1b4c83f44878b6a096444d4403880623c2239c259105a061a201c93f08060c444d944038b4e121c23984031e9d121e2f286a31361100e1328403104111ce2a589b0880724fc2d385bd15de09744d281df032a066483a89b087e32d145da4361820a3522184c6970d4e106208ec11d0d5d0b8e14d8f92851b12a40b0424d9a522f840828cda840b00f41218537047e096c29a81bb0b6e074e84c8d78807b0814577802f03a600540228043007a09340fe8ddd0afa0a3429b8e06849b074c021802f07e1074e102802f18de093486b81d304760b8c57e8ac30a26362c5e981091a3d0b8e1028c6f21ae074c11d802f211e178c21082e283a7423c2f181d308421ac2126c20518de093411e825b03a639f45638204849b00bc11d81bb1449081601783151b32103412f8d2517ba0f445b941fd8ac602bc817822083a700bc29a898f1ba103662068e46819309340fe402f846200bc11e820504b900be12e825b0462423c104820503d6090c12f80df005e14dc7158535008a074c1b080f2805f08c410482050486097c06f819f211e3e5c75581eb0192117c0fc840308e60a9c18480d7005a0c742be802f051a396c6458bfb01b23952184d08f04620824102824304be037c201819f04b6117c7cb8eab019207ac23982a7014215dc2f180191b362bbc30d8487061209244c7828785020a1a184c309154a16dc72c44878032103452d4473848611cc00c8f551b3511ce32184868807100c6f08a1a88bf067c7cb80d11d55110e0cf9060884f099c213440591ba10144b7844312d2087443e8dc30aae0eb2221c40512de19ac37d8611218615ac4b64405880a0964221823f16ae06bc22f85291bfa3e5c3428a891a15117e4b482590b6a0afc4b54443880a09647f5852b16b91016221896f0246101400581bb10fa370c3824443888624f422f887d08e625ac03081dd0ca61bb42dd896c88e724f403084050a4a117c1188be088e31494852445f8886101449e806103ba194c7b786ed0cda1f2c408806f1292155484f4443835e1014005896f16ae2372202c40508862372202c93d12de10142e086f5080a25a4061812307d23eca221c259127a25a4061829100c22f9421ac2590b6a06445f68a6881ff3e5c07f442b88921df2214cc6903ae2dd2213c44d0aba182220dcf8b055906262b5845b0ac606220cec4c509da2abc4de40d3833a034a1f4c47d0a9615542a989e50a96154c50783e907fa170437a86970a96154c2f2841b01d63d04514441b967e05dc37f86710bce09aa20cc3b71e890fa62a9854b141e17941fe84190b821bd434b83e9078d10662a980ed20010fa61da854b0aa628a202ec05d04b90f3e22b8b1485f7) (ReplayFast.packedGroup 6 0x1dca020cd771ab613f46b8401b80d2019c00382311ab9001e035804900ca015400380f71939001e02a806500d6012400d8c55010e001c0b88c45008232643b983d5191a046c032806b00d20c8c638411b80ca01ac2858c9a81ef010407b4087800e006c02a8049008201940358c5502e2311464c8087070e05cc646408780d601940c240498036001c04383830092046a043c0410036001c02a8087165605a40f28fad1f2e06920f2c06900ca2cac0b88c3d18ee3ac40b98c36834b3bcc01480df1d6e2cfc18d416981621f6208dc055008205a2043c01b000e37bc024c0d3008201540338065010e3162020c00708dd006e0038055003601043648ae100aa001c00d804100ce01940348049189631645b280878bfe316a024d0db0092028405a84b48093049c02a80070036297c08d81a515ba3d54043804500910696031812707b6178c020845b14be019419c85fd185e3f0c2e18c848083046c031806b00ca01a47b58c7118aa07a40928f530456327475680f68037006c020416980ca01a463c85ff18ed010602a80650082001c0358c55034a2ba40b48c61087207941b38c9883cb019c035806500d217fc64e837d192a120c3cd87bd0f9e09a42a78cd0834b015462a8125000e0692020c01b00810696032806b00d231c47da8475030b327407bc5ff1931010602a8c55000e049c092806b00ca31541e88c6101f60dfa00dc5e304be001c00d80f6800f015422a800702560594574806302563154033806900ca312c0f5804103f61154667816480830984583400780820154003845500c630cc0b38c551eee0c640c2400780c617840038f1921ca07942178319197e171c7d381a5194907960358065193a15ac3bf4041880a01043b84185847632fa02ac055011606143de81e508ca1ec20c2c06b030a1e642c6879c80ab0154045845504120914577808b041e0e443b8420f80ce01a46b3820f1ce235bc2e88d74848b2cbc1e285148413115402a808501160824202847f16920e0481e87668413018c21b83bd077615ec2024055841204ac202812b011601520f2c0670f361f3c0f287bc8413022c03382090f361f3c3de856b087e291c3d842098116006e00d818580d6019419a81470d121a9460040f7880a1d9c09585b50b61015600d8041828e1dfa00dc06b0f3a16343cc812b0ee10016033806b00d2180c22c8005008236ec02a8a5d041e006c6b2815502a2362407b8df1022a2f4207bc407042a091200dc0411b76083c30190e508b2006c03380691cde061444790550c36221c19080f7016612bc014815101f6101c6b18d61041233f20c2c603008243947378dbb041e006c0338069160a0614216902308da03ec67e8d6300d2019c6b082090d52101c1a08d691ad60f4c6d587b50f2e1edc1e183c107f108260338069155a359c1698ba30f1204343c98d68830b180c020845914ba03dc0c182cf048503de22c860309663edc2038aac80ab180c02090e508b2006c032806900aa2cac2278e6f186e03dc095842d18ee1f0461e817387aa1dca07bc44f1cde30dc301806500d2223c82a888718da31cc25782d3080e1e4c3c4405580ca01ac02a80411b7608246404055808236ec104806700ca31340208dbb041a180c872845900aa04ac447861b110e16c405184af1f6e173407b824480ab180c02090e519de034c2168b650f8205cc54d8fb706ee01520b9c603008243945b28cef00aa02d47c381f680ab39bc032831d050a397439a80f10ee605cc02a8c4882e701941ea85ff192503c66338ca109fa3242069cddb1c7e3bca020c06b00ca01a42f185e115aa010454b82bb153d010656a8ea10bc2178c0458f57008207dc03c80b50c35010656a8f0300d601a45608b170e0630c458d40058c0601ac0328069000a2b547ac8a97162e3d5c7628c311f6d001600280408197331412140418196085411f400581961164301840701e20014869817301a601040a884b881a71164035806500d205a40c28c7101a632020b9c4070c063f7413b8ebb095d001635480f10e6a101c0658edd1b761164032806902e6059c0028b4b054e0adc63a83b1175e39bc6328c9f09fa323a15bc065056e041c62042b787861d72153c06b00ca325c0838c4482e7101c0338069054e05440b98ccb196635a40898ba2854f101c22c904b080e3b74593801501fa017a0b9c06700d60a9a078c407019636ec22c860300ce01ac3ca839f0c162cf46e9839b0f1a03c40b98151068e0a9e6b98ba7022632e20b9c16706ae3cdc19f82d881e301ac032834306a63202065cdbb0c060adc078840702e6032c3058343029e3152078c2b701e236ec301806b00ca01a417882a7055a0d0c1a9839b18e21e341b542f189d6085411e42b79b76152417882b7067605541b9823100d6019463e8c8116d60b5c7378c7e86e7019403487430f161e2413190ef018d0cee22c806700ca01a419d8165189606140698c4c86770bc46dd821500ce01a419d8ccb1abd0cee033806b1ad90ade17880ef1b76180c033806b0f2a374c1cd878d042a0adc1b983471ad90ade0a781550f820f5c19d8fb7085a0ada1ebc06b00ca31841bfcb7102123112065c45902b2032a1b9c06700ca3132178c4590c061aa42038173073e182c1b98cdf05fa0b3c17841738c06101c775845901e20dfc213814f0972)))) (q (q (q (ReplayFast.packedGroup 6 0x144c29040a98ad2391a013cd4103223fac0f3821f0bf238d45f782dd1c8e129c20740259f160eaa00ac025004e02a400a827506b22db473d80471b51005613a8b6d002a41dc57280b50146095c129911b04b20ab418a840d214a14f470f40a9804a09d45b680a901a6039433080790b3d02a60128ae501a613141374027804a009c05480d3a0ee02cc07d40a984ea2db412b81cb0595005e0138017083642b2012c0a90052009413f801904fa01e42108d57050216d4069840d1b6d034e054827d00f2034c14040a996da198416382cb00f202cc07880a90a2214145aa40f181e203de12c840c81e329841658a8b03223b2c288908281a716d4287853481972f0c10d40b78ac200dc1ba4089847a021e019825c8107168c2d2890a80d716ec247406994721aa45184067963e048c345406586723f2a02ac20d0f590146850891d0a6901364a9804d024609e420888a0809b180c2038eea80931694533401b8526138437184ce800f014402681da800b012400280870f3a006c37a868300aa1ea2002c049000a001c00285b900ca01a433586f50c721974265874f0efe158c03387cf0c0a2ae4814873680cf001403380690cd61bd43bf80650cba132c3a786a700d6022439b808301a50226002866b0dea01242a98d030f51012600280870faa19ac37a865d009208743a740818a961a2a02ac06b00ca156419b40418b6e3354594802c803719ac00240078cd62af455f4005800e006c39e80050036001c0bc826500aa019c032825900821d2c1c4874507ba1d2422580ed076a0f1c31d814a8083006c00380051572190435f8eed0e91001e002826500ce01940348007061208042f2814b0c7e19bc7ad400782f2001600287230082001400d87210e52169402a806b00ca01a412c8231000e31ec6fb8de70246332c3018fc50e49010600287290b4a006c3908439000d006e044804100ce01ac04087bd003618dc35284250f61006e04480810082032c3de844104ca019c032801a8103015430180cb0082019c0358069016e1b6c35680f1010203dc22082650a96334207bc04100d601a43df826519c61ddc21c844d0e021e62040c0410196015430180b70dba1904002813701ee0204673879881ef010406580b70db61ab407886cd00ce01ac22084230b1209942a586ee816f01040358069016e2bc4078c06700d6034e3e184250f6d02de03580690d4a02dc57880410f861f541328441032d02de35280550c0601040028137016e1f0c132844119ce1e743d485a5185902de02a806b00d2151c05b40cb800a01ac03480cb0d561b4c578873681970104002872d00ce01ac212872a81130104002806700d602243968ad30d561c8c3698055000a13bc3998abf0e6d02261328088816f11c439a4089888e010402a806700d601a455c86370d4a2b4c3b184ef0f7e338c3e140638b463422020c04100c602dc0358069157218f43698af10efd018e020806b00d2018c57886dd0c82022404080b7800a1c92044c055000a04dc202834f0ee1018e3bf804180aa001409b80630082021c3e7860308a23ff4239876a810f01ac034854b15e202162b58bca8103019c0328265089a006a020c1dd0102152c0a380410e4d020639b879d15721a3455d404180d601a41328ab90c7a1904369804080c701542298005026e158c58a80630b3a0eec043812300d601a4578856b0da61c6c04082650e622f1c395408180d601a457886cd0a96338c37785a5158e344c3d14063a1ae02042d68735010a162c2c2805508a6001409b8563162a01ac03481231602018a040c08108ba01542298005026e158c58a800500d601a4043863515e1020602a8453000a04dc2b18b1508620204043c7370f9e09940be8ab90c7e19bc135406380aa001403187370f9e1dac55c830d0c8234243ea408580aa001409b806304ca1c8c76e8b5700861082040c31908a6158c03580690a962bc42b58f0b0dc62b1c0448081054212241af40818ac60224244835f054a409c6d44055800a1ce402a844b0f550156002873904ca019c032806900aa1d4426586630c7e006a02ac7e1000a1ce4132806b00d2152c02a8ceb0ddd01560358069000a1ce41328ce30fae152c03380650b0e151436e8b090c82053200dc1790295001600d865b0d9a0014065401b800a006c024875080370014033806500d2021c02a812b0fc2006c6258c5516ca15ac62d401b810e015400d8063010a020423f846b08da048405b4055800a1f1402a86ab0da6032e3f0806b00d22bc2041c08b00c604ac0418c3318aa2cac0c183170d01021e002878480ab0014033806b084a1eea00dc00500361f145778784803700143e9818100ce0db43dd400784c60194034801a800b0014003401b8aae2f9a003c00700121d5412c87550036019c0358065190e01546b6401b8eaa021c00d85750b6a2b54031806700ca3b74077825916ae313c7e187dd1705021e00d8575080a019c03481811aaa05bc6ae404980ca01a426540418a8a161c2f5401b8082006c024875500ab055476e40498eaa0194034825918d5010600d800700ca3d640f784f9027e034c0588129085e306c2da85b302023f0439a804101e217fc6498c4907aa2362020c00702aa032a00dc007003613e4003801b03de019c09f81f5016a00ac0d58b0d0e6a3f04020840508c6) (ReplayFast.packedGroup 6 0x8fc07580c9128a24ec49b83cd0c25009e847876e804b008c00b89930a69008e2da82510622008c11e8191002e08b40d9823f00863fac2da8015004a17cc76885cf1f3a14c42838adb008220344bf846f05560ea41f04025804608f40c885b5002e009405280b1013e02cc77d85070b3e09c47468027042e3cec4164027802a008c11e8191004a08fc2da8f971fd6100c0d78c470bf210e40af880903b100962da86b304a5008e01185b512260942011c0170a4a08ca00bc015004e005c335848d0dfe19c43e58822802f009c2dc80250046005c11f8dfd16ba010c077803d1e66067c7cb81b3212e3c4411288531359005e01385b9004a008c22c8015082e06bc11d80170462035410881bb0bf22aa40b3840309563adc2a98fe5044a1f0485c8a2d181d005e012823b004e16e40118459082e2f8466d80170226364c2e08e1f0df612ac24d86110bf2388c2a48f8e804f00940138015008e08ec017824d0496091c6bc8944805f00bc4a24047804e005411f803d1289009e2da8259004e1772022c5530b460fba012c045004a090c00a804700be2f7c17c8c2103a2158c81a405f808a00945ab80151ec60632023c02508d200540228b57031901165ab823d081a0c546e38247039a04cc75b8e1e804b090c5ab8015007a08c44a2800b1b72100c0d888768047103c2cb8e4704762b7c6078aa11a8a2ba48868e1e803f16dc7b98e1b0a31005601180f70029005e66d810f17c10056011801704b2007c00a831517f1005600b8015028a08a40118259004a08ec715808f154d00961218017002a051401182590a6e009400f8017002a05141148047008a139c03284ad05ba028402f4025803e005c00a81450452011c022802304b2009429b823b09ce12b418a805f17f202860878ce8803f005c00a81450452011c022802304b2007c05082430a6e139c256831507090196032822881430514114823b004a01962218aa717ad007e00b8015028a08a4011825905ae0b5400f823b004a110c5ee401f85aa005c00a81450452011c022802304b2090c03284570a6e081429a8b09037e06dc27384df19ce16dc2568fbd15b6007c0b88f4d02c6038a032c023002e00540a28229008e011412c806508b22a0429b82050a6a414458481bf036e139c26f85b7215242c42568adb1d0e3bca032c023002e00540a28229008e096429b853520a2139c26f85b70e12027400f4047802e00543228633008e0b54327404781ee008a022c02304b2103c0118259008a165c32740458046096400b8015008e011411d8229028a0e2c032818b0b2e017c42b853716122b443f84065808e005c00a8023008a08a412c83a7028a14dc273819280bf005c00a81d4808b011c00b80150452008c12c8047002e00540228144808f008c12c840e808b0e9c012cf850a6d008e0118017002a26ac53c8df28047005c00a84811356064405080b50046164409c81e70756005c00a84811356129c0c88ce71a01008e05a80a1002e00544d583af016a028400b8015090226ac0c8813903ce0eac00b8015090226ac25381910f2a121c29b870c802f005c00a80450b6e008c262802504b2091c7f3805f09d209ec0058205008e3c1c7f1806f0f0e035c1c78578808f008c02280150b6e005c01282470caa3f9a012c4c50b6e064411f827b1fd63f8c11e89b909d208bc6fe4023808a16dc0118025008e06442498240808f011c011405f8b32422c7bc8078804b0094023c2590a6d00962db81910ae1008e0228015002e10d42db8c1704f609541238f730c86009474e8022804b16740124045808a061c0238243008a005c02f824b0235017e11f8047808a14c400a80471c6a2fbc16e840d0a59011e00b80450a62105c1258492808b005c022804700be091c032823b05650196022801700be091c584823100ca138c6e84065808a017c1218017082e3d3412581b71596029407d405f802a011400b80471c6a2fbc16e80d8808f005412c89f11a823b2406e8edc808b14d42748b56804b207c1214017804a096400b8535002e011c01282590b6e017c12190b90396141c022853718322b6c05b8cd5166d017e118805f002a0094023801700ca16dc12c809704f6124c00582050f0e035c2b984f90af1019602285b71faa3fec07984c509fe335200bc047002e16dc20b827b048601141544023a14a124c12140178252011c0128259002e0c546e3401780ca0744011802b002d019678b802500be263c1248045002a12540238259014e02c405a82250392422c13d80d7005a0d343bd864314fa0c5403280e118422ac40058c8308f23bdc73b405f8486011e0128259002a08ec02385930b6e2f5406980f1092a017c0b0834b095903c60128259002a08ec02385b7081e2f543c88bd5051a126c70e834101e1034e0dd84eb004a096402385b717aa164c11d8015025212540698fef03260e9a094c0f70049034e00a849514fe04ca023c02501a609645ea8129036e138c02382571df6373405380b1016a2b6c206831508f2383a094c0d3004a096408dc5331d39034e023802504b2034c60b8a6881e317fc17240d389c60054274851909c600542748f73039a009412c840d092a0de42bb4025804a16dc129402793e21022012c01504a6093c2da823d008e2f5477d81a11a82029c05080b5004e13ec01280291d0a)) (q (ReplayFast.packedGroup 6 0xdc056892104b216d405f84f70d52029c034885107ba288424540bf84a2263c4b040bb815602f401b80bb1092274c490818709ee029c03483dd0f6502ee0558037017e061c05680bb0aa61424371857f0ad6249205fc0ab017a1aa423b80ad017e20a44e8817d00c502fe05e80ab0b461aa405685590d161b8c2678045108d02ae055884f006e28f44f38044817b005401b892100a6018400a88011dca241c0bc829107f61a7a05bc23d000700540014037816e06ec05580ad017a00dc6bf862d0a56279c501869114861694040854b179100de05b80bd017e00540298037002a27f201bc0b7006e15841e7891f072a200205fc015120d02f605e8053002a241c05688fd0b4a13d205ec0c9017e02f2064c54b0aaa275a05ec0ab017a280a05fc0b7015602b405f852b109e0ae450f40bf9e5615840dd8f631612395c40c8df9051d02de05580ad016e02fc45f884f0aae279c50185a50c121b9c34c816d20d6276410181af05be0a2437583ca817f02dc056852b017e41ac4ee907d024611bc06485a51b0a2d7a064c0c900ca1b9c45540c98d161c5c0648a331d0228fa064c3b90dce22da05fc0bb015a02fc44a88291376155c70687ca817f02dc05680bf0e5e1fbc41a85a50dce20040f8884a817f155405e83df009102f6026890681772e544dd844d1069025604a8a98816f02dc00a8ee4816f00540558927002a21bc46d821506a102ae05b80ad015641f47b240ab8156203a05bc0bb0aa602da05dc0ab015a203c7b240b7843a2584055c0ab0cd633ec33586ff0ce21f2c42640ab815602d62468a3a8157087404e85b9015a41f47b280ab20d62092055d07d01561a1c3cf8a3e81631e7c0118038815b0994056884f091a2132056c265015a096440040ad815a0994424823d035e22bc42640ad815a099442640ad84ca02c4056884f09de2002058c26504c61fba056c5a7043a16f437a8697015a1a1c3f740ad84ce22847ca88aa8157123445e40a98a5e3c52053c581002902962b589788137022c2b1839f01820a2c555819f1591019e22a856301160c6414c835c80a702a400a87fb014e026c05280ab0806019c3018053032217e421c8044814b005405240a9802a019c029809b0152234a055c06700b6026a054c4590155019e00a806680c709ac338806280cf029447780670152026c13287fb11a611c4577840311ea23b4840818911cd02a64778181024602a447485a520b5019e118886704c623bc0548d830cd2029c03340a9912202942518471013502964798015015a02a427b8341154a02c405280b5016e100c02981bb01962bfc58781d7150d02c627b8aa50162179c404869d04ca208a058c01509ee2a941a08053013623d405888e706c636ec47783a721020e444768e431ce2174473a40b78a9602a43778e6b11a502d62a585a3023902c6056806f0312100a056c0a909ee026c05682630b5a15b411886e701622fcc58f8b311d9e1b842ea8b250e262cb40d68600816327041188b34815b005443340ab8bc62c52054c01511a610e4029809b1f8a180c09140a7842a026a029c053014b005447a4053814a00542a4809b0ad6029c201869d11e617cc02940a78ad6029405386e31e162d1c5ac40a78ad615242bf40a5802a234a050c5690075027600a880481370054402801511ed026636b8cd8812f115c405839f0269024e1b08c0a811f09ec3bc4077902a15443f34071802a1ac2036c12307fd019648c803912b9017e2a9879e80b7180c029c215046d011e2618098808306d457b4035a0d60052011c023098a16dc2dc800b002a08740db82a30a4e005c11d840b017a33e428b8b5b060200b47a6837a804700542938417043a002c01a8015002e08ec293906b054606dc26285b70046010456d809b014a027405640418b7220947b281d30c5500d600a906b20a5008e8548015002e08ec83582a3036e13142db84591dce2a0407387c10fba2b6c59b86df04fe008a017c6871d6900160028052804f00148024025800a03d2011c1cd0a4e39b436c4017847a149c0118017004a0df4262801e804b149c0118e35065a005c181802505fd008e2938017058a37f40498576802f005c29384c50b6e146c36c80ab039a008c174904d151e37f2011c5271c82131428d906b1cde009c1758022804f149c71d906b098a41342768e2f076217cc1938ba1046e27b2011c4c50a4e146c59c8ebf060a01c4198881901ca335414b4017802e008c262800b0a4e0cb47b98e35039a15a47238e6d004b149c5f782f509d639040128e3b07060e92012c36505a213dc82f82730cf20c4c30b8527167213142db90a9004a206459b806d0826322418780bb00ee02fa012cb3901ca3354698810519c1008e29380170ace13142b48e4705d613b42a4898a802f1314293906b05a213442db8e4b0a361b6416282c3002e2fbc72083690ad2391c175904d1c5e0ec418e8035174243d471d401785de02a200ac017004609640178015043a14da00ac025002a065401785ab0046096400b85350b6e14dc11888910e2a002c2628567037e06dc0138523012e39ec02d8eca805f00540118259002e08144a24025804609641028016804708f40118043047d008e00b8023004a14d2013c1af03863d9c4a240258b6e009400a80170342009c2838adb0b6e094c0128023002a) (ReplayFast.packedGroup 6 0x13445ce866b0dea1b0c01c803b09aa06bc2be8741004a10f400e8aef091a2532012c025005613445ce866b0dea1b0c01c803b09aa06bc2be87410d2e0b241218c19065e03ac1fe83c71b3a0ecc00e85e115de108402f894a80771d0401584d1173a19ac37a84bf129a340c417803b15de00740cc89cc80772bbc4604039807200ac4a3866b0dee02644e14039807200ec022806795de0072022c03b087e19ac37d86110dea02b41f1403b8cd61bec30886f5015a256201cc02b0aa619ac37a86c30b4215f40d7900d007221043454039961600ac2a9866b0dea1b0c2be81af09aa12ec3ed900d0dee00942d081b9036600e42db8ebd003a402c132883c8063158c1ad870b06a900ae4028031013a16e426880250056019c33586f50d863c2c14c809b0ac601fc22b839f18ba078400e8ed30506011401d88151cfa14ba03fc025100a19ac37a86c31e1602740188299013616e4268802b00ce048c05c807e80cf0a64014856308b6022c312806716c6028411d81930bc6047a050c191165202a2015c019005200ac2b1824303fa366c415808b08be392204dc54d097e40340d782431606366a018cc2b100a028404e80250cd616e4018809b017202bc00e8045107a10f40cc8844808b110402240b98cd61bdc09180250b7218145d5801d017621541f9883c815f209c563409b8b720094402866b0dea027405080311e4e01fc2f2881518a2256203fc6f51e4e1422018c2d10ac60c940fc84d10276116c0458cbf059202bc23d839f1d82032c04d85e117563c6418b8e69005a08ec278875f1eee05047cb8cef02ca02e430e80fb209214bc5df82ed085200c403f86190cce0e5c1b48bcc819704bc0f9802c815f158c0ff82c90116034c3af80af044e178406580791bb63c72069c08b08b606cc11d8a6f056a35147898fac8143009433586f50d86158c8478e9f035e40343c0403b873e0bfa012c0a10cd61bec3088bf30cd61bfc33886fb0c223dbc050860d08f6034c192809d05a200ec73f856f02fe0092062cd810039028604e82d1014200ec268887f0e7e169c33587c90e2a3d9437f856f0ce209ac24280c5004e199c7b480d381a619ac37f86710df618447b786f5013a0b4405080d710f22fcc73f8f5b06d20314012c3970d1e001c01240d78d86028401d85a109ba1a2c43d897b1cfd034e268847c81430284069866b0dfe19c406b80d9089633ec3fa40d98f961faa06bc03b1845034e4f7866a807700ec069805f1101034e01d888307fa18ac402866b0dea13747a5845b0b4e1a5c36185e901a6090c15e80eb01de16fc1e3801d076617847dc842081a706bc80687ec80773cc42dc803b04c6227a065c5f10bde178c7248ea102c903266e08cb6817f02fc515801d14a633741e4856b1df1030613188cb130500f600a803d159902fe05f885d02f2337405f885d018219a46818a10818302fc42e826504d502fe5778972817b15840da81eb05f2422205dc5a30da902d611f853b04bd02c611482fd00a502b678586c3097e0b847df40ab8d520192053d025102501f616082fe80db16d42ec404d8bea10c424c8222803b01f4026801d124100de2d9860309490076026801d006e016c48f847110de155c036890680b71aa402d4037809a007401b80a71f32236c12f90d5024e02ac437806f08d214047f58b09083e172c78340ab809a248c46d856d0aae1a7449240a7809a01f4490404d806e007476e80ef04b200545ab85b5114e005c00e8259002a01342948b22809b01f400e8edd01d6005402682590b6a3ffc2ee8a211462048c1ee8a1909160604579407d8156005400e8037009a029c5ab82070b6a096403e80ad13ae11242a981af057e28fc00d86a9146902b600e81c10157029c01b89250a9a15ac0c4857f11fa1b8c36190c5120d029e053886f11b609740ef86cf0cbe1af485b8924814f00dc00e84d1090d01f622d8563011601f40478f39197d01f60458563167a0e7c145401d803a01f410e801d016a029c246801c814f029c00e866b0dea275c26e8a00814f00742d3807d100a19ac37d86110dea3c2c361803708b61284045855300be0b2451f90c30b06159c1c58965219a030456e8de91da615cc54a407d803a01f40d7800b00fa00742468a3b036222f203ec01d20fa19ac37f86710df6184437a865d006e04ec053800908f6169c03e809d05a241c42c1848d0ade28ec45e8fa31d4e098c0bf819a80fb01f4053c01d091a259203ec01d100a41f4058401d815628f405389d9140600741218a4301d612fc739807c803b06bc0558a3d014e27645018293130e287c00e869b0d8e029c4ec80ab147a156426c40ab8f8e00dc055896700e306ec6e781c700e235fc48e81eb131e4222055c967148615ac45f80a706de27644d4825d03be280c4c385a50a862f9c194841c814f029c51e80ab053e005449340ab806e029c51e90a30156131c264849f12cd02ae0538a3d0abe13cc0d78a430ad600dc03788bf0aae259c4d48bf30dc6197445640a792ce00dc03a80370312290a034c29100a500de03480ab014e02f435480ad006e05e40918062806f00dc40040a7815600dc03480bb017a02b4053856d017e10ec59e8f05148902fe2a985091791029e4918037815600dc0c380ab16ae06bc2da825900d202f405686a902460762034c0ab017a))) (q (q (ReplayFast.packedGroup 6 0x11e2fb808d08b2101422d804d00964204002403180ce097c3e0807d000e036484790d5024e2b1408c808d006201bc118800b0bc6017c03a8047215216dc293801f050201c2023c005023e0d0407180471c4a384c20a808a80fb049c003808d0062423c118909900120e7403e84e70a4e090c1a080e3029e2f8c69581091b2901f66e884eb00fa1f72037c0070062023411886b109ce096c6fe4017802e01ba046c02b04c6026c033808d087a169401586b1035e082a04dc25f00ce023421e85a5000e00ac04e809b002a0a6c27981af04c6082a04ec127211e135c003409b824e019c046908f000e001409980150fba2644612869b092e047a04bcc0900a9001e00380310135001e03380bf0056156c2d1800704c606c44c1843d0175001e21f80bf0b4600ac0188006801717cc018800a805700ac0024075a13a2a12015c031005602bc2a5856b00ea1a7405f811f20d600f2015c031000a097c00e802300550236018807300ce023408f856d17e61b843898db508ca0312046c03d011a1164018807300ce423c04e80bb087e025c1718c2502861f7204ec03120d6026e03a80be812f02fc67a80078362001a046c0310011022e056856b148d00c60188085817e097400280d303be12fc042908680ff423c2f1856308b6022c52c82c91bd204bc0658f55011e01fc1cc83a1096901fe00a86050b8a171c07e816103c5014e72082db00a50186030805280e3104c1df405f8826186a00ec12b0039013622a801c8083010405e4031a11e01c2014c5d5033900961428e0480470c2c23283f08033006405f80e5004641ac012844b002a01da012c019017e0394011906b002a00a200cc005115e06c400c80a7089601ca00cc0e50246158c00284390bca15ac00c857f073e0b9c3714019800a15ac25f84d10bca14dc00c8307179614fa00cc05301ca048c0798563000a134421c80251f8a00c400c83bb170210c4026849d196900c66eb856309a2025c01881210dd1009602984d1026200c41c58467052200ea011c11f024617940118a75060e00140718bce804714d407183410006392a002c02301ae008c002801d00fe009430284530e02017a03fc023004a001400e84510a92023402f80d304be097409681e90dd22a3456382a51a9d008e04f80230142340c33480f50f4901be07190ba8047017c0338005813e0234209843d000a026c070817b05f6231405086b700be1a5c353800900e2139420c80bf052602a2002c00501ae00140378263013e10f42d286ef0d4a017c011807e800b027402f8005004a034c09980151612209c0f6400580be027c21e85a5000a03d42f586410142097c08c81290291008e23280c8800b0054168843d011a1164164807103e602fc12f825d024a07a40f583db005a02a4136802309c21a84371857f0b0615b41c9800500fe0f941ec4007800e030205fc007017d029600380a48267001c2d74129800e0ac208fc00702d9047600390568237001c4c440fb800e32ea07bc007144503d60038b8a81e7001c4f340f1800e206a072c0071955038e003869081c3001c6a340d9800e229206bc00720b1034e0038cdc818b001c4fc40bb800e271205cc007120502be003889c815b001c4e740a9800e27b2053c0070fed02860038862813f001c50b409d800e24d204dc0071499023600387e280ff001c5174077800e2442039c007115101be00388d080bf001c4bc404b800e253a022c007110900fe00388e48077001c4ad4039800e1e1a017c007102d00ae00388b48053001c4034027800e20fa012c0071f91008e0038289052602fc0dd8d7f1412373c028400b800e01d483480be800f002c0118549075a001c011855f043a19ac37d86110016009c0048dc30fda0c7c7a540238046001c0058025087208748298f65000e002c012821d0cd61bf435d8027001211546e18f4b140a1f4400e4027800e087479840258872087433586f50b42116c229801d004a3cc4345402586922e5c01583f300ed008e003821d001616e430282311ab1002e2d3800b0046009c0129053007200bc3f44025804e008c00382310016157c22b8025013a0a7c0c7839f009600fc4e3808d013e028c30380291b3603ec5d440278046002c79890b30c1e009a01ccf311e9d008e10e80068017001c10e80070072002c0d7905300762014011866b0df618442c186930d0e1bd432e85a713d20ccc4f9403b8072001c829848d100a1e7c01188cc8073027409d800700de009c00e8a7520d60a7c1cf83071da600e423282fd07ba019435a8693116500e633586f50d4e1c642008daa804f201404e839f000e0a7c8358a751f820bfc003809d14ea01cc18c802520d6137c3ee80270e3211747018a730b521f9a013c0070fba178433586f30e2600e411d8f4d21ae334c01340398cd61bcc3898007067a26e4013c8150bfe029a012c00b000f001c33586f5091a009442d8a0f0d2e009468a400780760274168866b0df63dbc003847d0dfe19c430886f7004a168424685830afe23241b482631eb6360c013803902fe199c57780c5072d00ee01d85631f3a02741f482c908b6022c2b1866b0df618442c1838b00722b7414c80ca807700ec5778038807700e401289bf003a19ac0cc848d145100e6012848d12e100ae1fa85c10dfa1aec37a86a70d2e04f2012c8050056) (ReplayFast.packedGroup 6 0x5dc030886b04c6007c48540618082012402280771a8a3b6c1fb8e1e80bb00542fa85ed0be6010402e84c500ea0b8c3ee823b00c23b9a03bc04100920114016812302ee030c2d2807704c621c203bc8710aae225a023c02d008201241188017008e387a03ac03d1a7d01ce07c8b6e80c3039c2cf4047853a018201bc0470029001601b800480b7016c002407188e20012037c50d000901b62a0800480d3136c002406189a60012014c0290009017e1a780048027004c002405da08e001202acdbb0009014e354800480a336fc002404f9b660012025c407000901262eb8004808f174400240458c060012021c5cd000901062d98004807f14a4002403d8a56001201dc5d5000900e62e98004804308ec00a401d81560012005c00b0ff9003e010800f03020074075847b0246124435b86b90d2e18bc08b803901d600b446b8f4111b100e600a823b006a097c0138b791af500be0278864803b00e400e80050bc6005411d80131b8900760028039006a00542f1801305d9003e010801d005e00e4007802d19ae04140878d231782363a01cc02d053900be017802d01fd00be23d86850a71007612e8243006600b457e825f1f6211ec6c7818b15d2333c00e84611c2d0086010802e806b00b414a402f800a000c0168015005e08ec01a8afd04ba097c01c85d5080e14e40b58f1d0126336a01cc0331c2900d60028003005e005411d802d11ba235c2038b5319e603b43fc8dbb01aa3852017c005005a00bc81b825d11ba101c3548bc51c2900be7f68005002a17545c44021805e00d4086810b176200e401080cd17b500e60168090806b00bc0868107170d00be0018035005e00b45e08cad02262e62017c005005a005411d80f9005e34445cc88dd03ae1aa46918bc51a3100d61ee802d006a00bc01c80dd14e212c446e40399a0e04545cc402f805a0a5457e802f1a3100d601a8b8702222ec201ac1150226330a017c015047634440eb8b98801f001400a8c0b0baa301a001c0030029002e017800f0186118c09182650016122a007c005005a099400a80030d5205e448688d70bc609ac2b6866d0c5218440078555167500c600285610c06005400181bb080e166a017c905005b001412c8014801f001400782590c0621ac74888f8805705f41328062803f3db41c64015800a003c01585b5002a0944129802d039614a40368edd16ae0f9c0218a8901de43ac742874701660b0c00f402d800a147c015c23f0056236400788dd11ae03ac874402b800a003c12f825d047a08fc06f8043005606f429d815502ae0494016808900aa19442e78dfc805b001400b852b003100ae002823d047e010c12e81a304be037c00b908f005620642958ac52126177a015c00504ba08f411f804300aa2e0c2f1908f04be037c0d1802d005617d401785c3011e2b2c14080170a520d04044800f0162304c6ff85ff1bf500be0448dfc8057097411f823d0346010c02a908f04be037c0168fc502ae366a007c0050c0608f4017840715ae14ac2ed8593001e097c12e823f211e037c0d18043005a01546dd8d9a801f00140178ad700561aa429588e111be003c1a28864801f0014015802f0d52238456b852b11be12f446c8603080e176c2c98e91047e03ac00788d6805f0014015823d0c06005c0c8806111ae00bc46f806917de2f9425b8e91074500be030823d037608c45e9402b800a180c7758407002900662348008802f001410a80b70032005c71a8dfd0082034402e401980060062013c14f03150066002823d047e010c00b8015052a423c00c85b3059a028c02e8dfc8033178c140837120da37e472c4017800a005c2ea823d047e010c0f680050032149400b85d50bc608f405a85cf004e17e404b825c8033001400b85d5047a173c2f180190c62009e22c84088033005c29880050baa08f411f80430b92178c26f8e38802f005457e8003016a078a005c3eb07ca030a003c23b044100160058017000a001c00c80bb007600f40398e37017e01dc01a805e802f0014005803b007a01cc0038027064a047400c8231012a00fa005c005000e00642d2800b01f60cac017400b800a014c003856b0032169401e80f701022f22003c00b0062014c003802b002e03c4164803b009600e4022811f0ada15fc37186c31e1601ec05f81c70ac206ec69c800500a20be476681c4808b00546bf80bf000a02944b190c4802f001c015800b00a6011400b804a808b001c015803a802f031c30890c70009001e0058017000e00ec224804a800f002c12f801d000e10fc05d4017806201c400b403f8ad6330200bc031000a098c005856b03f200fc2b285f30bde011c029803b009600542d280490462005c20e86710dce26041c58f5b023e10140bb85b721520bdc7db823b0f723b9a01fc00b011a00142b5803b009616942248cc0801700c4029801500160014052857f0dc63c2c01f906b017e08d40c48044807f001408f8faf060e01e401f80bf0312046a01fc55f14ea064a005c00b011900c6018803e80a7152c002404180a62fba01ec0851fd6096c84781bb161200546bf804104be037c48e8595042500c6018803c800f00ac1318007011a10f42d280050abe04cc37786cd00de01c405c406f876e169474c811900dd01c6018801480df0c2c8338af080bf038c06b80050d3a047a026cdc10865)) (q (ReplayFast.packedGroup 5 0x362a985a30012001400b8053005a048c0068019009a006c47d807f0ffd006600f80ce801b001400b8053005a048c48a8f410d3202644964005805a024400c8009002a164c02f8031000a00b40064019880a006400ec02d11ad00660c08eaf005a2362005c02919b50026001802d046200240258cdb1c3e17ec694810d17c10026091802d0016006400e800902ea1b8c00f90c28013002c0168019003a00b443885530b4a048c016818120b609943f2800910c900762d288730246155c131802520b50066118802d0016242c0618181024600ac6c989df00c61fac66d814f04be220a005c003046200b401180390016241400c8123089201a447d4019920a16942ab80431302007448a400b8072155c0118231005a0104017800b11ae010c01d801880872cc43734041824601a402d8341008215b471340418246016c23d804108922402020c0c30077016c4864039805a21b40118231005a21ac1da83e519b600843169053085621a2011c02d00723934131803b00d22194033886d10d2008c43a403b8012101201cc47b1c9a0024741402f876a0f943be40298042374200fc01f004f00d400b856d0ace15ac4988007007e014c496851d1236118c0c082c507da36c2012c1811251007e2b588e2802b01b400a401380260052008c0430029003e01d8014800f001c01f8002800f00b40078007095205841778ae91a8a009c0e78577099a013a007c01f02ee00140c58011004a10e422d8153005a097c0148dc31e960e4400740299132020c82d4025805a0092013c0411ff1009600880051a8a062c0129037006a2fc412181591a8a3b6c0174025800a35140088edb17820094013824c804b2f040028ae90316351479c85770082146c28180e90e8e1c7c0b34011800a2ba46a2818b00820094016908f052a0b2412f8011024e20e2012c015000e00140c58ae91a8a007c01c8041008a009402382af009215dc143802880932d040ae4029802a00140c5804115d20b246a286850aee00a40ad823b01de3ce47458219034e3962014c015000e00145748d450d0a062c020802d00720114012801f055e011c7c381f71ec22dbc014404780823f3a012c02500f1011656e908b21c900a61ab8056804b00946d0401f800e007c0028d4515d2000c00a802d098a010401485f70aee3ce4179805117e20bac714401f802a0104036818a800f005400f8041009201142f9818b0d0a011c0ac8006808f00b40208049008a351400f8f87039e1a140c590eb008e2ba42f685f30aee147428d82c90502090c418806b02a21d4a023c045031617d4039401f808201240238045031643ac02e802d0246) (q (ReplayFast.packedGroup 4 0x6003800d000e019400180090002002c002801307ca012c003802d11c22bf4121808700b1002e003800b001b00b4486400b800e002c016892a8017001c016801900c9001e00480070b5a15b42a98b3b0dc61b9436186c503523aa2003c007005a237c2b68f3d0d3a24ba004c02d0016002406d802d11ae002e00485e3000a004c12180871b32329a004c009001e0012004c0030012002c0168bdd1d66009c608400b805a000c00488e117ba3acc2b68c10800f001c001400980de00dc0024007807a00160028009000e03ac0168bc10499001e004800501d6001c005802d17522d2c0b1845911ba06046c9400b800a00b40758afd0f21001e0048005000e03b401687f915fa364c0048005020634a2004c00501d600240058243005a001400380ed010e1fe2005c00501d608c47cb8b3f0016021c11c8c430f210026016800501d61a145368015178200442c980090485002e0168791065e0402003c00501d6001c584802d1216007c86186e304861b0c0d790be8013015406a80eb0aba044c6534007846200b400280eb003a2bf41264005800a00d40058009000a0974003803500662f32004c02d000e15ac2b68930800f0024002801700a601c401680071252242c0c08eaf122d001e002801700a600d4003800d0186060466380210e75) (ReplayFast.packedGroup 0 0xc000803f0009)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29478 : (runProg 6 (evenMask 217) (s29478,get4 s29478 0) p29478).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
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
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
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
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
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
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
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
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2958 := (m.upC 56 1 [60, 48] (by decide))
  have Z2959 := (m.upC 56 1 [60, 40] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4198 := (m.poolC true [21, 28] [2] 1 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4573 := (m.poolC true [41, 52] [2] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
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
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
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
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5934 := (m.poolC false [39] [57, 60] 0 1 (by decide))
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
  have Z5985 := (m.poolC false [3, 23] [57] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6025 := (m.poolC false [3, 54] [57] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6397 := (m.poolC false [17, 54] [57] 0 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6445 := (m.poolC false [18, 54] [57] 0 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6505 := (m.poolC false [23, 34] [57] 0 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6517 := (m.poolC false [23, 43] [57] 0 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6525 := (m.poolC false [23, 51] [57] 0 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6529 := (m.poolC false [23, 54] [57] 0 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6689 := (m.poolC false [43, 46] [57] 0 0 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6701 := (m.poolC false [46, 51] [57] 0 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h12 h20 h28 h31 h32 h52 h56 h63 h64 h68 h76 h84 h89 h90 h94 h96 h106 h107 h117 h120 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u24 := (R u56 (R u32 (R u20 Z1200 20) 32) 56)
  have u95 := (R u31 Z1553 31)
  have u29 := (R u63 (R u32 (R u31 Z1557 31) 32) 63)
  have u27 := (R u63 (R u32 (R u31 Z1560 31) 32) 63)
  have u23 := (R u63 (R u32 (R u31 Z1562 31) 32) 63)
  have u15 := (R u63 (R u32 (R u31 Z1563 31) 32) 63)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s29478 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4958 u27 27),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z1100 u24 24),(R (R Z5764 u106 106) u117 117),(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨(R u12 Z2260 12),(R Z6866 u68 68),(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z7705 u24 24),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨Z287,(R Z5230 u29 29),Z287,Z287⟩,⟨(R u65 Z1701 65),(R Z6016 u68 68),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2461,(R Z6986 u24 24),Z2461,Z2461⟩,Z3656⟩,⟨⟨(R Z545 u107 107),(R Z5459 u27 27),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R Z1868 u68 68),Z6400,(R Z1868 u68 68),(R Z1868 u68 68)⟩,⟨(R Z2635 u52 52),(R Z7192 u28 28),(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3866⟩,⟨⟨(R u32 (R u12 Z777 12) 32),Z5656,(R u32 (R u12 Z777 12) 32),(R u32 (R u12 Z777 12) 32)⟩,⟨(R u71 Z2018 71),(R (R Z6738 u28 28) u68 68),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R u56 (R Z2902 u24 24) 56) u64 64),(R Z7412 u24 24),(R (R u56 (R Z2902 u24 24) 56) u64 64),(R (R u56 (R Z2902 u24 24) 56) u64 64)⟩,(R (R Z4408 u29 29) u117 117)⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4996,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1128 u94 94),(R Z5796 u107 107),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R Z2319 u61 61),Z6888,(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨Z3386,(R Z7729 u24 24),Z3386,Z3386⟩⟩,⟨⟨(R u71 Z321 71),(R Z5269 u106 106),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1751,Z6084,Z1751,Z1751⟩,⟨Z2491,Z7035,Z2491,Z2491⟩,Z3718⟩,⟨⟨(R (R Z623 u15 15) u29 29),(R Z5482 u27 27),(R (R Z623 u15 15) u29 29),(R (R Z623 u15 15) u29 29)⟩,⟨(R Z1922 u117 117),(R (R Z6496 u24 24) u28 28),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨Z2664,(R Z7241 u24 24),Z2664,Z2664⟩,Z4055⟩,⟨⟨(R u65 Z840 65),(R Z5678 u107 107),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z2069,(R Z6764 u68 68),Z2069,Z2069⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7465,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,(R Z4562 u106 106)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5023 u107 107),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R u90 (R Z1338 u89 89) 90) u122 122),Z5830,(R (R u90 (R Z1338 u89 89) 90) u122 122),(R (R u90 (R Z1338 u89 89) 90) u122 122)⟩,⟨(R u62 Z2358 62),Z6909,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3458,(R (R Z7761 u28 28) u52 52),Z3458,Z3458⟩⟩,⟨⟨(R u7 Z339 7),Z5292,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1792,Z6188,Z1792,Z1792⟩,⟨(R u57 Z2515 57),Z7075,(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3775⟩,⟨⟨Z657,(R Z5527 u29 29),Z657,Z657⟩,⟨Z1955,Z6628,Z1955,Z1955⟩,⟨(R Z2741 u61 61),Z7275,(R Z2741 u61 61),(R Z2741 u61 61)⟩,(R Z4198 u29 29)⟩,⟨⟨(R Z913 u84 84),(R Z5712 u106 106),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z2138,(R (R Z6807 u24 24) u68 68),Z2138,Z2138⟩,⟨(R (R (R Z3097 u28 28) u52 52) u64 64),Z7548,(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z3097 u28 28) u52 52) u64 64)⟩,Z4631⟩⟩,⟨⟨⟨(R u20 (R u12 Z161 12) 20),Z5049,(R u20 (R u12 Z161 12) 20),(R u20 (R u12 Z161 12) 20)⟩,⟨(R (R Z1498 u89 89) u94 94),Z5950,(R (R Z1498 u89 89) u94 94),(R (R Z1498 u89 89) u94 94)⟩,⟨(R u63 Z2404 63),Z6940,(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3531,Z7823,Z3531,Z3531⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z5426 u27 27) u29 29),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1831,Z6276,Z1831,Z1831⟩,⟨Z2593,(R (R Z7135 u28 28) u52 52),Z2593,Z2593⟩,Z3826⟩,⟨⟨(R Z699 u94 94),(R Z5560 u29 29),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1977,Z6708,Z1977,Z1977⟩,⟨(R u126 Z2816 126),Z7335,(R u126 Z2816 126),(R u126 Z2816 126)⟩,(R Z4338 u27 27)⟩,⟨⟨(R (R Z1044 u23 23) u29 29),Z5736,(R (R Z1044 u23 23) u29 29),(R (R Z1044 u23 23) u29 29)⟩,⟨Z2244,(R (R (R Z6837 u24 24) u52 52) u68 68),Z2244,Z2244⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z7628 u52 52),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩,(R Z4715 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4967 u29 29),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1106,(R (R Z5770 u106 106) u117 117),Z1106,Z1106⟩,⟨(R (R (R Z2290 u76 76) u106 106) u107 107),(R Z6875 u68 68),(R (R (R Z2290 u76 76) u106 106) u107 107),(R (R (R Z2290 u76 76) u106 106) u107 107)⟩,⟨Z3319,(R Z7713 u24 24),Z3319,Z3319⟩⟩,⟨⟨Z292,(R Z5248 u106 106),Z292,Z292⟩,⟨Z1712,(R Z6028 u68 68),Z1712,Z1712⟩,⟨(R Z2475 u64 64),(R (R Z6999 u28 28) u52 52),(R Z2475 u64 64),(R Z2475 u64 64)⟩,Z3671⟩,⟨⟨(R u12 Z551 12),(R (R Z5466 u27 27) u106 106),(R u12 Z551 12),(R u12 Z551 12)⟩,⟨Z1876,Z6428,Z1876,Z1876⟩,⟨Z2644,Z7198,Z2644,Z2644⟩,Z3875⟩,⟨⟨(R Z806 u76 76),(R (R Z5663 u106 106) u107 107),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R u71 Z2023 71),(R Z6744 u68 68),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z2936 57),Z7428,(R u57 Z2936 57),(R u57 Z2936 57)⟩,Z4471⟩⟩,⟨⟨⟨(R u65 Z32 65),Z5004,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u71 Z1167 71),(R (R Z5803 u107 107) u117 117),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2332,Z6893,Z2332,Z2332⟩,⟨Z3425,(R Z7741 u28 28),Z3425,Z3425⟩⟩,⟨⟨(R u71 Z326 71),(R Z5275 u106 106),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R Z1760 u106 106),Z6108,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2498,(R Z7042 u24 24),Z2498,Z2498⟩,Z3737⟩,⟨⟨Z632,(R Z5488 u27 27),Z632,Z632⟩,⟨Z1928,(R Z6512 u24 24),Z1928,Z1928⟩,⟨Z2700,(R (R Z7246 u24 24) u52 52),Z2700,Z2700⟩,(R Z4083 u106 106)⟩,⟨⟨(R u65 Z853 65),Z5685,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z2078,(R (R Z6782 u24 24) u68 68),Z2078,Z2078⟩,⟨(R u57 Z3020 57),(R Z7477 u52 52),(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R (R Z4575 u106 106) u117 117)⟩⟩,⟨⟨⟨(R Z87 u68 68),Z5030,(R Z87 u68 68),(R Z87 u68 68)⟩,⟨Z1376,(R Z5843 u117 117),Z1376,Z1376⟩,⟨(R u62 Z2365 62),Z6916,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3505,(R Z7767 u28 28),Z3505,Z3505⟩⟩,⟨⟨(R u71 Z363 71),(R Z5299 u117 117),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1814,Z6212,Z1814,Z1814⟩,⟨(R u121 Z2542 121),(R Z7084 u24 24),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3782⟩,⟨⟨Z675,(R Z5535 u29 29),Z675,Z675⟩,⟨Z1961,Z6644,Z1961,Z1961⟩,⟨Z2772,(R Z7285 u52 52),Z2772,Z2772⟩,(R Z4219 u107 107)⟩,⟨⟨Z954,(R Z5718 u107 107),Z954,Z954⟩,⟨Z2160,(R Z6813 u68 68),Z2160,Z2160⟩,⟨Z3105,Z7563,Z3105,Z3105⟩,Z4650⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5211 u27 27),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u32 (R u31 Z1609 31) 32),(R Z5968 u68 68),(R u32 (R u31 Z1609 31) 32),(R u32 (R u31 Z1609 31) 32)⟩,⟨(R Z2423 u15 15),(R Z6969 u52 52),(R Z2423 u15 15),(R Z2423 u15 15)⟩,⟨Z3615,(R Z7828 u52 52),Z3615,Z3615⟩⟩,⟨⟨(R Z436 u89 89),(R (R Z5444 u27 27) u106 106),(R Z436 u89 89),(R Z436 u89 89)⟩,⟨Z1845,Z6300,Z1845,Z1845⟩,⟨Z2602,Z7148,Z2602,Z2602⟩,Z3830⟩,⟨⟨(R Z704 u94 94),(R Z5566 u29 29),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R u7 Z1987 7),(R Z6716 u68 68),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u56 Z2826 56),Z7339,(R u56 Z2826 56),(R u56 Z2826 56)⟩,(R Z4350 u27 27)⟩,⟨⟨Z1051,(R Z5743 u117 117),Z1051,Z1051⟩,⟨Z2248,(R (R Z6843 u28 28) u68 68),Z2248,Z2248⟩,⟨(R u62 Z3193 62),(R Z7639 u24 24),(R u62 Z3193 62),(R u62 Z3193 62)⟩,Z4926⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4972 u29 29),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1114,(R Z5777 u106 106),Z1114,Z1114⟩,⟨(R (R Z2294 u76 76) u106 106),(R Z6880 u68 68),(R (R Z2294 u76 76) u106 106),(R (R Z2294 u76 76) u106 106)⟩,⟨Z3335,(R Z7717 u24 24),Z3335,Z3335⟩⟩,⟨⟨Z296,(R Z5254 u117 117),Z296,Z296⟩,⟨Z1726,Z6044,Z1726,Z1726⟩,⟨(R Z2480 u64 64),Z7019,(R Z2480 u64 64),(R Z2480 u64 64)⟩,Z3690⟩,⟨⟨(R u12 Z559 12),(R (R Z5471 u27 27) u106 106),(R u12 Z559 12),(R u12 Z559 12)⟩,⟨Z1894,Z6448,Z1894,Z1894⟩,⟨Z2649,Z7210,Z2649,Z2649⟩,Z3879⟩,⟨⟨Z811,(R Z5667 u106 106),Z811,Z811⟩,⟨(R u56 Z2044 56),(R (R Z6753 u24 24) u68 68),(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R (R u57 Z2948 57) u61 61),(R Z7440 u24 24),(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩,Z4486⟩⟩,⟨⟨⟨(R u1 Z36 1),Z5010,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R (R Z1230 u84 84) u96 96) u120 120),Z5817,(R (R (R Z1230 u84 84) u96 96) u120 120),(R (R (R Z1230 u84 84) u96 96) u120 120)⟩,⟨Z2342,Z6897,Z2342,Z2342⟩,⟨Z3439,(R Z7749 u28 28),Z3439,Z3439⟩⟩,⟨⟨(R u71 Z330 71),(R Z5280 u107 107),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1764 u106 106),Z6144,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2502,(R Z7051 u52 52),Z2502,Z2502⟩,Z3754⟩,⟨⟨Z646,(R (R Z5499 u27 27) u117 117),Z646,Z646⟩,⟨Z1937,(R (R Z6525 u24 24) u52 52),Z1937,Z1937⟩,⟨(R (R Z2715 u84 84) u120 120),(R (R Z7255 u28 28) u52 52),(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,Z4095⟩,⟨⟨(R u20 Z877 20),(R Z5694 u117 117),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨(R Z2082 u120 120),(R Z6788 u68 68),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u57 Z3032 57),(R Z7486 u52 52),(R u57 Z3032 57),(R u57 Z3032 57)⟩,(R Z4595 u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z5036,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z1389 u89 89) u95 95),Z5855,(R (R Z1389 u89 89) u95 95),(R (R Z1389 u89 89) u95 95)⟩,⟨(R u126 Z2377 126),Z6924,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3512,Z7800,Z3512,Z3512⟩⟩,⟨⟨(R u71 Z370 71),(R Z5308 u117 117),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1818,Z6236,Z1818,Z1818⟩,⟨Z2560,Z7100,Z2560,Z2560⟩,Z3789⟩,⟨⟨Z680,(R (R (R Z5542 u29 29) u106 106) u107 107),Z680,Z680⟩,⟨Z1966,Z6672,Z1966,Z1966⟩,⟨(R u62 Z2781 62),Z7291,(R u62 Z2781 62),(R u62 Z2781 62)⟩,Z4247⟩,⟨⟨(R Z966 u84 84),Z5725,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2196,(R Z6823 u68 68),Z2196,Z2196⟩,⟨Z3115,(R (R Z7586 u24 24) u52 52),Z3115,Z3115⟩,Z4666⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z5215 u27 27),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u1 Z1666 1),(R Z5984 u68 68),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2449 u107 107),Z6976,(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3619,(R Z7844 u52 52),Z3619,Z3619⟩⟩,⟨⟨(R u90 Z483 90),(R Z5448 u27 27),(R u90 Z483 90),(R u90 Z483 90)⟩,⟨Z1850,Z6328,Z1850,Z1850⟩,⟨(R Z2610 u122 122),Z7158,(R Z2610 u122 122),(R Z2610 u122 122)⟩,Z3854⟩,⟨⟨(R u71 Z742 71),(R (R Z5573 u29 29) u117 117),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u7 Z1995 7),(R Z6725 u68 68),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u63 Z2836 63),Z7380,(R u63 Z2836 63),(R u63 Z2836 63)⟩,(R Z4379 u29 29)⟩,⟨⟨(R Z1072 u117 117),(R (R Z5754 u106 106) u107 107),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u12 Z2252 12),(R (R Z6847 u28 28) u68 68),(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨(R u126 Z3198 126),Z7674,(R u126 Z3198 126),(R u126 Z3198 126)⟩,Z4930⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4991,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1123 u94 94),(R Z5790 u107 107),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2310,Z6884,Z2310,Z2310⟩,⟨Z3380,(R (R Z7725 u24 24) u52 52),Z3380,Z3380⟩⟩,⟨⟨(R (R (R u7 Z317 7) u15 15) u23 23),Z5262,(R (R (R u7 Z317 7) u15 15) u23 23),(R (R (R u7 Z317 7) u15 15) u23 23)⟩,⟨Z1739,(R Z6057 u24 24),Z1739,Z1739⟩,⟨Z2486,Z7024,Z2486,Z2486⟩,Z3710⟩,⟨⟨Z599,(R (R Z5476 u27 27) u107 107),Z599,Z599⟩,⟨Z1902,Z6476,Z1902,Z1902⟩,⟨Z2660,Z7222,Z2660,Z2660⟩,Z3883⟩,⟨⟨(R u1 Z825 1),(R Z5673 u107 107),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z2057,(R Z6759 u68 68),Z2057,Z2057⟩,⟨(R u121 Z2958 121),(R (R Z7451 u28 28) u52 52),(R u121 Z2958 121),(R u121 Z2958 121)⟩,Z4523⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5015 u106 106),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R (R Z1234 u84 84) u96 96) u120 120),Z5823,(R (R (R Z1234 u84 84) u96 96) u120 120),(R (R (R Z1234 u84 84) u96 96) u120 120)⟩,⟨Z2348,Z6901,Z2348,Z2348⟩,⟨Z3452,(R Z7756 u28 28),Z3452,Z3452⟩⟩,⟨⟨Z334,Z5286,Z334,Z334⟩,⟨Z1787,Z6172,Z1787,Z1787⟩,⟨Z2506,Z7062,Z2506,Z2506⟩,Z3760⟩,⟨⟨Z651,(R (R Z5523 u29 29) u107 107),Z651,Z651⟩,⟨Z1951,(R (R Z6564 u28 28) u52 52),Z1951,Z1951⟩,⟨Z2729,Z7268,Z2729,Z2729⟩,Z4115⟩,⟨⟨(R u90 Z907 90),(R (R Z5708 u106 106) u107 107),(R u90 Z907 90),(R u90 Z907 90)⟩,⟨(R u57 Z2095 57),(R (R Z6795 u24 24) u68 68),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3071,(R (R Z7520 u24 24) u52 52),Z3071,Z3071⟩,(R Z4614 u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z5042,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u90 Z1424 90),Z5898,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u126 Z2390 126),Z6929,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3524,Z7809,Z3524,Z3524⟩⟩,⟨⟨(R u1 Z404 1),(R (R (R Z5422 u27 27) u29 29) u107 107),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1823,(R Z6252 u24 24),Z1823,Z1823⟩,⟨(R Z2586 u52 52),(R Z7124 u24 24),(R Z2586 u52 52),(R Z2586 u52 52)⟩,Z3806⟩,⟨⟨Z689,(R (R (R Z5547 u29 29) u106 106) u117 117),Z689,Z689⟩,⟨Z1973,Z6689,Z1973,Z1973⟩,⟨(R u62 Z2789 62),Z7300,(R u62 Z2789 62),(R u62 Z2789 62)⟩,(R Z4326 u27 27)⟩,⟨⟨(R (R (R (R u20 Z992 20) u24 24) u28 28) u52 52),Z5730,(R (R (R (R u20 Z992 20) u24 24) u28 28) u52 52),(R (R (R (R u20 Z992 20) u24 24) u28 28) u52 52)⟩,⟨Z2210,(R (R Z6833 u24 24) u68 68),Z2210,Z2210⟩,⟨(R Z3119 u122 122),Z7613,(R Z3119 u122 122),(R Z3119 u122 122)⟩,(R Z4694 u117 117)⟩⟩,⟨⟨⟨Z268,(R Z5224 u29 29),Z268,Z268⟩,⟨(R u65 Z1694 65),(R Z6000 u68 68),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2453 u107 107) u127 127),Z6981,(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,⟨Z3644,(R Z7851 u52 52),Z3644,Z3644⟩⟩,⟨⟨(R Z540 u76 76),(R (R Z5454 u27 27) u106 106),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1858,Z6376,Z1858,Z1858⟩,⟨Z2629,(R Z7168 u52 52),Z2629,Z2629⟩,Z3861⟩,⟨⟨(R u32 (R u12 Z770 12) 32),(R (R Z5582 u29 29) u117 117),(R u32 (R u12 Z770 12) 32),(R u32 (R u12 Z770 12) 32)⟩,⟨(R u71 Z2010 71),(R Z6732 u68 68),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R (R Z2876 u120 120) u127 127),(R Z7400 u24 24),(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩,(R Z4392 u29 29)⟩,⟨⟨Z1076,(R (R Z5759 u106 106) u107 107),Z1076,Z1076⟩,⟨Z2256,(R Z6859 u68 68),Z2256,Z2256⟩,⟨(R u126 (R (R Z3210 u94 94) u122 122) 126),(R (R Z7693 u24 24) u28 28),(R u126 (R (R Z3210 u94 94) u122 122) 126),(R u126 (R (R Z3210 u94 94) u122 122) 126)⟩,(R (R Z4952 u27 27) u29 29)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4959 u27 27),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z1102 u24 24),(R Z5766 u106 106),(R Z1102 u24 24),(R Z1102 u24 24)⟩,⟨(R u12 Z2261 12),(R (R Z6867 u52 52) u68 68),(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨(R u126 Z3302 126),(R Z7707 u24 24),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z288,(R (R Z5231 u29 29) u117 117),Z288,Z288⟩,⟨(R u65 Z1703 65),(R Z6020 u68 68),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2463,(R Z6988 u24 24),Z2463,Z2463⟩,Z3661⟩,⟨⟨(R u12 Z547 12),(R Z5462 u27 27),(R u12 Z547 12),(R u12 Z547 12)⟩,⟨(R Z1869 u68 68),Z6404,(R Z1869 u68 68),(R Z1869 u68 68)⟩,⟨Z2640,Z7194,Z2640,Z2640⟩,Z3868⟩,⟨⟨Z788,Z5658,Z788,Z788⟩,⟨(R u71 Z2019 71),(R Z6740 u68 68),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R u56 (R (R Z2904 u24 24) u52 52) 56) u64 64),Z7418,(R (R u56 (R (R Z2904 u24 24) u52 52) 56) u64 64),(R (R u56 (R (R Z2904 u24 24) u52 52) 56) u64 64)⟩,(R Z4414 u29 29)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4998 u117 117),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u71 Z1158 71),(R (R Z5798 u107 107) u117 117),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2320 u61 61),Z6889,(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨Z3388,(R (R Z7730 u24 24) u52 52),Z3388,Z3388⟩⟩,⟨⟨(R u71 Z322 71),(R Z5270 u106 106),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1754,Z6092,Z1754,Z1754⟩,⟨Z2493,Z7038,Z2493,Z2493⟩,Z3722⟩,⟨⟨(R (R Z625 u15 15) u29 29),(R Z5483 u27 27),(R (R Z625 u15 15) u29 29),(R (R Z625 u15 15) u29 29)⟩,⟨(R Z1923 u117 117),(R Z6504 u24 24),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨Z2665,(R Z7243 u24 24),Z2665,Z2665⟩,(R Z4063 u27 27)⟩,⟨⟨(R u65 Z843 65),Z5680,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z2071,(R Z6767 u68 68),Z2071,Z2071⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z7466 u52 52),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,(R Z4567 u106 106)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5024 u107 107),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R (R u90 (R Z1339 u89 89) 90) u94 94) u122 122),(R Z5833 u117 117),(R (R (R u90 (R Z1339 u89 89) 90) u94 94) u122 122),(R (R (R u90 (R Z1339 u89 89) 90) u94 94) u122 122)⟩,⟨(R u62 Z2360 62),Z6910,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3500,(R Z7762 u28 28),Z3500,Z3500⟩⟩,⟨⟨(R u7 Z341 7),(R Z5294 u117 117),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1794,(R Z6192 u24 24),Z1794,Z1794⟩,⟨(R u57 Z2518 57),Z7077,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3776⟩,⟨⟨Z661,(R (R Z5528 u29 29) u117 117),Z661,Z661⟩,⟨Z1956,Z6632,Z1956,Z1956⟩,⟨(R Z2743 u61 61),Z7278,(R Z2743 u61 61),(R Z2743 u61 61)⟩,Z4207⟩,⟨⟨Z917,(R (R Z5713 u106 106) u117 117),Z917,Z917⟩,⟨Z2151,(R (R Z6808 u28 28) u68 68),Z2151,Z2151⟩,⟨Z3102,Z7557,Z3102,Z3102⟩,(R Z4635 u117 117)⟩⟩,⟨⟨⟨Z194,(R Z5052 u117 117),Z194,Z194⟩,⟨(R u62 (R u32 Z1515 32) 62),(R Z5956 u68 68),(R u62 (R u32 Z1515 32) 62),(R u62 (R u32 Z1515 32) 62)⟩,⟨(R u63 Z2407 63),(R Z6944 u52 52),(R u63 Z2407 63),(R u63 Z2407 63)⟩,⟨Z3533,Z7824,Z3533,Z3533⟩⟩,⟨⟨(R u65 Z424 65),(R (R (R Z5427 u27 27) u29 29) u117 117),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1833,Z6284,Z1833,Z1833⟩,⟨Z2596,Z7145,Z2596,Z2596⟩,Z3827⟩,⟨⟨(R Z701 u94 94),(R Z5561 u29 29),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R u7 Z1981 7),(R Z6712 u52 52),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u126 Z2818 126),Z7336,(R u126 Z2818 126),(R u126 Z2818 126)⟩,(R Z4339 u27 27)⟩,⟨⟨(R Z1046 u23 23),Z5738,(R Z1046 u23 23),(R Z1046 u23 23)⟩,⟨Z2245,(R (R Z6838 u24 24) u68 68),Z2245,Z2245⟩,⟨(R u126 (R u121 Z3157 121) 126),Z7629,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩,(R Z4716 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4968 u29 29),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1108,(R Z5772 u106 106),Z1108,Z1108⟩,⟨(R (R (R Z2291 u76 76) u106 106) u107 107),(R (R Z6876 u52 52) u68 68),(R (R (R Z2291 u76 76) u106 106) u107 107),(R (R (R Z2291 u76 76) u106 106) u107 107)⟩,⟨Z3322,(R Z7714 u24 24),Z3322,Z3322⟩⟩,⟨⟨Z293,(R Z5249 u107 107),Z293,Z293⟩,⟨Z1715,Z6029,Z1715,Z1715⟩,⟨(R Z2477 u64 64),(R Z7014 u52 52),(R Z2477 u64 64),(R Z2477 u64 64)⟩,Z3672⟩,⟨⟨(R u12 Z553 12),(R (R Z5467 u27 27) u106 106),(R u12 Z553 12),(R u12 Z553 12)⟩,⟨Z1879,Z6432,Z1879,Z1879⟩,⟨Z2645,Z7199,Z2645,Z2645⟩,Z3876⟩,⟨⟨(R (R Z807 u76 76) u96 96),(R Z5664 u106 106),(R (R Z807 u76 76) u96 96),(R (R Z807 u76 76) u96 96)⟩,⟨Z2030,(R (R Z6746 u52 52) u68 68),Z2030,Z2030⟩,⟨(R u57 Z2939 57),(R (R Z7434 u24 24) u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R Z4475 u106 106)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z5005,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u71 Z1171 71),(R Z5805 u107 107),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2334,Z6894,Z2334,Z2334⟩,⟨Z3427,(R Z7743 u28 28),Z3427,Z3427⟩⟩,⟨⟨(R u71 Z327 71),(R Z5277 u107 107),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1761,Z6112,Z1761,Z1761⟩,⟨Z2499,(R Z7043 u28 28),Z2499,Z2499⟩,Z3738⟩,⟨⟨Z635,(R Z5489 u27 27),Z635,Z635⟩,⟨Z1931,(R Z6516 u24 24),Z1931,Z1931⟩,⟨Z2706,(R Z7247 u24 24),Z2706,Z2706⟩,(R Z4087 u107 107)⟩,⟨⟨(R u65 Z856 65),(R Z5689 u117 117),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z2079 u120 120),(R (R Z6783 u28 28) u68 68),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u57 Z3021 57),Z7480,(R u57 Z3021 57),(R u57 Z3021 57)⟩,(R Z4583 u106 106)⟩⟩,⟨⟨⟨Z88,Z5031,Z88,Z88⟩,⟨Z1377,Z5845,Z1377,Z1377⟩,⟨(R u62 Z2367 62),Z6920,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3508,(R (R Z7768 u28 28) u52 52),Z3508,Z3508⟩⟩,⟨⟨(R u71 Z364 71),Z5301,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R Z1815 u107 107),Z6216,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u121 Z2547 121),Z7088,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3783⟩,⟨⟨Z676,(R Z5537 u29 29),Z676,Z676⟩,⟨Z1962,Z6652,Z1962,Z1962⟩,⟨(R u62 (R u56 Z2774 56) 62),Z7287,(R u62 (R u56 Z2774 56) 62),(R u62 (R u56 Z2774 56) 62)⟩,Z4227⟩,⟨⟨Z958,(R Z5720 u107 107),Z958,Z958⟩,⟨Z2161,(R (R Z6816 u52 52) u68 68),Z2161,Z2161⟩,⟨Z3106,(R Z7566 u52 52),Z3106,Z3106⟩,Z4654⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z5212 u27 27) u106 106),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R u32 (R (R Z1632 u24 24) u28 28) 32) u64 64),(R Z5972 u68 68),(R (R u32 (R (R Z1632 u24 24) u28 28) 32) u64 64),(R (R u32 (R (R Z1632 u24 24) u28 28) 32) u64 64)⟩,⟨Z2429,(R Z6972 u28 28),Z2429,Z2429⟩,⟨Z3616,(R Z7830 u52 52),Z3616,Z3616⟩⟩,⟨⟨Z440,(R (R Z5445 u27 27) u107 107),Z440,Z440⟩,⟨Z1846,Z6304,Z1846,Z1846⟩,⟨Z2605,Z7153,Z2605,Z2605⟩,Z3831⟩,⟨⟨(R u71 Z733 71),(R Z5567 u29 29),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u7 Z1990 7),(R (R Z6720 u24 24) u68 68),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u63 (R u56 Z2827 56) 63),Z7342,(R u63 (R u56 Z2827 56) 63),(R u63 (R u56 Z2827 56) 63)⟩,(R (R Z4355 u27 27) u117 117)⟩,⟨⟨Z1054,Z5745,Z1054,Z1054⟩,⟨(R u12 Z2249 12),(R (R Z6844 u28 28) u68 68),(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R Z7641 u24 24) u52 52),(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩,(R Z4927 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4974 u29 29),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1115,(R (R Z5779 u106 106) u117 117),Z1115,Z1115⟩,⟨Z2295,(R (R Z6881 u52 52) u68 68),Z2295,Z2295⟩,⟨Z3337,(R Z7722 u24 24),Z3337,Z3337⟩⟩,⟨⟨Z297,(R Z5258 u106 106),Z297,Z297⟩,⟨Z1729,Z6048,Z1729,Z1729⟩,⟨Z2481,Z7021,Z2481,Z2481⟩,Z3696⟩,⟨⟨(R u12 Z561 12),(R (R Z5473 u27 27) u107 107),(R u12 Z561 12),(R u12 Z561 12)⟩,⟨Z1897,(R Z6452 u24 24),Z1897,Z1897⟩,⟨Z2651,Z7211,Z2651,Z2651⟩,Z3880⟩,⟨⟨(R u1 Z814 1),(R (R Z5668 u106 106) u117 117),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u56 Z2046 56),(R (R Z6754 u28 28) u68 68),(R u56 Z2046 56),(R u56 Z2046 56)⟩,⟨(R u121 Z2954 121),(R (R Z7442 u24 24) u52 52),(R u121 Z2954 121),(R u121 Z2954 121)⟩,Z4491⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z5012 u106 106) u107 107),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z1231 u84 84) u120 120),Z5818,(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨Z2344,Z6898,Z2344,Z2344⟩,⟨Z3443,(R Z7750 u28 28),Z3443,Z3443⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z5281 u107 107) u117 117),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1765,Z6148,Z1765,Z1765⟩,⟨Z2503,Z7056,Z2503,Z2503⟩,Z3756⟩,⟨⟨Z647,(R Z5501 u27 27),Z647,Z647⟩,⟨Z1939,(R (R Z6528 u24 24) u52 52),Z1939,Z1939⟩,⟨(R Z2716 u84 84),Z7265,(R Z2716 u84 84),(R Z2716 u84 84)⟩,Z4099⟩,⟨⟨(R u90 Z895 90),Z5696,(R u90 Z895 90),(R u90 Z895 90)⟩,⟨Z2083,(R Z6789 u68 68),Z2083,Z2083⟩,⟨(R u121 Z3046 121),(R Z7515 u24 24),(R u121 Z3046 121),(R u121 Z3046 121)⟩,(R Z4598 u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z5037,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z1390 u89 89) u95 95),(R Z5858 u117 117),(R (R Z1390 u89 89) u95 95),(R (R Z1390 u89 89) u95 95)⟩,⟨(R u126 Z2382 126),Z6925,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3515,(R Z7801 u52 52),Z3515,Z3515⟩⟩,⟨⟨Z387,(R (R Z5419 u27 27) u29 29),Z387,Z387⟩,⟨Z1819,Z6240,Z1819,Z1819⟩,⟨(R Z2581 u52 52),Z7102,(R Z2581 u52 52),(R Z2581 u52 52)⟩,Z3801⟩,⟨⟨Z682,(R (R Z5543 u29 29) u106 106),Z682,Z682⟩,⟨Z1969,Z6676,Z1969,Z1969⟩,⟨(R u62 (R u56 Z2783 56) 62),(R Z7292 u52 52),(R u62 (R u56 Z2783 56) 62),(R u62 (R u56 Z2783 56) 62)⟩,(R (R Z4314 u27 27) u29 29)⟩,⟨⟨(R Z967 u84 84),Z5726,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2198,(R (R (R Z6829 u24 24) u28 28) u68 68),Z2198,Z2198⟩,⟨Z3116,(R Z7587 u24 24),Z3116,Z3116⟩,Z4667⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z5216 u27 27),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u1 Z1672 1),(R (R Z5985 u24 24) u68 68),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2450 u107 107) u127 127),Z6977,(R (R Z2450 u107 107) u127 127),(R (R Z2450 u107 107) u127 127)⟩,⟨Z3620,(R Z7846 u52 52),Z3620,Z3620⟩⟩,⟨⟨(R (R Z488 u76 76) u106 106),(R Z5449 u27 27),(R (R Z488 u76 76) u106 106),(R (R Z488 u76 76) u106 106)⟩,⟨Z1852,Z6332,Z1852,Z1852⟩,⟨(R Z2611 u122 122),Z7163,(R Z2611 u122 122),(R Z2611 u122 122)⟩,Z3858⟩,⟨⟨(R u71 Z746 71),(R Z5575 u29 29),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u7 Z1996 7),(R Z6726 u68 68),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),Z7384,(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩,(R (R Z4387 u29 29) u107 107)⟩,⟨⟨(R Z1073 u117 117),(R (R Z5755 u106 106) u107 107),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨Z2253,(R Z6856 u68 68),Z2253,Z2253⟩,⟨(R u126 Z3201 126),(R (R Z7689 u24 24) u28 28),(R u126 Z3201 126),(R u126 Z3201 126)⟩,Z4932⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4992 u106 106),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1124 u94 94),(R Z5791 u107 107),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2313,Z6885,Z2313,Z2313⟩,⟨Z3382,(R Z7726 u24 24),Z3382,Z3382⟩⟩,⟨⟨(R u71 Z318 71),(R Z5264 u117 117),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1741,(R Z6060 u24 24),Z1741,Z1741⟩,⟨Z2487,(R Z7025 u52 52),Z2487,Z2487⟩,Z3712⟩,⟨⟨Z606,(R (R (R Z5477 u27 27) u107 107) u117 117),Z606,Z606⟩,⟨Z1919,Z6484,Z1919,Z1919⟩,⟨Z2661,Z7223,Z2661,Z2661⟩,Z3884⟩,⟨⟨(R u1 Z827 1),(R Z5674 u107 107),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z2058,(R Z6760 u68 68),Z2058,Z2058⟩,⟨(R u121 Z2959 121),Z7461,(R u121 Z2959 121),(R u121 Z2959 121)⟩,Z4527⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5016 u106 106),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u90 Z1328 90),(R Z5824 u117 117),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨(R u62 Z2351 62),Z6904,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3454,(R (R Z7757 u28 28) u52 52),Z3454,Z3454⟩⟩,⟨⟨(R u7 Z335 7),Z5287,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1788,Z6176,Z1788,Z1788⟩,⟨Z2507,(R Z7071 u24 24),Z2507,Z2507⟩,Z3762⟩,⟨⟨Z652,(R Z5524 u29 29),Z652,Z652⟩,⟨Z1952,Z6604,Z1952,Z1952⟩,⟨Z2735,Z7269,Z2735,Z2735⟩,(R Z4194 u27 27)⟩,⟨⟨(R u90 Z908 90),(R Z5709 u106 106),(R u90 Z908 90),(R u90 Z908 90)⟩,⟨(R u121 Z2126 121),(R Z6798 u68 68),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R Z3092 u52 52) u64 64),(R Z7524 u28 28),(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩,(R Z4615 u107 107)⟩⟩,⟨⟨⟨(R u20 (R u12 Z155 12) 20),(R Z5043 u117 117),(R u20 (R u12 Z155 12) 20),(R u20 (R u12 Z155 12) 20)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u96 96),Z5902,(R (R (R Z1445 u76 76) u84 84) u96 96),(R (R (R Z1445 u76 76) u84 84) u96 96)⟩,⟨(R u126 Z2394 126),Z6931,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3527,(R Z7810 u52 52),Z3527,Z3527⟩⟩,⟨⟨(R u1 Z405 1),(R (R Z5423 u27 27) u29 29),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1825,(R Z6256 u28 28),Z1825,Z1825⟩,⟨Z2587,(R (R Z7126 u24 24) u52 52),Z2587,Z2587⟩,Z3808⟩,⟨⟨Z691,(R (R Z5549 u29 29) u106 106),Z691,Z691⟩,⟨Z1974,(R Z6696 u52 52),Z1974,Z1974⟩,⟨(R u62 Z2790 62),Z7329,(R u62 Z2790 62),(R u62 Z2790 62)⟩,(R (R Z4330 u27 27) u106 106)⟩,⟨⟨(R (R (R (R u20 Z995 20) u24 24) u28 28) u52 52),Z5732,(R (R (R (R u20 Z995 20) u24 24) u28 28) u52 52),(R (R (R (R u20 Z995 20) u24 24) u28 28) u52 52)⟩,⟨Z2212,(R (R Z6834 u24 24) u68 68),Z2212,Z2212⟩,⟨(R Z3120 u122 122),Z7614,(R Z3120 u122 122),(R Z3120 u122 122)⟩,(R Z4695 u117 117)⟩⟩,⟨⟨⟨Z269,(R (R Z5225 u29 29) u106 106),Z269,Z269⟩,⟨(R u65 Z1695 65),(R Z6004 u68 68),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2454,(R (R Z6982 u24 24) u28 28),Z2454,Z2454⟩,Z3645⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R (R Z5455 u27 27) u107 107),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨Z1861,Z6380,Z1861,Z1861⟩,⟨Z2630,Z7171,Z2630,Z2630⟩,Z3862⟩,⟨⟨(R u12 Z771 12),(R Z5653 u106 106),(R u12 Z771 12),(R u12 Z771 12)⟩,⟨(R u71 Z2012 71),(R Z6733 u68 68),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R (R Z2877 u117 117) u127 127),Z7406,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩,(R Z4403 u29 29)⟩,⟨⟨Z1081,(R Z5761 u106 106),Z1081,Z1081⟩,⟨(R u12 Z2257 12),(R (R Z6861 u52 52) u68 68),(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨(R u63 (R u31 Z3229 31) 63),(R (R Z7694 u24 24) u28 28),(R u63 (R u31 Z3229 31) 63),(R u63 (R u31 Z3229 31) 63)⟩,(R Z4954 u27 27)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4962 u27 27) u117 117),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1103,(R Z5768 u106 106),Z1103,Z1103⟩,⟨(R u12 Z2262 12),(R Z6869 u68 68),(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨(R (R (R Z3315 u96 96) u120 120) u127 127),(R Z7708 u24 24),(R (R (R Z3315 u96 96) u120 120) u127 127),(R (R (R Z3315 u96 96) u120 120) u127 127)⟩⟩,⟨⟨Z290,(R Z5233 u29 29),Z290,Z290⟩,⟨(R u65 Z1704 65),(R (R Z6024 u52 52) u68 68),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2469,(R (R Z6990 u24 24) u52 52),Z2469,Z2469⟩,Z3663⟩,⟨⟨(R u12 Z548 12),(R (R (R Z5464 u27 27) u106 106) u107 107),(R u12 Z548 12),(R u12 Z548 12)⟩,⟨(R Z1870 u68 68),(R Z6408 u24 24),(R Z1870 u68 68),(R Z1870 u68 68)⟩,⟨Z2642,Z7195,Z2642,Z2642⟩,Z3873⟩,⟨⟨Z799,(R Z5659 u117 117),Z799,Z799⟩,⟨(R u71 Z2021 71),(R Z6741 u68 68),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z2933 57),Z7419,(R u57 Z2933 57),(R u57 Z2933 57)⟩,(R Z4415 u29 29)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z5002 u106 106),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u71 Z1161 71),(R Z5800 u107 107),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2321 u61 61),(R Z6890 u24 24),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3390,(R Z7731 u24 24),Z3390,Z3390⟩⟩,⟨⟨(R u71 Z324 71),(R Z5271 u106 106),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1757,Z6100,Z1757,Z1757⟩,⟨Z2495,Z7039,Z2495,Z2495⟩,Z3733⟩,⟨⟨Z628,(R (R Z5484 u27 27) u117 117),Z628,Z628⟩,⟨Z1924,(R Z6505 u24 24),Z1924,Z1924⟩,⟨Z2694,(R Z7244 u24 24),Z2694,Z2694⟩,(R Z4067 u29 29)⟩,⟨⟨(R u65 Z847 65),Z5681,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z2074,(R (R Z6768 u24 24) u68 68),Z2074,Z2074⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7470,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩,(R Z4571 u106 106)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5025 u107 107) u117 117),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R (R u90 Z1340 90) u94 94) u122 122),(R Z5839 u117 117),(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R (R u90 Z1340 90) u94 94) u122 122)⟩,⟨(R u62 Z2362 62),Z6911,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3501,(R Z7763 u28 28),Z3501,Z3501⟩⟩,⟨⟨(R u7 Z343 7),Z5296,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1797,Z6204,Z1797,Z1797⟩,⟨(R u121 Z2535 121),Z7078,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3778⟩,⟨⟨Z663,(R Z5530 u29 29),Z663,Z663⟩,⟨Z1957,Z6636,Z1957,Z1957⟩,⟨(R Z2744 u61 61),Z7283,(R Z2744 u61 61),(R Z2744 u61 61)⟩,(R Z4215 u106 106)⟩,⟨⟨(R u20 Z921 20),(R Z5715 u106 106),(R u20 Z921 20),(R u20 Z921 20)⟩,⟨Z2157,(R Z6810 u68 68),Z2157,Z2157⟩,⟨Z3103,(R Z7559 u52 52),Z3103,Z3103⟩,Z4643⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z5208 u27 27) u29 29),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u62 (R u32 Z1516 32) 62),(R Z5960 u68 68),(R u62 (R u32 Z1516 32) 62),(R u62 (R u32 Z1516 32) 62)⟩,⟨(R u63 Z2413 63),Z6967,(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3534,(R Z7825 u52 52),Z3534,Z3534⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z5429 u27 27) u29 29),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1836,(R Z6288 u52 52),Z1836,Z1836⟩,⟨Z2598,Z7146,Z2598,Z2598⟩,Z3828⟩,⟨⟨(R Z702 u94 94),(R (R Z5562 u29 29) u117 117),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R u7 Z1984 7),(R Z6713 u68 68),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R Z2821 u117 117) u120 120),Z7337,(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩,(R Z4342 u27 27)⟩,⟨⟨(R (R Z1047 u23 23) u29 29),(R Z5739 u117 117),(R (R Z1047 u23 23) u29 29),(R (R Z1047 u23 23) u29 29)⟩,⟨(R u12 Z2246 12),(R (R Z6840 u28 28) u68 68),(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨(R u62 Z3191 62),(R Z7632 u52 52),(R u62 Z3191 62),(R u62 Z3191 62)⟩,(R Z4922 u27 27)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4969 u29 29) u106 106),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1109,(R Z5774 u106 106),Z1109,Z1109⟩,⟨(R (R (R Z2292 u76 76) u106 106) u107 107),(R Z6878 u68 68),(R (R (R Z2292 u76 76) u106 106) u107 107),(R (R (R Z2292 u76 76) u106 106) u107 107)⟩,⟨Z3326,(R Z7715 u24 24),Z3326,Z3326⟩⟩,⟨⟨Z294,Z5250,Z294,Z294⟩,⟨Z1723,Z6032,Z1723,Z1723⟩,⟨(R Z2478 u64 64),Z7016,(R Z2478 u64 64),(R Z2478 u64 64)⟩,Z3675⟩,⟨⟨(R u12 Z555 12),(R (R Z5468 u27 27) u106 106),(R u12 Z555 12),(R u12 Z555 12)⟩,⟨Z1888,Z6440,Z1888,Z1888⟩,⟨Z2646,(R Z7200 u52 52),Z2646,Z2646⟩,Z3877⟩,⟨⟨(R (R Z809 u76 76) u96 96),(R Z5665 u106 106),(R (R Z809 u76 76) u96 96),(R (R Z809 u76 76) u96 96)⟩,⟨Z2041,(R Z6749 u68 68),Z2041,Z2041⟩,⟨(R u57 Z2940 57),(R Z7437 u24 24),(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R Z4478 u107 107)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z5006,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u71 Z1174 71),(R Z5809 u107 107),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2336,Z6895,Z2336,Z2336⟩,⟨Z3428,(R Z7744 u28 28),Z3428,Z3428⟩⟩,⟨⟨(R u71 Z328 71),(R Z5278 u107 107),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R Z1762 u106 106),Z6124,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2500,Z7048,Z2500,Z2500⟩,Z3739⟩,⟨⟨Z641,(R (R Z5490 u27 27) u117 117),Z641,Z641⟩,⟨Z1935,(R Z6517 u24 24),Z1935,Z1935⟩,⟨(R Z2713 u120 120),(R Z7252 u28 28),(R Z2713 u120 120),(R Z2713 u120 120)⟩,Z4091⟩,⟨⟨(R Z859 u89 89),Z5691,(R Z859 u89 89),(R Z859 u89 89)⟩,⟨(R Z2080 u120 120),(R Z6785 u68 68),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u63 (R u57 Z3029 57) 63),Z7483,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩,(R Z4590 u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z5032 u117 117),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1387,(R Z5848 u117 117),Z1387,Z1387⟩,⟨(R u62 Z2368 62),(R Z6921 u24 24),(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3509,Z7798,Z3509,Z3509⟩⟩,⟨⟨(R u71 Z368 71),(R Z5303 u117 117),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R Z1816 u107 107),Z6224,(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R u121 Z2548 121),Z7090,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3784⟩,⟨⟨Z677,(R (R Z5538 u29 29) u117 117),Z677,Z677⟩,⟨Z1963,Z6656,Z1963,Z1963⟩,⟨(R u62 Z2777 62),(R Z7288 u52 52),(R u62 Z2777 62),(R u62 Z2777 62)⟩,Z4231⟩,⟨⟨Z961,(R (R Z5721 u107 107) u117 117),Z961,Z961⟩,⟨Z2162,(R (R Z6818 u24 24) u68 68),Z2162,Z2162⟩,⟨Z3107,(R Z7581 u24 24),Z3107,Z3107⟩,(R Z4658 u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z5213 u27 27) u107 107),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1659,(R Z5976 u68 68),Z1659,Z1659⟩,⟨Z2431,Z6974,Z2431,Z2431⟩,⟨Z3617,(R Z7832 u52 52),Z3617,Z3617⟩⟩,⟨⟨(R u12 Z453 12),(R Z5446 u27 27),(R u12 Z453 12),(R u12 Z453 12)⟩,⟨Z1847,(R Z6308 u24 24),Z1847,Z1847⟩,⟨(R Z2607 u122 122),Z7154,(R Z2607 u122 122),(R Z2607 u122 122)⟩,Z3832⟩,⟨⟨(R u71 Z736 71),(R (R Z5568 u29 29) u117 117),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u7 Z1992 7),(R (R Z6721 u28 28) u68 68),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u63 (R u56 Z2830 56) 63),(R Z7356 u28 28),(R u63 (R u56 Z2830 56) 63),(R u63 (R u56 Z2830 56) 63)⟩,(R Z4362 u27 27)⟩,⟨⟨Z1060,(R Z5748 u117 117),Z1060,Z1060⟩,⟨Z2250,(R (R Z6845 u28 28) u68 68),Z2250,Z2250⟩,⟨(R u126 Z3195 126),(R Z7649 u28 28),(R u126 Z3195 126),(R u126 Z3195 126)⟩,(R Z4928 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4975 u29 29) u117 117),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1118,(R Z5781 u106 106),Z1118,Z1118⟩,⟨Z2297,(R Z6882 u68 68),Z2297,Z2297⟩,⟨Z3372,(R Z7723 u24 24),Z3372,Z3372⟩⟩,⟨⟨Z298,Z5260,Z298,Z298⟩,⟨Z1734,Z6052,Z1734,Z1734⟩,⟨Z2482,Z7022,Z2482,Z2482⟩,Z3707⟩,⟨⟨(R u12 Z564 12),(R (R Z5474 u27 27) u107 107),(R u12 Z564 12),(R u12 Z564 12)⟩,⟨Z1898,Z6468,Z1898,Z1898⟩,⟨Z2656,(R Z7213 u52 52),Z2656,Z2656⟩,Z3881⟩,⟨⟨(R u1 Z817 1),(R Z5670 u106 106),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u56 Z2047 56),(R Z6756 u68 68),(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u121 Z2955 121),(R Z7443 u24 24),(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R Z4518 u107 107)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5013 u106 106),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z1232 u96 96) u120 120),(R Z5819 u117 117),(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,⟨Z2345,(R Z6899 u52 52),Z2345,Z2345⟩,⟨Z3446,(R (R Z7752 u28 28) u52 52),Z3446,Z3446⟩⟩,⟨⟨(R u71 Z332 71),(R Z5283 u107 107),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1773,Z6152,Z1773,Z1773⟩,⟨Z2504,Z7060,Z2504,Z2504⟩,Z3758⟩,⟨⟨Z649,(R (R Z5504 u27 27) u117 117),Z649,Z649⟩,⟨Z1948,(R Z6529 u24 24),Z1948,Z1948⟩,⟨(R (R Z2717 u84 84) u120 120),Z7266,(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,Z4103⟩,⟨⟨Z897,(R Z5698 u117 117),Z897,Z897⟩,⟨(R u57 Z2086 57),(R Z6790 u68 68),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z3048 121),(R Z7516 u24 24),(R u121 Z3048 121),(R u121 Z3048 121)⟩,(R Z4599 u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z5038 u117 117),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1391 u89 89),(R Z5864 u117 117),(R Z1391 u89 89),(R Z1391 u89 89)⟩,⟨(R u126 Z2384 126),Z6926,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3519,(R Z7806 u52 52),Z3519,Z3519⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z5420 u27 27) u29 29),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1820,Z6244,Z1820,Z1820⟩,⟨(R Z2582 u52 52),(R Z7121 u24 24),(R Z2582 u52 52),(R Z2582 u52 52)⟩,Z3803⟩,⟨⟨Z683,(R (R Z5544 u29 29) u106 106),Z683,Z683⟩,⟨Z1971,Z6680,Z1971,Z1971⟩,⟨(R u62 (R u56 Z2786 56) 62),Z7295,(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩,(R (R Z4315 u27 27) u29 29)⟩,⟨⟨(R Z968 u84 84),Z5727,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z2207,(R (R Z6831 u24 24) u68 68),Z2207,Z2207⟩,⟨Z3117,(R Z7590 u28 28),Z3117,Z3117⟩,(R Z4679 u117 117)⟩⟩,⟨⟨⟨Z247,(R (R Z5218 u27 27) u117 117),Z247,Z247⟩,⟨(R u65 Z1689 65),(R (R Z5988 u24 24) u68 68),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2451 u127 127),Z6978,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3635,(R Z7848 u52 52),Z3635,Z3635⟩⟩,⟨⟨Z493,(R (R Z5450 u27 27) u117 117),Z493,Z493⟩,⟨Z1855,Z6340,Z1855,Z1855⟩,⟨(R Z2612 u122 122),(R Z7165 u52 52),(R Z2612 u122 122),(R Z2612 u122 122)⟩,Z3859⟩,⟨⟨(R u71 Z749 71),(R (R Z5577 u29 29) u117 117),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u7 Z1997 7),(R (R Z6729 u52 52) u68 68),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R (R Z2873 u117 117) u120 120) u127 127),(R Z7390 u52 52),(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R (R Z2873 u117 117) u120 120) u127 127)⟩,(R Z4390 u29 29)⟩,⟨⟨(R Z1074 u117 117),(R (R Z5756 u106 106) u107 107),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨Z2254,(R Z6857 u68 68),Z2254,Z2254⟩,⟨(R u126 Z3202 126),(R (R Z7690 u24 24) u28 28),(R u126 Z3202 126),(R u126 Z3202 126)⟩,(R Z4933 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4993 u107 107),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1126 u94 94),(R (R Z5792 u107 107) u117 117),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R Z2316 u61 61),Z6886,(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨Z3384,(R Z7727 u24 24),Z3384,Z3384⟩⟩,⟨⟨(R u71 Z319 71),Z5266,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1744,Z6076,Z1744,Z1744⟩,⟨Z2488,Z7026,Z2488,Z2488⟩,Z3713⟩,⟨⟨(R (R Z620 u15 15) u29 29),(R (R Z5479 u27 27) u107 107),(R (R Z620 u15 15) u29 29),(R (R Z620 u15 15) u29 29)⟩,⟨(R Z1920 u117 117),Z6492,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨Z2662,(R Z7227 u24 24),Z2662,Z2662⟩,Z3885⟩,⟨⟨(R u1 Z828 1),(R Z5675 u107 107),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z2061,(R Z6761 u68 68),Z2061,Z2061⟩,⟨(R u121 Z2961 121),Z7463,(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R Z4539 u117 117)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5017 u106 106) u117 117),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R (R u90 (R Z1336 u89 89) 90) u94 94) u122 122),Z5826,(R (R (R u90 (R Z1336 u89 89) 90) u94 94) u122 122),(R (R (R u90 (R Z1336 u89 89) 90) u94 94) u122 122)⟩,⟨(R u62 Z2354 62),Z6905,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3455,(R Z7759 u28 28),Z3455,Z3455⟩⟩,⟨⟨(R u7 Z336 7),(R Z5288 u117 117),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1790,Z6180,Z1790,Z1790⟩,⟨(R u57 Z2509 57),(R Z7072 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3763⟩,⟨⟨Z653,(R Z5525 u29 29),Z653,Z653⟩,⟨Z1953,Z6616,Z1953,Z1953⟩,⟨Z2738,(R Z7270 u52 52),Z2738,Z2738⟩,(R Z4195 u27 27)⟩,⟨⟨Z909,(R Z5710 u106 106),Z909,Z909⟩,⟨(R u121 Z2128 121),(R Z6802 u68 68),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),(R Z7526 u28 28),(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩,Z4623⟩⟩,⟨⟨⟨(R u20 (R u12 Z158 12) 20),Z5045,(R u20 (R u12 Z158 12) 20),(R u20 (R u12 Z158 12) 20)⟩,⟨(R (R (R Z1495 u89 89) u94 94) u95 95),Z5934,(R (R (R Z1495 u89 89) u94 94) u95 95),(R (R (R Z1495 u89 89) u94 94) u95 95)⟩,⟨Z2401,Z6938,Z2401,Z2401⟩,⟨Z3528,Z7812,Z3528,Z3528⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z5424 u27 27) u29 29),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1827,Z6268,Z1827,Z1827⟩,⟨Z2589,(R Z7130 u28 28),Z2589,Z2589⟩,Z3809⟩,⟨⟨Z693,(R (R Z5554 u29 29) u107 107),Z693,Z693⟩,⟨Z1975,Z6700,Z1975,Z1975⟩,⟨(R u62 Z2792 62),(R Z7332 u24 24),(R u62 Z2792 62),(R u62 Z2792 62)⟩,(R (R Z4331 u27 27) u106 106)⟩,⟨⟨(R (R (R (R u20 Z996 20) u24 24) u28 28) u52 52),Z5733,(R (R (R (R u20 Z996 20) u24 24) u28 28) u52 52),(R (R (R (R u20 Z996 20) u24 24) u28 28) u52 52)⟩,⟨Z2242,(R (R Z6835 u24 24) u68 68),Z2242,Z2242⟩,⟨(R Z3121 u122 122),Z7623,(R Z3121 u122 122),(R Z3121 u122 122)⟩,Z4702⟩⟩,⟨⟨⟨Z270,(R Z5228 u29 29),Z270,Z270⟩,⟨(R u65 Z1698 65),(R Z6008 u68 68),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2456,(R Z6984 u24 24),Z2456,Z2456⟩,Z3647⟩,⟨⟨(R (R Z543 u76 76) u107 107),(R Z5456 u27 27),(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨(R Z1866 u68 68),Z6392,(R Z1866 u68 68),(R Z1866 u68 68)⟩,⟨Z2632,Z7176,Z2632,Z2632⟩,Z3863⟩,⟨⟨(R u32 Z774 32),(R Z5654 u107 107),(R u32 Z774 32),(R u32 Z774 32)⟩,⟨(R u71 Z2013 71),(R Z6735 u68 68),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R (R u56 (R Z2899 u52 52) 56) u64 64),Z7407,(R (R u56 (R Z2899 u52 52) 56) u64 64),(R (R u56 (R Z2899 u52 52) 56) u64 64)⟩,(R (R Z4405 u29 29) u117 117)⟩,⟨⟨Z1082,(R Z5762 u106 106),Z1082,Z1082⟩,⟨(R u12 Z2258 12),(R Z6864 u68 68),(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨(R u63 (R u31 Z3230 31) 63),(R (R (R Z7695 u24 24) u28 28) u52 52),(R u63 (R u31 Z3230 31) 63),(R u63 (R u31 Z3230 31) 63)⟩,(R (R Z4956 u27 27) u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R Z4964 u27 27),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1105,(R Z5769 u106 106),Z1105,Z1105⟩,⟨Z2285,(R Z6874 u68 68),Z2285,Z2285⟩,⟨Z3318,(R (R Z7710 u24 24) u52 52),Z3318,Z3318⟩⟩,⟨⟨Z291,Z5247,Z291,Z291⟩,⟨Z1706,(R Z6025 u68 68),Z1706,Z1706⟩,⟨Z2472,(R Z6995 u28 28),Z2472,Z2472⟩,Z3665⟩,⟨⟨(R u12 Z550 12),(R (R Z5465 u27 27) u106 106),(R u12 Z550 12),(R u12 Z550 12)⟩,⟨Z1871,Z6424,Z1871,Z1871⟩,⟨Z2643,Z7197,Z2643,Z2643⟩,Z3874⟩,⟨⟨(R (R Z805 u76 76) u96 96),Z5661,(R (R Z805 u76 76) u96 96),(R (R Z805 u76 76) u96 96)⟩,⟨(R u71 Z2022 71),(R Z6743 u68 68),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z2935 57),(R Z7421 u52 52),(R u57 Z2935 57),(R u57 Z2935 57)⟩,(R Z4416 u29 29)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z5003 u107 107),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u71 Z1165 71),(R Z5802 u107 107),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2325,(R Z6891 u28 28),Z2325,Z2325⟩,⟨Z3424,(R (R Z7732 u24 24) u52 52),Z3424,Z3424⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z5273 u106 106) u117 117),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R Z1759 u106 106),Z6104,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨Z2497,Z7040,Z2497,Z2497⟩,Z3735⟩,⟨⟨Z631,(R Z5486 u27 27),Z631,Z631⟩,⟨Z1925,(R Z6508 u24 24),Z1925,Z1925⟩,⟨Z2695,(R Z7245 u24 24),Z2695,Z2695⟩,Z4079⟩,⟨⟨(R u65 Z849 65),(R Z5683 u117 117),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z2077 u120 120),(R Z6773 u68 68),(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u63 (R u57 Z3019 57) 63),Z7471,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩,(R (R Z4573 u106 106) u117 117)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5029,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1375,Z5841,Z1375,Z1375⟩,⟨(R u62 Z2364 62),Z6912,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3503,(R (R Z7764 u28 28) u52 52),Z3503,Z3503⟩⟩,⟨⟨(R u71 Z362 71),Z5298,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R Z1813 u107 107),Z6208,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R u121 Z2541 121),(R Z7080 u52 52),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3780⟩,⟨⟨Z667,(R (R Z5532 u29 29) u106 106),Z667,Z667⟩,⟨Z1960,Z6640,Z1960,Z1960⟩,⟨(R Z2745 u61 61),Z7284,(R Z2745 u61 61),(R Z2745 u61 61)⟩,(R Z4218 u107 107)⟩,⟨⟨(R (R Z943 u23 23) u27 27),(R Z5717 u107 107),(R (R Z943 u23 23) u27 27),(R (R Z943 u23 23) u27 27)⟩,⟨Z2159,(R Z6811 u68 68),Z2159,Z2159⟩,⟨Z3104,(R Z7562 u52 52),Z3104,Z3104⟩,Z4644⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5210 u27 27),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u62 Z1520 62),(R Z5964 u68 68),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R u63 Z2418 63),Z6968,(R u63 Z2418 63),(R u63 Z2418 63)⟩,⟨Z3613,Z7827,Z3613,Z3613⟩⟩,⟨⟨(R u65 Z431 65),(R Z5443 u27 27),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1844 u52 52),Z6292,(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨Z2599,Z7147,Z2599,Z2599⟩,Z3829⟩,⟨⟨(R Z703 u94 94),(R Z5564 u29 29),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u7 Z1986 7),(R Z6715 u68 68),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2825,Z7338,Z2825,Z2825⟩,(R Z4343 u27 27)⟩,⟨⟨(R (R Z1049 u23 23) u29 29),Z5741,(R (R Z1049 u23 23) u29 29),(R (R Z1049 u23 23) u29 29)⟩,⟨Z2247,(R (R Z6841 u28 28) u68 68),Z2247,Z2247⟩,⟨(R u62 Z3192 62),(R (R Z7633 u24 24) u28 28),(R u62 Z3192 62),(R u62 Z3192 62)⟩,(R Z4923 u29 29)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4971 u29 29),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1112,(R (R Z5775 u106 106) u117 117),Z1112,Z1112⟩,⟨(R (R Z2293 u76 76) u107 107),(R (R Z6879 u52 52) u68 68),(R (R Z2293 u76 76) u107 107),(R (R Z2293 u76 76) u107 107)⟩,⟨Z3328,(R (R Z7716 u24 24) u52 52),Z3328,Z3328⟩⟩,⟨⟨Z295,Z5251,Z295,Z295⟩,⟨Z1724,Z6036,Z1724,Z1724⟩,⟨(R Z2479 u64 64),Z7018,(R Z2479 u64 64),(R Z2479 u64 64)⟩,Z3689⟩,⟨⟨(R u12 Z557 12),(R (R (R Z5469 u27 27) u106 106) u117 117),(R u12 Z557 12),(R u12 Z557 12)⟩,⟨Z1893,Z6445,Z1893,Z1893⟩,⟨Z2647,(R Z7204 u24 24),Z2647,Z2647⟩,Z3878⟩,⟨⟨(R (R Z810 u76 76) u96 96),(R Z5666 u106 106),(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,⟨(R u56 Z2042 56),(R Z6751 u68 68),(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u57 Z2945 57),(R Z7439 u24 24),(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R Z4480 u107 107)⟩⟩,⟨⟨⟨Z35,(R Z5008 u117 117),Z35,Z35⟩,⟨(R (R Z1229 u84 84) u96 96),(R (R Z5812 u107 107) u117 117),(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,⟨Z2339,Z6896,Z2339,Z2339⟩,⟨Z3434,(R (R Z7746 u28 28) u52 52),Z3434,Z3434⟩⟩,⟨⟨(R u71 Z329 71),(R Z5279 u107 107),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1763 u106 106),(R Z6128 u24 24),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2501,Z7049,Z2501,Z2501⟩,Z3742⟩,⟨⟨Z644,(R (R Z5495 u27 27) u117 117),Z644,Z644⟩,⟨Z1936,(R Z6524 u24 24),Z1936,Z1936⟩,⟨(R (R Z2714 u84 84) u120 120),(R Z7253 u28 28),(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,Z4092⟩,⟨⟨Z864,Z5693,Z864,Z864⟩,⟨(R Z2081 u120 120),(R Z6786 u68 68),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u63 (R u57 Z3030 57) 63),(R Z7484 u52 52),(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩,(R Z4594 u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z5034,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z1388 u89 89) u95 95),(R Z5853 u117 117),(R (R Z1388 u89 89) u95 95),(R (R Z1388 u89 89) u95 95)⟩,⟨Z2370,(R Z6922 u28 28),Z2370,Z2370⟩,⟨Z3510,Z7799,Z3510,Z3510⟩⟩,⟨⟨(R u71 Z369 71),Z5305,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R Z1817 u107 107),Z6232,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R Z2556 u117 117),(R Z7096 u24 24),(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z3787⟩,⟨⟨Z679,(R Z5540 u29 29),Z679,Z679⟩,⟨Z1965,Z6664,Z1965,Z1965⟩,⟨(R u62 Z2780 62),(R Z7290 u52 52),(R u62 Z2780 62),(R u62 Z2780 62)⟩,(R Z4239 u117 117)⟩,⟨⟨(R Z964 u84 84),(R Z5723 u107 107),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z2194,(R Z6821 u68 68),Z2194,Z2194⟩,⟨Z3114,(R Z7584 u24 24),Z3114,Z3114⟩,(R Z4659 u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z5214 u27 27),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u1 Z1663 1),(R Z5980 u68 68),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2448 u107 107) u127 127),Z6975,(R (R Z2448 u107 107) u127 127),(R (R Z2448 u107 107) u127 127)⟩,⟨Z3618,Z7843,Z3618,Z3618⟩⟩,⟨⟨(R u90 Z472 90),(R Z5447 u27 27),(R u90 Z472 90),(R u90 Z472 90)⟩,⟨Z1849,Z6324,Z1849,Z1849⟩,⟨(R Z2608 u122 122),(R Z7156 u52 52),(R Z2608 u122 122),(R Z2608 u122 122)⟩,Z3833⟩,⟨⟨(R u71 Z740 71),(R Z5570 u29 29),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u7 Z1993 7),(R Z6723 u68 68),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u63 (R u56 Z2833 56) 63),(R Z7357 u28 28),(R u63 (R u56 Z2833 56) 63),(R u63 (R u56 Z2833 56) 63)⟩,(R Z4376 u29 29)⟩,⟨⟨Z1070,(R (R Z5753 u106 106) u107 107),Z1070,Z1070⟩,⟨(R u12 Z2251 12),(R (R (R Z6846 u28 28) u52 52) u68 68),(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨(R u126 Z3197 126),(R (R Z7650 u28 28) u52 52),(R u126 Z3197 126),(R u126 Z3197 126)⟩,Z4929⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4977 u29 29),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1121,(R (R Z5784 u106 106) u117 117),Z1121,Z1121⟩,⟨Z2304,(R (R Z6883 u52 52) u68 68),Z2304,Z2304⟩,⟨Z3373,(R Z7724 u24 24),Z3373,Z3373⟩⟩,⟨⟨(R u7 Z306 7),Z5261,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1735,Z6056,Z1735,Z1735⟩,⟨Z2485,Z7023,Z2485,Z2485⟩,Z3708⟩,⟨⟨(R (R u12 Z572 12) u28 28),(R (R Z5475 u27 27) u107 107),(R (R u12 Z572 12) u28 28),(R (R u12 Z572 12) u28 28)⟩,⟨Z1899,Z6472,Z1899,Z1899⟩,⟨Z2658,(R Z7216 u24 24),Z2658,Z2658⟩,Z3882⟩,⟨⟨(R u1 Z823 1),(R Z5672 u107 107),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z2052,(R Z6757 u68 68),Z2052,Z2052⟩,⟨(R u121 Z2956 121),(R Z7449 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R Z4519 u107 107)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5014 u106 106),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R (R Z1233 u84 84) u96 96) u120 120),Z5821,(R (R (R Z1233 u84 84) u96 96) u120 120),(R (R (R Z1233 u84 84) u96 96) u120 120)⟩,⟨Z2346,Z6900,Z2346,Z2346⟩,⟨Z3451,(R Z7754 u28 28),Z3451,Z3451⟩⟩,⟨⟨(R u71 Z333 71),Z5285,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1779,Z6168,Z1779,Z1779⟩,⟨Z2505,Z7061,Z2505,Z2505⟩,Z3759⟩,⟨⟨Z650,(R (R Z5522 u29 29) u106 106),Z650,Z650⟩,⟨Z1949,(R Z6532 u24 24),Z1949,Z1949⟩,⟨(R (R Z2718 u84 84) u120 120),Z7267,(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,(R Z4107 u117 117)⟩,⟨⟨(R u90 Z899 90),(R Z5703 u117 117),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨(R u57 Z2089 57),(R (R Z6791 u52 52) u68 68),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z3059 121),(R Z7518 u24 24),(R u121 Z3059 121),(R u121 Z3059 121)⟩,(R (R Z4607 u107 107) u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z5040,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R Z1393 u89 89) u95 95),Z5878,(R (R Z1393 u89 89) u95 95),(R (R Z1393 u89 89) u95 95)⟩,⟨(R u126 Z2388 126),Z6928,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3522,Z7808,Z3522,Z3522⟩⟩,⟨⟨(R u1 Z398 1),(R (R (R Z5421 u27 27) u29 29) u106 106),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1822,Z6248,Z1822,Z1822⟩,⟨Z2585,(R Z7123 u24 24),Z2585,Z2585⟩,Z3805⟩,⟨⟨Z685,(R (R Z5545 u29 29) u106 106),Z685,Z685⟩,⟨Z1972,Z6688,Z1972,Z1972⟩,⟨(R u62 (R u56 Z2787 56) 62),Z7299,(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩,(R Z4322 u27 27)⟩,⟨⟨(R u20 Z973 20),(R Z5728 u117 117),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z2209,(R (R Z6832 u24 24) u68 68),Z2209,Z2209⟩,⟨(R Z3118 u122 122),(R Z7592 u28 28),(R Z3118 u122 122),(R Z3118 u122 122)⟩,Z4687⟩⟩,⟨⟨⟨Z267,(R Z5223 u29 29),Z267,Z267⟩,⟨(R u65 Z1692 65),(R (R Z5992 u28 28) u68 68),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2452 u107 107) u127 127),Z6979,(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,⟨Z3641,(R Z7849 u52 52),Z3641,Z3641⟩⟩,⟨⟨(R (R Z519 u15 15) u27 27),(R Z5452 u27 27),(R (R Z519 u15 15) u27 27),(R (R Z519 u15 15) u27 27)⟩,⟨Z1856,Z6348,Z1856,Z1856⟩,⟨Z2613,Z7167,Z2613,Z2613⟩,Z3860⟩,⟨⟨Z758,(R Z5579 u29 29),Z758,Z758⟩,⟨(R u71 Z2007 71),(R Z6731 u68 68),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R (R (R Z2875 u117 117) u120 120) u127 127),Z7396,(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R Z2875 u117 117) u120 120) u127 127)⟩,(R Z4391 u29 29)⟩,⟨⟨(R Z1075 u117 117),(R (R (R Z5757 u106 106) u107 107) u117 117),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R u12 Z2255 12),(R Z6858 u68 68),(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨(R u126 Z3207 126),(R (R Z7691 u24 24) u28 28),(R u126 Z3207 126),(R u126 Z3207 126)⟩,Z4935⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4994,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1127 u94 94),(R Z5794 u107 107),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R Z2318 u61 61),Z6887,(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨Z3385,(R (R Z7728 u24 24) u52 52),Z3385,Z3385⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z5268 u106 106) u107 107),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1750,Z6080,Z1750,Z1750⟩,⟨Z2489,Z7033,Z2489,Z2489⟩,Z3715⟩,⟨⟨(R Z621 u15 15),(R Z5481 u27 27),(R Z621 u15 15),(R Z621 u15 15)⟩,⟨(R Z1921 u117 117),(R (R Z6493 u24 24) u28 28),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨Z2663,(R (R Z7238 u24 24) u28 28),Z2663,Z2663⟩,Z3886⟩,⟨⟨(R u1 Z830 1),(R (R Z5676 u107 107) u117 117),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z2067,(R (R Z6762 u52 52) u68 68),Z2067,Z2067⟩,⟨(R (R u121 (R Z2964 u89 89) 121) u122 122),Z7464,(R (R u121 (R Z2964 u89 89) 121) u122 122),(R (R u121 (R Z2964 u89 89) 121) u122 122)⟩,(R (R Z4554 u106 106) u107 107)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5019 u106 106),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R (R u90 (R Z1337 u89 89) 90) u94 94) u122 122),(R Z5828 u117 117),(R (R (R u90 (R Z1337 u89 89) 90) u94 94) u122 122),(R (R (R u90 (R Z1337 u89 89) 90) u94 94) u122 122)⟩,⟨(R u62 Z2356 62),(R Z6906 u24 24),(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3456,(R Z7760 u28 28),Z3456,Z3456⟩⟩,⟨⟨(R u7 Z338 7),Z5290,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1791,Z6184,Z1791,Z1791⟩,⟨(R u57 Z2512 57),Z7074,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3764⟩,⟨⟨Z654,(R Z5526 u29 29),Z654,Z654⟩,⟨Z1954,Z6620,Z1954,Z1954⟩,⟨(R Z2740 u61 61),Z7273,(R Z2740 u61 61),(R Z2740 u61 61)⟩,(R Z4197 u29 29)⟩,⟨⟨(R u90 Z910 90),(R Z5711 u106 106),(R u90 Z910 90),(R u90 Z910 90)⟩,⟨(R (R Z2131 u106 106) u107 107),(R (R Z6804 u52 52) u68 68),(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,⟨(R (R Z3094 u28 28) u64 64),Z7547,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩,Z4627⟩⟩,⟨⟨⟨(R u20 Z160 20),(R Z5047 u117 117),(R u20 Z160 20),(R u20 Z160 20)⟩,⟨(R (R (R Z1496 u89 89) u94 94) u95 95),Z5942,(R (R (R Z1496 u89 89) u94 94) u95 95),(R (R (R Z1496 u89 89) u94 94) u95 95)⟩,⟨Z2402,Z6939,Z2402,Z2402⟩,⟨Z3530,(R Z7813 u52 52),Z3530,Z3530⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z5425 u27 27) u29 29),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1829,Z6272,Z1829,Z1829⟩,⟨Z2590,(R Z7133 u28 28),Z2590,Z2590⟩,Z3823⟩,⟨⟨Z696,(R Z5559 u29 29),Z696,Z696⟩,⟨Z1976,(R Z6701 u52 52),Z1976,Z1976⟩,⟨(R u126 Z2815 126),(R Z7333 u28 28),(R u126 Z2815 126),(R u126 Z2815 126)⟩,(R (R Z4334 u27 27) u107 107)⟩,⟨⟨Z1023,(R Z5734 u117 117),Z1023,Z1023⟩,⟨Z2243,(R (R Z6836 u24 24) u68 68),Z2243,Z2243⟩,⟨(R Z3123 u122 122),(R Z7625 u52 52),(R Z3123 u122 122),(R Z3123 u122 122)⟩,Z4704⟩⟩,⟨⟨⟨Z272,(R Z5229 u29 29),Z272,Z272⟩,⟨(R u65 Z1700 65),(R Z6012 u68 68),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2459,(R Z6985 u24 24),Z2459,Z2459⟩,Z3651⟩,⟨⟨(R (R Z544 u76 76) u107 107),(R Z5457 u27 27),(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨(R Z1867 u68 68),Z6397,(R Z1867 u68 68),(R Z1867 u68 68)⟩,⟨(R Z2634 u52 52),(R Z7191 u24 24),(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3864⟩,⟨⟨(R u32 (R u12 Z775 12) 32),Z5655,(R u32 (R u12 Z775 12) 32),(R u32 (R u12 Z775 12) 32)⟩,⟨(R u71 Z2016 71),(R (R Z6737 u24 24) u68 68),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R u56 (R (R Z2900 u24 24) u52 52) 56) u64 64),(R Z7409 u52 52),(R (R u56 (R (R Z2900 u24 24) u52 52) 56) u64 64),(R (R u56 (R (R Z2900 u24 24) u52 52) 56) u64 64)⟩,(R (R Z4407 u29 29) u117 117)⟩,⟨⟨(R Z1098 u24 24),(R Z5763 u106 106),(R Z1098 u24 24),(R Z1098 u24 24)⟩,⟨Z2259,(R Z6865 u68 68),Z2259,Z2259⟩,⟨(R u63 (R u31 Z3231 31) 63),(R (R Z7696 u24 24) u28 28),(R u63 (R u31 Z3231 31) 63),(R u63 (R u31 Z3231 31) 63)⟩,(R (R Z4957 u27 27) u107 107)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29478 ok29478)
