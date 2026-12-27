import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
private def s34912 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 85771235524636) (lf 792714904183635988) (lf 90117)) (node (lf 1008911880453079196) (lf 900819985864507416) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 120410282221763) (lf 112163072344128) (lf 120410282221763) (lf 120410282221763)) (node (lf 1076488969238724782) (lf 128658297159782) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 1206973497100812292) (lf 136350985551883) (lf 792721499508572192) (lf 1206973497100812292)) (node (lf 102816082665643) (lf 900805692213231644) (lf 102816082665643) (lf 102816082665643)) (node (lf 6107586579) (lf 125357210992692) (lf 6107586579) (lf 6107586579)) (node (lf 3482023) (lf 134701986119728) (lf 3482023) (lf 3482023))) (node (node (lf 14161207443) (lf 900825487919087680) (lf 1044949475108126800) (lf 14161207443)) (node (lf 12550856883) (lf 128656551936028) (lf 12550856883) (lf 12550856883)) (node (lf 15101305037) (lf 1026937275487518774) (lf 15101305037) (lf 15101305037)) (node (lf 3522869) (lf 936838891574001700) (lf 3522869) (lf 3522869))) (node (node (lf 10477894764999764770828) (lf 126459139154022) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 141300197695665) (lf 1008911876090232872) (lf 141300197695665) (lf 141300197695665)) (node (lf 1892455) (lf 128656552230976) (lf 1892455) (lf 1892455)) (node (lf 3440993) (lf 7674539165976971395084) (lf 3440993) (lf 3440993)))) (node (node (node (lf 1335431) (lf 1116978478555529244) (lf 7453178242589612261398) (lf 1335431)) (node (lf 11476983971) (lf 1116994970222805016) (lf 11476983971) (lf 11476983971)) (node (lf 114362968260748) (lf 123158993928288) (lf 114362968260748) (lf 114362968260748)) (node (lf 2007267) (lf 1026943874973302874) (lf 2007267) (lf 2007267))) (node (node (lf 385035) (lf 119852807651339) (lf 7674638258362913259556) (lf 385035)) (node (lf 103915460059301) (lf 125355869569052) (lf 103915460059301) (lf 103915460059301)) (node (lf 134155184283858) (lf 126457528238132) (lf 134155184283858) (lf 134155184283858)) (node (lf 3195157) (lf 747674513084563468) (lf 3195157) (lf 3195157))) (node (node (lf 83418980732527781374738436) (lf 954873077803057163) (lf 1044949469739221060) (lf 83418980732527781374738436)) (node (lf 101717107957911) (lf 1035953269090598940) (lf 101717107957911) (lf 101717107957911)) (node (lf 1843423) (lf 7379562422871689527354) (lf 1843423) (lf 1843423)) (node (lf 3408193) (lf 909823890879496240) (lf 3408193) (lf 3408193))) (node (node (lf 103914386137229) (lf 864776894657298456) (lf 103914386137229) (lf 103914386137229)) (node (lf 15235342531) (lf 136353133035560) (lf 15235342531) (lf 15235342531)) (node (lf 131407143526599) (lf 9150593972437638709312) (lf 131407143526599) (lf 131407143526599)) (node (lf 3424633) (lf 936849886958714892) (lf 3424633) (lf 3424633)))) (node (node (node (lf 9463472261) (lf 119855827861544) (lf 7453205266386399789082) (lf 9463472261)) (node (lf 1368103) (lf 116561923440664) (lf 1368103) (lf 1368103)) (node (lf 14027448519) (lf 1035951071141085280) (lf 14027448519) (lf 14027448519)) (node (lf 206716307161176) (lf 1117021365884354662) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 1433759) (lf 900819990360948790) (lf 891813892429758502) (lf 1433759)) (node (lf 4228243499) (lf 7084369465202851627036) (lf 4228243499) (lf 4228243499)) (node (lf 66526426865737) (lf 128657893621812) (lf 66526426865737) (lf 66526426865737)) (node (lf 3244315) (lf 1044916486538067988) (lf 3244315) (lf 3244315))) (node (node (lf 819742003734659206) (lf 15705145355) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 34638576050203) (lf 100059182432296) (lf 34638576050203) (lf 34638576050203)) (node (lf 1585320401457250336) (lf 981896881435787322) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3293511) (lf 127552476479556) (lf 3293511) (lf 3293511))) (node (node (lf 6375596055) (lf 13690535960) (lf 6375596055) (lf 6375596055)) (node (lf 13893181639) (lf 136354743648296) (lf 13893181639) (lf 13893181639)) (node (lf 8121032777) (lf 1053958874459701320) (lf 8121032777) (lf 8121032777)) (node (lf 3489857543) (lf 6125012668180596998164) (lf 3489857543) (lf 3489857543)))) (node (node (node (lf 79174032212100) (lf 105564659515403) (lf 7453277323980437848090) (lf 79174032212100)) (node (lf 1035927981531652230) (lf 128657490919448) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 123709085573325) (lf 1116992771199516724) (lf 123709085573325) (lf 123709085573325)) (node (lf 2097390) (lf 1103475376589717516) (lf 2097390) (lf 2097390))) (node (node (lf 11879456905) (lf 112162668757003) (lf 101166881636400) (lf 11879456905)) (node (lf 4362477609) (lf 7379562406379015110684) (lf 4362477609) (lf 4362477609)) (node (lf 12765570287405265141786) (lf 8043645207327418089526) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3227943) (lf 738678308946083872) (lf 3227943) (lf 3227943))) (node (node (lf 102815008792731) (lf 125358956036107) (lf 102815008792731) (lf 102815008792731)) (node (lf 864795044787617948) (lf 954863182198259752) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 6913024035) (lf 9150593969139103825978) (lf 6913024035) (lf 6913024035)) (node (lf 3539285) (lf 666609714825691148) (lf 3539285) (lf 3539285))) (node (node (lf 53330676293661) (lf 15302230040) (lf 53330676293661) (lf 53330676293661)) (node (lf 57730333810761) (lf 112162401255478) (lf 57730333810761) (lf 57730333810761)) (node (lf 131407411765419) (lf 1008922878454530132) (lf 131407411765419) (lf 131407411765419)) (node (lf 119855827861528) (lf 720657310145576980) (lf 119855827861528) (lf 119855827861528))))) (node (node (node (node (lf 286731) (lf 837755301926486044) (lf 81368424366100) (lf 286731)) (node (lf 1335331) (lf 1008906378532012056) (lf 1335331) (lf 1335331)) (node (lf 129207314800843) (lf 125357211877440) (lf 129207314800843) (lf 129207314800843)) (node (lf 7449747505) (lf 1026940576035717204) (lf 7449747505) (lf 7449747505))) (node (node (lf 95118293049477) (lf 102263641554996) (lf 792721501253402656) (lf 95118293049477)) (node (lf 129205167038635) (lf 125354794876956) (lf 129205167038635) (lf 129205167038635)) (node (lf 14295916691) (lf 112163608395828) (lf 14295916691) (lf 14295916691)) (node (lf 3178765) (lf 16443179076) (lf 3178765) (lf 3178765))) (node (node (lf 1220629) (lf 981890277923356683) (lf 108856349327422) (lf 1220629)) (node (lf 12550824083) (lf 1026937273742688284) (lf 12550824083) (lf 12550824083)) (node (lf 14832738461) (lf 8265123229802647207990) (lf 14832738461) (lf 14832738461)) (node (lf 3522871) (lf 101166210940966) (lf 3522871) (lf 3522871))) (node (node (lf 1279039888305586188) (lf 136354743804024) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 1153027620096901280) (lf 954873077803057192) (lf 1153027620096901280) (lf 1153027620096901280)) (node (lf 65428391780423) (lf 1026937276158607424) (lf 65428391780423) (lf 65428391780423)) (node (lf 3359079) (lf 828750301761896460) (lf 3359079) (lf 3359079)))) (node (node (node (lf 1597579) (lf 11543863336) (lf 792716002353086486) (lf 1597579)) (node (lf 15235113123) (lf 1008911876090232856) (lf 15235113123) (lf 15235113123)) (node (lf 1695823) (lf 136353133461624) (lf 1695823) (lf 1695823)) (node (lf 1859763) (lf 1035953273251348570) (lf 1859763) (lf 1859763))) (node (node (lf 81605370723245044590002182) (lf 15301246987) (lf 8560226089090658467876) (lf 81605370723245044590002182)) (node (lf 103915460010125) (lf 837755296490618908) (lf 103915460010125) (lf 103915460010125)) (node (lf 14967005383) (lf 1008922871206674484) (lf 14967005383) (lf 14967005383)) (node (lf 3162391) (lf 720657313366802452) (lf 3162391) (lf 3162391))) (node (node (lf 954848892909928580) (lf 1008916274136809483) (lf 8560226107782356140102) (lf 954848892909928580)) (node (lf 101167352135830) (lf 1117021360918298652) (lf 101167352135830) (lf 101167352135830)) (node (lf 14967070927) (lf 8265006138411358617658) (lf 14967070927) (lf 14967070927)) (node (lf 3522881) (lf 1071953477465129008) (lf 3522881) (lf 3522881))) (node (node (lf 8117414157133615939724) (lf 981870486713761816) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 46734143692867) (lf 1035944469373550632) (lf 46734143692867) (lf 46734143692867)) (node (lf 1071984270166999238) (lf 1117021363334217792) (lf 1071984270166999238) (lf 1071984270166999238)) (node (lf 3539321) (lf 1044912086343729164) (lf 3539321) (lf 3539321)))) (node (node (node (lf 11074117765) (lf 15301148683) (lf 6272640667264605274138) (lf 11074117765)) (node (lf 56628003282983) (lf 126457528238104) (lf 56628003282983) (lf 56628003282983)) (node (lf 14966972619) (lf 136354744074360) (lf 14966972619) (lf 14966972619)) (node (lf 140754200461496) (lf 134701181370404) (lf 140754200461496) (lf 140754200461496))) (node (node (lf 1187857) (lf 1008906381149601846) (lf 999900283486847014) (lf 1187857)) (node (lf 7449600047) (lf 1026920781068025884) (lf 7449600047) (lf 7449600047)) (node (lf 53332287234073) (lf 136354743648308) (lf 53332287234073) (lf 53332287234073)) (node (lf 3391773) (lf 747680010642702358) (lf 3391773) (lf 3391773))) (node (node (lf 48930482233365) (lf 1008922873824018516) (lf 48930482233365) (lf 48930482233365)) (node (lf 102816351084699) (lf 13690634280) (lf 102816351084699) (lf 102816351084699)) (node (lf 141302345490641) (lf 1117004870257147962) (lf 141302345490641) (lf 141302345490641)) (node (lf 3195211) (lf 936859782294929482) (lf 3195211) (lf 3195211))) (node (node (lf 14966595743) (lf 15301148696) (lf 14966595743) (lf 14966595743)) (node (lf 15503843527) (lf 102266124582964) (lf 15503843527) (lf 15503843527)) (node (lf 136904835916005) (lf 8486484168583169130568) (lf 136904835916005) (lf 136904835916005)) (node (lf 100064618266648) (lf 7305604288900155785236) (lf 100064618266648) (lf 100064618266648)))) (node (node (node (lf 1138699) (lf 13691617291) (lf 909811792090742810) (lf 1138699)) (node (lf 57727649128487) (lf 128657893621784) (lf 57727649128487) (lf 57727649128487)) (node (lf 123709085556881) (lf 954865381221548084) (lf 123709085556881) (lf 123709085556881)) (node (lf 2105569) (lf 1103509461987557396) (lf 2105569) (lf 2105569))) (node (node (lf 14027202705) (lf 981886979388424203) (lf 8560181059691454447664) (lf 14027202705)) (node (lf 864788446912544912) (lf 1026926278626246684) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 122610245001371) (lf 7822320307239519846454) (lf 122610245001371) (lf 122610245001371)) (node (lf 3457321) (lf 87970057535520) (lf 3457321) (lf 3457321))) (node (node (lf 120409073885339) (lf 1117012562409111563) (lf 120409073885339) (lf 120409073885339)) (node (lf 34638576148527) (lf 1035927976698888232) (lf 34638576148527) (lf 34638576148527)) (node (lf 15369789603) (lf 918844288031850560) (lf 15369789603) (lf 15369789603)) (node (lf 3277145) (lf 7674512144379207122956) (lf 3277145) (lf 3277145))) (node (node (lf 87046200935750735069642768) (lf 102258474123288) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 128106595147913) (lf 1035927981396901942) (lf 128106595147913) (lf 128106595147913)) (node (lf 130857655943338) (lf 1117009269511618644) (lf 130857655943338) (lf 130857655943338)) (node (lf 123154362794008) (lf 738671708655091732) (lf 123154362794008) (lf 123154362794008))))) (node (node (node (node (lf 548899) (lf 954848892238331932) (lf 1044916484390240276) (lf 548899)) (node (lf 3422871587) (lf 900822184887795736) (lf 3422871587) (lf 3422871587)) (node (lf 8634058124478226456714) (lf 981894681473007688) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 7047094321) (lf 1053965472334872660) (lf 7047094321) (lf 7047094321))) (node (node (lf 6346382602072256233604) (lf 105562444922932) (lf 1044936279357980704) (lf 6346382602072256233604)) (node (lf 6862972516324592599178) (lf 94568469397532) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 14698569923) (lf 125357747929140) (lf 14698569923) (lf 14698569923)) (node (lf 3326221) (lf 134705745166440) (lf 3326221) (lf 3326221))) (node (node (lf 29139004497941) (lf 125357210992651) (lf 108857557303358) (lf 29139004497941)) (node (lf 1387137825643986964) (lf 8265123215508996046876) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 53332690034719) (lf 9150566945342316298294) (lf 53332690034719) (lf 53332690034719)) (node (lf 3506491) (lf 91268592631846) (lf 3506491) (lf 3506491))) (node (node (lf 86322065875085) (lf 1117019160754192486) (lf 86322065875085) (lf 86322065875085)) (node (lf 1597507) (lf 1035937872303685672) (lf 1597507) (lf 1597507)) (node (lf 108203214755541699262988326) (lf 8265123235300205346880) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3408241) (lf 7453205258689818394636) (lf 3408241) (lf 3408241)))) (node (node (node (lf 7158066364012550996100) (lf 100059182333963) (lf 82469278171158) (lf 7158066364012550996100)) (node (lf 29139809902597) (lf 112163608395800) (lf 29139809902597) (lf 29139809902597)) (node (lf 7449747535) (lf 128657088938068) (lf 7449747535) (lf 7449747535)) (node (lf 2007269) (lf 1117021365079048282) (lf 2007269) (lf 2007269))) (node (node (lf 1433745) (lf 15703900167) (lf 828759099599880230) (lf 1433745)) (node (lf 846771849111306380) (lf 954848888547082268) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 14899888326) (lf 1117009263874179124) (lf 14899888326) (lf 14899888326)) (node (lf 3293463) (lf 792714907404861460) (lf 3293463) (lf 3293463))) (node (node (lf 116558702747780) (lf 1117002668079775816) (lf 116558702747780) (lf 116558702747780)) (node (lf 136902151184567) (lf 109962706092072) (lf 136902151184567) (lf 136902151184567)) (node (lf 1826975) (lf 7822320309438543102010) (lf 1826975) (lf 1826975)) (node (lf 3227973) (lf 114361558433872) (lf 3227973) (lf 3227973))) (node (node (lf 2214846491) (lf 128653329661976) (lf 2214846491) (lf 2214846491)) (node (lf 1459212463588810756) (lf 125358956036136) (lf 1459212463588810756) (lf 1459212463588810756)) (node (lf 1071983720075411622) (lf 125358017413192) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3383707) (lf 1044912086343942156) (lf 3383707) (lf 3383707)))) (node (node (node (lf 188423) (lf 136348502523944) (lf 7674593216869081333786) (lf 188423)) (node (lf 88859811120685952419553286) (lf 1008922871206674456) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 16040845519) (lf 864791188308672564) (lf 16040845519) (lf 16040845519)) (node (lf 2105565) (lf 16443179144) (lf 2105565) (lf 2105565))) (node (node (lf 3288604689) (lf 125356540518454) (lf 1044926379994890278) (lf 3288604689)) (node (lf 11745452199) (lf 7379535384781250838556) (lf 11745452199) (lf 11745452199)) (node (lf 12691900403601361141784) (lf 7379535399074901999670) (lf 12691900403601361141784) (lf 12691900403601361141784)) (node (lf 3178785) (lf 82472499396630) (lf 3178785) (lf 3178785))) (node (node (lf 1261056276323049492) (lf 1035944471588290644) (lf 1261056276323049492) (lf 1261056276323049492)) (node (lf 846779546229620890) (lf 15301247016) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 141302345375905) (lf 8486457139288823463994) (lf 141302345375905) (lf 141302345375905)) (node (lf 3211601) (lf 5534689831825006821388) (lf 3211601) (lf 3211601))) (node (node (lf 999887088878043286) (lf 11543150616) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 48933166964805) (lf 116559775957044) (lf 48933166964805) (lf 48933166964805)) (node (lf 1117020816129425608) (lf 8486511190180933402696) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 109960491499544) (lf 6125039689778361270292) (lf 109960491499544) (lf 109960491499544)))) (node (node (node (lf 614411) (lf 119858310889483) (lf 738678303980027936) (lf 614411)) (node (lf 1333122667058085924) (lf 136354743648280) (lf 1333122667058085924) (lf 1333122667058085924)) (node (lf 941365585509941392) (lf 1035930175722176564) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 17248821441) (lf 1103509462792863776) (lf 17248821441) (lf 17248821441))) (node (node (lf 1812111379) (lf 125356808290315) (lf 12348588094) (lf 1812111379)) (node (lf 105564995944592) (lf 918844285615931420) (lf 105564995944592) (lf 105564995944592)) (node (lf 999920078253801626) (lf 1053952276181876790) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3260715) (lf 936836692550746144) (lf 3260715) (lf 3260715))) (node (node (lf 8043618172539944263818) (lf 125359359090784) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 1581121) (lf 981886979388424232) (lf 1581121) (lf 1581121)) (node (lf 15772442819) (lf 1026930679088742464) (lf 15772442819) (lf 15772442819)) (node (lf 3490139) (lf 8781316788803793485836) (lf 3490139) (lf 3490139))) (node (node (lf 123705863954589) (lf 116553870114840) (lf 123705863954589) (lf 123705863954589)) (node (lf 1044949476249747592) (lf 112162669690938) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 7449927759) (lf 128657491853402) (lf 7449927759) (lf 7449927759)) (node (lf 126450682494987) (lf 7305658332095684329492) (lf 126450682494987) (lf 126450682494987))))) (node (node (node (node (lf 1204357) (lf 1008892084880637963) (lf 8191291198819703324692) (lf 1204357)) (node (lf 11208532131) (lf 1008908577555300376) (lf 11208532131) (lf 11208532131)) (node (lf 114912724082829) (lf 128656283631688) (lf 114912724082829) (lf 114912724082829)) (node (lf 811091) (lf 1117018066141511764) (lf 811091) (lf 811091))) (node (node (lf 139271) (lf 116557292929076) (lf 1044923081460219936) (lf 139271)) (node (lf 8633913991695749628042) (lf 112161730035740) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1531272257522516036) (lf 116561923440692) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 3260687) (lf 666609719791747084) (lf 3260687) (lf 3260687))) (node (node (lf 46731190509573) (lf 1116998268757737483) (lf 936857579513495620) (lf 46731190509573)) (node (lf 11437512784544503578662) (lf 1026943870812553244) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1576312102422429726) (lf 1035953270835429430) (lf 1576312102422429726) (lf 1576312102422429726)) (node (lf 3277119) (lf 101166882029616) (lf 3277119) (lf 3277119))) (node (node (lf 88521223348365) (lf 94568469200920) (lf 88521223348365) (lf 88521223348365)) (node (lf 5033746499) (lf 119860458373160) (lf 5033746499) (lf 5033746499)) (node (lf 128108608643239) (lf 9150566950839874437184) (lf 128108608643239) (lf 128108608643239)) (node (lf 3391859) (lf 8560036924712169029644) (lf 3391859) (lf 3391859)))) (node (node (node (lf 4630618117) (lf 109960223064104) (lf 828750302701420570) (lf 4630618117)) (node (lf 94569074278532) (lf 125357747929112) (lf 94569074278532) (lf 94569074278532)) (node (lf 6375989319) (lf 1035947772606201946) (lf 6375989319) (lf 6375989319)) (node (lf 7986798647) (lf 9150621011627589025888) (lf 7986798647) (lf 7986798647))) (node (node (lf 1695883) (lf 837769590141796363) (lf 8560081975002093977638) (lf 1695883)) (node (lf 3288719399) (lf 1035913683047710748) (lf 3288719399) (lf 3288719399)) (node (lf 122059885166742) (lf 128657490919476) (lf 122059885166742) (lf 122059885166742)) (node (lf 3490073) (lf 891794099207192596) (lf 3490073) (lf 3490073))) (node (node (lf 10256632915856673923078) (lf 119860458373131) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 136352328261814) (lf 123156845821992) (lf 136352328261814) (lf 136352328261814)) (node (lf 53332689952801) (lf 8486403096093294919738) (lf 53332689952801) (lf 53332689952801)) (node (lf 3162439) (lf 127552476479550) (lf 3162439) (lf 3162439))) (node (node (lf 2080595991) (lf 100059182333976) (lf 2080595991) (lf 2080595991)) (node (lf 12027736542807803314182) (lf 1035951066443415592) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 7047274537) (lf 8043735289215570313288) (lf 7047274537) (lf 7047274537)) (node (lf 85771235328024) (lf 6272568606372032331796) (lf 85771235328024) (lf 85771235328024)))) (node (node (node (lf 1237127) (lf 100067101990966) (lf 765696603612069914) (lf 1237127)) (node (lf 127005875364007) (lf 1117009263874179096) (lf 127005875364007) (lf 127005875364007)) (node (lf 6510223433) (lf 981884780365135924) (lf 6510223433) (lf 6510223433)) (node (lf 1810621) (lf 16442785880) (lf 1810621) (lf 1810621))) (node (node (lf 10805715085) (lf 128655075401782) (lf 101166478983210) (lf 10805715085)) (node (lf 1450033) (lf 8264979100320919928860) (lf 1450033) (lf 1450033)) (node (lf 1558297154224275530) (lf 8264979114614571089974) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3178789) (lf 747682209665957914) (lf 3178789) (lf 3178789))) (node (node (lf 50031738724379) (lf 1117009264881107028) (lf 50031738724379) (lf 50031738724379)) (node (lf 12685107357) (lf 837769590141796392) (lf 12685107357) (lf 12685107357)) (node (lf 1153045214564843680) (lf 9150566947541339553850) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3391829) (lf 6124985642184786214924) (lf 3391829) (lf 3391829))) (node (node (lf 18143888220177) (lf 13691617304) (lf 18143888220177) (lf 18143888220177)) (node (lf 57730333745223) (lf 126455380754484) (lf 57730333745223) (lf 57730333745223)) (node (lf 136355080093896) (lf 128658162909256) (lf 136355080093896) (lf 136355080093896)) (node (lf 116553869885447) (lf 720657308400746516) (lf 116553869885447) (lf 116553869885447)))) (node (node (node (lf 1663115) (lf 123156846174304) (lf 828753601639006240) (lf 1663115)) (node (lf 10994520702000933650442) (lf 85765396955164) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 1728595) (lf 112163071459380) (lf 1728595) (lf 1728595)) (node (lf 3252619) (lf 1103509463195516966) (lf 3252619) (lf 3252619))) (node (node (lf 12013707411) (lf 128655343837242) (lf 127555697705022) (lf 12013707411)) (node (lf 3557187619) (lf 1026930676672823324) (lf 3557187619) (lf 3557187619)) (node (lf 14832853205) (lf 125358017265718) (lf 14832853205) (lf 14832853205)) (node (lf 3391797) (lf 792723703497883684) (lf 3391797) (lf 3391797))) (node (node (lf 18143888236565) (lf 128657893621771) (lf 18143888236565) (lf 18143888236565)) (node (lf 175926222913568) (lf 900825483422728232) (lf 175926222913568) (lf 175926222913568)) (node (lf 134155989721314) (lf 954875284074168384) (lf 134155989721314) (lf 134155989721314)) (node (lf 3277151) (lf 693631312589963276) (lf 3277151) (lf 3277151))) (node (node (lf 123708011454621) (lf 126450682724376) (lf 123708011454621) (lf 123708011454621)) (node (lf 1663051) (lf 125356809224250) (lf 1663051) (lf 1663051)) (node (lf 16040943823) (lf 1117015866581385312) (lf 16040943823) (lf 16040943823)) (node (lf 136348770959384) (lf 828759098391920660) (lf 136348770959384) (lf 136348770959384)))))) (node (node (node (node (node (lf 548869) (lf 819740903416971292) (lf 101165002375188) (lf 548869)) (node (lf 8265006124671624773776) (lf 112162400288792) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 129206375243971) (lf 954868685662224448) (lf 129206375243971) (lf 129206375243971)) (node (lf 909361) (lf 1117019165116268646) (lf 909361) (lf 909361))) (node (node (lf 95118293082253) (lf 136350985707640) (lf 792721499911225376) (lf 95118293082253)) (node (lf 129204361732267) (lf 954848888546983964) (lf 129204361732267) (lf 129204361732267)) (node (lf 1745107) (lf 1035933474257109044) (lf 1745107) (lf 1745107)) (node (lf 3514795) (lf 1103490772168654896) (lf 3514795) (lf 3514795))) (node (node (lf 12013756563) (lf 112163071459339) (lf 127555697705048) (lf 12013756563)) (node (lf 12282388643) (lf 1117004868243882012) (lf 12282388643) (lf 12282388643)) (node (lf 15101304989) (lf 8486457137089800208438) (lf 15101304989) (lf 15101304989)) (node (lf 3359031) (lf 90169081004068) (lf 3359031) (lf 3359031))) (node (node (lf 1279039888305635348) (lf 15705341963) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 141300197695649) (lf 1035933474257109032) (lf 141300197695649) (lf 141300197695649)) (node (lf 61029942616135) (lf 1117004870659801152) (lf 61029942616135) (lf 61029942616135)) (node (lf 3490145) (lf 693631314334793740) (lf 3490145) (lf 3490145)))) (node (node (node (lf 1597575) (lf 1116978477548142603) (lf 7674566193072293806102) (lf 1597575)) (node (lf 12013854883) (lf 900825483422728216) (lf 12013854883) (lf 12013854883)) (node (lf 990906280989769868) (lf 15302492332) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 2007251) (lf 8486511200076538052698) (lf 2007251) (lf 2007251))) (node (node (lf 647179) (lf 119856096297012) (lf 1044936279626416164) (lf 647179)) (node (lf 95119232770189) (lf 128654404452380) (lf 95119232770189) (lf 95119232770189)) (node (lf 134154714497172) (lf 15705145396) (lf 134154714497172) (lf 134154714497172)) (node (lf 3227925) (lf 936825697434468364) (lf 3227925) (lf 3227925))) (node (node (lf 117108525670547) (lf 981894679258415176) (lf 122052099637316) (lf 117108525670547)) (node (lf 101717107859607) (lf 128658162548764) (lf 101717107859607) (lf 101717107859607)) (node (lf 15101321375) (lf 918839889582620730) (lf 15101321375) (lf 15101321375)) (node (lf 3440961) (lf 936845488643768368) (lf 3440961) (lf 3440961))) (node (node (lf 6936696433977169445004) (lf 900805692213133336) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 14161633475) (lf 981901273039798312) (lf 14161633475) (lf 14161633475)) (node (lf 131407143526567) (lf 128658162843712) (lf 131407143526567) (lf 131407143526567)) (node (lf 3449251) (lf 101164465717260) (lf 3449251) (lf 3449251)))) (node (node (node (lf 10000343173) (lf 123151745089543) (lf 7674566195271317061658) (lf 10000343173)) (node (lf 30239321546787) (lf 119860458373144) (lf 30239321546787) (lf 30239321546787)) (node (lf 14966989007) (lf 128657894244448) (lf 14966989007) (lf 14966989007)) (node (lf 206716307046488) (lf 134699570757644) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 1695903) (lf 954863185621057590) (lf 909828290939273254) (lf 1695903)) (node (lf 7449468971) (lf 7379517370382741323804) (lf 7449468971) (lf 7449468971)) (node (lf 48933972287513) (lf 1117015860944044084) (lf 48933972287513) (lf 48933972287513)) (node (lf 3277083) (lf 1071938084302340116) (lf 3277083) (lf 3277083))) (node (node (lf 18143619768341) (lf 15705145483) (lf 18143619768341) (lf 18143619768341)) (node (lf 1414164371814629418) (lf 102258474123304) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 1585320401054597152) (lf 1008918479200059450) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3342663) (lf 936857583271673926) (lf 3342663) (lf 3342663))) (node (node (lf 6375858207) (lf 116553870016536) (lf 6375858207) (lf 6375858207)) (node (lf 15503794375) (lf 128658296324136) (lf 15503794375) (lf 15503794375)) (node (lf 8121032745) (lf 9150539933640156676168) (lf 8121032745) (lf 8121032745)) (node (lf 9060122648) (lf 828747003763834900) (lf 9060122648) (lf 9060122648)))) (node (node (node (lf 900799099506311300) (lf 109962706608200) (lf 936849887898239002) (lf 900799099506311300)) (node (lf 8486322024707295297670) (lf 1117012562409111576) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 123709085573321) (lf 864793387331960884) (lf 123709085573321) (lf 123709085573321)) (node (lf 2097374) (lf 134702523580428) (lf 2097374) (lf 2097374))) (node (node (lf 14026940553) (lf 954865384644313146) (lf 1044936280431722544) (lf 14026940553)) (node (lf 11215908654132681310224) (lf 7822284264148849655836) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 122610379350171) (lf 8486367065097252634678) (lf 122610379350171) (lf 122610379350171)) (node (lf 3260711) (lf 747685508200841248) (lf 3260711) (lf 3260711))) (node (node (lf 120407194837147) (lf 1035947767908483083) (lf 120407194837147) (lf 120407194837147)) (node (lf 35738356244535) (lf 981884780365135912) (lf 35738356244535) (lf 35738356244535)) (node (lf 15504023779) (lf 1117018064396681274) (lf 15504023779) (lf 15504023779)) (node (lf 3178841) (lf 666609715228344332) (lf 3178841) (lf 3178841))) (node (node (lf 53330676293657) (lf 15704883224) (lf 53330676293657) (lf 53330676293657)) (node (lf 12101532535098593321030) (lf 954863188104085558) (lf 12101532535098593321030) (lf 12101532535098593321030)) (node (lf 129207851638955) (lf 125358554316884) (lf 129207851638955) (lf 129207851638955)) (node (lf 119852807421963) (lf 738671706910261268) (lf 119852807421963) (lf 119852807421963))))) (node (node (node (node (lf 548875) (lf 112160655245323) (lf 891794094777942036) (lf 548875)) (node (lf 2617548835) (lf 125356539822104) (lf 2617548835) (lf 2617548835)) (node (lf 129207314768067) (lf 1116998272247857216) (lf 129207314768067) (lf 129207314768067)) (node (lf 860241) (lf 9150566961834990714964) (lf 860241) (lf 860241))) (node (node (lf 112710479093893) (lf 102258474123275) (lf 8560081971703559094304) (lf 112710479093893)) (node (lf 102816082649251) (lf 1035913683047612444) (lf 102816082649251) (lf 102816082649251)) (node (lf 1794259) (lf 954873077803057204) (lf 1794259) (lf 1794259)) (node (lf 3195149) (lf 134703463465030) (lf 3195149) (lf 3195149))) (node (node (lf 46730922074131) (lf 981890281211904064) (lf 114354578554942) (lf 46730922074131)) (node (lf 837769598262853778) (lf 8486457122796149047324) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 8265136760400524181660) (lf 1026940574022451254) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 3359035) (lf 91268592468006) (lf 3359035) (lf 3359035))) (node (node (lf 88521223397525) (lf 128658296324107) (lf 88521223397525) (lf 88521223397525)) (node (lf 1153027620096835744) (lf 981894675969933352) (lf 1153027620096835744) (lf 1153027620096835744)) (node (lf 61029808136231) (lf 8486457142587358347328) (lf 61029808136231) (lf 61029808136231)) (node (lf 3457383) (lf 720652910354235404) (lf 3457383) (lf 3457383)))) (node (node (node (lf 1335443) (lf 9060122664) (lf 7305703369191469744150) (lf 1335443)) (node (lf 8338730055520019054755) (lf 125357210992664) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 5436465227) (lf 981901278542774356) (lf 5436465227) (lf 5436465227)) (node (lf 1728691) (lf 128658163056730) (lf 1728691) (lf 1728691))) (node (node (lf 1187979) (lf 15301959732) (lf 1044925280483475492) (lf 1187979)) (node (lf 846773498580123812) (lf 864776894657495068) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 14967005335) (lf 125358553333812) (lf 14967005335) (lf 14967005335)) (node (lf 3211543) (lf 738671711876317204) (lf 3211543) (lf 3211543))) (node (node (lf 116558702747794) (lf 125357747929095) (lf 1044943972181147718) (lf 116558702747794)) (node (lf 828762948696850582) (lf 11543150632) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 1827035) (lf 1026926280639512634) (lf 1827035) (lf 1827035)) (node (lf 3547567) (lf 12349145150) (lf 3547567) (lf 3547567))) (node (node (lf 8117414155484147122316) (lf 1008892084880637976) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 11953868501719538221060) (lf 128657088217128) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 1071984270166999206) (lf 954875284611039304) (lf 1071984270166999206) (lf 1071984270166999206)) (node (lf 3187075) (lf 7674737324360576057356) (lf 3187075) (lf 3187075)))) (node (node (node (lf 11074183301) (lf 15301959720) (lf 828753601236353050) (lf 11074183301)) (node (lf 56628540153895) (lf 15705145368) (lf 56628540153895) (lf 56628540153895)) (node (lf 16040714443) (lf 1117019162968784998) (lf 16040714443) (lf 16040714443)) (node (lf 136905574121656) (lf 134701315588134) (lf 136905574121656) (lf 136905574121656))) (node (node (lf 2214731789) (lf 1008906381418037302) (lf 1044936279760633894) (lf 2214731789)) (node (lf 11879702699) (lf 1053942378832248860) (lf 11879702699) (lf 11879702699)) (node (lf 66526963769369) (lf 128658296324148) (lf 66526963769369) (lf 66526963769369)) (node (lf 3440925) (lf 765694409152217110) (lf 3440925) (lf 3440925))) (node (node (lf 1261025489527685140) (lf 1008922874092453972) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 103366643826858) (lf 116553870114856) (lf 103366643826858) (lf 103366643826858)) (node (lf 123710025113761) (lf 8043735281518988918842) (lf 123710025113761) (lf 123710025113761)) (node (lf 3244363) (lf 114358336815184) (lf 3244363) (lf 3244363))) (node (node (lf 10671579287) (lf 126450682626072) (lf 10671579287) (lf 10671579287)) (node (lf 8486430125394151096454) (lf 105564659515444) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 128108608659657) (lf 1053962172994633800) (lf 128108608659657) (lf 128108608659657)) (node (lf 100064886702104) (lf 7674539170375017906196) (lf 100064886702104) (lf 100064886702104)))) (node (node (node (lf 106507) (lf 13691617419) (lf 7453376403172240179226) (lf 106507)) (node (lf 57727649128485) (lf 1117015860944044056) (lf 57727649128485) (lf 57727649128485)) (node (lf 123709085524113) (lf 981886979388424244) (lf 123709085524113) (lf 123709085524113)) (node (lf 2105537) (lf 1103509462121775126) (lf 2105537) (lf 2105537))) (node (node (lf 7674638256168252833928) (lf 981886982677020730) (lf 8560226095687728234544) (lf 7674638256168252833928)) (node (lf 105564995961004) (lf 8486367050803601473564) (lf 105564995961004) (lf 105564995961004)) (node (lf 120410684874907) (lf 8043681236124437119030) (lf 120410684874907) (lf 120410684874907)) (node (lf 3162411) (lf 87970057584672) (lf 3162411) (lf 3162411))) (node (node (lf 120409073868947) (lf 1117012563684425818) (lf 120409073868947) (lf 120409073868947)) (node (lf 96111964126363120197550110) (lf 1116992771199516712) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 15772475619) (lf 7822320312737077985344) (lf 15772475619) (lf 15772475619)) (node (lf 3359067) (lf 666609716570521612) (lf 3359067) (lf 3359067))) (node (node (lf 87046201075363972919820304) (lf 105557411659800) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 128107132035209) (lf 128655075672118) (lf 128107132035209) (lf 128107132035209)) (node (lf 129207784521898) (lf 1008926176989413466) (lf 129207784521898) (lf 129207784521898)) (node (lf 15301926936) (lf 828753600833699860) (lf 15301926936) (lf 15301926936))))) (node (node (node (node (lf 77978150488493595035746308) (lf 981870486713761803) (lf 936830091722784788) (lf 77978150488493595035746308)) (node (lf 6644097059) (lf 112162668757016) (lf 6644097059) (lf 6644097059)) (node (lf 8634058123378647646346) (lf 1008916279237279816) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 1657385142991847472) (lf 9150593983432754987092) (lf 1657385142991847472) (lf 1657385142991847472))) (node (node (lf 7526974222789667537028) (lf 109960491499572) (lf 1071957877122252832) (lf 7526974222789667537028)) (node (lf 8633859947400709554314) (lf 819749700650844188) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 14698569875) (lf 1035937872303685684) (lf 14698569875) (lf 14698569875)) (node (lf 3162383) (lf 134705744511038) (lf 3162383) (lf 3162383))) (node (node (lf 46731190542357) (lf 1035933474257109003) (lf 114355115524158) (lf 46731190542357)) (node (lf 169328347742228) (lf 1026940572277620764) (lf 169328347742228) (lf 169328347742228)) (node (lf 1576312652513886286) (lf 1026943872557383734) (lf 1576312652513886286) (lf 1576312652513886286)) (node (lf 3522875) (lf 999890385868931110) (lf 3522875) (lf 3522875))) (node (node (lf 121506572230805) (lf 136355146301451) (lf 121506572230805) (lf 121506572230805)) (node (lf 4765294659) (lf 128656282812456) (lf 4765294659) (lf 4765294659)) (node (lf 108203214782563847118569510) (lf 1026940574693539904) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 3457393) (lf 7674566187574735667212) (lf 3457393) (lf 3457393)))) (node (node (node (lf 1089541) (lf 102258474024971) (lf 1044917583901868054) (lf 1089541)) (node (lf 1315073083908046852) (lf 954873077803057176) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 5302214727) (lf 1117009267364134996) (lf 5302214727) (lf 5302214727)) (node (lf 2007253) (lf 1035953273654001760) (lf 2007253) (lf 2007253))) (node (node (lf 1695889) (lf 15703900171) (lf 7305703377987562766374) (lf 1695889)) (node (lf 846773498580074636) (lf 981870486713958428) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 14899888278) (lf 1008926169741606964) (lf 14899888278) (lf 14899888278)) (node (lf 3326231) (lf 101165002981396) (lf 3326231) (lf 3326231))) (node (node (lf 1237015) (lf 116561923858516) (lf 1237015) (lf 1237015)) (node (lf 12886417590) (lf 13691617320) (lf 12886417590) (lf 12886417590)) (node (lf 1843297) (lf 8043681238323460374586) (lf 1843297) (lf 1843297)) (node (lf 3260741) (lf 12349145176) (lf 3260741) (lf 3260741))) (node (node (lf 2214846487) (lf 1116978477548142616) (lf 2214846487) (lf 2214846487)) (node (lf 1630279) (lf 1035947767908483112) (lf 1630279) (lf 1630279)) (node (lf 1908841) (lf 1035940077903855688) (lf 1908841) (lf 1908841)) (node (lf 126452897726475) (lf 5682272796012252938260) (lf 126452897726475) (lf 126452897726475)))) (node (node (node (lf 319495) (lf 11543150603) (lf 747682206444732442) (lf 319495)) (node (lf 88859811120685952352403462) (lf 125358553333784) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1712209) (lf 900819985864507444) (lf 1712209) (lf 1712209)) (node (lf 2105533) (lf 16442785860) (lf 2105533) (lf 2105533))) (node (node (lf 5436088337) (lf 1035927976698888203) (lf 936839987864404006) (lf 5436088337)) (node (lf 16040452267) (lf 918836589034422300) (lf 16040452267) (lf 16040452267)) (node (lf 12691900407449987383320) (lf 918836590779252790) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 3211553) (lf 82472499609622) (lf 3211553) (lf 3211553))) (node (node (lf 1269787) (lf 1035944469373550603) (lf 1269787) (lf 1269787)) (node (lf 102816283967642) (lf 126450682724392) (lf 102816283967642) (lf 102816283967642)) (node (lf 1153045214564942032) (lf 9150539925943575281722) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3244369) (lf 5682263784414951669772) (lf 3244369) (lf 3244369))) (node (node (lf 1318945) (lf 102266124582936) (lf 1318945) (lf 1318945)) (node (lf 57729259987013) (lf 119858310889524) (lf 57729259987013) (lf 57729259987013)) (node (lf 136355080093924) (lf 1053965471529566280) (lf 136355080093924) (lf 136355080093924)) (node (lf 13691314200) (lf 6272613642368306118676) (lf 13691314200) (lf 13691314200)))) (node (node (node (lf 1155211) (lf 119858311290970) (lf 738678304382681120) (lf 1155211)) (node (lf 1333122667527872550) (lf 1117019159478976536) (lf 1333122667527872550) (lf 1333122667527872550)) (node (lf 1008921229322190992) (lf 128655343173684) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 3162371) (lf 1103509463061299236) (lf 3162371) (lf 3162371))) (node (node (lf 1812127763) (lf 125356808953914) (lf 108863999754302) (lf 1812127763)) (node (lf 1466419) (lf 7822320292945868685340) (lf 1466419) (lf 1466419)) (node (lf 990912328639266970) (lf 9150485880549023481910) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3309867) (lf 87970057748512) (lf 3309867) (lf 3309867))) (node (node (lf 8043618171440365453450) (lf 1035951068658057312) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 35738356162593) (lf 1008908577555300392) (lf 35738356162593) (lf 35738356162593)) (node (lf 15772442787) (lf 8486403099391829803072) (lf 15772442787) (lf 15772442787)) (node (lf 3539291) (lf 6493929530858903093260) (lf 3539291) (lf 3539291))) (node (node (lf 123708011454623) (lf 119852807651352) (lf 123708011454623) (lf 123708011454623)) (node (lf 127556839325832) (lf 954865387127341114) (lf 127556839325832) (lf 127556839325832)) (node (lf 7449927727) (lf 1117012568046501978) (lf 7449927727) (lf 7449927727)) (node (lf 15704612888) (lf 7674593213570546450452) (lf 15704612888) (lf 15704612888))))) (node (node (node (node (lf 1335429) (lf 125354794778631) (lf 8560226080294565445652) (lf 1335429)) (node (lf 11476967587) (lf 125356808290328) (lf 11476967587) (lf 11476967587)) (node (lf 121509793849485) (lf 1117002670294368328) (lf 121509793849485) (lf 121509793849485)) (node (lf 811059) (lf 1053968770869805140) (lf 811059) (lf 811059))) (node (node (lf 253969) (lf 116553870114827) (lf 8560289137286418513952) (lf 253969)) (node (lf 97318390292645) (lf 954857689472204828) (lf 97318390292645) (lf 97318390292645)) (node (lf 1531272257522515988) (lf 119860458373172) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 3293455) (lf 693631317556019212) (lf 3293455) (lf 3293455))) (node (node (lf 46732801187861) (lf 112163608395783) (lf 108857557303364) (lf 46732801187861)) (node (lf 11437512784544503578646) (lf 8486511165991677591580) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 15101321435) (lf 1117018064128245814) (lf 15101321435) (lf 15101321435)) (node (lf 3309887) (lf 96766150557744) (lf 3309887) (lf 3309887))) (node (node (lf 121506840682645) (lf 85765396856856) (lf 121506840682645) (lf 121506840682645)) (node (lf 5570617411) (lf 123158993305640) (lf 5570617411) (lf 5570617411)) (node (lf 131407277777095) (lf 1026943873228472384) (lf 131407277777095) (lf 131407277777095)) (node (lf 3252619) (lf 7453250294686092181516) (lf 3252619) (lf 3252619)))) (node (node (node (lf 2483200005) (lf 109960491499560) (lf 720660606935629850) (lf 2483200005)) (node (lf 125355869642914) (lf 1035937872303685656) (lf 125355869642914) (lf 125355869642914)) (node (lf 7449731143) (lf 128657491591258) (lf 7449731143) (lf 7449731143)) (node (lf 2039929) (lf 1117021365481701472) (lf 2039929) (lf 2039929))) (node (node (lf 1302663) (lf 837769595577647158) (lf 8781442903887011250214) (lf 1302663)) (node (lf 4228259887) (lf 128653329858588) (lf 4228259887) (lf 4228259887)) (node (lf 53332287332425) (lf 1117012562409111604) (lf 53332287332425) (lf 53332287332425)) (node (lf 3522841) (lf 909808497716707348) (lf 3522841) (lf 3522841))) (node (node (lf 10256632915856606773254) (lf 15302492171) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 16644571321) (lf 15302230056) (lf 16644571321) (lf 16644571321)) (node (lf 53332287299617) (lf 1053952276450312250) (lf 53332287299617) (lf 53332287299617)) (node (lf 3211591) (lf 108860778528836) (lf 3211591) (lf 3211591))) (node (node (lf 4228112411) (lf 102258474024984) (lf 4228112411) (lf 4228112411)) (node (lf 12027736546106405347334) (lf 128657893621800) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 66527500755017) (lf 8265096218100487585864) (lf 66527500755017) (lf 66527500755017)) (node (lf 9060024344) (lf 828744804740546580) (lf 9060024344) (lf 9060024344)))) (node (node (node (lf 1368199) (lf 102266124582919) (lf 7305676349792728727578) (lf 1368199)) (node (lf 819750800901554310) (lf 1008926169741606936) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 6510223377) (lf 1008906378532012084) (lf 6510223377) (lf 6510223377)) (node (lf 140753864720572) (lf 134705744773224) (lf 140753864720572) (lf 140753864720572))) (node (node (lf 11879456909) (lf 1116992771199516683) (lf 1044936280029069354) (lf 11879456909)) (node (lf 35737416622121) (lf 1026922980091314204) (lf 35737416622121) (lf 35737416622121)) (node (lf 1558297154224275482) (lf 1026922981836144694) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3195173) (lf 765696608175472666) (lf 3195173) (lf 3195173))) (node (node (lf 85231410240267290920763402) (lf 1117009263874179083) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12953559213) (lf 864791188308672552) (lf 12953559213) (lf 12953559213)) (node (lf 1153045214430625952) (lf 1026943872825819194) (lf 1153045214430625952) (lf 1153045214430625952)) (node (lf 3424597) (lf 6272559594774731063308) (lf 3424597) (lf 3424597))) (node (node (lf 35736342732825) (lf 116559775957016) (lf 35736342732825) (lf 35736342732825)) (node (lf 48933703852101) (lf 15704883252) (lf 48933703852101) (lf 48933703852101)) (node (lf 136355080077512) (lf 1117018065336205384) (lf 136355080077512) (lf 136355080077512)) (node (lf 116557292929048) (lf 720657308803399700) (lf 116557292929048) (lf 116557292929048)))) (node (node (node (lf 1155085) (lf 15302230027) (lf 8560036935707285307424) (lf 1155085)) (node (lf 1342097980609806346) (lf 819740897712603164) (lf 1342097980609806346) (lf 1342097980609806346)) (node (lf 6107603027) (lf 954868679756480564) (lf 6107603027) (lf 6107603027)) (node (lf 3318163) (lf 1103478677137915946) (lf 3318163) (lf 3318163))) (node (node (lf 14161191059) (lf 1116994971229945914) (lf 127555697705028) (lf 14161191059)) (node (lf 3959873587) (lf 1053952274437046300) (lf 3959873587) (lf 3959873587)) (node (lf 14832853197) (lf 128656552149046) (lf 14832853197) (lf 14832853197)) (node (lf 3424565) (lf 101166076723236) (lf 3424565) (lf 3424565))) (node (node (lf 18143888236557) (lf 1117015861950873696) (lf 18143888236557) (lf 18143888236557)) (node (lf 106115557171377) (lf 112163071459368) (lf 106115557171377) (lf 106115557171377)) (node (lf 1099005867797004452) (lf 981896881838440512) (lf 1099005867797004452) (lf 1099005867797004452)) (node (lf 3318163) (lf 693631312992616460) (lf 3318163) (lf 3318163))) (node (node (lf 123708011454609) (lf 15703900184) (lf 123708011454609) (lf 123708011454609)) (node (lf 1486230763019452426) (lf 128655344107578) (lf 1486230763019452426) (lf 1486230763019452426)) (node (lf 16040943791) (lf 126459139686502) (lf 16040943791) (lf 16040943791)) (node (lf 94568469200907) (lf 792714902438805524) (lf 94568469200907) (lf 94568469200907)))))) (node (node (node (node (node (lf 155655) (lf 837755301658050588) (lf 936849887495585812) (lf 155655)) (node (lf 1008911880453079184) (lf 954863182198259736) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 129207314784459) (lf 981890283426496576) (lf 129207314784459) (lf 129207314784459)) (node (lf 7449944145) (lf 136355146989688) (lf 7449944145) (lf 7449944145))) (node (node (lf 112710479126669) (lf 100059182432267) (lf 7305703374689027883040) (lf 112710479126669)) (node (lf 102815948431523) (lf 981870486713860124) (lf 102815948431523) (lf 102815948431523)) (node (lf 14698586323) (lf 128655745876020) (lf 14698586323) (lf 14698586323)) (node (lf 3547567) (lf 1103496269726875696) (lf 3547567) (lf 3547567))) (node (node (lf 14161240211) (lf 954868683179196480) (lf 130854232637528) (lf 14161240211)) (node (lf 12282388627) (lf 8043735265026314502172) (lf 12282388627) (lf 12282388627)) (node (lf 14832804045) (lf 1053958873251741750) (lf 14832804045) (lf 14832804045)) (node (lf 3408183) (lf 1044925282631090212) (lf 3408183) (lf 3408183))) (node (node (lf 1279039888305635340) (lf 15705342091) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 869298094524989600) (lf 128655745876008) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 61029942616103) (lf 8043735284817523802176) (lf 61029942616103) (lf 61029942616103)) (node (lf 3514795) (lf 6051252709085342334988) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1204363) (lf 1116978478823964700) (lf 828753600967917590) (lf 1204363)) (node (lf 15235080355) (lf 954868679756480536) (lf 15235080355) (lf 15235080355)) (node (lf 120960038027404) (lf 126457528811622) (lf 120960038027404) (lf 120960038027404)) (node (lf 2007219) (lf 1053965472737525850) (lf 2007219) (lf 2007219))) (node (node (lf 647199) (lf 123154362794036) (lf 90165859565604) (lf 647199)) (node (lf 103915728511141) (lf 1116987276057837596) (lf 103915728511141) (lf 103915728511141)) (node (lf 1098999269653364884) (lf 136353133035572) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 3277077) (lf 675621317093015572) (lf 3277077) (lf 3277077))) (node (node (lf 117108525670533) (lf 1008916274136809479) (lf 127550328864836) (lf 117108525670533)) (node (lf 100617327796375) (lf 1117018062383415324) (lf 100617327796375) (lf 100617327796375)) (node (lf 15101321423) (lf 7822284280641524072506) (lf 15101321423) (lf 15101321423)) (node (lf 3473729) (lf 96766150770736) (lf 3473729) (lf 3473729))) (node (node (lf 8117288054694580748428) (lf 112160655245336) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 15235375299) (lf 1008922871206674472) (lf 15235375299) (lf 15235375299)) (node (lf 127008828350631) (lf 1117018064799334464) (lf 127008828350631) (lf 127008828350631)) (node (lf 3473785) (lf 1044936278015803404) (lf 3473785) (lf 3473785)))) (node (node (node (lf 11074084997) (lf 123154362794024) (lf 720660608680460314) (lf 11074084997)) (node (lf 56627600613411) (lf 123158993305624) (lf 56627600613411) (lf 56627600613411)) (node (lf 16040730831) (lf 1117015864433901664) (lf 16040730831) (lf 16040730831)) (node (lf 141303956185273) (lf 134700107628564) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 1695919) (lf 954863185889493046) (lf 936849888703545382) (lf 1695919)) (node (lf 4228243495) (lf 7822239228152575868956) (lf 4228243495) (lf 4228243495)) (node (lf 66526426865689) (lf 126459138850868) (lf 66526426865689) (lf 66526426865689)) (node (lf 3293467) (lf 720658412878430230) (lf 3293467) (lf 3293467))) (node (node (lf 48929945346069) (lf 136353133035531) (lf 48929945346069) (lf 48929945346069)) (node (lf 1414164371814629402) (lf 105557411659816) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 123710025212113) (lf 125358017298490) (lf 123710025212113) (lf 123710025212113)) (node (lf 3408201) (lf 108860778676294) (lf 3408201) (lf 3408201))) (node (node (lf 10805829787) (lf 119852807553048) (lf 10805829787) (lf 10805829787)) (node (lf 13893165251) (lf 136355146301480) (lf 13893165251) (lf 13893165251)) (node (lf 7047028777) (lf 8265123239698251857992) (lf 7047028777) (lf 7047028777)) (node (lf 3489857547) (lf 693635710636474388) (lf 3489857547) (lf 3489857547)))) (node (node (node (lf 109960357789828) (lf 109962706092043) (lf 101165405241370) (lf 109960357789828)) (node (lf 26940786663461) (lf 125359358738456) (lf 26940786663461) (lf 26940786663461)) (node (lf 123709085556937) (lf 900822184887795764) (lf 123709085556937) (lf 123709085556937)) (node (lf 1949918) (lf 1103475377126588436) (lf 1949918) (lf 1949918))) (node (node (lf 11879587985) (lf 954865381221548043) (lf 96762929332272) (lf 11879587985)) (node (lf 106114751783085) (lf 8043645193033766928412) (lf 106114751783085) (lf 106114751783085)) (node (lf 122610245066955) (lf 1053947878135300150) (lf 122610245066955) (lf 122610245066955)) (node (lf 3309863) (lf 792721504474628128) (lf 3309863) (lf 3309863))) (node (node (lf 102814874558611) (lf 128657490919435) (lf 102814874558611) (lf 102814874558611)) (node (lf 35738356244527) (lf 1008906378532012072) (lf 35738356244527) (lf 35738356244527)) (node (lf 15772459235) (lf 9150620990736868098106) (lf 15772459235) (lf 15772459235)) (node (lf 3211609) (lf 7305577262904345001996) (lf 3211609) (lf 3211609))) (node (node (lf 53330676293649) (lf 136350985551896) (lf 53330676293649) (lf 53330676293649)) (node (lf 128107132035271) (lf 981884785868357686) (lf 128107132035271) (lf 128107132035271)) (node (lf 130857656139978) (lf 1035944476218802260) (lf 130857656139978) (lf 130857656139978)) (node (lf 119856096296984) (lf 738671707312914452) (lf 119856096296984) (lf 119856096296984))))) (node (node (node (node (lf 286739) (lf 954848891969896476) (lf 936830091722735636) (lf 286739)) (node (lf 2885984291) (lf 128655074705432) (lf 2885984291) (lf 2885984291)) (node (lf 8043708269824413548682) (lf 112163609215048) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 860209) (lf 1026943874570649684) (lf 860209) (lf 860209))) (node (node (lf 112711552835717) (lf 102263909990452) (lf 936849888300892192) (lf 112711552835717)) (node (lf 129205167055019) (lf 128653329760284) (lf 129205167055019) (lf 129205167055019)) (node (lf 1728707) (lf 981894675969933364) (lf 1728707) (lf 1728707)) (node (lf 3244301) (lf 134704134553680) (lf 3244301) (lf 3244301))) (node (node (lf 46731190509587) (lf 1008911878707740736) (lf 5906137150) (lf 46731190509587)) (node (lf 169328347856932) (lf 1053958871506911260) (lf 169328347856932) (lf 169328347856932)) (node (lf 1826911) (lf 8486484158687564480566) (lf 1826911) (lf 1826911)) (node (lf 3391803) (lf 891803994811842598) (lf 3391803) (lf 3391803))) (node (node (lf 88521223397517) (lf 128658296627302) (lf 88521223397517) (lf 88521223397517)) (node (lf 1153027619828400288) (lf 1008916274136809512) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 108203214782563847118798918) (lf 1053958873922830400) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3285391) (lf 720652910756888588) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1597587) (lf 9328558120) (lf 7674638250666331865110) (lf 1597587)) (node (lf 1351717) (lf 128655745875992) (lf 1351717) (lf 1351717)) (node (lf 5436465223) (lf 1008922876307046484) (lf 5436465223) (lf 5436465223)) (node (lf 134155586912434) (lf 1117018066544164954) (lf 134155586912434) (lf 134155586912434))) (node (node (lf 1187975) (lf 126450682724363) (lf 828755801064947750) (lf 1187975)) (node (lf 792728653582860428) (lf 900805692213329948) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14161600663) (lf 1035944469373550644) (lf 14161600663) (lf 14161600663)) (node (lf 3227927) (lf 747678911131074580) (lf 3227927) (lf 3227927))) (node (node (lf 116558232961156) (lf 125357747929099) (lf 1044949469739286608) (lf 116558232961156)) (node (lf 101167352037526) (lf 100067101294632) (lf 101167352037526) (lf 101167352037526)) (node (lf 14967070879) (lf 9150449853951027707962) (lf 14967070879) (lf 14967070879)) (node (lf 3178821) (lf 12349145156) (lf 3178821) (lf 3178821))) (node (node (lf 8117414157133615890572) (lf 125354794778648) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1459205866317692932) (lf 1117009263874179112) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 1044962122311188646) (lf 981896882375311432) (lf 1044962122311188646) (lf 1044962122311188646)) (node (lf 3219847) (lf 909804096448970764) (lf 3219847) (lf 3219847)))) (node (node (node (lf 738671712145571973) (lf 126453166161960) (lf 747682205102555162) (lf 738671712145571973)) (node (lf 88858040197222780681601030) (lf 136353133035544) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 14966972615) (lf 136355146727544) (lf 14966972615) (lf 14966972615)) (node (lf 1153058410180968632) (lf 134701584023594) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 3288473613) (lf 125356540485686) (lf 1071957877524906022) (lf 3288473613)) (node (lf 11879702695) (lf 9150404801462079504412) (lf 11879702695) (lf 11879702695)) (node (lf 66526426767385) (lf 1117019159478976564) (lf 66526426767385) (lf 66526426767385)) (node (lf 3490077) (lf 792716006916489238) (lf 3490077) (lf 3490077))) (node (node (lf 10330573015638421454868) (lf 125358553333767) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 103366643826842) (lf 119852807651368) (lf 103366643826842) (lf 103366643826842)) (node (lf 141302345490593) (lf 8265096210403906191418) (lf 141302345490593) (lf 141302345490593)) (node (lf 3342667) (lf 1044949471886901328) (lf 3342667) (lf 3342667))) (node (node (lf 14966579355) (lf 15703801880) (lf 14966579355) (lf 14966579355)) (node (lf 1646665) (lf 109962706092084) (lf 1646665) (lf 1646665)) (node (lf 136904835915977) (lf 9150566955237920948296) (lf 136904835915977) (lf 136904835915977)) (node (lf 102263909990424) (lf 693635712381304852) (lf 102263909990424) (lf 102263909990424)))) (node (node (node (lf 221195) (lf 116559775957003) (lf 1044919782925336602) (lf 221195)) (node (lf 10920940892388331929636) (lf 126459138850840) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 1008921229322191048) (lf 1008908577555300404) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 17249018081) (lf 1103475377529241626) (lf 17249018081) (lf 17249018081))) (node (node (lf 1204243) (lf 1008908580172857402) (lf 1044931877553242160) (lf 1204243)) (node (lf 97318457409680) (lf 1053947876390469660) (lf 97318457409680) (lf 97318457409680)) (node (lf 999920078253867210) (lf 8265042165009354391606) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3195179) (lf 891800696276959264) (lf 3195179) (lf 3195179))) (node (node (lf 6862900449933387776138) (lf 125359359058016) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 11732417495893935570990) (lf 900822184887795752) (lf 11732417495893935570990) (lf 11732417495893935570990)) (node (lf 15504007363) (lf 8043681241621995257920) (lf 15504007363) (lf 15504007363)) (node (lf 3391835) (lf 8191020978444014092300) (lf 3391835) (lf 3391835))) (node (node (lf 87046201075363972919787536) (lf 109955995041816) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 127557309112518) (lf 1116992774689718326) (lf 127557309112518) (lf 127557309112518)) (node (lf 1071985919098699946) (lf 125358956970074) (lf 1071985919098699946) (lf 1071985919098699946)) (node (lf 15301017611) (lf 747678906165018644) (lf 15301017611) (lf 15301017611))))) (node (node (node (node (lf 1106053) (lf 981870490002604060) (lf 7674737328758622568468) (lf 1106053)) (node (lf 3422904355) (lf 954865381221548056) (lf 3422904355) (lf 3422904355)) (node (lf 8634058124478159274122) (lf 125357748748360) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 974931) (lf 1035953272848695380) (lf 974931) (lf 974931))) (node (node (lf 7527046280383705464964) (lf 13691314228) (lf 87966836310048) (lf 7527046280383705464964)) (node (lf 8633913991695816810634) (lf 864785696924631068) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 1744981) (lf 128656282812468) (lf 1744981) (lf 1744981)) (node (lf 3211535) (lf 1103509466014089296) (lf 3211535) (lf 3211535))) (node (node (lf 46732801155093) (lf 128655745875979) (lf 122052099637310) (lf 46732801155093)) (node (lf 1499191) (lf 1053962170041843740) (lf 1499191) (lf 1499191)) (node (lf 12913153249393756454942) (lf 8486511180285328752694) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3211583) (lf 1044926382142717990) (lf 3211583) (lf 3211583))) (node (node (lf 103914386186381) (lf 136355146457208) (lf 103914386186381) (lf 103914386186381)) (node (lf 5033730115) (lf 1117002666804314152) (lf 5033730115) (lf 5033730115)) (node (lf 131407277777123) (lf 8486484164185122619456) (lf 131407277777123) (lf 131407277777123)) (node (lf 3482023) (lf 720652912099065868) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1409392645) (lf 105562176487464) (lf 1044917583902081046) (lf 1409392645)) (node (lf 125905692565667) (lf 981894675969933336) (lf 125905692565667) (lf 125905692565667)) (node (lf 6375989323) (lf 1008926174841929818) (lf 6375989323) (lf 6375989323)) (node (lf 8121147495) (lf 128658163105888) (lf 8121147495) (lf 8121147495))) (node (node (lf 1302667) (lf 136347495333899) (lf 7674638259462424887334) (lf 1302667)) (node (lf 1433647) (lf 1008892084880834588) (lf 1433647) (lf 1433647)) (node (lf 14094483606) (lf 125358956036148) (lf 14094483606) (lf 14094483606)) (node (lf 3408153) (lf 81372987768852) (lf 3408153) (lf 3408153))) (node (node (lf 84022336846697872777953286) (lf 116561923440651) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 136352328261814) (lf 116559775957032) (lf 136352328261814) (lf 136352328261814)) (node (lf 53332690018385) (lf 8265042167208377647162) (lf 53332690018385) (lf 53332690018385)) (node (lf 3293509) (lf 127555697967208) (lf 3293509) (lf 3293509))) (node (node (lf 4228128799) (lf 11543052312) (lf 4228128799) (lf 4228128799)) (node (lf 12027628456416746422278) (lf 1117012562409111592) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 8121032807) (lf 128656552296520) (lf 8121032807) (lf 8121032807)) (node (lf 85770966892568) (lf 5903633724897170210836) (lf 85770966892568) (lf 85770966892568)))) (node (node (node (lf 581639) (lf 11543863348) (lf 8560036932408750424090) (lf 581639)) (node (lf 100617059360931) (lf 1035944469373550616) (lf 100617059360931) (lf 100617059360931)) (node (lf 53331750412361) (lf 112162400288820) (lf 53331750412361) (lf 53331750412361)) (node (lf 2007261) (lf 134703463071814) (lf 2007261) (lf 2007261))) (node (node (lf 5436219409) (lf 1035927979182309430) (lf 8560226090190170095654) (lf 5436219409)) (node (lf 16040452263) (lf 7822257242551085383708) (lf 16040452263) (lf 16040452263)) (node (lf 1794139) (lf 7822257256844736544822) (lf 1794139) (lf 1794139)) (node (lf 3244321) (lf 720660611901685786) (lf 3244321) (lf 3244321))) (node (node (lf 50029859676187) (lf 128657088217099) (lf 50029859676187) (lf 50029859676187)) (node (lf 12953559227) (lf 15703900200) (lf 12953559227) (lf 12953559227)) (node (lf 1013431976714698912) (lf 8265123232001670463546) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3342673) (lf 5903624713299868942348) (lf 3342673) (lf 3342673))) (node (node (lf 35736342749213) (lf 105564659515416) (lf 35736342749213) (lf 35736342749213)) (node (lf 48933703852103) (lf 123156845822004) (lf 48933703852103) (lf 48933703852103)) (node (lf 128108541542600) (lf 9150593976835685220424) (lf 128108541542600) (lf 128108541542600)) (node (lf 13690404875) (lf 6493974571253223391252) (lf 13690404875) (lf 13690404875)))) (node (node (node (lf 1269899) (lf 123156846141536) (lf 7453223284083444187168) (lf 1269899)) (node (lf 1333122667527872548) (lf 136355146301464) (lf 1333122667527872548) (lf 1333122667527872548)) (node (lf 1008921229322158224) (lf 1116994970222805044) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 3195139) (lf 1103478676869480486) (lf 3195139) (lf 3195139))) (node (node (lf 10134659219) (lf 1035930175722176523) (lf 114361557975102) (lf 10134659219)) (node (lf 3691421747) (lf 8043681221830785957916) (lf 3691421747) (lf 3691421747)) (node (lf 999919527894007962) (lf 981896881167351862) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3244337) (lf 1044923083607834656) (lf 3244337) (lf 3244337))) (node (node (lf 8043618172539877081226) (lf 1035951066443415563) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 175926223028272) (lf 125356808290344) (lf 175926223028272) (lf 175926223028272)) (node (lf 8634112179769926238370) (lf 1053952276852965440) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3162463) (lf 6272586616372495335436) (lf 3162463) (lf 3162463))) (node (node (lf 106113677893777) (lf 123151745187864) (lf 106113677893777) (lf 106113677893777)) (node (lf 1044949476249747592) (lf 981886984891613242) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 1648378493358686254) (lf 125359359623264) (lf 1648378493358686254) (lf 1648378493358686254)) (node (lf 136348502523928) (lf 747678907909849108) (lf 136348502523928) (lf 136348502523928))))) (node (node (node (node (lf 1597573) (lf 1035913683047514123) (lf 999880487445659668) (lf 1597573)) (node (lf 12013838499) (lf 1035930175722176536) (lf 12013838499) (lf 12013838499)) (node (lf 121510062301325) (lf 116561924161620) (lf 121510062301325) (lf 121510062301325)) (node (lf 679987) (lf 9150621005030519259220) (lf 679987) (lf 679987))) (node (node (lf 647185) (lf 116557561364532) (lf 828753601907441700) (lf 647185)) (node (lf 103915728511147) (lf 981879287236476956) (lf 103915728511147) (lf 103915728511147)) (node (lf 1531270608053633044) (lf 123158993305652) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3326223) (lf 720652915320291340) (lf 3326223) (lf 3326223))) (node (node (lf 46732801122309) (lf 112163608944712) (lf 1044943972181000260) (lf 46732801122309)) (node (lf 11437512780695877238806) (lf 1053965468576776220) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 15101321435) (lf 9150620988537844842550) (lf 15101321435) (lf 15101321435)) (node (lf 3350935) (lf 96766150606896) (lf 3350935) (lf 3350935))) (node (node (lf 103914654638221) (lf 819740897712504856) (lf 103914654638221) (lf 103914654638221)) (node (lf 13624729795) (lf 15302492200) (lf 13624729795) (lf 13624729795)) (node (lf 131407277777063) (lf 8486511185782886891584) (lf 131407277777063) (lf 131407277777063)) (node (lf 3375481) (lf 8560081960708442816524) (lf 3375481) (lf 3375481)))) (node (node (node (lf 4630683653) (lf 13691346984) (lf 720660607338283034) (lf 4630683653)) (node (lf 125355399856260) (lf 128656282812440) (lf 125355399856260) (lf 125355399856260)) (node (lf 7449862223) (lf 1117012565899018330) (lf 7449862223) (lf 7449862223)) (node (lf 1693419988264484952) (lf 1117019166726881382) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 1433735) (lf 864791188308672523) (lf 101166210334758) (lf 1433735)) (node (lf 7449485359) (lf 1116978477548339228) (lf 7449485359) (lf 7449485359)) (node (lf 66526963769429) (lf 125359358738484) (lf 66526963769429) (lf 66526963769429)) (node (lf 3162395) (lf 936830095480979476) (lf 3162395) (lf 3162395))) (node (node (lf 12282159251) (lf 15302492299) (lf 12282159251) (lf 12282159251)) (node (lf 1531963) (lf 15704883240) (lf 1531963) (lf 1531963)) (node (lf 1585320401457315920) (lf 9150485882748046737466) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3227975) (lf 114358336749636) (lf 3227975) (lf 3227975))) (node (node (lf 6375596059) (lf 105557411561496) (lf 6375596059) (lf 6375596059)) (node (lf 12027736546106338197510) (lf 126459138850856) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 66527500754985) (lf 1026937276695478344) (lf 66527500754985) (lf 66527500754985)) (node (lf 11542921227) (lf 675621312126959636) (lf 11542921227) (lf 11542921227)))) (node (node (node (lf 1630343) (lf 102266124582923) (lf 7453250302382673575962) (lf 1630343)) (node (lf 1035923583015338118) (lf 125358956036120) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 12396644407632502259728) (lf 125356539822132) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 17248936159) (lf 134706147426414) (lf 17248936159) (lf 17248936159))) (node (node (lf 14026940557) (lf 864793387331960843) (lf 8560199070791429079082) (lf 14026940557)) (node (lf 4362477615) (lf 1053944577855537180) (lf 4362477615) (lf 4362477615)) (node (lf 1558297154224209946) (lf 7379562420672666271798) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3227941) (lf 792718205939744794) (lf 3227941) (lf 3227941))) (node (node (lf 85232590831888008332066826) (lf 1008926169741606923) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12953559197) (lf 900819985864507432) (lf 12953559197) (lf 12953559197)) (node (lf 1859683) (lf 8486511182484352008250) (lf 1859683) (lf 1859683)) (node (lf 3473749) (lf 6493920523659648335884) (lf 3473749) (lf 3473749))) (node (node (lf 53328528777241) (lf 119858310889496) (lf 53328528777241) (lf 53328528777241)) (node (lf 57729796874309) (lf 136350985551924) (lf 57729796874309) (lf 57729796874309)) (node (lf 131407411962059) (lf 1117021363871088712) (lf 131407411962059) (lf 131407411962059)) (node (lf 116553869885451) (lf 7305631310497920057364) (lf 116553869885451) (lf 116553869885451)))) (node (node (node (lf 9887580933094851559428) (lf 126455380754443) (lf 765699903489130528) (lf 9887580933094851559428)) (node (lf 1342104577880973322) (lf 837755296490520604) (lf 1342104577880973322) (lf 1342104577880973322)) (node (lf 5704933443) (lf 981890277923356724) (lf 5704933443) (lf 5704933443)) (node (lf 3350935) (lf 1103492970789290026) (lf 3350935) (lf 3350935))) (node (node (lf 10403111059) (lf 1116994970222805003) (lf 1044943977549987910) (lf 10403111059)) (node (lf 3959840803) (lf 9150485866255372320796) (lf 3959840803) (lf 3959840803)) (node (lf 14832853149) (lf 1117004869988712502) (lf 14832853149) (lf 14832853149)) (node (lf 3473717) (lf 891802895300214820) (lf 3473717) (lf 3473717))) (node (node (lf 15944730714125) (lf 1117015860944044043) (lf 15944730714125) (lf 15944730714125)) (node (lf 106115557171361) (lf 954868679756480552) (lf 106115557171361) (lf 106115557171361)) (node (lf 134155788370084) (lf 1008918479602712640) (lf 134155788370084) (lf 134155788370084)) (node (lf 3342687) (lf 7305604284502109274124) (lf 3342687) (lf 3342687))) (node (node (lf 864779649745649808) (lf 136347495333912) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 12175256455500754599946) (lf 1116994973712973882) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16040911055) (lf 15705342156) (lf 16040911055) (lf 16040911055)) (node (lf 85770967089180) (lf 792714902841458708) (lf 85770967089180) (lf 85770967089180)))))) (node (node (node (node (node (lf 155659) (lf 837755296490422283) (lf 101165002588180) (lf 155659)) (node (lf 1008911880453062800) (lf 981884780365135896) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 129206509461699) (lf 1008911881190768704) (lf 129206509461699) (lf 129206509461699)) (node (lf 7449944113) (lf 8265123246295321624660) (lf 7449944113) (lf 7449944113))) (node (node (lf 112711552868493) (lf 100064886702132) (lf 7674638256163890004000) (lf 112711552868493)) (node (lf 129204227498147) (lf 1008892084880736284) (lf 129204227498147) (lf 129204227498147)) (node (lf 14295916739) (lf 1116998268757737524) (lf 14295916739) (lf 14295916739)) (node (lf 3383707) (lf 1103509463866605616) (lf 3383707) (lf 3383707))) (node (node (lf 7748434236364146507923) (lf 954868679756480523) (lf 1071984267011932264) (lf 7748434236364146507923)) (node (lf 12550824099) (lf 8265096193911231774748) (lf 12550824099) (lf 12550824099)) (node (lf 14832803997) (lf 9150539923744552026166) (lf 14832803997) (lf 14832803997)) (node (lf 3424567) (lf 792724803009511462) (lf 3424567) (lf 3424567))) (node (node (lf 1279038238836817932) (lf 136354743648267) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 1153027620096901296) (lf 112163608395816) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 57731273252903) (lf 8265096213702441074752) (lf 57731273252903) (lf 57731273252903)) (node (lf 3539297) (lf 6493974566855176880140) (lf 3539297) (lf 3539297)))) (node (node (node (lf 1335435) (lf 11543052299) (lf 7453250300183650320406) (lf 1335435)) (node (lf 12013887651) (lf 981890277923356696) (lf 12013887651) (lf 12013887651)) (node (lf 120960239378572) (lf 15705145516) (lf 120960239378572) (lf 120960239378572)) (node (lf 1859795) (lf 9150593986731289870426) (lf 1859795) (lf 1859795))) (node (node (lf 647215) (lf 123154631229492) (lf 1044925280483262500) (lf 647215)) (node (lf 97318390243469) (lf 819740897712701468) (lf 97318390243469) (lf 97318390243469)) (node (lf 134155184283796) (lf 981901273039798324) (lf 134155184283796) (lf 134155184283796)) (node (lf 3326229) (lf 693635715602530324) (lf 3326229) (lf 3326229))) (node (node (lf 85771907383428) (lf 1008916276754251848) (lf 936857580050448454) (lf 85771907383428)) (node (lf 101167352135846) (lf 9150620974244193681436) (lf 101167352135846) (lf 101167352135846)) (node (lf 15101321375) (lf 8043645209526441345082) (lf 15101321375) (lf 15101321375)) (node (lf 3506497) (lf 1044931879700856880) (lf 3506497) (lf 3506497))) (node (node (lf 8117414157133615939732) (lf 954848888546885656) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1017928978064261315) (lf 125358553333800) (lf 1017928978064261315) (lf 1017928978064261315)) (node (lf 131407143297191) (lf 9150620994035402981440) (lf 131407143297191) (lf 131407143297191)) (node (lf 3506553) (lf 76971720032268) (lf 3506553) (lf 3506553)))) (node (node (node (lf 10000375941) (lf 15301926952) (lf 7453223280784909303834) (lf 10000375941)) (node (lf 30239724216359) (lf 15302492184) (lf 30239724216359) (lf 30239724216359)) (node (lf 13893198023) (lf 15705342124) (lf 13893198023) (lf 13893198023)) (node (lf 140754200461544) (lf 134700912934944) (lf 140754200461544) (lf 140754200461544))) (node (node (lf 7600842271574581133446) (lf 981884783653765174) (lf 101166210547750) (lf 7600842271574581133446)) (node (lf 7449468967) (lf 8043600157037493141532) (lf 7449468967) (lf 7449468967)) (node (lf 66526963769417) (lf 15705342004) (lf 66526963769417) (lf 66526963769417)) (node (lf 3375389) (lf 738672811387944982) (lf 3375389) (lf 3375389))) (node (node (lf 48930482233367) (lf 981901273039798283) (lf 48930482233367) (lf 48930482233367)) (node (lf 1414162721943142426) (lf 109955995041832) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 123710025212065) (lf 128656552181818) (lf 123710025212065) (lf 123710025212065)) (node (lf 3162443) (lf 1044943974328762438) (lf 3162443) (lf 3162443))) (node (node (lf 10805829783) (lf 123151745089560) (lf 10805829783) (lf 10805829783)) (node (lf 15503777987) (lf 100067101294644) (lf 15503777987) (lf 15503777987)) (node (lf 66527500509225) (lf 1026940575230410824) (lf 66527500509225) (lf 66527500509225)) (node (lf 9328558104) (lf 693635711039127572) (lf 9328558104) (lf 9328558104)))) (node (node (node (lf 109960827576454) (lf 109962706640968) (lf 1044936278955327514) (lf 109960827576454)) (node (lf 57727112241189) (lf 1035951066443415576) (lf 57727112241189) (lf 57727112241189)) (node (lf 114912724066449) (lf 112162668757044) (lf 114912724066449) (lf 114912724066449)) (node (lf 2105593) (lf 134702523645972) (lf 2105593) (lf 2105593))) (node (node (lf 14027071633) (lf 954865384912748602) (lf 1044931877553029168) (lf 14027071633)) (node (lf 106114751766673) (lf 8265006121918684200988) (lf 106114751766673) (lf 106114751766673)) (node (lf 122610245066907) (lf 918844287360761910) (lf 122610245066907) (lf 122610245066907)) (node (lf 3326247) (lf 101165808287776) (lf 3326247) (lf 3326247))) (node (node (lf 120407060603027) (lf 1117012563415990362) (lf 120407060603027) (lf 120407060603027)) (node (lf 35738356244511) (lf 125356539822120) (lf 35738356244511) (lf 35738356244511)) (node (lf 15369789635) (lf 1117021362931564602) (lf 15369789635) (lf 15369789635)) (node (lf 3227993) (lf 7453151215494289850380) (lf 3227993) (lf 3227993))) (node (node (lf 87045020344130017658339344) (lf 100059182432280) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 114912455614601) (lf 125356540788790) (lf 114912455614601) (lf 114912455614601)) (node (lf 130857656139946) (lf 128657089200212) (lf 130857656139946) (lf 130857656139946)) (node (lf 123151744958471) (lf 7674584206371291693076) (lf 123151744958471) (lf 123151744958471))))) (node (node (node (node (lf 548883) (lf 954848888546885643) (lf 81369766543380) (lf 548883)) (node (lf 2886000675) (lf 864793387331960856) (lf 2886000675) (lf 2886000675)) (node (lf 8634004080183119200394) (lf 954873083708735560) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 663601) (lf 8486511196778003169364) (lf 663601) (lf 663601))) (node (node (lf 112711552966797) (lf 105557411659787) (lf 101165807894560) (lf 112711552966797)) (node (lf 129205167022243) (lf 1116978477548240924) (lf 129205167022243) (lf 129205167022243)) (node (lf 1728659) (lf 1008916274136809524) (lf 1728659) (lf 1728659)) (node (lf 3260685) (lf 16443179096) (lf 3260685) (lf 3260685))) (node (node (lf 46732801122323) (lf 1008911876090232843) (lf 936857579513495614) (lf 46732801122323)) (node (lf 169328347856916) (lf 9150539909450900865052) (lf 169328347856916) (lf 169328347856916)) (node (lf 53332690034767) (lf 1053962171786674230) (lf 53332690034767) (lf 53332690034767)) (node (lf 3440955) (lf 936839991085629478) (lf 3440955) (lf 3440955))) (node (node (lf 121506840682651) (lf 1117019159478976523) (lf 121506840682651) (lf 121506840682651)) (node (lf 9445602263833815416992) (lf 125357747929128) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 108203214782563847118798886) (lf 9150539929242110165056) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3309935) (lf 7305631306099873546252) (lf 3309935) (lf 3309935)))) (node (node (node (lf 1597603) (lf 100064618266664) (lf 792716003695263766) (lf 1597603)) (node (lf 29139809902627) (lf 1116998268757737496) (lf 29139809902627) (lf 29139809902627)) (node (lf 6376005711) (lf 125358554054740) (lf 6376005711) (lf 6376005711)) (node (lf 2040053) (lf 9150621008329054142554) (lf 2040053) (lf 2040053))) (node (node (lf 1302673) (lf 126453166161972) (lf 7453250308979743342630) (lf 1302673)) (node (lf 846773498580123788) (lf 112160655441948) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 14966907031) (lf 128657088217140) (lf 14966907031) (lf 14966907031)) (node (lf 3277079) (lf 765693309640589332) (lf 3277079) (lf 3277079))) (node (node (lf 954848892909928580) (lf 1035937874518523976) (lf 1071971067906162768) (lf 954848892909928580)) (node (lf 100617260679318) (lf 105564659515432) (lf 100617260679318) (lf 100617260679318)) (node (lf 1827023) (lf 918844287629197370) (lf 1827023) (lf 1827023)) (node (lf 3195205) (lf 108864000294982) (lf 3195205) (lf 3195205))) (node (node (lf 1302559) (lf 1035913683047514136) (lf 1302559) (lf 1302559)) (node (lf 11953868501719538221060) (lf 1008926169741606952) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 1071984270166769830) (lf 1008918480139583560) (lf 1071984270166769830) (lf 1071984270166769830)) (node (lf 3416479) (lf 999876089399148556) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1105927) (lf 15704612904) (lf 7453232287984164061210) (lf 1105927)) (node (lf 88859811084653856798556166) (lf 981901273039798296) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 16040714439) (lf 837769590141796404) (lf 16040714439) (lf 16040714439)) (node (lf 2105589) (lf 134701986676784) (lf 2105589) (lf 2105589))) (node (node (lf 5435957261) (lf 125356539822091) (lf 91265371193382) (lf 5435957261)) (node (lf 16040468655) (lf 7084387479601361141788) (lf 16040468655) (lf 16040468655)) (node (lf 12691792317210304249880) (lf 136355146301492) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 3522845) (lf 101165137199126) (lf 3522845) (lf 3522845))) (node (node (lf 1261056275853262868) (lf 125358553333771) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 103366643761306) (lf 123151745187880) (lf 103366643761306) (lf 103366643761306)) (node (lf 123709890896033) (lf 1026937275755954234) (lf 123709890896033) (lf 123709890896033)) (node (lf 3178833) (lf 127552476479576) (lf 3178833) (lf 3178833))) (node (node (lf 14966579351) (lf 136347495235608) (lf 14966579351) (lf 14966579351)) (node (lf 44535120453701) (lf 13691617332) (lf 44535120453701) (lf 44535120453701)) (node (lf 136904835899593) (lf 1026943873765343304) (lf 136904835899593) (lf 136904835899593)) (node (lf 109960223064088) (lf 6051252713483388846100) (lf 109960223064088) (lf 109960223064088)))) (node (node (node (lf 352267) (lf 116559776407636) (lf 6125057710773940551712) (lf 352267)) (node (lf 10920940892388331929636) (lf 15705341976) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 8265082710607389065360) (lf 125356808290356) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 17249018049) (lf 134702523744288) (lf 17249018049) (lf 17249018049))) (node (node (lf 1543675923) (lf 1008908580441292858) (lf 8781695110963702595632) (lf 1543675923)) (node (lf 105564995960976) (lf 9150449837458353291292) (lf 105564995960976) (lf 105564995960976)) (node (lf 999920078253867162) (lf 1026930678417653814) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3244331) (lf 909815094786474016) (lf 3244331) (lf 3244331))) (node (node (lf 8043492070650799079562) (lf 125359358738443) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 11732412989545260630046) (lf 954865381221548072) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 15504007331) (lf 8265042170506912530496) (lf 15504007331) (lf 15504007331)) (node (lf 3440987) (lf 8559955859918876213260) (lf 3440987) (lf 3440987))) (node (node (lf 106113677910173) (lf 13690634264) (lf 106113677910173) (lf 106113677910173)) (node (lf 114362699792520) (lf 900822191598796858) (lf 114362699792520) (lf 114362699792520)) (node (lf 1957999) (lf 1035947774753685594) (lf 1957999) (lf 1957999)) (node (lf 126452897726488) (lf 747678906567671828) (lf 126452897726488) (lf 126452897726488))))) (node (node (node (node (lf 1138821) (lf 1008892087498440732) (lf 936830092259754004) (lf 1138821)) (node (lf 6644129827) (lf 981886979388424216) (lf 6644129827) (lf 6644129827)) (node (lf 121510062301387) (lf 1035937877001551944) (lf 121510062301387) (lf 121510062301387)) (node (lf 974899) (lf 128658163007572) (lf 974899) (lf 974899))) (node (node (lf 139275) (lf 13690634251) (lf 936836689329520672) (lf 139275)) (node (lf 8633913990596238000266) (lf 900814493943660572) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 48933972254741) (lf 1117002666804314164) (lf 48933972254741) (lf 48933972254741)) (node (lf 3244303) (lf 134705744511064) (lf 3244303) (lf 3244303))) (node (node (lf 29139004465157) (lf 1116998269764829248) (lf 127550328864830) (lf 29139004465157)) (node (lf 34638307581975) (lf 9150566931048665137180) (lf 34638307581975) (lf 34638307581975)) (node (lf 1576312652513787934) (lf 9150593966940080570422) (lf 1576312652513787934) (lf 1576312652513787934)) (node (lf 3244351) (lf 792727002032767018) (lf 3244351) (lf 3244351))) (node (node (lf 121506572230797) (lf 85764591550488) (lf 121506572230797) (lf 121506572230797)) (node (lf 6644342851) (lf 116561923440680) (lf 6644342851) (lf 6644342851)) (node (lf 128108608643271) (lf 1053962172457762880) (lf 128108608643271) (lf 128108608643271)) (node (lf 3359091) (lf 828753600296828940) (lf 3359091) (lf 3359091)))) (node (node (node (lf 2483134469) (lf 105557411561483) (lf 6051252716781923729434) (lf 2483134469)) (node (lf 125905692565637) (lf 1008916274136809496) (lf 125905692565637) (lf 125905692565637)) (node (lf 7449731147) (lf 125358956707930) (lf 7449731147) (lf 7449731147)) (node (lf 8121147447) (lf 1117018066946818144) (lf 8121147447) (lf 8121147447))) (node (node (lf 1433739) (lf 136348770959412) (lf 792724799788285990) (lf 1433739)) (node (lf 3288719403) (lf 125354794975260) (lf 3288719403) (lf 3288719403)) (node (lf 14899789974) (lf 1035947767908483124) (lf 14899789974) (lf 14899789974)) (node (lf 3424537) (lf 81372987818004) (lf 3424537) (lf 3424537))) (node (node (lf 10256524826167014998022) (lf 116561923891284) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 16644513974) (lf 119858310889512) (lf 16644513974) (lf 16644513974)) (node (lf 53332690018337) (lf 1026930678686089274) (lf 53332690018337) (lf 53332690018337)) (node (lf 3342661) (lf 9127526462) (lf 3342661) (lf 3342661))) (node (node (lf 6375612447) (lf 3489988632) (lf 6375612447) (lf 6375612447)) (node (lf 98531217785703672605851654) (lf 125359358738472) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7047274569) (lf 1117004871196672072) (lf 7047274569) (lf 7047274569)) (node (lf 85763786211339) (lf 6051207677487115059220) (lf 85763786211339) (lf 85763786211339)))) (node (node (node (lf 1122439) (lf 100067101294603) (lf 828755800259641370) (lf 1122439)) (node (lf 127005875298467) (lf 128657088217112) (lf 127005875298467) (lf 127005875298467)) (node (lf 6510223439) (lf 954863182198259764) (lf 6510223439) (lf 6510223439)) (node (lf 2007229) (lf 134704134160464) (lf 2007229) (lf 2007229))) (node (node (lf 9731940489) (lf 128655074705419) (lf 1044926379995103270) (lf 9731940489)) (node (lf 1071953480082866342) (lf 8043618171436002656284) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 52232909840411) (lf 8043618185729653817398) (lf 52232909840411) (lf 52232909840411)) (node (lf 3277089) (lf 738675010411200538) (lf 3277089) (lf 3277089))) (node (node (lf 50029725442067) (lf 1117009263874179079) (lf 50029725442067) (lf 50029725442067)) (node (lf 12685107373) (lf 136347495333928) (lf 12685107373) (lf 12685107373)) (node (lf 1153045214564941984) (lf 1026940574290886714) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3375445) (lf 6051198665889813790732) (lf 3375445) (lf 3375445))) (node (node (lf 53330676293663) (lf 109962706092056) (lf 53330676293663) (lf 53330676293663)) (node (lf 57729796874311) (lf 15302230068) (lf 57729796874311) (lf 57729796874311)) (node (lf 1117020816129425608) (lf 1035953272043389000) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 13691346968) (lf 828750302298767380) (lf 13691346968) (lf 13691346968)))) (node (node (node (lf 1400971) (lf 123156845821963) (lf 7674584212968361459744) (lf 1400971)) (node (lf 1400875) (lf 94568469299228) (lf 1400875) (lf 1400875)) (node (lf 1008921229187940496) (lf 900825483422728244) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 3227907) (lf 134702523793446) (lf 3227907) (lf 3227907))) (node (node (lf 10403094675) (lf 128655343173643) (lf 12348751934) (lf 10403094675)) (node (lf 3959857203) (lf 8265042150715703230492) (lf 3959857203) (lf 3959857203)) (node (lf 15101305051) (lf 1008918478931623990) (lf 15101305051) (lf 15101305051)) (node (lf 3375413) (lf 747687707224096804) (lf 3375413) (lf 3375413))) (node (node (lf 1286173) (lf 128657893941344) (lf 1286173) (lf 1286173)) (node (lf 175926223028256) (lf 1116994970222805032) (lf 175926223028256) (lf 175926223028256)) (node (lf 128108474425509) (lf 9150485886046581620800) (lf 128108474425509) (lf 128108474425509)) (node (lf 3211615) (lf 828747003226963980) (lf 3211615) (lf 3211615))) (node (node (lf 123705863938193) (lf 15301247000) (lf 123705863938193) (lf 123705863938193)) (node (lf 127557309112456) (lf 1008908582655885370) (lf 127557309112456) (lf 127557309112456)) (node (lf 16040943847) (lf 1035951073288568928) (lf 16040943847) (lf 16040943847)) (node (lf 136347495104523) (lf 7674611227969055965204) (lf 136347495104523) (lf 136347495104523))))) (node (node (node (node (lf 1204359) (lf 128653329661963) (lf 1044916484390453268) (lf 1204359)) (node (lf 15235063971) (lf 128655343173656) (lf 15235063971) (lf 15235063971)) (node (lf 120960239378634) (lf 119860459044954) (lf 120960239378634) (lf 120960239378634)) (node (lf 1666396739890462770) (lf 1117021364676395092) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 253963) (lf 119855827861556) (lf 828759099465662500) (lf 253963)) (node (lf 97318390292621) (lf 1008900885000749084) (lf 97318390292621) (lf 97318390292621)) (node (lf 1531272257522401300) (lf 15302492212) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 3178773) (lf 738667313829806092) (lf 3178773) (lf 3178773))) (node (node (lf 83417800140907063963435012) (lf 954873081225707592) (lf 114355115524164) (lf 83417800140907063963435012)) (node (lf 101717107957927) (lf 9150593952646429409308) (lf 101717107957927) (lf 101717107957927)) (node (lf 15101321423) (lf 1117021362663129142) (lf 15101321423) (lf 15101321423)) (node (lf 3375425) (lf 891809492369981488) (lf 3375425) (lf 3375425))) (node (node (lf 121506840682637) (lf 837755296490422296) (lf 121506840682637) (lf 121506840682637)) (node (lf 14161600707) (lf 15705145384) (lf 14161600707) (lf 14161600707)) (node (lf 128108608413863) (lf 1053965470992695360) (lf 128108608413863) (lf 128108608413863)) (node (lf 3408249) (lf 101164465504268) (lf 3408249) (lf 3408249)))) (node (node (node (lf 4630814725) (lf 116557292929064) (lf 7305631313796454940698) (lf 4630814725)) (node (lf 125355869642884) (lf 1117002666804314136) (lf 125355869642884) (lf 125355869642884)) (node (lf 14027448523) (lf 125359359361120) (lf 14027448523) (lf 14027448523)) (node (lf 206716307161192) (lf 136355147186296) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 1695879) (lf 900819990092513334) (lf 101166210383910) (lf 1695879)) (node (lf 3154468903) (lf 6863008536317934354460) (lf 3154468903) (lf 3154468903)) (node (lf 53332287332377) (lf 1035951066443415604) (lf 53332287332377) (lf 53332287332377)) (node (lf 3195163) (lf 81372987981844) (lf 3195163) (lf 3195163))) (node (node (lf 12282224791) (lf 126457528238091) (lf 12282224791) (lf 12282224791)) (node (lf 34638576115755) (lf 136350985551912) (lf 34638576115755) (lf 34638576115755)) (node (lf 1585320401457315872) (lf 954875283671515194) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3260743) (lf 9127526468) (lf 3260743) (lf 3260743))) (node (node (lf 4228112407) (lf 109955994943512) (lf 4228112407) (lf 4228112407)) (node (lf 13490512067) (lf 15705341992) (lf 13490512067) (lf 13490512067)) (node (lf 57731273269289) (lf 8486457146985404858440) (lf 57731273269289) (lf 57731273269289)) (node (lf 11543863320) (lf 5903651739295679725588) (lf 11543863320) (lf 11543863320)))) (node (node (node (lf 110510650499205) (lf 102266125246522) (lf 7674611231267590848538) (lf 110510650499205)) (node (lf 1035927981061849222) (lf 1035947767908483096) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 114912858317001) (lf 1035927976698888244) (lf 114912858317001) (lf 114912858317001)) (node (lf 17181819102) (lf 1103463281961631756) (lf 17181819102) (lf 17181819102))) (node (node (lf 10805715081) (lf 900822189384204346) (lf 1044928579018358826) (lf 10805715081)) (node (lf 35737416572945) (lf 9150422815860589019164) (lf 35737416572945) (lf 35737416572945)) (node (lf 1558295504352788506) (lf 7822284278442500816950) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3211559) (lf 909811796251590682) (lf 3211559) (lf 3211559))) (node (node (lf 85232590957989897410068490) (lf 1008926172627337306) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12684992669) (lf 112162400288808) (lf 12684992669) (lf 12684992669)) (node (lf 6913024067) (lf 1053965470590042170) (lf 6913024067) (lf 6913024067)) (node (lf 3490133) (lf 828743704692031500) (lf 3490133) (lf 3490133))) (node (node (lf 53328528777233) (lf 123156845821976) (lf 53328528777233) (lf 53328528777233)) (node (lf 57730333745221) (lf 900819992575541302) (lf 57730333745221) (lf 57730333745221)) (node (lf 131407411962027) (lf 981901280690258004) (lf 131407411962027) (lf 131407411962027)) (node (lf 116557561364504) (lf 7674566191972782178324) (lf 116557561364504) (lf 116557561364504)))) (node (node (node (lf 9887580933094851559428) (lf 15704883211) (lf 828759099197227040) (lf 9887580933094851559428)) (node (lf 10994520702000933650442) (lf 864776894657396764) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 6107586627) (lf 1008911876090232884) (lf 6107586627) (lf 6107586627)) (node (lf 3449251) (lf 134702523875376) (lf 3449251) (lf 3449251))) (node (node (lf 12013723795) (lf 900825487650652224) (lf 114361558040656) (lf 12013723795)) (node (lf 3959840787) (lf 125358017052700) (lf 3959840787) (lf 3959840787)) (node (lf 15101305045) (lf 8265096208204882935862) (lf 15101305045) (lf 15101305045)) (node (lf 3506485) (lf 909817293809729572) (lf 3506485) (lf 3506485))) (node (node (lf 18143888187405) (lf 126459138850827) (lf 18143888187405) (lf 18143888187405)) (node (lf 106115288670369) (lf 981890277923356712) (lf 106115288670369) (lf 106115288670369)) (node (lf 134155989721252) (lf 125358017347648) (lf 134155989721252) (lf 134155989721252)) (node (lf 3408225) (lf 7453178237092054122508) (lf 3408225) (lf 3408225))) (node (node (lf 1008894837821505680) (lf 837769590141796376) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 129206509478091) (lf 900825490133680192) (lf 129206509478091) (lf 129206509478091)) (node (lf 16040911023) (lf 136354744336504) (lf 16040911023) (lf 16040911023)) (node (lf 85765396856843) (lf 7674638249566820237332) (lf 85765396856843) (lf 85765396856843)))))))
set_option maxRecDepth 524288 in
private def p34912 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x196a8f3c05923cd47b602c91eca50301b4078817902b549fe2b8803085af17ec16b527da44a31ca0d2c059038e05020d1c1a50cb2068a93dc6dd0ddd0b8e15d80d106e60b8a932c059038e499213fc06f03760d0413f815aa3cf01048f351ef80a247ba361c04101ae45a213ec06f04f909fe361827ea45b0d5c1a747938ca6198a361d22d0d851b863288659070d0e3616281bb06821e4c1b786e10f361c5a1c2c38d0ca60e123a6c71d0e994676022919c8d7b1eac35e407d80d6033401b807c8dbb1e6c36e8232a4f30ac493bc0db05dd49d602d81c706460502939c3c309691bb6376827ea28b01dc8a2527180ae01140314699889a16c2054c699015149be022916aa4db0fa4031526b81d21104063526981d2499e22180c6a40f481c0405265828200648f35263859e0bba352c78d0d49079e1b981e6a4c301bc33c525f8e561ca41bc522fa45e07b292ec39907f9496e15f87928e931eb43a4525980ee0b2c063441180f2104292bc0e503fd105603c8414a4ab016c16680c6a4a306ec0369250a4a702cc06282eca4a303cc18b8678a49f14cc28b524d81660bba34ec69d0151492e05780c105d9492633e83ba8d271a4c054423f847e093a3ccc7af0f32187a38cc78d0e31491e05780c105dd47ce35686c08ceb004c05491f30ce91bce3bd86f2a3eb01dc8fa5245818a11d2920c1bb00da4902398c79b0e61490e10d82ae8e871c743a1524186d6056c38dc71b0ef61b12903d207015148fe02482a3247b086c11c46958d2a02a28abc0a908ba455c349523ba44e0de291cc0db05d109e61a08278a46f01bc13c523584da48ce37487a4a46303dc0d6470d8f5e1c32917c6ad0da948b63c686f0a45703941775229859a0bba906c07301b60a9c90652278f421c8a912d22502220454586522594ae046c4d85223859a096a910c6fd0dd31e54374521f815e02ec03051dd88f613148ee46838d061d7a8f7d1ef0ddd1db63d7876ca39f0b841ba470ba39e1c2a3d0c7a30f411a6e34d80a88eb31ebc3ac521d85ee0c3a90dc3750d0f1a1c385521985ee0c3290bc445018d481606b92048ddb02a48f986ec8dd71eac3755215841e162c12952138f361b8209bc051026d19e60288678a4231ec4385520fa3aa18fa345c7ad0d1548360248090a40701bc029820f240609ec36f920b8f5a1bb2904c0532405481e34987ab0d1148160398041012119f63a180a90cfa1a7234bc69701511cf63cd873c8dcb1b943bd8740a407083c127520187320ef28ffc04522c901860218060a3fb01e48fdc43f018d47e68fc80a88d5b1e6c35651f98d5a1e6c34b467981521a5c33c86ad02751aa63d586a8846308c45eb51f78f1a1b0a35fc7ad0d7d47d610d82988e731eac39c51f38f5a1a520b8c07502e147c6054869723df19e43568136a3db03d40a046af8d5e1e3437151eb8da61a863d686a0a2f301e48bc467b8cf61b9211fc6e5015219ec34d423b8476006c11f417580ea05d23c9c20f049905d607e817480cb015c03246818d021e4a8f4c01d005e08e28f3c0df00c1479603a8174a3c70ecc25a51a5898e11642e091a48e1318cc28284a08d0b1a1438451c7a38e1c2a324c6330c91478611182250c5946be1ae8509235d477e31785cd0c8d477624d875f0c821a0e34187a6a3b7077429f51d9810a109a8ebc159030546ee8dd870aa3ab1e7c37cc7af0df119fe3d0867f0e460dd28e9c62f0cde0cc4324471fa2f600c2343c6870e3d47460f18376a39f1a1c38f8376a39b0ddc18d91cb8e3e1c0e3d88702a393092c86951c78f621bda8e2c6cb0eb71e8c3ad476b8ed61ec436351c3820618b235cc6830d7147063b887850e2146fe3d8876aa37b1dac8ddc7b10f3946e60fc855aa36f0d341a78307052546d636586fb8f461bea8d9c02b005a15d28d8c22905a60a4a8d7c1f5010a06a28d6c35d0cb546ae1688292890311ec24091a98756004c39687ab0ce5469e27d8405083d469631e91a38a7a11de3d087a30f0111b623680b308ed15e63188578843b087410d8350a343086c1508290a33f12bc2548106a33b015c0708060a337194432c84ff070e08028ccc0f9024d15461ce8550a32f01e4223839d0829465607a8126a32737fc2da8dfaa32346447a583d71e891936336864ca32346147a683d91e85463e093802b047946361ab8350a31719ac8c4c35b0cb5461e05980c303fd46161f083d51e8d460e39f91818f1a1aba8bfc3cb0b2e18b28bec0b9017e00c28bdc21d043e18b28bcc449082945de06f81c703f945d62808422a2e7189c25951718cde19328b7c0df22db071c0ff516b81be45a602b80608eeb1eac3ba516781ea04a2103c501084d080610380af040134b660583571a59459602b83eb00c5458e3178648a2c3152c8afc44308e9457602b80e100c5456e072837f05dd456622e873922af1eac3a7455180f2111c206454f8aa2153c32d45498a92151432d5155839207f40ff86710a8e196a8a8c44122a1454e02b844107ce0f2a8a8c3e708e9453e31b84cb0c814536284914b86be196a8a4c62306ba451e284865aa28b0b4c14a514384420a428a0c5010cb511ae07d8105034d118e231846b018d44fe082816ea27b171c2638642a27718dc3205139890e1224018513785f60d8c1a1513584420b441315133849609b2898c4591bf1) (ReplayFast.packedGroup 6 0x263c33489750f661e7c46984cb0fe11ece99b931d0cd225d433589130ca2193c3d9806900da01c403786c90eda4c6426f881d0c3a24fc43e897f1316023c1a3856511ea15f4212862d06120c1c11b9339880600c2469d33312c64cdc98e8667131e194c327913b11a64ce4316933b11ea19941a585df13154cee036806f068e185c320533980da01bc179830126414cde98e866912ea199c4c7866b1226194c328806d00e211e426f876f0ee61db43ad86cf0efe4c6440e893f10fa023c99a848312a54cd625e849b021206b421381d308a6150a999c98b09164c7432884ed080a24fa998c48509d94cbe0b49327891613ba991c5ef0cbd4c7649f93270ee61c4c99189750a0221f44bf931d265b18c432d531d80da01bc1ab931ca6530d5c32d41f7a44e0dda0f8c1f703e2031a993d3272652258a995c11b030d4ca699189750a3a198a993d32312ea4c9c0368071262a137c4a9847909414c9e036807109ee13fc9945323a6464c9c40e8509127d4ca64b1931512a54c9e991806d00e2198c28693270d8e46fc26e896309f624fa993c06d00d6061c456811b12a6141449f532392fe4c9c47a9323103a01b4037863110fa462c456891305ee4c641a392110d8d4c9e4bf86310cb60d5c43e53258512179a991c97f0c62196c1af887ca6430d1c47a531f85120d2a98ec8f5115a4c6e17b8346a63301b4035931783c2061298ac47b09bd4c4e02987410e7a19ec34b8009049d4c4603980d9018d4c3e185930d803208e28d7c509235e0d74063807303514c2e27d84f2a6130d041b75307809608f2933c1c901ce499a3cbc0510f2e460c09d530585760dcc1b553038c6208f2980c56b0bc94bc606692f0a5ff033401c8480a5fb140c0d652fb8082024a294c52925f3122c276464d839603f40b6455989ce44fa2aac5590ca21552101d1710c9a080a97bc1cb02814bd624584f70a3613b2979c0cf25e300e404052efa2f61d9a93fc57324fd16862d0862ca5db15d431652eb8a0e196a974c66d0cb54b9e2908552873f0e841cf862c8ddb01bc16083410dd94b9622083caa5c704b428381a8854f010490682a7012a14240d3835d05e14b8623d84d8a5bf03a417752dd885e1a4a96dc2cf0cc14b662a58204a5af0dec32d52d58cd24b4e2908662a5a3073c0a051cba3960dd2967c0e124294b3600c9168a59715942bc52c9859e0bb2963c501083d4b163358660a587141432d52c186820b0435e86eb257e003491b52bf868206ec0ad527b841a49ea95ec56b0bd54aee2418708a57314ec22e52b787260ed295ac35f05611b4e0f4807f0d161b4a959c5650bd54ac6351868ca55f15dc31652ad85ee0d0a7d6c1491f5945960719164a557141425252a98d524a4a953c30d0df21c841ba52a58a7607a28f7c0f323dd4a8e8bd823ca5430aa432d400380060ed294fc24f253b1b9c3a183b8a537125c090421d843a08e294cc13723e6057294bc7690a2d464602291688ddf4644377529587260eda949c1b901e604da948c239043e17aa93dd27b04f54a3e3a7845ca51b460409b528b81f618b28f7d1ef04f54a26355868b010149b607381fea4d706f4349525d8cce458a92dc6690a42197a928c0df242b010c8b4520787d249c2901c4830941480637191810275466e07a9284a323484c92d518f8d5a04ea372c6e5076d45fe079813a8f631bc438c836a890301ac903423f80a608fa23fc47f09011ebe02e917e84ff0b0413f438d80a60e3213cc06f04f11eb6038925c8f5710f428c47a3858a49423cdc05524291e5e21a92008f2b16cc8c8478f8a0e466a3c6c04b231d1e2e02e926c8f1301749354785857e480a3b3c04b0471056e036815a849b014c126408180d6020213dc06f04f50576036815c82bf01b40af43b980aa0ee21dbc055076d0fee03883fa876b01541da43bd80aa0ef21ddc0550775094e0298252849f014c127425180a6094209dc051027504e60288138826b014409a407f80d601fa1fec07107f9018602c80608e0f1e8c38346b78f461ada364c7af0d91004e3cd80128e8f1e6c3b346a38f361a8a349c7ab0d2519ce3d586728e571eac3a347298e561ca2389c72b0e251c0639587008d9f1cac36746bb8e561aea3c1c7850f051dc63c287708ebf1e143af46cd8f0a1b323bec7950f15187e3d8861e8ef71ec43c4471d8e3a1df23aac71d0ea91cde38e87368ef31dec3c747698f1a1de2397c78d0ed11b5e3c686d68db71eb439746778f5a1b6a30fc7970c3d004e33b80128ce719cc0095287868206ec160836aa4b7014c92d52858096049a940c1b12501488e02d9222a36301dc8d851ab80ee46aa326c62f0c9946660259198a34301dc8d051718c5e45c28a8c0e322a145860739160881b01e4206409580e6025212dc05b04b5103e03c840e882701e4209426380b6098a12fc05b04bd097602d825c84c3016c130429980ee0a62148c07705210a4e03b8292852b01dc14a514380ee450a14bc077052d191e3178646879701741e5414180b20502033c05700cd024e0398092812301cc048457f8c6215fa2bdc6310af515f6318857c894f18cc25344a38c66128a250c6330941129631984a480c7015c031464b8c5e192a89fc075227d05be03a816e82db01d40b6417380ea05ca8aec04522b947fe07191fea26b016c89a52838cd2)) (q (ReplayFast.packedGroup 6 0x23462b18fb4915f159414185e6910f0d7c04782ae905b01e403b92bc9003052c7e288f910be1efc1ad807900e601dc46885d325660abc15882d9045a2654400863f0f3e1e9437c86e92432221c45791331059234603c80771f6623444c6807900ee4acc4c048d191f202dc013825b029602e403c8077229e236430092b311a1236605b802704b6453c883807900ee17bc2f488d8a29f092c865484d8b8616d44264fc38cde191a7e0c5631f730f0c2d648f980f201dc47c85c31f67212c959884e91f3052c2d9917111e701e403b93a71311217e03c807711e64acc47c47bf8f7e217a441c50d0a811efe3df8fb311053ed62e585789f6719bc0a591629f1711942ad493780f201cc212486b80e6009400b8075025a06aa42cc50908451efe42c886b0f7d21be7eb8fc302f63d7a435c4830e1221aa42ac79f0df248720a5c14b066d1efe42a87bf05f621bc2628115061e1bfc380875f0f52126c8a7847b1f1523ae18788d58e021ea432048cb8bde1982463c35b118b01cc00b8077004e08f415848bb80e601dc157489d85ea0444187487385ea0c3a27ac35d00e601d427a4815890649ca408c4ff094d200e2e1884a900318dc31a88d48fcb1be490c47d78f521f362e1863e89eb140c0fc81a8829718bc337814b06ba4b8c0fc84f50f9a21541bf835d00ee4d323e6c35d25c607e41bf866f0c5e4bac0398025002e01dc03a812d0356142427e82af10e60bd43eb87cd11ce23bc3efc115061e4ea43e547d78fbe1f5c43c47dfa43a21bc08a87be8faf1f7c3eb8115126d1f7e3eb86ff0ebe21bc3e5c4bf0f7311ec24d44f580e6009400b807511761f2c44388cb05ee13d418786ff0ebe1ee409688c5035612fc27e849b08f6231a3dcc62f25d513d60398075021204540d585071189052e0a58025002e049c98e414b804a005c09380ab22d24e8403b807509ea052c45d87cb1006221c46282f7061e1bfc366875f1f721ee49d7807908f6231c97a93ad11951ee640180b5015601e40e981ff0306056497a88c689eb13d43dc87c702361f7a3dcc1130222227227ac7b910020454408414b8296009400b8127016e009c12d93a1016a02ac40884f525aa07fa27ac7df0156005c8b4807300ea3ecc47581471d7d052e0128017024e02dc013825b015645a49d087e510121ee440082fb061e1bfc3af814b11d63a940a3849b08f613d440a48eb9fa23ed418b8fd882970bec400830f0dfe1ae43dc8025002e049c055916902951f960128017024e02dc013825b015645a49d087e50f9a223417a830f0dfe1ae43af8fc111d6052e0e9814b1d6a0c5c75648eb80f201cc03a8fb325ea23ac23d93af8936051c7544fc18f9a02d405588ef03fe4eb23f2c025002e049c05b802704b602ac8b493a1016a13d43f292d503fe3f040ac93ad12bd3f0603a8ea69f673ecc7a8817b1f693ee67de8fb906823eca3f2c2fb00ea1f1c3f2830f02b21bdc7d98fc124220c5c1a253ad897e07747f053ab89360c3c9d4c7010ec14b8e0398025002e01d497181a2a74f4acc4ca53a580e64e8e03b82b0a74302d40128140a73f19ac33145958b2a18b29cec35b00e6005c03b802723164e6e98182b0a7330abc05b80ab05dd4e5e2b1862c9287005c013823c927b01e403b8943256624f227ac07900ea13d27c5c07910e64bd443c4f799f163de29c5c637272d3e2e9c58fd902fa3e2a81dc70d0e093de67bc903aa72f0c6c32086858d0a1ea29cac47508454e4e24584f2a72318dc17d836323991a0e341849aa71f046c4464f8182fe05e47c0538d8cb20e3a7e2c66f22c53de67e2817f1ef14e2e0bc817b1ec13e560be8f9489eb122c29584f49f47401c832817d1f454e26168822104b94e1e16693848453089c114862ca70b086412e5337a66e0d7c049538381d211ca9c0c4370732162c1de537f8b160eea9bec40f082a4dee27d9326a6f314d428b537781ca4dd60e480c6a6e70b2c176537185960a6c9b7c21b05214db623d84daa6d301649b4536b8666458a9b4c05d096d4d9e227865ea6cb012c0965363837203cc0ad529b807a4a6a9b0c20f04f506760ce865aa6bf14ac8f2535d81de03cc7a9535b820647928f8c05123e14d661069236a6af15b4316535585ce0d6c04382aea6a710ec2c183b6a6770314059825d0036018a8fcc44726750bc60d991f902710bae17880b105d54d4637d8722a69f066c32d534d85560abc0cf92a0a6970c041a553498a12023c0d6534799924d162e18b50a68719bc32d413189fe1282095c131003204aa9a0c5cf0c8d262e4c584a0a67f121425051a185a6468299ec0dd08e54cee1ce83caa66f037404a533389f21214252532182d206aa98ec4830945263e33885529317189c2bc497f880a4bd24bac70f0df648724b1c2892319254e2b285e4927f13ec20284ec922713f40b484ee915b01b4038931508f61dbc3ad849a90fb1e7c320481d8efe1e043ac87a10936185432047b3927e4c7433589130cd225d43d987110d9a4c6440e865110fa262c04788ad12c623d62028424915b4c743d987110ee21c3c37d865100da01c499b84df262a18744a984a502120c3c45648d3824a12923f8c5690ace00c23d9c7b30fe214ac4b147f1a63a1ecc32e864f00da01bc99b887d12fe262c2b2862d0bce0bcc14493208f674ccc4b1931d0cce) (q (ReplayFast.packedGroup 6 0x4e29d9c04107d64eca97dc0d725f5459e0219166a907121427754818ade00c2a3fc39507f951f62cd93c4a35708848d5547b85d60b2c1585479807e0f741d654778ae2100c2f25475803a4f32a39c289055551c68f0946f859a0972a36c3db0072033c216839327aa1cec39e86db0ea60eac25f845c8cfb01b402a81bd0cfa4f52a35c393085a4bcc346873d076951a63f484bd0fde1fd29e8c58b27a1519e28481ac8dbb1b74346546588f61262a31c7830a8551861c0833aa8bf13a40b7545b8366516aa2ec2390af93e0e0bf81791f0525ee3f7897aa8b703448f852e78cd24b9aa2cc3790a861e0c39354578c560cba2a6c54d0cb551560d9945381de04daa28d2270c85513e0bf80cb00fd15362a69368a89b141c253544b806a05f409054498242511e35186c0a88b00d40658f8ea887189c25252d78ac615e238ec5150e3a1aca94bd2970e7d0e061c092d6a8831ea4321543f84160932a1ec05d00b2189c25c543b86b205baa1cc1370d661c7428b54378a1a4da28eac63f23aa0c3aa1ac3d907be3ceaa19c20f047d482615f92089e8f3d1c1e88f40a863120c098542fa41e21ca05fc0bf285b14849b4542b8bee1982a12c16928370c041a648d591aa487205fc8c92856506c3f7897b079a02fc05680571292130479f83cf284950aea0d87ef12f6017402b88c9129213047a242138f3e1be443942118426084430f54298e7e1cf48c08697000e04daa0dc5332835509e37e86e904e1509623a8f4aa8370f3405f80ad08ea506aa11c5630af5508631384b49e4f3c9c78a541b88b21fbc02b941b1e95507e2ed85d9283b158c2be541b898e12ec4648958a5631be4189503fa346190a7c7c17f25613df67be903f02fa3e3a7bec17f02f23df2a0cc4832555505620285e4a8230c5c16282f0a81f023c21353f78f3e1be4186485590aa190a74dce9b1d523a640bd8ea69d373a6c74e817d1da93a6e0bf81791d354ac603f92b102414fd61ac93f4919b3ae41e78eb6917f0ccc92e47ef8fde503c05e80bb015a016c02b801500423c443338647117e081477993f10b9e0bbc792823d1e0609949fb87ba917f015c00f8015117e1eec41588c9025a20fc08a8ebe917f474c02d80571e22016476988bf1e6e0c5c46647ef80ae503c3f7805d1e8a0f3c79f540f8fde230c229805d00ae0fba953c2f5254d503637c872128170b841bc540980ba016425a540780b6015c78748bf8b92173c45f53e584ca3c92461d4091192230a3f7c7ef27ca501aa04c7e90f9e232425d87daa80f501c33386471192502aa03c7bb017a02b402d80571e963c44a08805b00ae3c4405e801500424b7ca038f25047a099478153e581761fbc056820500b2015c00f8015281250349f281470292503c75253e580b2015c00f80151d8a0514a0793e4a81b503405e80ad00ae3d2c779940727ee50467a7826905de3c92a04c7ef017602b410280bd00ae0054010823d28225024a0a8f4b1de64fdc13292df1e49505602b8f02a813504400a8021047a016402b801f28125054464812d282f3aac0a28ec6a8132324a045415817a02b402c8057003e005413288c9025a0bbca09cecd028a3ac2a08c015003e5034a079404a81b016c02b8f108fdf016c02b866f0c8e1fbca068f10a81f23240965407817e02b4a03540d803e0054464812d280a502e3f487db09761f3c2e787eaa80b016c02c80571d92016c02b81451d59247e02d80571ded1fbe337864724ba0cc4a0287ef1193017402c848309691fbe3f785cd11861fa43ed84bb0f9d230e46184c3097e249a461c9490992247a3f7c7ef2812232425f89510496230a464c8c9049625caa04c845097e20faa02c057280a3d2aa03c5cf08e9501602c80570cde02fc056805d003e005425a8483025a3afc406914908e5500e36d83aaa80323244b9824b10891fbe3dd87ef0f914ffe79981471d9d4ff60a18ecea403480412953fb803e005409653f9840a0d740ff53f7908a078c41a4f2784ca3c9a9a4c35f26914fd627e8169034d4fce37c830ea7e3249c3e781e311fd4fbe37d87808fdf092c3f753ed8cce191a9f5cee304d23b929f4c0bd015a0bba9d0c3550715203640693a0a7cf13f432d53e580ae3aa29f1d3a9243924be02d805906020cba45fc8bf049624ba9f0c5630b594f7e02d805906594e6e32b939aa7bb45a400d825aa60b06d498251cd837206ec8e653db86024f661ab834ca7af13f40d653d587260f441da53d384164f46163824e8e971d2c9e7c73107594f3609681270a0e12829e5c04127654f2600e8023005200bc89c84a2a78f10ac1fe83ab0e621d2a8bed17d07954f1622783ca8bdb15ac2f644e789ce47929e1d1e104b54f061ac9146a77f070c164836ea2ff06e48bf53bd891a0e9431653bb8036049a9dcc4e90aa14ede15f8252a76b06fc09d5299837203cc0bc814325314ece06b8062a763012c2be53af81ee47929d6c44b0bba0e9420753ab86aa4d2a9d3d3a7275626b408a8b08a757044408d8a52a74f27dc55b811319554e863da87db02361f0a406d3a10ffa045440653a18226044444c534d80b6097401380c6a5eb136c0c2c76b03094af61aa865aa34318d431e514f890618b2883c67123113ece0218064931b175432349818c2a185c9d548f9891613b48fc84b891b3159495991a10bc9) (ReplayFast.packedGroup 6 0x568ab08c2d32589583e24683bf074d58362248410ac17123431656098d421ceab03d1bf09b558161708b36aaa70bccaa95603891618b2b00c5632be957fe08a87caabfb16a4afdc2d504b557e61e183f4abef1314ac046738ce61cb41d655f5878616a2af9c4db2be3143433155ef8a1a12daaf6c53706f157ae2b185cb1f7157a60f18378a347468c320428b8516309aaeec4ab0c594e5e318939685170a2ca2ec52b265d0a2e284945d2bc2550c039828b2bd215f41ac95dcabd30d64aca421d843a15f2aefd5df2b8d579e25e84c1098a28daaf2c5090116109aaf1c5c30b6a2ee2af0c509003a022caa155df897e130c6ea55dda47a08e4183834a9a2f345c25d8cf2abb70bd431b8318abb3389c23d8e12a987530c64b8cc3097632c2a61d5d92986131c64555d9991e130465455d799fe130467655c794d628fc25d8a58a72b01cc03c80ab01724e523e7c0bf0f9d5396ae2834aa3b3039c8ec428ba9ca02f414595c6a8bb00bc00e856728b9575622c8c88aba71044ae8c4490896568aae7c5c10b862d1aae6c66b0cb5572e03a8077069d572605580b5040a4b8aae3c3592b8a00c40b2834cab8b0c1c1848030ab8701d403981aaab8308140d451b7869e01dc8db55bf834e06ac06c8204aa87550c21255bd884a037423a55bb85960a4a8dbc66b236e0d3cadcc2d30cc156de1a591b10c5956d609091eb03d156ce2e08642ab63185426f54c5a98a136aad7c1f50715548623c861d2a4156b6179830ca2fb15a42b1917cab57141c9015521aa421292ad4d17b0471569e0a984deab4b11eca92533f89f24cfaad1c6670cbd56863288662ab3f4ac4321559d83c214faacdcbeb113a278aaccc0db0121565e8d5834aa44f0784913511987c20f7c1ec9118ab2b18a41a55593860252eaac8c10910e5563e27c84852b1b012c252558b8c5e0c0431654e5a9ca0a4a33fc67f0c7d56261808352aacf0b64ab35587874612c28ecc50923b1561608a849aa9cb15a4a7255838aba15e243ec2f50f3221f2ac0c1152a1d55fe0158292aafb12f4689557b81b20242a5ec0e1297955e63bd879caaef0bd431c861eaaeb0ecc2c64c5f8c6a317aab9c4bd197d55c626084bd15ed55be275862caadb04544d153f7a7ee44eaab5c07b031155a63b086bb02a1559e0e98378aacb07840ed89f4aac70bd418654af89fa0d64a5755618c46196aaafc3552835557625e955b8236543aaacc0490125555e25e950f9302543aaaac6350b7a50baaa9c22d061955461ce8447081d553e8899111079e44328ded1bd26294fde17a93f6aa9b141421f84a1090e121420a554b887e11d2aa4d21d061e0bd466d55478b8e16ec5de554583c2076c5325543882a10fc21354d5a9aa2ba2aa0d53f1b9e1334532553f898e132c51c553d83c226c2a9dd1bd09bd54e6016841491a71414469553786b64d0aa9ac1e108b2150aa99c36329c154c6333866291ff02fc47f552fa83e15faa96c2cb0531545606080c32a2954ae0718062aa53054c98d5527805a00740965525897a4cd43215523897a190aa90c109061d547e23380c6aa3b045418752e98c5e4ba291dd23b0c81546e08a91dc874b0e9420a53358a121e7c3d387590f064cd2a8cc66b0cbd545e22582d32a2b0a640178414aa27072ca88c0fd02dd543e32094c78f3e1be43ac94c6aa1b08b42be550b81ce11d2a84d3f70c85541e3d08642a5af172496b52b1a5621e7aa7ec11b29f954160188309230b123c31647958f2a4612a81c11b022a2682a80c13d29ff123c08354fd83c221cca7dd35106f1489e1bc92270c7d53e637d876ea9ef044c8ee54f5803a08f2a79d1bd0c7d53c60e2838aa9df0f0ca4a53438c5e4d0aa76c0c1040953ae2a1847788ee190a8e3d31b238e4862a74c7830e52150ca73c60f06f1539610d857ca9c711942a94213842644eaa70c1f72275537e11b857ca9bb071406342f180a20bc2a6dc115023626aaa6cc4bb097a376aa6bc2cb05dd53560ee8a2aa9a74ea418954d183c2060aa67c1e31335533611082d10531532e08d81e11fc153267f090170a724072a63c49b298b187418754c3897612f464b54c1897a12fc4fe46ed83761bb2153c0db054d19f621c867ca78f0e549e35379885e4de23cbc1c10f2d4c261609308a89703c4a2554bf806e0202a5ec2cd27b923d627d88f4a97718cc8a7537f88764dfaa5cc0cf00fd09e61608278a96f10cc3d647ab83861eaa3cdc2c30f35527e111949ea8ff10aca3f54b5839a517aa27c035289d503e284940ea2b70b3c8ad533781ba4cda997c4fd265d4bde07e92f68f1703843c554b386aa0d32273c1cd09cd15660e68558a363177c8d854b18cce19828a1c2d1228552be0b484ef0c560d42a56c06d00de4c6a790c45105a6031a77fceff04ca3c82a55c5b50c7d52a62e48646a94f0c0419354a5859a0982a51c02b003208f2a50c02b06a60d2c8f08359091605baa4fc31f04bd527610c825ea93715942bd54998c560caa1dcc3930771525e22582d30bc218029dbc20f276d5256245852b0961524e2959326a92319a43314f95809604ba7c1cf831f2a4112a47c4ff094916de2db85c11c7952362b185a8972316d42e18b90a917038417751859e9a46147a75489a912376c2e18b8ea91317142e08bc0a90f376c2da8dd689cf041427354858d5e)))) (q (q (ReplayFast.packedGroup 6 0x169c1f94215867e08543d89236a67b106499e56f38cda191ab3fc52b2cfd5bc61468281051547ee0e2807501ce47eab77c1c502d906760cf819caddb478412f482980ee01cc1568828add70704a2956e988724f52b73c42d27a95b9603b82d1018d5b8e219839907695b8607881b102b95b7e07e94b4adbb0e4c1e896d2adb7037421f84190126007420655918aca179a4bbc9770e41520e27c9482a80315f43f5531f8ad64c92874d1b5030542ee06a837892f7178420749778e1a25b24b9c11b10e5128eac884a292db0bdc1a2494985f60c62493c5072359243602e8059091614ac25c484585ee187a3f4c7e910891a0e341863c91db0bec1b1831890eb017402d80590b5a18a419747e98fd202fc49390e910e922961ab931e90eb1fa402e805b217616b23f4c97b12e616e44bb85ef00ba015c31a80bf0f9a249c3d286810fd224341708613102f114c1f747e992ee25cc31a87cd0f4a1df42dc85ef0f3e1be43f494010b1e25b430d855d114a543418647e980b60164497832f11da22943f48625243a045443a81111292462c283881692ef4b144bb56d9a88615f2877d32505125652874c5cb12d925de02d805d12ee16c485dc05d00b250824bbc05d00b601644bb940121670cbc31584b492ef25ec4b980ad017a0bbc02d890d05c242ec4bb805d216616242dc90e90c76174c3e685650f4a1ba4a86826ca1d3017402d90ef21d2162c85c56d78b4e59a2a71c50129c551560a19454ad8319acb605667811e599ab22c4fd2c89545e2f09516a8e70d5ca3954bf819a52fab52c4f72d49059e27e8166a8eb0e8ca3a54a1860e5282a08c053282147360d891cca8530144a144f8f806a3e3ab6ac03b07b20e4cb69c497075d4f462c586e527a153eea7d921cada30b9c17280c6ad9f076c8e256cd8bfe1982b65c11b24395b260739216ad8f475cb62d1b524395b0e33082d32b720d3c081816e83ef07dc31f48eb822223aa8e2c47b0226126c8e291d6a6ef0b3c9bb56c186aa0e22b5fc2b305620b9414c56bd85360d3ab5dc5e7228616c2ae0c07500e65702b46cf3f2d1a3d3a195c13d06555ae6b3e9184acbf01d403980ab016a597ab5bc62b06515ad606b8094ad67159c2bc452989fa14a2b58c1431d994c261ae81f925f914a6b3284f30a5207340634d07a612341ab57c569046a15eaa76c0b129d95ab60e291e4ad5706b40d480f726c95aa618291e4ad4f132c6f056a58a364c9a9fecee727fa3acab51d21917dd5a8603a807706a15a7e32981acab8302ac05a95c0ac970cec193416782ce592ab4ec2cb059e179ab4dc2cb052152e601c94b8ad33086c14b56978c5215e2b4ad55f066d4c36015930cad0b5a1469a84c11a995a1625e96849da73b4c75f5693974a092c7075691897a2852769ced32d13050c77955d787461032984d5d7098e5a2238dc0f1257e1c6c984568f889a0f2ab46c3d31e895a2e0b184eead1333a467684bd19e55a1eb3e862cacef59dc77d5685898e34c2b41c1010c595a0619084b4acfb0c0cb3e567f89165992b3bd6771e3159f61828030acf7110c2375679817e20e2b34c2d504b936eeb348a33099636eab34c4c5097a28dab0cd0df222e0d0483655dfacd256faae3d5df2b8e5864709567784ca3c22b3ad267096d59ce08a863523b9345e24783050c59216604788589a0f345c6835671a1ee43841b9908eacdf140c974528b81f24a2ab36c0b301860812b35c509084d44ce8998f18acd307240d356678a121092b32c4fd09d90e9e24683a6acc70bdc17a8cd8acbf08140d156579a2a16e45b254e7a9ce15020e8c13f03a1595631680ff0969593617086128ddb083c376564b892613ba8e4c13f097144ce1348f089bdf31c45a1824b189d008e1af8289004605a41a74023acc218c42b282890bce17ac225965f081a0e8c2bc96570b6615f4011802f0aa2592c03c835f0bf617dcb26862d04b6020c15782d929164e0cb3186510a0e59542e78def05e608b41fc85ef06be472489986130f221db4b29834ea2671164aea8ce7170e44cc6d951c985e6327467b8b9b1bee44ce8999221061937be2e78deb1bde377c25d8dac9bdf37ac6d68cf5173237bc22c91c8acc7196c3339654acc318c41af965cacbf592c2b282890bd601e42f3835f011e1424a6f888708060ac4167823505de02b4072803102ca06a2b2ec5032505596e37586d0acb3148c2aa565785120d7c9a5565587de1762b29c1532c9f57c426e564b8c62593cb2882890aca17ac2f3844b2c960d7c03c840d00465932b28c6310a12462ab27c4fd231559362fd80c702c20d3ab25c35f01060b9c157564993e213346455647896a4b442584863817e218ab22c16909e507c62a9855b0a4a07c2b21c35902c20d32adcd5b9069511862348461018d590628384a4ac7f18b4a40c56d29014c8e2869322ac7b18a42d4563ba37e4db2b1cc52f0cbd21f631b887cac6f4ea424e5607ac0e1bdab1ad5af018d565e1809597294d547617a951cac6712fc29f563183c65162b17c6bb0f0d58b616994b0a6a347449a8830eac571be435a56298496163ab13c667296258962288662aa3f006c015812c88bf117ca8f428b8516311ab11c0df00cd5886023812cac3f0b549e1561d85ea1f7ab0dc5cf27d958662648dc2ac2f130c64756158b664fb2b09c5ef0a1a) (ReplayFast.packedGroup 6 0x3bde1348ef6a3770f748934fc981c2019a426c1e123ad200e7e4884d100546de1aa91b6909b46ec468884ca3773f248dd85c3107546ee2e08fc89f9b11ec089849a909b21347e44f83a27646ec89b484f9f063f32425c84f2f3a212abdfc82d13095ef62828936af770bdc3ef57b986aa5a828e0d1c109bd17b603c80770bd95ede39e96e2af6b0d7c97157ab80ee01d4180918c9f935eacbce961513293df67be8fc8af6701dc03a9588af631cf41db50e38e86438abd7c07700ea5eb2916c07700ea48b2bd6c355069d5eaeb0a8988aeb315acbac5427a84e0c42bd4c02f005a0c2abd3c5632ec15e9628296d8af4700b4248930b2e4e13b2bd0c08706ae0acc0748426ac6b0d7cb1a579f8aca00b41448309264a4acc8c6844b02d61032bcec07700f24acabcdc28906ae51ccbcac2b12efb036c04957718ad208d42be554da81e5534b33576f869218b29cdc52b0cbd28164f38a0502362672984d7172edd1efe3128657004e01dc00b80732d424e6c3df4f8f8c6e483cab14e8d8c6218bc2e94e8b87ca176a744c0cb01de3e3a737c6310c5e176a731c7390ec5391ebb886550cae193c317979b02925df426284cb1cc639bc7388e4706760e2c07080672f2a0fac2ad4e63af365dc4bbe84c50996052408486310c664c24bca93a701be019c361862f03f23a2419d8e911cc60fac1f48e8d28da3a2abcac6310c663832bc0c1692abd4c26317979b1ca20cecbbe84c50996052408486310c664e9c318863326123832bbec1490c6218bc319977d2f2a5e0470c5795821218c431786331d12125c70c577daf2a5df2744c62f26120cec744530983f24c243618e46af375e6c317863114e158d6b689634af3718c43198a53097a4b54532579983f2155abcbc28927555e5631784c5022a044c55e579384165e4615c824eaf1f1a2ca27578d885a4564b71578b837e514abc4c0e5056507de31b81f6af0f3864a6c8e36af071304bc157859b9e53646de5783898e3832bc0c62f097e0454661577f9c1e132c52a577d8c5e18cc6588a5902222c3abbdc4bd098a299abbbcb0f022a2af2bbac9b3161e12fc58f54098c465022bb8c6312ee25dd4bbb84c513915ddebba9776aef30b4c15557778c5e5dc45ab8115139d5dd6bb886310c5e170c664811514e15dce318862f0db95dc6318862f0c665dc42e18e18aee318c43198ba6adbb00f4b6e576f8b5616c41e185daaedb15ac2f3576ba73e4ddc96257698a0a4d0ab14c6392c5154462959510aecf07249cf576586921564adb57638ad617dc2f352eb8c660d7c9755761ae2e16c2baed28b00615d6e1148292aeb317dc2d4541f8bde184a504ca650ac628242bc51498bee4b12514c0df03fd28262d985cb0b92271c53597590c861e7c3ac8a092eb62912504ca452ec211e42e48a6b0b66172cbac86430f3e1d64504866b229227d42418a5129b6126a504ca292ec2172453585b30b965d6432187a90e521e7c37c89f50676120c528975d21c20bdc17a82eb143228241ab934b0536507abb0c5c914d616cc2b185cb2eb218c431682f313ea5d7ea869508aebb0de44ef830f03a604249a494daaeb718c417089df145219ac8c5914d0a0a13ec4d58a5114b611ec24d811b13e95d6651b95e72eb229443848a44ad735ae4018537788a24ddabacc4c109062942babc5f72b455d562988662aea707341a657518bee16aa793c48b2bad252612589489e0b3c9c782574f84324c1aba6c63309f2196aadac0ef036656d2ba5c4f70a0605baba4c659055d5be628396f88e970e543a583faad6b0104b5a556faade0d429c7c6370f9940e6144834f069618a408194b50bd53e269c790391f115b2636f868b297d13be07b80fb09dd589603b82d32d914e3e0bf8f88a4370b1412850e3836a034c34e50a3ac4a180284fc2d3053140f631c824b11d93f7689b836324353e367c690a321c609948654f8d9f1a09ac13390b09f1b427c134909c9ef73dec0be81791f193dee7bd817f20793f267e48f6491cf4e3c4734fdb803a018a7e6cf6b1f9a05ec7f04fc79f8e05ec7ed4fc99fba05ec7e457479ec63d647b2843b04160e4c1e893d09f133e240bc8f76a07305f481c46dd977a1b745e04bbd8b8616d45de46dd8b7238f201bc0370dba52faba2cecd028e3c92ba1cf03028e3b1aba0d1e104b95cfe0158126ae7b4a2c093573b86ba06a2b9cc22905215cde110859d04b95cd626a816eae6718ec2ed5731862e04e2b97c2c50d255cb605780c308e15cae17d8344ae5349649d58336ae4f07340b656b1ad623ac2917c06f00da3dd27d5c43108763eaa09ac1b3245e04d2b92c7370d215c8e022857904795c861af966ea8f7191c329947b05dd5c7e58d89af03c62baab8ec0df038e0812b8dc0e307d611d49e5846d087e1092952c0d325495c662b185c90af55c5e11082d104b5487e07a921f02815bb6b768261020203040a0522981c248a2adfd5bf038e069a8cac04323295c56021812cae27037c1025711a6260edcb87c00b002208fab86c48309654ae61ea92b8ae1710f4218853cae130144029831cae0f1014985570585aa0982b81c4f929255c06224840cadff18ac25956fbadf6277c25e89daadfb30cc62284bf13c95bee26584c518595be689c84a0adef102c27656f5891e12d23d8c355069e0e2c0e296c8867f)) (q (ReplayFast.packedGroup 6 0x8f42b1972287b302bc06094bd04b90eee1768f5c847f5b5c7b280c104ba16747b78f6b07b2096c18a8581047e3db40e781c91ea23d54be686b30e860ee47b1423fadae3d94060825b087208fc09f8f50847f06bc060825d04b65b5c2c0859d062a3d947b7813907b21acc3a183ba83b33dac05780c11d3209347aa9169028e006c7a88f5f03b23d64191825a83b33dac74c824d1eaa051c7a881cb1ea601b40d180af22d201147ab81af058a082c33e8f6f04ce606c11f81d91512508c545581b9d3202bc7b59169008a3d5c1268f55028e3d440e58f53058a19f47b782670346019c28685871eca0f9c2aa939f1379601e94b96e8aff31da439f467d9d323d8c03383e907d63d947b480d30cf90bc60d782c9087650a4178806f00163d6c1de858127115fce14d82ecafe30b247b05675862a096aa5ec01b22d151ee11097172fda49d6166825d1ea249d407080671ed23dbc1f685a72fe549d67b18581049a3d540708f6f062a3dac1ef814700ce0f9c7b297cd23060ee21fdc42b072a0fea8b5c2d5089e1802126d47b1eca3eac1268f6f1006015cbf88f691ebe45ac00d801924ea52f4b3a825d2cd20b34bf08f70aceb0964b3a54bda2d6006c1268f6f24de3eacb8b94bd04be5f7ea119806a8f709347b780df2fbe3d7c9378f5704d63d741bf947b06755f7ebef97f8b0030f9c7ed9152aff3606c7b8824d1ede60047d5981b2ff23dc2c0dcfab089e1b64b6b580188825fee3028f68aff309347b7880301be4954bf0c6071eb95f7e7d580df0182030c36c825d0786019a8adc6e70e860ee27d5cf59049a3dbc06f8fab1ee2456c7ae919d00ce3d5c1338f6b0c0a5d1c1f38f68a2b70934bf34fab9eb209347b780df1f563d748ad8f6500ce0f9c94fc6111ed1456e1268f6f04d23dac7b1839307b2161c15c926f1eae082c94f4fab859e037cbfc82ee849b5f7c7b28fab1ee2456c7b5824d087210b47b68f6907d64582126cf632ff63d647d58f712e6e4f54c0087411ea219ec932831524de09347ab57df87d2588a126c20b049a09948adcf5f22b63d72006c1bf00a20c5c90086970cf2484c0068252a403001c0049200a49316041e683c31eca01549245731856a0b347ac8f61041e0c5c12986af22fd4f4ebfa8f68a51b1694316413781c64a3409b8f652e624f4c2c0858522a65f847b75731ae621b8a9e9d3d324e23d5a09bc2c70b1604dc9e8d7df1ec504de39f8741230219ec09b800d049d4a361e683e71eca3d8c1c9843b2fbe4f4439f800d251960667a881b31ec660641f38f652fbe5cc439f581981c6605c0315731a3025cc47b05817808a3d5c1328fc91eb960561f48066b0270fa42cf933b0795604600b80790156200c7b38f6f00c60fac7b483e92f6e3d92c07c05701c2031ac06cf53067a05b2c05c06f05821a5ac04c6111edd5edebf780d308563dac95c97b70ea55cde15a82b705720af47ad8f592e6e3dc2c02c6091eb948a6110821924520d6c15852298442086491482acacb310c47b846d9804e08647ab98050442006c03183e91ede08942bd980724aa3d8c01f83e71eb6082411986d90dd659640e28f6104f23d4ab2ccf691ed63d5429d9659176d601e7ab8f5d055a601ac02c225044208b405980df01c603847ae82ad300a0fa47b7857b300f09ac59d58059ed63da47aa853b005e397c1e591e10b3e15547b7826b16716006bfd8f590572037c7b58f6324de019c7ab83eb041609947b496e70e8219ecc01824caff73eac7b882d50b3a097400d916a9f5717bc7d58f512ff660047ae57fb9ec610ec7b593d50e8219ec8ce8f57300a0b34bfd58059eb20b1c2c5820b04a6600e18b8f60b003037c03383eb2fff18247b44fab81be3eacbfecf6907d6019a7d5cf7101be071c1d98fab1eba46748b58f6b1eae005cbfb80c52ff748acbfcc37f1ebd5fde02b925524b23d64ba386e51eb55fd63088f5cafe718147b857f18b66037c1d9845307da019abf7c3d51ed55fb61918f5eafd710ec1dd57e9872a3d8aa19c06f286547fe8ff97e78c0e3dbabf2c4e9232d519e0d99466afc706d47b05467895e3d42871c35928cd3eae3048f708dcb1b947b7879b84ce46747ab46e59f920f347b183e907d63d947d5858b07261b947b180e100de0b1c029858b0f3610ec1c9831524ca3d547b08067079a0fac1db90e31ed15f8600e9164afbf162c1c9843b07794d8e4ba896ca3e745fc8f99362afbb0d7c04181acabcf3cfc1e78f4aab8f571c6ddcdbb2bce5f6e26684c714a15f664d389ab097a26cabebc4c5099638327c4cd9b097a3622437cf8910dd478625491e0afab0d5c1a54ecb9d5e051476557d3897a31fc25e811b15cd5bf66c78aef0236321ab7dd6fb2df95f46b3e832895375f44be98a9b022a2a42be9c11102262f42be8c9db1332046c4e8568b89fa5a2abe3c509083d4d4e1c993529d1f5f1c74757cf803a0f2abe6c1b3027104be023812eaf971d241fd57c9936e270c08d8996af8f391c73357c186760ca2b3dc62f067639429f5d1f12852003c1da4efb9e6a3c241338efaa26726bc585811515713c168998f349deb4fac77a4b8181ba1074b3d49bd937a29fe5c081e303ba29fa5c0cb8103b62a1a4dec9c7137a07844cb4ef79e0a5f0477b97c11df15f1612e832eaf87125c1e88a32af833c1413582671e0d) (q (ReplayFast.packedGroup 6 0xc14a7f42798d8a1bcc13c41019d32040405892cc82033d84b418f5900a603f47a9806d0cfa06ec378919f020210a4227845108961a747b28f6d1ece1d3426b87ac82031bc407e8f532d063d6408080ff004a00ac72f86ed0b0216547b7938126fa19f4107834124121b7c9059236a70300341348f5d26f3603c74c46ed805a1bc48cf80fd1ea601b433e81bb2d063d6402980ff02024de434d86f300561bb4b888f5b04f3083c13c46ed80a6397c31685df0dd94df67ad94672e211bb63768f5aa6f3397c9bc8f6d086a3d9c9be862ca6f3397c2578f6526f210cc7b353798c0247de2ee862ca33f007c012800d0192161406384451ed11bc607e8f532d063d6400f8025001a3dc437880c90b0a031c7b48441088610fc7b28f6d1ece135c9c097f90f551bc67b880fd1ea606ecb418f5900a601b433e86f1233e02a434b87690e7a47dc9e88f64a3ef03f47a981bb005a007c012800d095e3db47b587ab26f2135426b8f691ece4b9422f85508de33dc407e8f5303765a0c7ac8053020203fc33e802b1cbe18b42b597111eb6083c1a086f1246d467e07f80fd087a10ec7b6919f1ec91bc6036867d01da1bc490591f70d2a057c21d843709aa3d948cb8f66ae230a649ec8292ad075fb4b4156e39ed24ade0718e988cfb4adc7b083050cfa397c16482c11ee23d6c2ef9184a56f4adc15a96838056096a33ec67d2fe23dc2a5ec13b23065b8a33ec2b5005652f414c867d1eb552f601282b5003e4adc01680190056397cae2848f04ba52162d1862ca8f34f648d58352a8cf177c316537d889617749be542988620b2434b54118a7206dc7b2842d300e3daa9aecf631eca0e4c216805500f20f342c2800d08924d747b894111eaa205c02b80e124aa49647ac8f5b1ec2162c0da97b130155046229824d07dd4d762248453001a0b3cc0783eea4371d0c7b18fdb2dce3d9290bc3052d053f6ec0483e91d31246e227800d059e603c00b88030f163dba3cdc071085e16141268f55028e50447b0474f87d603a40334607859e485a1dcc2c304f508fe7ae8f6f0c0e3dc20f6d429076904e60718066814f029c00e81391ede45940ecc01d0f163d74b9b824d1eaa03441ce8f6700e23d8c7b4842108563dac29d83db08ba246c3a794670d2504e6053839d1ece3d8c1c881391ed210ac7b483dd0b0a09347aa8f6b0a7611743a9873128f23d5c8ae97f48273029c0718fda814f1134b4780a71eb2169c2cf8f711ede181409c8f68835f003415a82bd03b104e67b7880300ae003407192712dca4954bef40a7895e3d44b478581014e3da40d7858502723dbc2cd8f71058e454a09cc24d1eaa04dc09c41d9b01e3d7209cd68f0b0212bc7a881b3027106be0538f69049a3d542578f5103665a3c2c084311ee251f47b7813702733d8418b9485243504de13382691eae45747ae40a7849a3d5422684af1ea206ccb47858100ae003407180a71ee251f47b78f6110060c5c063813905a61ac47ad81358cf64eda053c24d1eaa3d440d99819026d003600680a71ed23dac1ed8f62801b3dac11f8f59014e3da4006842f1eda3d840e78f51062e07247aa81cd26ba161429d81472e2204d2006cf61014e3da42c283b9297a1e6c7aa823f1eb2014c0d782c501521b5c0068f51039e3db429c971103b207b2b88c0af01820dc41b982ef1eb907660e781d91ed9003611f8f59014e3da42c282c5001952f60538f690b0a08fc7ac806d01423d4c0e58f5122a700347b0479b847e1e6a2c2c0d305e10ee62c083b91eca029c7b4823f1eb23a641268f552e220fa47b78f6b0b0a14ec7b89153014e3da411f8f5900a606bca5e9156ae230ee47b280c3015e3f6c1e554bd847e4adea5e8f58a2a701bc0388f5b292e3d9a1dcc23f1eb20ee47a88f61058a06bc0e58f5300da029c7b481c71eaa034c0e78f6d00a610b405487690a72145a7d5c3cf256d0ee67b5823f07723d543cdcfab1d310ee60538f6907aa10b4069853b22a61acc3aa845c814f08fc7ac8e992ffa3dbc0538f5d0f360ee28a9c147047e3d64c0197cc8773029c7ae8e9907725ff47b7823f1eb202bc8ce8f611eae45a4162820b003a454c12743b98dce1d0cc0f97fd1ede3a6411f8f59079a0f9c7b28f630b0e0ee2053d7fd1ede3a641268f55047e3d640d7826905720344c1083cd07ce3d947b1858707265c4494e80a6a2a716042c391531ec9608611f8f592ffa3dbc134981f9d3202bc93897fd1ede3d8c2bf8b8f07be3daabfece9907d602bc03354bd858a3d829eec2290531029e053823f1eb2161c21c82511eda073c36cd8031ea10f6606882f19eaa093474c423fb03e3a647a8824d1eaa08fcc0d97fc847f08fc7b2982305e108fe7b793dd047e3dc41ec80c30db26082178d7fd27ba0c541268f55047e3dc47a894bd24ea3d7406882f0a97b02bca5e57fda7ba08fc7b88f51304e5ff47b2582787b2030c06086d9303b167c12e423fb03a08fcc12ce9930473d44126981b1ea96076057981cb04349d4bf053dd815e03049ee43d987b23d44c0fc0af01823a648b4801b2fda096a1ecd81f07b23a62c0fc0af0182096cc0ec01b22d23a6233ec2c11ec10f661ec824d1eaa19f42ce859f1ee23d94bfe981b828e3daabfec0af062a09347aa97fd01a60bc61788f608cfb095c0998f6f24ea3d741358f57008a) (ReplayFast.packedGroup 6 0x40409b8f5d04d209ac7ac8f57008a086401883a12e4504de080800b1ede200c0d7824d1eaa015c00680e124b249547ad8f5900de083c3728f6100a604dc7a881b507ce0c5c7b482530b0a484ca14410180163dbc401800d02023d640d98f5d01c249520d9c00b2fcd04060058f6f2fc204047b6824d1eaa06dc21e800b1ede200c0d78057001a038492c8f5b241250cc37185850ed23da41f3924f08e904061268f552fc6002c7b797e100163dbc40181af00ae003407092591eb648247b086e30e321da40d9831702023d420d9d2090dc61c6436f8749013600341c6836f1ea60cf48f284d509d23d9c21b97e907f9002e1788f6903d63d443038f7100163d941f4859b28fa47e401781d91ece5b5c7b68f590f363daa005c3bd1eba5cdc1788f690b0a09347aa81eb1ea23dac21681b3028e0f540f6800b27d5181e1de8f5d05e25ffa0f6c14707aa07b21dec0e100ce3d8c1788f69049a3d541f48f6528225edc7b6935d1ecd07ae0f58f6905e30fac09c41eb849a3d54bf1824d1eaa00340f58f5d01c260441de85f505e23dc47b68449095e3dac9ae97f722ba3d5a1dec24d1eaa3d9cbdb83bd1ec90bc628681eb1eba3d8c12682f108a6181c1f4878b073a3dac2aa981307b62e34c0b8f588c0f10bc7b182f11eca0f3c1c99297076917d622582cf301d0ef60f58f5d01c260520f5c09b001a397c0f58f651ebe0fa4033814100ca02cc2568321003a1eba0f5c1eb1ec50bc61268f550a763daa0f5c393079e09347aa842d2e6e16147b5853b00aa09347aa809b001a050418a8f61076a0dcc39f873d0dae1c6434b81eb260a01b40bb980c83db06cc0f642d1885a0f3c94a42798c0a3dba09ac5650af9041e238850108e9040604d800d028212bc18a8f6d277e1eac1c6833d09aa47947a940a781d2181a04dce5f005a029c7b281071ea6040c082809b085210ec21c84331ee23db47b384e923ee105204dc2f1013604d47b88279231e3db41de81011ea219f407681b3303647c209ac09b231e3db40808f5105a23d641de867d014e04d47b2409b85a23d640538f6502023d4433e809b0bea3dc409ac58b22a5026e06282d11eb2029c7b281011ea203b404d858507b23da47ae8fdb059e0b2c09d8f711eb61ac42c581348beb0b447ac81011ea219f407682d31ec23d6c0df831724c10b462fa867905a23d6c037867d059a3d741ec81011ea23d840df80191d32492403246798bea0b347ae83d902023d447b081bf05a23d6c03786f08beb463c7b681071ea6041408181011ea219f4076802b1cbe0ef42fa8f71290a09e41318315259a19e22fac5f51d32041c7a98105020200b400c801f004a00ac72f825b04ba5a1c2cc9275300917d68c78f6d003e00940068f6908864adc06343bd803e009400680c90b0a031c2218f6884f3041c7a9802d005601bc0388f5b1ece112c2f0829902d6105211fd3132e1e0ef2083c107047e3dc4012800d059e467c9bc823f1ee204047a881b900da029c7b280510cfa10a422584450d3a3d9c7b4874307325fbc1da41079eba3d8413c83d9020e3d640808f510f46029c7b2801f004a0034357427987b208fc7b881071eb204047a881b9014e3d94076802d018a0b4c7b08f5b062e0d0413c874d02be10cc26a8f670bf6105211fc1071eb204047a8823f1eba0f642fa423f847e029c7b281071eb2162c0808f5105965cc47ad423f814e3d940838f590b1604047a8869b300608fa34dc1011ea2041c7ac85f5814e3d9421d81b90cfa01b4028869b0ef2162c2fa423f814e3d940808f5101da007c012800d019216140638f69088610fc7b687971ecd041e0158107047e0f64a378f5c847f054c083823f00561bb43a6423f814e3d94080802b08763dc416a86c504c5041e0838f6f047e16141ec8f691eba1d3c74c423f8b023d840838f6f0b32167411f80a71eca3dc421d874d82023d4403681b901da19f433c423f814e3d947b8843b02023d440dc806d00a219f4076802d00560c543d68f5d07b2096cb8b86950d3a03147ad86bf0e860d040af84d50bce10547b383990779041e0a980a71eca040400f8025001a16cc08382d5047e1abe214842d2dc6031a11fc101014e054c2d9810705aa467c7a881b900da014433e80a923021d348bf4107ac7a16a43138106814f029c0808f51047e600c7ac423f8d5e029c18a802b0b4e167c911823e9fb704047a88025001a486a357c02d0d5e0f2c7ed937d1ed1486e0748f6124aa0c5c7ac4fdb9d3200b435783cb07d23dbc3028f7112363f6c7ae518f891e040428684b28d5f04047a8867d01da10a4226844708823db47b38f69038201c42c2982523e1029e0808f510cfa03b40538429089a111c2208f6d1ece3da40e080710b0a19e2053c0190d5e029c7b4952b1d31029e35781011ea2463c7b68f6b1d32093405381471ea9463e2c2802d0d5e0f2c2c0848f02023d4433e80ed1cbe0704217867900da48047a98f5902064a32357ce99231e1acc1f38f691ed6486c7ae86af123659628c7c1011ea2463c966c1b305e1463e0808f5101da04ea357c1011ea2014433e80ed005a4b3416682cb1eb23d847ad81bf00de463c34b85851ed21abc9bec3e71d311abe1e58581276a1abc9db52cd804a00349bc47ad859a1d3601596748de319f4076802b0cf21bb618a825e8d8b))))) (q (q (q (ReplayFast.packedGroup 6 0x333c9198caf097a46ac651850923421e7c3ac8039007a1ee465c85190a56524c7d781912039448e9148ccf23564b546609233195e12f48d0879f0eb2519465c85190a56448a93ad1ab2452333c96a8cc113f632149198caf097a468464a845917b61e9c3c1854303c22aec3cf8635234a1d64651934902121ee428c5261a5aa33044fd8c852452333c9198caf097a46ac8d087a70f06150c31a860f2475497e0f09458a35748a48d5524f8a0a4ca2914c6672452328a91ac52b2a6148a6914862f229a2f6a914c9fb190a4b546608abb03c248a43238b5505c2516422c8c950b9e331a914d2d51982199c6639341245232528c0c5610ce527ee4fd9233195d27ee8c092d5198212fc4fd5181a49e333c8c0924f199e328c91a8abb1eda32e45ed92d5198219ac1ae808f25d6569465752558a56198a927d2351576328c924c50906ba4d0a91acca30cd657c491a877f25aa33048ed89faa46b48cc6578759198e18c45ed918b09f632e47e689faa4674aec6515229899227ea911c66723bd486e3a182d0a413156425a51ff83c658ca115c257045547de2809282a373140c8dc51ebad560aca8d5d181199d467e2819798a31f234466351818b862d528afc21f0aee4c1a8acc11b0305454e27d8401084914b622284748a5314a420480c70a5a5a2a899c5f7260143e62b5856f0531436e0728204a0cf5ea41cf4fdb896a03d4b234f71851e08aa7b7c5f729613d8617b83109ebf42b41a090bc9ebb0b8492f4ecf9d9e4e7a4edc9db1ebe3d847ae4f6d8a564e7a7b5c63906313da617d87989ecf2ffc1708b309ec312fc7b04f658a563d8e245893e9ec3275c2e789e09ebf276c6078f5d0b9e30ba7aec5332df5276e25d84c913b53d6e01c83ab2e4a01fa7acc2790c4e5c1a7abc14925353d56088811515c53d4e303857523664eea128c56504f204d447a821b00920a8c1284f518b3a5c12292c5251e8b17f432f4ecf8cd60e241c393770cc105b60b68173039a13b252ad13314aa044c08d89f894ab29540888cac9d67109c27d841508413a6633892bc835f0a6c0d7409d899e1d8c3a387390daa0ed4052809d03d1398e21c8537076a398c2674ca78aa2329c1f74e5faeaa0502653c43f0819145621a85370a29246e0a492a523d64a6a0d3c1a9008e069a475c04b009206aa3d6c5792596159caa147a381ee05ba3cdc0d90f2f011c0494779ac5648722dbc5b7290d0a5e0178291052e0b4ca3b474f9dc23b941328ee28e9b011403246f585120d5c15846f1aabe4eac07e9389065d1bb62e187cd05c248d2138c5c30f9a48cc13846e58ca2109a33ec6d919661b6433e86371a124b1431a8e230cca18ec19d86e5065212ac9cb8e208dcb1b6433e86371a124b146c88a5b0c6a388c5d782e10b86199429886610ca6194430b8301077a35543718b112bbe042418787010f52190c71084cd11a23712371c1db022253ea36cc67d24b516a61af81a68adb15b41e385a88d8b43e486d834120cd19f633e92d51c491ac615682b30cb20d5ca8b84228d5f14046f8469da3560cba34dd43b069519f631a85f725aa388a33cc5312391181e016801d024d17d60898115156916be2c38b050222329a2c3c113022a2aca2c2c43f083210422c1d77b2efd10f603c844926e9081e2328206886f071451443d9839a47921dec3012d510eee7998ecf028a3aca1dcd5e71e890ede2b585650ba10e862b8960a86df03a48af42e3a7fe3b9a163c2f511d50b0e14485ea84f310142f54251812202c406e91a70525093e06e8090849b18a419341ed82564ff20f5c35d07150766328969e8367034c96e410181b60a7c9b9409b89c605ba005c00b1d310036083910708e9002e0d9858103b2002c0f68f5c801707640d9858102023d9404d8f7100163dbc4018057001a07ac7b48445018e3d8c16a82d307a60e4c7ac8f5b04d24a7490441eb801660220d9c00b1ede06cc0808f6500163dbc0f58f590b0e026c7b8880300ae00340f68f5d0c2209a47b48445018e3d8c16983d31eb6456c90441ed82023d9404d8f7100163dbc401824d1eaa015c00680a7059e17d47b480c71ece161421683d708a20e647b683b70a7245620f5c09b1ee2002c7b7880300ae003416a966903b2031c2228f69245218441dd41d980163dbc0d9c0e101c64f4a080c00b1ede026c7b8891b1eba0404071929e835f011491e410181363dc448d8f5d089e002c7b78803049a3d5402b800d018e0ad416a82d31eb23d6c7b08269041e04042c0824f24261bd4171410181363dc448d8f5d00163dbc080929e8137002c7b7809b0b02160c7b281012ff504de031933b2f9d040607198008137002c7b781011ed6026c7ac81371eae099cba34137826e3da40808f650876002c7b78f6307a60e4c1db87410cf6026c7ac82c70366038c8ff8f5d035e3d6c90486e50db106ce071800b1ede09449db826904ce3d6c7ae8f57035f0b2cbf9409b81361ecc0808f650876002c7b78f6307a60e4c1db874300aa09347aa93891eb60b0cbf1869d07b23d749c381ae813704040058f6f0bde200c02b809b0b5e06cc0228219006215b42d441b38bde002c08085af1ede06bca3d97e0835f002c7b78f5702023d9421d8f6307a60e4c1db873b24163d6c10683b8820304042208f69026f002c13c410180163dbc40180570136) (ReplayFast.packedGroup 6 0x8d499c88d8842f0d5c1af865906b6077c10b835706be2b549698d4d03c22dbc2e194512815085e1ab835f0212196425392d3286648bc6344119a5a60d7c1ab81192716085ca19c4bd15b2046c6364217a71619641ad835706be04640ef92d30ca650cc08d821718d950ce24a925506ae0d7c969863b15ae2aa423d93f710fa08b48b594298aba15f29c5c65906ae0d7c08c81092716129c56a538b8cb20d5c1af81190212129c9b352938a1a3da63078540842f44ec3d387832be256720efc109159e318c08d84a71a49046631b92d324aa0d7c1ad82fb25264e2cbe981df079a19043cf879d0eb21c0ca149709021a046c08c8c7d111e320423d946511a23da41cb91811905077e1ad835f25a64a4c9c597d324aa0bec31b86410f3e1e743d3870d0eb21c0c3c197092852043408d811918fe31f44478c7702b211eca3291a508b25cac1a38f69072e143c288854306d2085c0ef8674a8530d7c1ad8aab15d22bb49fb93918aca54329c5d29305f6042432c835b094e31ec9c5879f271e2df29c5c6f9061a08b46c681351b114a4e17d863706c64a4c89d94e127161e7c3ce94550e1a1c0c355943b226d4a4e1b182fb0c6e0424969835f0cb2129ca14870d226e5caca19837727221c8c0a292930e0e1aaca1dc31924164d8615f9360a8670d8ca14870d2e5618ec0a481792fb150a61b186370e421e7c1ba94118c1a18fa94cc36305f644eca70938b0f3e1ea40a181b701de515438687290d5a44dcb9583750daa01bc15b817925320344a2d850f03d14b4e32992d2a7ff0f4475c53eb82924f8e0a38ea4a7a732ec8eb8abca7a305642d753bf843e08f29ddd68f28414ed62e48d88a737056493ac11b24e94e1e0ac960724394e062a895d709694df6b5b84b4a6f302dcbe85375989e2afc08d8cd4a6e70f94a3e45af8b5e293c08d89f2a6cf4d9c91789e8a6cf04440898c68a6bb10ac240535383061b2c36386fb237e531299ed3e30f7143a690e81db21d14cee99d977702260444658533b94b226cc08d89fca6631becb7e921d190d02060658080a6270d8cb95464d89165a9428d864ca5bb2b8425d8ae6a5b318a419452cd898a5a9a520d2cd1bc236ac2648a40a59b4b346d784bf14614b3625d84c314894ade08a900ea53f0b8494ec45924bd4a5e65e8ab703c2320294ac657251a0cba92ac65324a949d6b629158a4c3046c4d0523383c6076c56c522fa45e2b5408a899ea45f046c0888a14a33f122c295919ea4530a6415651ab858a0b048564d9f86be195ca6f973c88b7116c6cf8b1d03b629a28d0cae103c62bda8cfd3270c9b1934259518fa26a098c16a9590a2fb0adc93d4311a7520c428bccae90236362271acaf91922376caae8dce96472c8c08f8e351c7e557470b4c95891614ac9cd9703192a193425c88f90bee55428b5cc6f1a9e356c56d955d1ac5448e312862b27b940e6297936682db05b4279501d820605ca378c3050de13ebe07a8e5e9f571004bd14f8b86ae40e27a1c35d2b5d3cee0e492d88a5b03a42964ccf8ce2467a5c0c42d1f551b6629986d88b4f169c8b545458a8a2e02665c56b2ea1331e21f933c99830514b754cb982f25b82657c05b2dc9328e33694e28a4b19a42924c9589f24cc23cdc1990f353216035922e82eb072c0ba4c73879e51aa5edc35b2d7d2d561ce958695770884a50471b83761c6a4fdc1452d1122ce2808f8a9163159c8be471d8e3a514a3d5c23b047a086cba4471f80961c7a04dc1cd01ee064c04d476989d245e228cc3d326a50ee61dc95e707aa0f4479e43b987723cec1ed8f4288fb04940919480883f1404232841e88b7116c0ee81e315d9116ea9e8a2c85bb132c23b91da83af14f426c845307f25f1a08fc45b08fa075c663811f03a61da416e41d7a5aa33044fd8c8503ae331c08fc519023d11f68d59229199e4b546609233195e12f44fd8c8508ae1464b85847d0f4a2d54340964c88b748a466792d5198248cc65784bd13f6321422d81e50a32150a3b4ccc713f632148d59229199e4b546609233195e12f428c811f03c22aec5ed86430f3e1c343b4861d08f632e427e945d292631cc0a9836506891da69148ccf25aa33049198caf097a46ac4fd86430f3e1d646428519023e078455d849b02124d246514519a35648a466792d5198248cc65784bd08ed0b768d59229199e4b546609233195e12f445888b301521da416e8cc708ee047e08f8ccb2452333c96a8cc1246632bc25e854308b2234464a42dda5aa33044fd8c8503c22aec16e8ca3235648a466792d5198248cc65784bd13f6321423e879f0f4a1e9c3d487590d021e0c394853d17b64d245aa810905c21ee430987ab06e911f68d59229199e4b5466092332a4632ba16ed2d51982047c6658459231e325208fc9fb190a4b54660926103a611f40eb82dd03ca047a16ed2d5198227ec6429229199e48cc65784bd2356498465181e1157646843d2868105ba17cc3098453281e2f6a23ed2d5198227ec6429229199e48cc65784bd2356498465181e1157646843d387830f4a1df431a84570be214f45ed843906be023c2c686192669047e45888b301521da434b87310d46448c93a9229199e46ac96a8cc113f632149198caf097a18d41e6926103c6078428c83ad001e11f408f86828a3327ec64292d5198249840f08abb2452)) (q (ReplayFast.packedGroup 6 0x53408c835b0b76555c6c492bb06b635fa2ddd25506b60d7c30b814d0c1a046432c86532406555c90e86f7242246fc17b8d8515c605642dd46178c2e4b4c0a6860d0232495490e87010f521eb454381591b8a2344711946b175d2a1e0a681190c1a487438087a90c2e4b4c1af8af711a22c6ca358a868f5b053408c860d243a1bdc8df92d306be19643298b6f0f5a480c3318b070a1a4db25b7c14d0232183417b861725a649546e2867d23aa2344af147ad829a0464306921d0dfe1b3430b818700f6053408c860d243a1bdc17b91bf25a6495432c865324061eb46f08ad588f657ca3d6c6590f5a10942d983f92b62475230bc14d0c1a0464969925506be194c58c8e2102b2487437b91bf0cc6143426d847b1c1a4aec6fa460d8c2e120c1ab92d30c1a2b4e3848d428c2f05341ab92d30c1a04646a6950f2d0a185c6ad83570b9635745b9946b0f3e357c37c88158aca543418946179abe4b2c6ad460d902a0d7c1ab86170232053430684bd15aa2b4c6a8863516de16f4635c2e1244d2b4e1ab8617023205341af92d3102a1834b42863b11a245aa306c35f06ae543c56a81e10c19205630b8357029a04641ad95571a49185e1ab835b0c2e2052507ca0f155f07740a8488da51245fa40ad2bb1a45185e1ab835f0c2e4aec5694781a57637f230bc14d023207843c0860d8c1a0de491d87210c2e4fca306c60d03c2190c3d3878327151e061ab84cb2576284a0a6caaf25a649541ad811906ae194c0a689e913e627d44f5815903c2534436786cd0f0e1c9c1bc86b7a526198a0a6caaf25a60d5c329901d18da132c0a687812be2476a0a6c35725a6407463684cb06be0d6c631923324aa31ac08c87a10d6e1d6c320814d0f96223431a813318d22054638501d955e4b4c92a835b0232194c80e8c7f1966076c0ac91d70d961b1c36687a1237e1c9c1bc86630a1a4d7280ecaaf0232132c0ee8ab924aa0d6c63e943b155e2bb6305860d24bd2ae60ee84cb23ae1b2c36787a10f0e190c3058542955f4b4c1af8ab5157212f455892bb155d2ae61af92d3156a0d6c555863b04022bb214ec135023d085e06f9270823304644a692d324aa0d7c14e82170c760d5c1ad8ab929862bac10085f5203a4f4482281dd03c227aa80ec63b06be0d6c5558aed9336078c8474aeb82e604140168aea95732ae41af92d3053a25342fa835b18f627c40f184cb2876253414e934515da2d2a55cc35f25a60a744a685f50c760d6ca608ab913d6266c0f0943b136e4d142de88d113f12ae614e863b06be4b4c4a685f529820d6c0898aab03c62ae4a1d45f5995217d44fa4b238c2e1f32576c5bd11a232b255cc29d06be29e49a285bd11a22ae208cc29d02320d7c553894d18ae0d6c9698c5118b6078425e943b0b862d02575d01d02e2544c06181cd23924a541e5429d82121964253829c8b770d1c575964e853b0d6c14e85bb06be3d545124aeb87f209dc9598d8c8b770d6c1af829d023616ec575822d026a2bb2575c35b06be0a7408d92d32fa6085c31d92190e021ea4321864128a218d45918aea8b770a741af835b0b7612548bc45bb8b762536084922e8b770d6c6c4829d853a042432c84a7023616ec5d3925525a6042410b8659094e0a7408d85bb1c1a045c70481e10ca605644bb836506ce2534331850d1c374ce4a0545bb853a046c32c81090b76129c10b86531c3608b490c86ff0e021be43c187a90e4251bcaf89466a8df4b4c5d288d11c1e51ae31a85bd0c7d519e0f094e6a8670784a054e1b8b76386c86cc5cb2845386e14e811b0212196425390d90b66526c5d585bd1c35436632c84a725a6436409a8baaa1b3436439187a10c7e18d409a8e1aa1b3502c0f09065826a384214ec35f0cb204242dd84a7042e0a745419065161618d42de863f0f3e1be490c822d161204d4586506586be2344584429da5a60d7c2dd8217053a2a1c2e190650f3e18fc31a8b1b11a22c62832d2d306be1be490c822d163204d458e43438efe078ca19429d86ae49541af865306865d540b884bd042e18ec969835f06b6080419d967120ca0a741a090d8a2fb0e5c8c04343823a12f42dd821706be519c1a18a8b11a22a221a1c2f70c6a19043cf87a90df21c343949219068645f41ba5467822a49541af946713512c8e4688b22a8cf04742dd83cd28b6170c23d84bd0c861e7c3d387590eda1e0ca3284d90a7a10ac3a5545b8ca657c2591c35f1646194ca1554518b820d7c2e18a80a877190c3d387830ca650ceaf8853e8b8f171c5435411a56638429aec4db0c2a504299cc1e10e421c9c364876d0f064c5c26e8541134b033c9ae497792ee0dda2ddc1090c764b4c32c85bb094e571a2ddc5bb134a4ce29c5c60f0a8526960f1938a8b770d7ca19821705ee04244d189ad134a16ec52a8563132e171cbaf45bb8b765424116813513612696a0c89a4a8674ce40f0938b86b64b4c1af82010c76423e19d908ea6730424969835f0cb2536c99c84a714a14ce6969835f29b604240888b07245f1964253421782121964253821695bb2b440888a10911b0d5c1af92d318da2aa463281e108b220162e094ea842f0d5c10b8c6f06ae085c1af811926ea0d5c446888906be195c93e922f18cd085e1ab835f02324dd4969863b0cae085c08d8805101245ac56e8ad3245f159468b857d29be) (q (ReplayFast.packedGroup 6 0x1d7c98a84db2656127421a80390102145c3ba868883bf0a94969925506be0d5c1ad865903be34a46c88ae702b2480c6c396cb0dee1bfc8df86cd262a4cac1fc807b084a35f20efd25506b6077c6c981df24aa0d6c329835706be04646cc8d2715ca0a949a08d6d0f5a289a0efc65906b604640ef8a0f2406363a507c6530cb20d6c1ab835f03be283c9699255054a480c6928159159e289408881dd040204ac7df8d8926822baa567c1df0ca619641ab835f0b8e480c1ad94b124aa5d540b88d25141e05649698cdf1b162df4b8285b9049641546c493411ad61164828971b1db1283e9018ae283bf4b4c1ad835f054a0d5c32981df0976283c5a18acf25ba4d045744b439a424d046954acf82b24e6cb6585372c761bda507c35b023234b41af8aef02b2125432995f126da4cc43b741df86b60d7c152865906ae077ca81933c83bf077c3dc87610d762d0c3b087012a0648745078ace968757fc93087b8929b4ea43dc42a5a5a649541af835706b6196490182a518f631f45558c7f18c627ac2fac1dd16dd0a9632c835706be253490192d324aa0d6c15285f5169e2d345a18b4b136e26f45b7c4bf2389213642691792c2e32a2426c9ed13ea12ec4f845f58cb2194c170884d0bea476a585c6132c261502426cc6d18d20784637934118ca12ec58545f585c2076c1bc87210d92076c2fa8b6f268232d49d3884c8beb32cc2fa91d696df076c5b78c8d191612fc63851db93d227d44f981e102b20de439086c90eda213408484a715aa27c2152c35f054a29e28e5c363239640f2152c2e106be266c1ad92d304022ad432c82a524062ac2152c1e306be12fc84482a5053a2ada8bcc4c9097e322a81dd313207640f2847c17302e2544c082802d01860f2c25c494da5a649541af811906ae0d6c32c945b18ea2af465d8159190e330c0f0894d0efe15042298ca5257632c423d92f500f6109a4a6cc75157a32ec0ac8c8719860784364876d27a64db408484a719611de628687790cbd171e2e3894c9b0b07340b8494d8ca619843bcc5f7023d1d6e38787110eb61b343b887b922b214dc9b645c786b604643bc85c70ca619842fb8da88b8f1de408c85c70ca6198495d85f71c091adeb62884c8b8f2534969811924aa1de42e383570d6e35846ac8d5303c23614390837905c22dda6c2c7590f7212ec69e88d11ac51ade329921d0dee1bfc8df86cd1a46056471381e1243a1bfc3c186530d6d348ea688e272bb257ca4a6c1190ef2171c329811b129a19842fb8e1e9683129c70947798cb20d6c96985c70ef22d0469186531b0a45e48478109094e046c32385c91ede385a847c159211d45e632385c902b245e490e86f70dfe46fc36691d71b3614dc9b692031b1145e6084811b094e36226c2cd231682171c3bc92d306b619643298d8522f2042408d84a7276a191a8bcd1790c8e17246cd5179a67a487437f86cd23ae07749018a249b0b1de42e38d2302b22d049698d85211f423cb6294d0a11f487437f86cd23ae076c5044d858b8e2d0496986590ca6042408d84a71b0a407632385c91c19361632c8109094e2d042e381110236194c8ef81e114662c2c4e14d238b8e4b4c1ab835b0ca6348c6c2901d0c8e17246ad501d8c8e477c2e481e11a6e2c2c5ba4d85a95234aa691c6530c8e172496983571ab6194c32385c923be0d5c32c8d370976480c6a74b4186ae194c5a086470b9231ba638cc8f191627b40f091c496831de42e381590ca6477c969925506be0d5c1ad86591682323c63b81e10e16314c575820113da31c425f9203191531c60ac904496830d6c3298b41295232025a0d2d30ca62d04a548cbc96830d6c1ab835f24aa4b4c2e3865323be1de45a086470b9232f426489f696834a7c0ac8b4f03c21c2c5a08aeb04024112385c3630e164c4a3bcd25506b6194c3bc8c710c8d1eb60ee87ac98e317246c947ad82224874b158d848ef3171c969925506ae31c469187790f5a38823bcc1db02221de26c2c4c902a11de63bc8d849c471be41a14d858ca6477ca548dc68ef313243d681510ef2355a691c65324aa52a452e4c718ca6191c2e48cb496df132458545c7a4aa0d7c2e38119162e2c4c3d6c6532951171e08c92d306be194c3d6865306be04642e391df11a22c922e3c65306b60d7c08c85c716de2bf44d9835f03c613245858a8e96df0d7c329835b0232171c5b78c710c2e2bcc58dc9a709922a0c5798b1b134d31c624a8d5118e21dfc3ac87b925ae4e9a638cd51092a31c4691850d0eb21ee4bab92249aa312fc25d89a29a4731c428683432eae26c2638d1ff0a7a11644d14b6f957a477c556899b14f2132458dc1e316170b8422c9458950f045499e47ad963e191c2e48b188c1b1a04a0f45c795de191c2e48ae88b7718dc8ea414da0720f2a08cc5bb029a183417b811924aa194c90e86f7237e171c3d68a8723aa185433e81592be52a1e2e085ba8f5b487438087a90f59171e0a681190c1a487438087a90b764b4c1af8a870b8e190c26689aa950f053408c860d243a1c043d485bb0f5b131cad945bb8cb2480c2dd46178cb2480a2ddc14d023218342dd921d0dfe1b3430b925506be2a1c42687ac950f04640a6861706be555c306921d0e021ea45798b0911a22c2ca358a828f5b194caab921d0dfe1e0c58281e10d6f1adca7d45bb8c2e) (ReplayFast.packedGroup 6 0x3c5a2a6c0bd106a20e4174922b102e015c1708ef8865b1f3c41c80bd00b2015ca02922b065a0994a0b432d80b2015ca0942e98042153400a823d05d21fac19648358a9a0ba43e7832d00b2015c0108863106a4fac4234863a7d21f3c41c805b00b2015c3a79745028e5d0c1328ec8906b4c1c3f5c5cf0675153605f80bb015a015c2a6820527e2230c779454da7d2218c05d80ad00ae59ec3f581fd0a060d7c2a647eb9072015c3e7881700b20b84ba28ee485d3008400a87eb1072016c02b80ad017a0ba411c8ef68fd7016c02b8839017a02b417787cf065a205c02c82e106761fac77a88352d611fae05d80ad040a5c840fe47cf8fd61f3c47fc32d0fde0cea3e7c7cf11fe173cb79491786b250921dac42d076910e602e805b00ae3c4c21c8f0c8a37146c47c48ff86760cb2423c05900ae3b140a28ea89073211c47f80bf122e20e42e78850922f59e402e805707e523fe196863b06751f8602d805704ca3c422ddc2f50b751f261af808f05650cb6482832d11921f6a196c32d120a1f0a196c90524ba245ca1687e9092a016c02c87f528d220343e4850d0fc218dc19647e18c821e7c3d3876d0f0624343f0847b03ae1f4a3e4c8ff287a1f249fb822d2801449602d8059062e0cb619687c8922f497448287f526d2555c29087e8920b016402b801f002a232409683ba91ff017402d8059293212e241ac8c927f5205e41a9125122e170ca1b88ff00ba015c9b485210fd2232448284bd0c861e9c3c188170a794496a1687eea20b15ac874c5f70b613e5614783509f270a241a74f7f86aa572c7674f218c5218ac2d6961f2c79388e2f285eb05a65ce270dd389294d262e2e786470ca2262a4a4c5cf0afd15ee2b482190af51a161b189490d0a51aa6c5cd8b02fa05ec7ef4d8b801605e47c94d7da58e4bea699c117055534b603a94dc9a47045c15943d387a646ea638d12522560f3c89645a58b4a1d32631c06b00e23dfa5d6c4e50892575a5bbc69b23c92dbe25a94210c562c6a5a1c06f00d601c47cd4a7785c229da5a0d13909492c6eb0596b8960b500c39d43af892e00f41d74aeb8c5a124e24984910061283e882860921c11696022916901624e1410c85a50b3a168cb9145a5941e04dc2d24a0f808a45a405893850432283c11e45a5808a45a4058938504321694b914ae7815645a256fd2df018a145a56ac5cf25952b3e7ca857c959b0b0c2259324955f012411e4a8f83ba2b7a53ec573050e179a527c35705120aba34dc69b06a5283e2e5948c92f7112c4bd413787d2604c2cf802f026e02c412e495780ee3c8246cc06d24d5232e07492c9088a00349314825815e030c23a48218c664b0a3ecc35506951b2e9dd91728d77015c021975c8d6f122c259460d8cc24ddc33145c783464f5c0ba451781d211d224ec9db18590d9e910827483bf0a24ac841d58e12189c2be411982a625da08bc11706be04640ea8367022e075408c835f16062c94594856529be171c5938821104a0d5c56f81df0cae08d446c8a8f080600c45078d1715990d9e592813516510a96465861283ab4b4c08c9255022e077c152835703aa358432c8367093a04245a0449d9c4e487437f86cd23ae076c53543679c4e0564329849502365b2c37b86ff237e1b3469141d58232495408b81df054a0d5c0f081d5093a0d9ca068bb4893b12740ac81df03c2046408b835716ee50341528357093a056408c811703aa046c24a92d306be0c4c116916b026a359a24ec2a503aa077c0f0811924aa045c1ab865322b21b2c36386fb237e2b541b3d6cb1ab1075632c920303a90a8617086e283ab077c0f0811924aa045c15283570ca6382c4ab8d53175a05644bb836706ca1ada08bc1df054a4b4c1af835706b61964329920303aa127415085170c1a2854329835b06ae0d7c92a92d3054a077c32c920303aa127415085170c1a07840ac897706ce0d94100812b0fb2270cbaa866302e2143408b8fbe8d6f198c2869353022f045c70d460d83c24e6c28b82010256286c9a08a110976532a28bc1e10222136c100812b0a2e57fc25f87610d762aba28bcd4f268234c42648fe089b7044435b42a183aa4b4c1af86530cb2480c0ef82a506b6080409584db079a2c6c1ab835f054a077c32986590b8e480c0ea849d0a2e4b4c1ad82010256136c52789af0b7e267c4d6845905c226c42b28135045a0a8490c85e70c1a1bf2527c4bb03c657fc08a95688a2f29f44cb97bb1505136e26d81e30a2e12fc08a8fe08a2f2bcc9a08b0889b7268c9a089ac893b077c0ea925525a60d7c32c9203054a0d6c26d8b05040204ac4d4849d03c6045428b8af4941f0d8c81e87070e46473a24ecb05040204ac4d481e3022a127226dc1d50cb20d5c90182a524aa136c6a58a0f1b721eb45274a0f8ca64d0470444db83aa077c92a92d306be0d5c152835b02360784329865924060804095851709b612ec7f045178ca64d047f084bf14b9136e6998a352d9612fc71141d5a4aa4b4c1af865906ae480c0ef82a506b607546aa8baf1622381cb6586f90e42296c0ed940a83ab194c32c920303aa2b646a6811b040204ac50c81db1ab64d0469a849d89863f820eac65303aa2c1ca6d89ab267a130c57b9341163107560ac81d5093a0444528449da1d229420eac15908f6046c9cd96cb03aa1bdc37f91bf0d9a)))) (q (q (ReplayFast.packedGroup 6 0xe2234ec3010516557c9d595130d393be631984850c593bd602382b2897318ac19284b89dcb045c158447d8a0e189c23e84a4955f0aac55782ae9dbb131426089ec82e703dc0b94ecfa73e11449624905827a241202bc0572a36355a766c45111113b262ff85fd018d3a865df863b1d425222763c81711c53a862d98bbd1c6b0f0cbac4bbf8b862efa6edc35721dd226624688988e6b142439a4dd9828656d26e7c5010ab536c620585e49ae30d7c69bc08f0a1206a202bc4c500ad1586284856099230abc8bd8aae982b0c040e781cd28f20cba5c7d513065d2be61aa939f258a5d949d549278c66249a0c2c18509bd2bb6184964692cf428c33042fd92ce0bf43198db1182a28e6282918a92cf35c457682fd0cce2e3c4b38a3895db4b545768ddb2a7e373a576d2d512ce2be46ec8aed1b9d2e3e3198db1249e305251ccd371ae22be451c8c9105422e3a6eccddb1ae22be46e7864303c21e9ca7487a89baf194c3304dc7a1fa3e948808c7321f534b60b0883499df14bc0634ccf86ba141c31995cc992b14bc7a240bf817e06aa5b7d75523c925469fb8637045a254491d4b41aac621cc58dc22d15d704244ab4967ab560bf24acc4052265255e9a495670f91254616c87c8868b0d7c1a24933a4f20aaa496d2f72b7d0bf617e892d1ede3762497c76f2ad924b605d82fd85fa36f2495c55902de0c24adb41f1999e07c429387e883e3140c0f8491fa9a61ee200ac0151681244e00a8956921b00546964905802a2dba47fc01515d5124e00a849291f700547bf48e3802a2c6a38fc0150e3d183600a860c919300549bc447d802a11f2294c0150a51230e00a8ece887b005421e489f802a520244cc0152c7d225600a91fc814f00540534889802a58d243ac0152d0d1fc600a87f090c70054a824851802a5ca2423c0152ed5210600a96f8907f0054b124839802a539241ac0152da120be00a91fa905700549bb47b1802a1ec2230c01508c1205e00a967c88bf005422f480d802a57123fec01524b11fd600a93108fdf00548d747eb802a499a3f4c01524d1031e00a80c688c700542314031802a00c23f0c015227103ae04280ea8edf046c08989ec8d07076c1bc42fd85fa4b5471a42fda5aa0bf46d8945d06b2376c3418dcf1b8e11ec3b747d386324c923b7cc15011e376499a828922764d2c67741f1802a19a40f84735802a023c9a4940f2cce47ec0d546f386ea09dc16c888685fb36c417e8f651bb10c4623d811506225612341d4d91b9d17c684f86608ac30d7c047966703560fe4ad3455f8ad65aea17ecdbd182a157c17e86670c5e36c41ad914d23ee34dc6e38af91b9e17d451c455f9b7a0bf46d88d37182a371c3178667229a35c46488af91472076c9cd42fd9b7a0bf46e38ddb1bb2324496285f71bae59cc51c42fd9b7a0bf46ec4345811e0ac217ecdb11b8e376c6b882fd1bae17dc3f0948922660fe423d82ff0a1a1364a83876e85ff17dc33242fd9b8e34dc6ed847b125a24ac2da863505fe1f84341863d02121e7c60a87590eda0bf4a3285f1007a1d2c26c84df0a1a054c0ac865f15f21944329808f03550bfe6ed8d371b8e24b449585ef05fa53643e942fd8c6a11ec341863d0f3e1e9438687590efa519401e82fd0c3615842af83ad23021cd407886f3068a0d1c1b2827a85fb1e642c682ff05fa0e4c33947e1a9b2496c6e747dbaeb2154489947d3a5aa373a3e7c3571f251f0e144959505851eee9d884a48f6b5a7491c46b3a3f25252349c5d90af1153600a84932dee00c221cc35926410da618c862c865b078451b4319802a49fa174c51d29210b7e29586b685b717dc98f424789f6196a0f6c5fb0cc106e6a0d8336833317dc32f413b89f23252094c015295e244c1428492817f5ab40d640bb8baa4fb2056c0e529ad0056a1687ef002901761c983aa80b30bd4027c10923a9005600a885110561eec464890d009e20fc42080592a35016e1ae867103f20e2a02cc637105d015e08a88d4809f017402d8059216500560278057285a00543f48337119224bc48680ad1112226444f85f50ffa142444a40ada85a015c19b890d125e232400a87e9015a238c4ac84cb0176203428489328177235442a86350b6621d44a840ad897e0454aab88fb267a259a02bc905009f50b400a87e911921f0c3ed87f5097a556c3da85090fa50056464801480430994725401f9e1e3c041328f22802b04ec027805b00b2007c00a8057025220349ef866b00420cbc05f86250701015e09d942d017602b40ff801f002a04a402d805900ae0cdc40681ed1f763fac89290028277013c335835d2812196a010c015004204ec11c418b85f6091c1b48318817f016c02b80bf1d5a0994758413b809e0d6c00a80212606196a05fc0571d5502f627f928280fb138c331404f85d2013c41c80571e061f849f48f24809f02f441a883905d248ac02d805900ae013c7668ec904ca3b1a027c0bd106a20e405d82e9065a48ac05681fd0332062c0bb88ff102e017402d8057009e02fc7838f0d1db23a8448f82df05b601b40dc807d0d121a4c21684390a96501a05fc0bd106a20e405d82e9065a48ac05681fd031605dc02b854d04ca3b7405f83171e3502fe07981b900ae017478f8839017e04ec8f994bd0d561acc19e8eff24161afc3a1815d26fe1354794951726c2) (ReplayFast.packedGroup 6 0x110e2ad855701d2110c2384f41839a12da1f0c55b0aaa148cba543dd9e820f741ef83e11e793d1eb4694351e8d22662b58898935f092c4d74899a30a22640185225a3f24f144a948cd919a3af28f7c56b29753aae75582651d593d061ee8f4107b63d328e6c0c323d93cfe22c8b9a87bb3cfc7a583dd1e9d3cc60cf81ea948b11645224f2fae2e3d44ac84f2d87720bf2785c7092f7a1f82781c5050849368e78683d11e15360678783db1e15345616982909a0b179c2f480790631339678893e51e05153e2a7926c83ff02c406081fe97f73cc479a83dd1e592fae7978f31079e3cb25e1c2cf0c01054622c81dd0226150cb1781508d671accb3f4b1d89fa4cb2565d7bd1a292a8eabc863e951b4d5c44f887488fb11f4ac94a5785aa1982516d21919ad1ae635c96d8941b042498e492faafa340243ec07700e64e623f9d7a52ee21ae611b80148cff1ee4084856088b74f2c784431b845a3e3a121c5cb1785062e1b191ce817b0d8c989817903ed016605e8059141a131468292bb19f5016605e80590316295c25e92d514d1062e02c92bb1495016605e84c50996062c02c80bd099650c431b8bbf0c7e1e7c37c92891639016605e84cb098a01640c5d2d51c21016631b8bbf0906141c2528059023d04a64f884bd13e902f605e8beb177e02f45068ce50c861e9c35c81291596076c99c811e825302f4506811f025257dc6824129817a553467d40bd951a278c5468a2d139a2efc31b863d0f3a1c0c3cf86f9017a287c1b1867f023d02f65468a2d139a04a44d88bbf0c6e18f43cf86f9017a295c4b9811e817b0d5c31980bd177e18dc31e879f0df218ec19c8a8d145a2734094811f2ac608b43d4872908b6080496e4129977e18dc31e879d0e061e7c3868129143e0bec1b1931311da3e0c0c5831b239a090c8f74129977e18dc31e879f0df22a8c08f8a5706be1fcc5df86370c7a1e9c3c1879f0df2558c439892f045a0424318965d14d204a4530847b285221f2551c507023e558c439822d02125b645374a8d97f62a345df86370c7a1e7c37c8aa2951b2fec6c08117177e18dc31e87a90e521e7c37c811f113a21cc54692250c66502c05e845a97f7368c6c08bbf0c6e18f43ce87030f3e1be408f92f9177e2cf45fd867ea5f30a2c6d1c11f1b022efc31b863d0f521ca43cf86f9168254746f38bbf0c6e18f43cf86f925f22efc31b863d0f3e1be46c087a90e522d046fe4d81977e18dc31e879f0df2368c08f951d10e6558c6c68109045a5e946c053398222054299ac11726594cc60f1940a980f077460353218ac652ea33fc6372ac619fc13295daa63f08b4a9753118f9202b41a2526b8b9649aa97cd56310e608b408485072db14bd6158952d05654b761bc82d904ca0aacb8b9078a5a7049409187f09907092c64152c988b23082677c4591be919de2988cee846719dc119492f9c2e5474537476f8ede24bc55652c78106031a6ecc0d31bb1498eab2926295472a8c08f5289913a047a6cdd2892a8a53546cd46cb8ac61b2a342c6350d0948060509200a52b034c94a52c38b9658028dcc67123711f0e1ab87c29f5713ec7d54f3b81ce3cea794c6691e51318e0368c628f635ebc3d852b9805a51d294fc0c12d8514a62458528858f18dc1634515836e1452900c09f240106ce0db81b2a52b10b495c42158582085241cd5cb10712fee1b18bfaa5132ba44d681e31631498ea678ab49547566c55151db803a0234aa146af89ee1aba504c02d078e498a266c4c7099a28227e0d7530cc510e61e184831fb64c72094c4fd27ea10e40e980890a7e14340944bc39f8257ecb004a8b8b6a170c5454bbf977e170c2da8bc2977f2efc46891daa4ff2d3c25e8b4aa4f307742a152718ca2259a935c3c32d5e158cafe8fc0a4d3073c33151258c6e18d468c4f218c4a3c8262fc63718bd345631391250fe132b6ab98cac9a07345425e8d029e2f5f5c78b5267805a498e2469646a4c30d740f7838aa4b302c40ff524f809600c291cc4c5160d48be00e8090a44f272c68050efa1de0aaa910c63309fe441a8ffc0d9055d47f619b88faa3f7054c0c3492b839a24aa8edc5c10b862e4a8eac63123ed47161de832ea3770d7c99651b381b61e5a8d7d591256644e62fc840c9e374e2489c42a99e364f82103c63123ee0aa410351ad906a07ec1ad838aa2f3012402581ac9f77073c1974b9180621fc4b0549cb93962e445a9c5c316a52ea64b38ba90cc1272e75086310c7616cc4e58483263a480c2bf85790a0e45ec31485631f765f04197966925892ea616a832e93974b545c88bb90b862ea4ac089ca9707170c5c14b9197223a842d9856307864f8412b94232e460fca47cc52b09f223e25c8d17917214606444850aa2f33a842b191738b6615e28b5c52b25f13c1e281867123592ea62da8ba896a716d45a94bb98b8616d47838bb8939716d44e54b838b6a2e0a87ec02d003a43f289cc25d059a0aaa896c0b1018a11ca5c8c5c1172144960919640a20318c42b28d16a1fb200c2d990fb8fe215e2457c25d2cd222ba533d71f03b607845334fbb81ea049c0258fbaa1df55641574fbb8b6615fa7d2c74d0afd1b2e2b386ca9eff05f438d4f45a3664a2a794c5270cc53c6e2d283f29e2f299425e8a529e2713dc32d4f07897a2ea277fc5830b7a5f5c4e4438983de)) (q (ReplayFast.packedGroup 6 0x4f941de83f505ce4b14167863b10a20d749cf85f70cee009c03992f487eb4b1416782ed01d203841fa95f927d10fd631d85db0b360fba1ded2c5016a0b3c7678beb1d424f941ae83bd07ea211c0f787f527450fd617392c5059e4e7cbda8676877b4b4c05a92c50c762fac2e982cf0cd63a849f2939f06ba0bb492581f501d2036c0708f6d07ea0ef44939356877b06b40d185c70caa0ef42739471065d4d5ea9393ea87eb4e7c1ae830128460cbc25783f5280502d65f592c5016a17dc6fe40b597d63a849f2866b1e864b140f581ef0c76174c9ab801701694d5e9eb8dfca5a72fac9698dfc83e30b9427a81f0a5a74d5c31d8beb1d424f943358e1b05ce4b4c96285f710025d549eb53e597d64b549cf850d27ca37d28c3cecf273e0d6cbcb97ab2756305441a8281230e0acaa12c4c119ed50767c58662a6af2fac611530b8bee496a969d4730dea01cc696516babee385a887c2892f36443c00e93331e1a18a4bea4f0d85862b342064d2d85121f0cbd68ddb089634b270dc35d066e0e1a700d7a9277937c603a807909e12faea0e829c963b0d7c58e491d97d6247225cc59f0971161e1ac934a853b161c985835f1be20a7431d857d04aa18a4b2545af867616ba525c13d0651095612a8f1a8b0f0a742c38b01026a507c613811f1c02045c31a863f0f3e1be4901931d0ca2292a6f3c04726ad2c0627c910b0a5645acac993ad0cc9292e0849405243a1e8ca0d8d468b5f0d5c70d934a8b0f161c09a8a4a8b0f507c09a8b00893f127ca3285870b5e26a2580cde7023e33dc5804bad8bca2eb43324efd9e1a3bf26f8d42521b237c2929c62725a659026f8d30b026a37c417291c58cd6259a6f8d30b1be20d7431882b30cd606741c54f418ace15f2783c175238937c6a1290d925aa04d433592c51d9e2f0c30081ff07160d6c6134a4b9bce13145254cfba4a62f0c962438d84ca0e32428cecf2abe058442888fa959f4a2c567422b860608aa28dc4f70a352be67a091e494d3577419447998ce24b147678f29235a4f5a2aecaf92abd0a7614e813519f5128e318918a85f70bec1a3429d853a128c09a80590a0e18c48c58c26853b04d46f384a3026a01643188f07053a12f42628a68853b04d46f3941f0c6e18f43cf829d05ea15f42ae8799286e04d423d8df0a86f4c2c251863109fa04d48c58058a86b18c47834cf782362604a63863c894704d467d81350946379ca0f86370c7e1e7c37c829d026a25cc5804aef823658dc4b944a3a8622bbc2518cf70996280a251c637283e18fc3cf86f9053a15f431384a295df507c09a86430f3e1be4577542d81c20acaa12c63b2a5d4c2e09a8c26a30f19ac1c591872ece1fd2577c11f160233ec44e8a4a89272bbc6064279880a09e414380310926470c985527b891e595215fc2bf24f543a62b2942521d1453e2b28631229d50a609a805884ab4e2412a8932a84b166c2a88952a6af4d5c3cb80b105312e3e5c793d8a8474e241a55421ab760d2aa0fc5b329362efa38ec1c10e3916862ca85a127e31e541f882fca7c307649f8911d2b6d4d3696f84eb10b120a69f08b3e816b02d405580b701724d348b48828a82f117c213540d987e12f461754098b2e5082a03c6c305e2108288ed11d065d0cfe2ce833ea7d7174c1fb93ea90533bdc41454058182259aa01c5d728030f4c17e53fb8bee56429fad79d27ad4fce361919d055d4fc60ec86608bd347e49e285e8a7d7176417e8f4725ca4fa61ee82fc9e1b3c341328f1ea7cb2bfc16e8a46a7c30b8460542d7851a0b5a9efc3ff018d4bb68bd92eca7af17ec2fc80c6a7a7132cb48410b8216004a114c2290be14f4633596cca777131450c53b59bf237a425f8a4ca4735f642659238a75317dc9ccd7172ed94e560f08459098e150a4dec9bd21214e2e13b83f9256548ee25e86352475118e231855aa6ff101427d970709e2189c32e94148e170784385537984be3cbc2bd50eda4a6603a7a7d0d721563d3c13292cf21d94dde71b8b2503c236929b4c5b325962efa9b0d61126dd48ee170923aa2eb11848ba535da77a10920e8c0c70cee07428cfc0ab00c544e64ed8c449f8f17ac2f285fb26dd3dee89c85ea94af3dec7e3800a84c7295c13151459c3212fc71b5129a28a1982890c4e70cc9447e2f385e90ae2103288ec4ab0cc5446e0b881cd0cc544662fc85e4a21f5e6c02386f49b630fdc1e08472948b29145184d0585820afc86743199a0a01dc18c8db100612a7e0f18a9e8e9711643a54d198b6a3462681c6350c6e340a885c4f9233d2a7e0ed8a9e94d729ac51781e3163d2bbe2638c20945f28bc5358aee9dd33ba40a38ed08b5715ac2f391430b55288e51189b2a213552c2124c71aa9e31c488583d5221131c61e883db221d12460b484fd0922102c27942978ae20a5c96e43d7af0a5e0cbc343d387a64464894912107aa44721e9cc7107a6447c1eb911aa2530f6c1e89128a6af5e5415551318bd634542f24da1a26236da535c1dd03b63682511ca6b03c228ba196c32d14454d16b4796fe82db00b427c840b02d94ce62fc9638a5f327845fc8c2f186e30fc2fa8aa0a5bb100c2f550a9a1d6435413290a89133100c959410780e6041c9ca482d905a2262083c079015602e40838420a39b47342595289913e16c2936ca03049629226c0cd811e21) (q (ReplayFast.packedGroup 6 0x5247b08fa702164292231c00b1ff6042c7f143e1a19e05247f6424980ba16043618fa9214e0924873810b21a2445c8408147064640ca124d2cf1b39042e10596c904ca5e4202ec05d0d86074c08591d30492019c8b49215003201140ec81a31292191c17883e10c2e045c12281ac8493017436181d30166038c2ad82490c8e07641f68fb28493074c02e810b01561b0c07080af0162474c31786450b8e017c2e78463049256ac3594249a3a61b0c12482450a06185a359c1ad035203dcb8a446383a619641af84630c2f30fc0f18c088b8f1b0c0e98fb30e9a3ef40d183210646171c1ac86b302e9171e3618fb301c2171c15993e08ab7156c32383e92f9e01922adc6c30ca2194c0ec81a901ee56acb8a410b80ba1b0c0e9810b259e0ccc27bc66f03d5042e0e98fbd25ee068a02ec6c303a60174336810b233a01143a69169015602c4057846304934d043d5410b80ba5bcc02e866d0d86074c178855b0aaa373c27b810b1f663ef4a8984af1ef231c4578410b83a619b4178855b09fe042c0958fbc8217173c0e9866d05e2156c27b84ff0cb2155436191672a263de408591d31542091632c82b105660b2ca45410b8d864b4400c916901c20acc122405d80ba0cc4337810b0492397c7de42498cde0cc40e9801922d20194070838b06b6091636181d31f7a4bdc7bc93411541042e02e866f03a604ac967861707150176199805d008648548ca8127016200ac07c97c480bb0ccc3ad8a7f0d863ef4191901105e20174807900d0016402429d946d07b6402c1f48af680bb05247d390cf00a60924122803502fe01ac0a49113221a52e43468689036644542578731221a31c4888805d0726042a808c5b91b3b445c0a490108eb75c7c3ad81dd1b392bde9c68af6a063019c0328fb3015e00640a08fbd9f7a050c0a3900e9f7b3ef40a49030a103445c0a481471e72404490f90329ec3173403390e501be05248404f4787ba4b947a34a4f8cd6293ca0e43f585ee05647b083f507f20d1c13b92b2a123554ca5d4f61823605647b094f92629421e2b2828929be299c40697d4a10b19c43189140a107420c26584c51749420e4e184bd138d41fe255917aa05b12a48bd502b9726497481585d90bb65d8c2fb9093205a54bc9b8860320fd40b692e902b0bb20b6c598502ba4ba2e548488bbf25965222814c0e301ae10827c3c4170cb53b4e17089d49d8b0724a9849fb9da63e1c4fd81491d893e1e9f18ea89ee70b846014f379e6e40ac8168f7328da40a279bc1471f0d3ba67748f369f0f421c7c3908328da4212a6bc28305614936062924c935f26bc4ce54d59e6e3b4675a81451da152860d694a10355436e86d80c124555296b8b94a50559534e9de840ca9a31b0ca168066a99f5c14a5851a1a3424e360ee81db1add1e3e3c7865127191e263c485b08d33114434c51eb85c22cea821d771279204c2142c285045502b615880ad05653f2e1af91ea9f035dc4a634d8b9b16410c6c58f811f95532e52b884f07a23df2a63c13525e95246a48857ca98b159c52554c1ad5e00c411b857e97b7006c11b808d026a2f6a525c817149600c2a5ec2372a5d4f2631394df0fc147fe30393c8a1df47fc87754af89f654daa50c1c521b5526e318856529be09e2a4cc62f0cce4532a4ac3052a010e1633594590709121624286332b1e56a277cc56528291eee9c282d5296113e664081e313ed05b624284f90aca3be40b687bb102d524602687f0a36b054c9ed4189a36a0622a46ce1d02362c9aa43cc3302362a92a40c35b11854426884846ca4b3056465d4385a58a3b3ca028967178649641c2432b860a0caaa3dd3bd082521064209475824a59021c4c35d071151ce2019666a8e30c04a3783572b72259aa37c301114951a687c94cd0b59519e0718426a6fb18948a648c991920efc9be5463850e0d12a1bc40300614dfe284835926fe5584a1b537f82d24dfa2a6c4fd02ce1532a2dc4030ae2583aa2cc35d118551461ff84452f8d16aea9c91e48abf157c1f285aaa87b1f841b444238a124e741ae866b23161894766808f26925cec07b842307153b36335835d2c8656e49cf8ecd0cc1108e3318661039a0b3c3f491e509d2108a696d3d30e3d293e6968a4ea87751dc2f3828f006150de2029644825304a426284cb19514f7e2f385e52de24f7a0f8c1f100b54f4e01794f4a7774f4c9dd8d4ca8074f5c6ed53eb847602d29f4d7632e2e332a9f2c35705121bd404693a394ce20e29b3c6331471464e2b5910f8bee5d8c1e197609aff1cac94747c3880a1f0a580c02d02dd07de5f58dfd17d6327c0fb8aff26ce37d405a8d7f2aba378c5808ded193e2bfc611910f1a8a136c52341f7816a2fac0fb85b300b218ec8c985c10ad617dcafa82fc83ef2fac05a8d7f15fe4d9c6fa8cf900b255746f181e103ee0d8c6a2910f18454d9e5f58c9f17d650c49abcde325bb57dc5234ea1860e3a82794c6691e510d8608b83609bcf379c97a4f299e524f5c33052d38ad621d2913c50d05fd46b63d384c728c534664e58d189dbb3b74b244f71aa1e489a750c5731ee105b6242816c844f089c2f8473586be1cd22b7c0232a9908ae2b7822a94cf15c496e4927815646b2154c5cb0551214628297a08eb70dc4533454d9be215321fac11b0eb50ef60bb9366816b4b4c05a8beb1d42) (ReplayFast.packedGroup 6 0xada277c61121950af629a90c6856f432415b90c11aca3e5c421806b00aa312c862842f1a6e032415e81b3251d0af678480e121620aec85e42b79b4e432462590c5085e0adc348875512490ade86487e71c06430c1ce80ab1e12038406f90b120f20af415b90cd215a25ec2f09197297e513c27d909d1fd613bc10d924e9c07312c862842f124a1d443a48c4b218a0fec85f47e78fce369e7cb8d6581ae3c22492cd3718964314064845c8fcf312c86290c9085e34dc064806b0fce409402881c122ad1f9e3f38843a0f2037c78447e7a19206dc0358c4b218a10bc69b80c922ae074c69b8c4b015639dc78480e1124a0fa402f90c70aaa1f9c42181491f1a0efc2568feb22f6292c90f49258aaa249269bcc4b218a431c1ed90be9a3b42c430490cc999b3fac8618c8b82ee05ec82580f728bd312e0718f088af715ecafd4b279cd2196a579c62f0cce4f02575c631228d108e211918b273a07d40f7862127ae505242cc43d0fd62162539d4ef2b8d26460d582772a511bce17b864310aa542437987a8868f487437b921105ee0d7c1a287c904ee0b641a394fb02a6074c69b411986c604624bbcec5040925b604482b29133022c21247cf845a507a3b7c76f14662bcc0888c8a8e6b2a0c5a5811113851c5640b83268adf4fd430043a387464d241af8d3701ee01d4b28808f0e2a0d144438949248e454c8f2856f26c91c561d1934906be34dc07b873500ea023c31887151292454cb3393bd069254549ad471587464d241af8d3701ee1cd403a87152bc2110a38ac7c905960d7c1d18d37269203dc39a96510c6205a49a693dc87471c541d187350c6215949454735a8e61594a6f979d1292518c01843a3acc20e8c1af8509011e06ac38a979d0c6215943e7810523851c56b3096512cda599c1d18415281e594428489371e76059c38a43a3aca2599c016801d0746476410280c1279a1cd23e7d6510e2b2524988451dad961bdc8df9211262a4e2c98d416d989605b46b289911ce6380a26dc1690f9d05b662584db0e2a369c0b68d1d06c6333408c8e0289b71c546d3816d1a3a0d8c6668b2709b638e40f0870b06ee05643908e2f0df2487408493332919136e59387151b4e05b468e8363199a136c989815302b238bc28e948312da38720b6c16d1c811bce116872915d511ae328835f01065e24bee41198232042490e86f70df2484439086f325590466284808f06be4d240d581d3023105b60b686610c9e312c53e89911c7a380c2b294df28ee3b1a0b6cc4b0bf605b444c846b1c06525cb334899999a2c9c26d931b02b238bc625833d132238f47018fab2935136e666870f0df6487490c8e030212523411697a51c7905b62fd87151b4e333413b816d08d62c9c96a8e3903c225dc701815302b23d64717416d84ee17ec1a0816d08d7312c1af8715132238f4701856511320d14443863129be142440b89490c5a48ac235416d8e2a369c666833d13222c9c96a8e3903c249d470e84db1c5e05b471e44db999a1c546d384db14e525b6b6586f7242225b40a981592d4a38ba38ace030e2a359462589911ce738f48438e408e2f19aca0e47158e2a2c9c6258e3d0c620d6c3358ccd1c82380c12391f7104238bc71c8e1d27220fd238ace3d1ff6380a0c4c111113a07740c44549896212dc24781a48703167416a938486db36e4646811b15e90dae0208549266e11949e542c589d25c0214ec01b2e7d08c67768ef107aa3bca0e1c28b010340341aa93ab051e452480580810c62159432d863106aa0c04a1197b92abe1bc4a53832f0c5a0e0c0e58b912c0644fc8bc8fe30539020680689cb06aa4524805979723a6174c11d80811ce65732040d14906aa0c04a11832f20164034bcb91d32292174c1b68e9906aa196c4e5830128460cf41b88315294e0e041c1808121a242e483d93050e2a1a2ca5f8f990d863c52040c9cb062a0204873855b2d923ea43618f388103272c18a82c501020dac0e181b52136422c25582650942420c84c40818476272c18a87170e2a484c345943f0ab63bdc118908b0d8602047ce436da01a272c1aa93ab06024524a11828d2f725e5caaf83150c9e3a4c73c9009058a0db438b92130ab6396c8768e8686db272c749833d06e20c541b6500daf2e474c8068631189140361aa95cd20171954bcb900b2f021572805d00b2f2e4524aaf819306aa063c0cb86550602508c9f0500b86aa557cbcb86512012195418097b902de44fc00c802d25a61bc2804d24b29e13fee1ae86310cd6451a7f6c3592836245c0b28fe308852e463188b909fc704d4af044438fe215f202dc05b03f2110a7dec3551e1a19849cf8f9f178602c4169838b055e3e9e0ce91549f3f3c344b34f79822a12fc1a18dd78df21d646eb4f618cce4baa790c11103ba5b1a786c0232839375e187861d2b09373e0f0811b29f536769e98f0c98e3375c9a54af7a3d6302253fc017233d252611b823500611d6e40683528c2f0364aac45c785aa5d04a42859d063e3c822adc2b904ca50fa124c3cf0491118e31683e18aee528a124c68d0e620e4c1d6405d8d8601741f080e321ee052480182491f650f8602e91690086400c0a490f68493192c1f490f71f3e43d4878946d21e5017602e824924461d32124d61500ba160436182490b9a40c47d980671f7a038419183e108c6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x18494d81771e1201e4020920525f60a04200880d2319035600884d5067a10ec7f58007209603c40af809d837642f2008c33d000e412c01a8f97218e10ec7f58061000642fc01e8497012a41e421e8011232e161486090c501330af4b6e409581e205e4a249280802310ec7f590c7217e125c01e833d000e412c0788061056a0a34856801102421a7c375827c802300d47cb800302ee0044049801d2e01004621d8feb000e00d47cb90c7217e125c03c941908060044314880d2d3a010404680492cee2cd2008c28d06a5001e01a8f970006001c86484e9039a00440bb94b502e200640168103012222943b44011812a431486380351f2e001c864844909d242fc1ed843b1fd6125c01e81cd000601e4063806101324094077929b0d3e1a9c37587390e6e5b9c86097e50756004404e8d85031a41e429d8dd8813b0ad419e828d246e42b204cc007219213a407e8175294e4b42003c095218a00d47cb90c708763fac0308535013202740c69079036e034c0f486d50d5a330481281cb217e034c29a8061036e07a436a87470d461b4403c83f908763fac00183db1eae0014003839b065a06ca04ec099006a3e5c04a90c51e12010486385350a1a10ec7f592fb083642fca0c8497160e15544c785530cda134c5718b0f1506409417085c3085a42c4865878b2181026604a90c5218e14d4217843b1fd642fc01e849707b6026422e87530e620ec204cc095218a431c01a8f9702ee0fe478490bf07b610ec7f5803d240a14d4217815300c2026404b80d301aa41e485884d3053e483481290ad213a083438e847f0309025601a8f97083202540bb8166812b0b142758003006a3e5c04a8419013a5a2c0b3409d800600d47cb8419112a02740b3d2fb1e1102761628003006a3e5c04a90c9083210fc8638079031a059c83c81b7013a103c78482b500825ad40188283041229f4856827b2cb6079a04ec53708763fac0308391073a42fc860849707a20272162c003006a3e5c04a90c9083210fc863843b1fd60184b6d8551081a063485f90c1072241e424b83d11cc5025620c807909d207341628585005a00742b891e5012a4f5c9924035a18e10ec7f58061000601ec01a907902fe0ed400790c9086e412c0e68895217e125c2688e892049134627496df108605d41ac92fd225910de01a9079076a432421d8feb02fe003c8638755039e070435187a283831b5421b40359e1200d40e080d787ce035a0e0c035088e01ec21d8feb00064314007817702fa412c269890d204a070486493b92fca1b940f641c1819e10bc3454035a18200d4052d0c708763fac03090bf263a5f0a01ad0c1218e10ec7f58061079a07041f590bf2196125c01a9025014a4324b74873b0e7e1a84397944b09a2412c4e592f6814b152c79d916f22e2513452c8bbf2596294a01ad0c1072610ec7f58061006a4f5405294530d561b6c1d74035892e00d4582442d9982460cb7441c1a182431c21d8feb00c24314007817702fa412c26990252412432429a842d03821d42269c1c52dbe45dc8b780fd2e96263a1dac43b1fd600d48638061019606dc0bf85370da50e6e3ba8739085e14d48618061088e112c86090cd0c0a5fac2c483b509a617cc31f851307362364a9d400fa18a42fc00783db218d003e86290bf00c210ec7f590c729721a3435180cf092e4a6c0078f5a8d1701ac21d8feb00c2000c07781c123e2514c15a86ab121a1a2ca2790789087544c87181748fcf409421d8feb28aa5e3c35547a388763fac0bc80f100c2431c94d90be886f000c21f843b1fd61b04940843721621ff47af44378362000c44a81e7219a018406881e9218e42fc21d8feb01e201843aa929b0a6e1a7c8648739095e10dc86041e780c20b3c85881e721791d5621d90251fd603c403090bf25364aa434f41e781a2079a3a8c0ef28711b5e85f96e92c124a6a348c44107ca1eba21dc003242a3c2221bc43b27a90cb615a80c6856f0cb44d140619e120adc862806120f210dc2a590c9218e42fc06b83eb07ce432c86096e90e761b6c928926f1fd65b5484e443780c241e421b92511fd51a3e095812701f6128221bd0c700c241e40848145204a45bca2684370ca2142486392cd22c64ed221bc10900c241e48638145204a45bc00181c727f25c74ae188c2856f0adc3618f08856f0adc85f4431928634b215bc003056e0f340338f08856f3c247cb8039056e005c0228043213a3fac347843121623e34a5f80370d1a00449e744318072018483c8431086e1cc41d88497218d10de067806120f21a343a994b908ba05dc0be8533086e412a15ec2bd0e591a3e001806707d2431ca3690c0886310c421790cd10564322030c0031e1201848128143242a3faa15bc00322d101860308feb0292431a06bc00300cd0186784806100073c2486382b71a6e312c86280c9015e035c06f8f9720f214ec85f800302ee05fc0bd8feb2096322c3d190c309aa10ac6bf947e8007035c7cb8c4b218a42fc00190c1218e037c83c853b056e34dc06494b90d1e1a4436b875508ba029495281470e7b12bc81240039896431421680df20f2431c15b8d37252a1d4c3a8873d0e921a2c00180d71f2e037c83c944f1fd60324057807f0fce05dc0bd84d50f46412a3f3c0c9015e513c03f94b719990af639c8b80856f312c86290c9057a) (ReplayFast.packedGroup 6 0x8dc5c840cb9e1a384205ec0a50662252ca408c2c814b384c0528cff0c6e30b46548e0d0c62032c6a68de107462c1c9b48f8f285e18fc116879f0e1a02f46c3835b231613ec7038159263609dc158841b2821032e65480a519fe384c6169065045a3e3c5d28bbf0b7a0b6c70740a59c2232a470989cb014a353406585f71c1e18d431f879f0df2486411681351c19032e0528d4d195238346f0895307f2564413b85650c6230b44a583a31df251dca6f8b071c0e205c0ac862d263611e48e040a5a8de30b204ecb8d097e2e2204cc46525cd025604c8c490476278426584c5187e30bc04a920281332bdc175833b21c10256280850303ed018633592db05d901465e18e1a80830184020832b0afe014404a90fd1292272c9f68b3e812b001c79a406180820144030801b005e1c52030c0510afe018411b94c50af1018602095eb2596001c7828cfb05d5014600388031e690106020857f07860aa2020c57f0432001c9f6949d270a02dc0208051064a04f45c882371e6a272c59f40518afe527496c8578808315fca4e800727da3cd44e585b902d9001e2bf8007008a45a405590fa806b05b452a8583200d003e012802b1209001e2d2800706564b2c016802b2bd601149f686c322d2467493780b10166038c9868117055e3acc14c96c1000701640b680031742092c67e4007805a00942d28045000e04f440b832e800f4fb419b40059e12000e8638003218a001c861843b1fd642fc01e839507b6125c1d5872d0e560fea001c0d7000a41e400390c308763fac03090c1086600d40018177001e3c2485f90c7014a513424b93d507d61cec865864b0d42296494d89cb01da0692007c003000a41e40bb800f1f2e00d48f38f08800700d400290790082000c86290c1000e430c2998f091afa3e5c067978d079a0292001c00520f201442a58003006a071c9cf81fc80a3001483c8035008345bc7844035800e430c8608399086600d4be586aa806b409421d8feb00c25e2c85e4005800a010401a845b1f2d00160028041218a14e40698007218610d421d8feb079a42fc01e839508ba1d4c39896d3218d010600390c3217e001421d8feb218e125c78480512096025426a80990082544ca26809d07a243048a890c7217e001c861843b1fd6125c0028051209602647848041012a1354a898175289a02741ef90cb06b2074c9d992fc813b01845194099800e430c85f80051e1210ec7f58497072a01841e683e71cc6430204ad0c7000e430c00290bf086a0e5428a87770e920ff2028c0f102f2135c7ab94471971001678490c9000e430c0028433218210ac86283e7217e12bc020c43b1fd6431c24b8061204a03bc9e594451f2d001685f90c7000a3c2486483d1218201047cb84af0fcd00167848005219a42f486390c9000e430c21d8feb0006026402880952356244c0e6904b01e205e485f83951eae0ebc39b86a680a3432402a90c100a21cf204cd0c908a2431c0e9843b1fd6018473b80d3019603448628f97216201cc05393b3039a0a9c1b5857f217e4e0ca0c849714a5025685e90c7036a001c86180710d2e1cc404c90be800b42fc863843b1fd6018424b8f09012a01440029025288a3e5c020800721860e5421d8feb007a01841d5872d0e661cac35283fd024213540bb81792a26412a04ac007218601c485e81b505923c2421d8feb012a01047cb80cb2f1e1a5204ad0c7217a3c2421d8feb092e432404a80d3019603448628f9721624ecc86580990e5a1ce428c90c107ce45742a2857f094e36f204cc00721860e5421d83af1fd5025600390c300e206d4164839508763fac24b803d0d2e1cc41d54041879a4f2a01ac43b1fd605fc007401189aa1052003d0bf008205dc04a839d088e3c24003904b002243240de843b1fd603c401a8f97218e018494d869f0d521af4660815d204a13542068419218a246c04e4041806a3e5c784804100224324003904b218e10ec7f580610006024c20c90c5217e0f6c29a8497099e10ec7f580f100c21d943b186a10d524a6c660817901a9025601a8f971e120104863843b1fd6000c8608095012610648628099217d025600890c9218e430421d8feb000e412c078806102ee1b5a008cf09012a00d47cb90bf08324314863843b1fd6004404c90c081ab409404ed1e720f1004604a80351f2e0274046808f08763fac86390bf092e00f420c90c507b60044003904b01e201841ce815f01aa431421d8feb02f241e40e4816707d21e2ca3e8d1c82cf10ec7f5817920f2431c85f84972832000c865857f040638646a78bbf02b2469c704415f812a00d47cb809d011e10648628003241a481c27790b0813b10ec7f590c7006a3e5c04a90bf092e00f420c90c507b6001c82580f100c2000c04e809102ee035694d86a70e6e0ec204ac0351f2e0254b5a8f08812b00d47cb8095013b01047844095a17e112421d8feb000e412c07880351f2e431c0308003012605dc94d869f0d7a035483c819f012a104426a809d02b9035621d8feb218e001c82580f100c24a6c35181b1123643140e081cf0ea902560bb904b0876000c2d4843d050642b496090bc8023431c21d8feb012a004424b90be812b10ec7f5803d217d004619e843b1fd6001c8258061012a41e406a86c10d4642fc001843d002210ec7f58007209603c401a8f97218e)) (q (ReplayFast.packedGroup 6 0x3c2123ccbd023e31fc1cc8cbf17aa2d3c17083a3156a158ca6f8631114e17dcbb191330726256416d92d714fa09dc1fc8031196607ec661928b02b23f7415e8c5b014a46f4123439d85e618b21ccc399197a0e741d743b1aee24f2438443af991e160408f856506550e765ea8cbd193a0e8c55a839d03f60e6463f88a70cce48d408f8cb30aca09f4052810d109a5b3a1ceccbd193a2f54453839c87332f544538399197a32741ced087023d0e6665e81fb0732330c63f858117aa5dc45a7868518b6047c09a88af046e229cb25881728b632721cdc66728e10e66b0d8cbc872717dca3b42479396190c46884cd191d04a61ad863f0f3e1d64318866b021a32744108ffb048e02940948ab51f9a32ca1c8c35d0cd63d0c1c581c91d910dde241884084f33eac13c437582a64d8a1b5d7a907410d9e330939f0bee14ac34e43518ab25dba1a2c3572e9a5dc478d81e523f90cb60bf813486570f34349431b9da626d2176d6b329810b169e5946700cd0aa61b3921883f7356c0fd82a92c363582154c28d055231b2146c1fb11de356c5fb8d5f1a865dc42b2910128b6537c01841fb83f602946ad8d35051a3584b4285c118da33dc18d8ad885530aa45b9428d97ee356c96b82c51a5231b46ae8b731ab623bc50c80d705190b165b9832b058a356c1708a1904ea1ba4392868305da2b62195cd350b8a2dca162c2c51ab60c6e5fb82ed8746350a164c66727cd0b1663681fb014a34d416284c314310b1656c822d058a35841648d5b1a6a5c646ae85bf16e50b260fd80a515b2046c6ad82c905da3e9476042ed845a2b641628d611ab607ec052811b05922dcc5fb8d43200e191408b932d09f635543dc87610e521c044b98cd906622864694923328150b260fd8d5b1abe18c42b28ace858b07ec0528d5b2d0a507c67b8c6c857b14143f942a98c760aa46ae8cd90ac6170c15ac31b0af90aa66ad8d610b7a33646af82a7863604d2146ccd90b72092cb3181fb014a0454a13822d026a357a0fdc48315a507ce9eb87d282434ec4347410d83d227bc4fb8631021a14140f9410d82420434b0d89fc8243048496a884c824307ec09089ef03f623444f681e90c6219ac4fe95b30f4e1e0c4e8918b0a0227d422c87790a7907ee0f481fb13de0a34a5789d0851b07a44f78ffb133607ec14689e913e60564335911b0f8e2744a4089b713f207a419889e7299e092c829428d83d218c433596271f7a27420fdc9fd021a27b44fc863503d218c40fd89f5234a0836286939e83f707a44f7850103e7462c4e841e9841a27f44f789f7021a27b40fd95b30f521ca44f581f303d226da106c9f72c36199c4f589ef0f8e27b44fb811f13a21594a4c89b713360b8413e820d23aa27d4426929c84fb20842828d9f0fe509c619994cf02cd084e333958b06024472108c66b2741083608b89d08407140499441fdad3a49da0fdd2bb1db904364f7810d03e70e8c4e8410d93de07ec46889f9023e04d41168565136e0f3412892bb13e607cc31a863d133627443d2877d0f3e1db43ac879d0f8a1f044f8849f08f61ee401e810d22fa07f43398393072a163498a85ef02b24c941de41fd842209c20fdd2bb25aa04a20f9c5c10b6a27b44fc88d113ed07a6a0592d524c5079e473880883cb0c045c741cb84c24e24ac441c582b214720e0c65b0c4a0d2a0dec6570c4a0d420dbc1fb03e64f4429280c68367044c0888c568363079485d854283570564ace81e1262e143c288837706f20d9497f4191aeaa22220c6c631220d05fe2b282c3046a08dcbcf840b006105e602380f70322049a0b3c24b0009048696b89f681e311ec33f40e581962f5c4fb8c9f023e32ac09080e528de0b6c3e18c5d18be32d489d91dd08f61e7c084817f274d03960658cab023e327c4fb8bd701ca0424095808f11ea32d48ee8635198a45240658cab193e047c0728bd70256023c47a8cb508f60d7c0908109103a4b5465e84f90a86182ca9240e5819631bc64f811f01ca03c20afcf65196903c655b93a713ee3d9465a8ab901e103960658c9f024222ac08f8bd70a120d7c04793490356074c0e280e502be320421194a3017d057e637953318ba272c32187a70f521e0c39483790c1e150c078d2d519790396047835f0f920d14a6b80e50ffa21649eb83ff0cbe45d4335820481974d5c0af8167019605e4078417f8eda15820bcc12128de4f9411693f7141657dc6804167a2d629ba065c12102ce042406593a682cf084c7b8885481974d5c0af808f06be142417b81210356054c065822d061a4fdc8e3870104ee1ea43218bbf2ec63462065d34903a614241af886b02ba1f2438682d90e420de442380ca82bf2784afb8c2e82bb14241af808f13220d12090d2d51e2d03c650d95f71a9d03be31a8aa30b1d032e6408d892bee28aa05ec50125d1029665480a50196353405e8d870cce29443178c2d174a0b843718b07229a3782065cc2d01960c044528e10817b02f406540d786625202065ce0d019632a2069c74d29a1032e70880a5019619bc9a080d31bc103563a6813481a702940658cff01a65a4c9bc8a510aca30b492494df160e04ac03281111d59034e05280cb0cde4072065ccff174a361c1708e0d019632a405292a705ea08b41ba97190e46383cb4987071ed5032e61680a506c6353433380ca81a3) (q (ReplayFast.packedGroup 6 0x474c7e2835d0b5211746fe45a9ab96052a22ec66f2eaa4b14b13845c8b2719bc317914c8b1b49242c6458f80c202c44b3458d8cde16048e9835d0b12327c96a80d72c362bacad5846d109a5754869824b18a9162e15980450f5516268e994ce8b07528c9b2457b9fca3fa41ed8fe68913449c897858b21a5121e6d18f1083ab1224243894903a9158695887cc8aa748740fd40998a0202622a5c2e1145514e6a098f248a6b0bc407389fa8a3b177c30045199d563ac228ad0a1216a099c8544513859e52c227cc4831fb513be762971289af3cdc844902f02864002269c4d3133227540f089de89a72a7c6038a94819f3bc40678e9c899f3ecc98e43bd9e963ecc80b417da43207ea012c31500ea01dc039906d21be3ec488b80251efe407a012d10302fa40d403b90df0646341403a9619004a0c541de919b2b564d921ded0d721563d3c377935882fb01dc86f807520da009418a917f01e61aac90586bf02fa407c88b9619257e0b049ac8177250a42aa0bec31500ea41b40398fb100ee05f4b0c91f28243048496a81fa8243287c02793ed009e284c50d85cf04e21594267813504a2285c0908a1509760ef2090c505024250621dec22d099e267c50a810d077a247a268c1171041133e4e9804f0cce18bc8a68a12809f013c50d44c5939618fa24fc637093d013e510810d098a133c96a81fb13fe0bd431b804f142a4eecaae93f7133e08b47fd9428809f013ca0c44cf898a27fc0868a2117d608b47c78bbf0aca2efc2e085b504e2443c50e44c59426288408684c5133e274c08b8a1f23aa44042b281fb29be55740939419142913161d189d2893f1bec3d095630f9e18fa138c10d04e228fc51e87d105fa28c44eb908714220e8c4d18a3d0aca1314519955d038a127c51b44c5a9be0e8c15e85050d1d127e4bf8a3487eb1bec3d08b23061909c6138810d0c5e28f417e89d72a6e0d6c21b8a11093e08b451891f71ff652bc2828a37134628d41fa8a32893f28f409a82fc856f19dca984271856e0bf496b8a3b062a09c422341cb8ca60d6433181ed2b16084c2ac81ca856f275c500810d0c5e28f4333946f1422127c51882fd265a47dc1d184fb10420adc4d18a35273628ca24fca3d28de284417e85650cce04343e8835f134628c413e82511466071451a449786b6208223fc4c90986029223ec7350226045453c446585c659dc223c447139111762fd888888b7140c8dd444783b218c44e089b5022e47da0ecc447138607644e3961b00ba12ec9f685c908b6265c4e689b5246a271408697c9087607144dc839b1375116e4e083a3136907660ec8447a576270221fc22d021210f6bd28bea83ab07545f541d99382273c84189c3138e0434aae89971ff60e8c19d82eb06364382056c0ad03b110ee4a68872886f19ac786432daf3a0cb2007c019001d10d6284889888673d442bd442fa93a52921c1c67107050af6bde82bc885b24ac6c2442386f6508220cc937282d103e315911c82a313240a844039b0a423a200d0e919950ff6beb914487f75dc435c4383815e249a1bac0810d390d8e08d847b2be24e1a04ec35915d60bf202ec9bf25aa2e3402e8b79079e2d1c19886671ef256ac5c4405d80ba474c1e7405d80ba2cc202dc66f0a06016a02ec3cf00ba2de44df866f168e0cc431782fd25aa48d4b138f6125ae02745c58b89150e3ef45b6405d96ba017419883cf0c5e0d8c3338b6d27822e1a02ec9bf07f62e341e78b47066218bc41d805d06ea2e242838483094a049409191d302122de49a882f305ee0da45b6828b08fa0e6a1bac05d168e0fec5c68331022a0e0c5c584fd0a560dd21c1cb47079e57fc3b091d30e5247445bc4375968e0dd4198405d879e0174a984375a65e4c9c1ba8b6c80bb0fec19883cf07063ecc033805d289a037c04e909487070ff41e783310c5e3cac77494d506660e0c1be934e87fb0fec5a38331095612bc7ed96411712027495b433195020f3c1fd8b8d06622d1c8e983fd16b90cc61fd8b79137e2e1c5c682fd079e199c19881d517123de45a343fb879e0f9e290953086632a041168b4707ce0cc496a8b8c86630cc45ae95630df21c8437f8783079e0fec5bc83fd937e062403d83cf05fa20ec5988b93170e293c95d923516da2e240e28b8a87f707841bc92932a610cc61e78331137e2de408881db06261bfc37c86cd0f061c841bc95310a1a0fec7b48b8c87f70ba45c58b3123ae4d4c8da8b6c87cf49741e7cb8705fa2e541e78b4716620d6c31883a3150242145c6955d14722e221e7c3cf171a0bf48ea81171661013e9b4804e879f14cc5c68b79137e078c1e78201067640aa1e7c2fd07462cc21dacdd31b82557457d43af98360e8c6db426fa94605ba094d4250149035e06b826f197d035e65e81291986586c0948cc307322f5408680d70eba0d6c64e94af24925da46598ab5014a21347e6412981ae1e9431a94aa81af2d3c06b826f197e04a465e8c5b023e092c9bc8337000909be08f9149073104a6661811f073204a48a48cbe8253272c1cc8bd50c6a04a465e40d78732047c5ea8c9d24922ad4a578cb30cde229c06b8c5b197a4b5c7868ad517b62d3c65f937903f6446c64785b90c72092c0ac9055026a08b4826826f20a2459476c426f8b721df437483cf0b2618241374399848e32721c9c7590eda) (ReplayFast.packedGroup 6 0xf168e98fc50a920df4337862f2312151c2a78a2907dd036e31791d31f8a19bc323934102560dfc1be83e9077e0e7c06d823b078a08f4185804908524bb431682af0bbe4b12214c4a92a610f16317902d2a61036e3178519226a097c13091e1003602c40ff80db194610bc612439f8056528c12f8518809b016c095824f009a01ea1bdcf7d14ae31cc6c543099efa213c52b8d8b28da2782026d1d31f8a0dec1aa866f2682191c317939f01265ebc91a94b1047610b41a7804d2965040697b9209096d0136315862906120c1cb2383e9077e1464431810100990dee89a949f0fb1093e337807b2682016c0d9c109263a4e9a049c1170cde507491a929f12cd01ee02d866f23a618bc03d81090b12024c3a6931d14aa1dbc05e824b1b02121c22092e520ce47a47de93d281230374024955901221074a9b40bd940a06cc5628115154d024e3378647073e024c17285d5026a259a049c37b049e0e7c337811723a60e2c08b80d9034a45b400c80bd01250dee084931d08524e9a127c109049e3f141e2837b0cde191c8e985d508c6146c29a866f23a600ac72f45359f8a19bc32385d506f6531a28dd2f7069a18a42be44638cde191c2ea84298d9615f21e2cd23073f0424127d31d153501ee8e994cf00f5036e699809080f719bc323805b23a618bc2c9807b0c7a0e7c1e280db049e591c25a80ff0851093e024920d23a63f1431e848f08c60df41ad8091049e02bc466814113f609c2231d1d30cde4d0c23181a50715118e8e98fc50c7a18bc25b8545119a09c44fd80d90901036e1e291d30c7a0e7c28c80db2c8e189c33786470afa175206dc0db00e60064247809109620b9433b43c58cde191c2ea91d31f8a18f41cf83c50a360dfc1bd866f0c5e14d417282b10b1e5d54231458f80565bd407f927b25ee1594b884535a3a63f1431e839f078a0dfc337862f2496118c93d85650b1d118eb2381410916118a28dd1d31f8a0dec2d4837f0c7a499c33786470c5e17542bb927b2c8e2524245924b0282118e89f851a878b474c31e839f0cde191c3178519078a14d430284b7096218ac2314605a3a618f429c8605261a591c96885590a35181633786470aee474c933862f022e22ec93d89488a7319bc4c645359f8a474c31784810a91146e4fd8e9b135d12061be915488c718bc337864723a610a42478e5e8853118cb2343c58c7a146405783c50282123c07f8462878b02bc00584b5091644fc2148271078a26ba214c5351d6e3ae475f946d1d790f1646680e71d350e7e7e493cb00ce01943a68139015e037c00c96470282122c89f839f04e2532c4d7439f89ae099415dcfcf1fd2051c7db407b80b6474c10a860500f50856303812b07965a3c24191cc80f701ec2579530837f14040c6407b80b64c742c980530cde3f148e9862f06e201ec4fd837f29aa146429c82bb1d7e3a9418b81bf073e0124abd8617247e4a84a578ecb0a02085423f884d19da33a43ef8cea873f47e475d8eb70016033401c839f23d24b942108ebd07b6339a1cfc481134a10a475e80e7001901ee02d91f90b263f148e9862f021a26bc03d837f0a3208b418986ff0d9a0e7c33692e50882039c00691e8873f074cab5407b821a474c02d8593135e47e4317860b0ce600b424683c5073e12cc179830f0dfe1b3428d807b23f608441aa864a8a37474c4d7866f0cda3a6c0e693a102de03a428d84748ce718bc8e989af0c160d541e5968f268a030c25986b7227e0d32305d1f90c1601ec83392e50cdb1084936464b81b60d34bd69345053e48ba305c10d0242487437f86cd20ce5a3c35b818702b2297c1258a068b27016c8e985930c163ab431ec4f90255182e9e58fb3027217ca2c9c5930c0b019c03280b32f9d164e2c983cb2d1e030c756812b23da5c322c9c6071d5916467f98ff507b63fba2c6c47f1ba212fc6df405b80b6492433786471ede17246fe414999ca052428c44f7834a117607f9184877b27ec4f0409d8ad6166c2a885e480b7016c92492d51bee1174ad592d5249211b404e8a491bca12fc08a8db308b20ef222ec66f268249246fd409d8cde0d7404e845d2682331222ec6470baa2bac650409d8cde492432385c9193d016e2c8858d013a016a18ec35d2cdd067e9259260813b3f141ae809d06fe4b8c22e809d05ca19bc2c08966813b160433786470baa474cbb8835d0c5e22ec0cf809d0aca008c31697a90616489407f96f4833f1234247894912da00c204ec5810cde191c2ea91bb23a60e8cbb8825f06ba034cb90809d0c5e0c74259819f03de13da0cfd1ed028203fc31685770566339428c819f02921d3a18ec5810cde191c2ea91bb2ee218bc2978fbd0be23cc4ba4409d88da02741258a02813b3604138405b8b0219bc32385d506ba016c57589d880b702742c0805b0cde191c2ea95ab06ba2bac60e405b8cde191c2ea835d09860454575805b08da4b241de409da3a6160433786470baa56ac2d98271181e2f7c125809d0dee1bfc18e875f0c3250d460984bf2b09027613881150cde48745f7809d181916462c68fc30b9e164c8e995ab0b6627846178be70496164437b86ff0ebe181430c831c8c0b561425f92d5187d16468e985cf2b562f9ca8e8c2e863b0bd431c87030ef655dc18e859108f204cc8f145f39fe6002c7f88c731fdd164e7e185cf0b26)))) (q (q (ReplayFast.packedGroup 6 0x14c4a77813d0d3614bc1918caf00be2a340968e8e80bf0f0c02f833f0cc2193c534859907e5055602283ee8273571c1e1813902833db41ba4139851604048db40ff8c562bb2076ce3f1c0a0e8c62640db866e230a067d39f258a17ec33b409b801a49bca0380b518510266733865a812730fc4f081dd1541016e09586c324a21aca026c12b26ca453498640398162491201bc4c90135003600684470cde474c32380370072013402d941908fa02642e7805d01262a0c5b088730dfe1e0c96a80a508fe026e22c9278812719bc32380990b9e01742e48447009a474c02d941908fa130c04d80cf0a0213ec26180ed08764cf45ac809301b503b65b18baf10e6116437f878324f1036e59b843b1659033e223805d09860b1475f409b94f610ec91a8a848133013402d9419174e026c02691d30a72111c5b382f5013248d45db87df1761026e223804d23a619bc02d941908fa477c02e809b09862d9c21d8bb1295e2cea04dc04d00b650645d3405ba57604aa026cb9d009a14cc3378647088e474c2e785c900ba11b4264845900b6024698e807b842a18f202dc447025611f480b404d809a2e6ca188b96809b2e6c5ce8447022a19bc32391d30b9e01742618b5f08762e645cf8b33065a193201cc00d0072492418e8b9a8073003401c92492b562e5a01cc00d006e49248e98b5f088e0d74337862f27ce58745cc4037801a2d2400692490cde191c01c866f0c8e474c01b863d042a17245a8403780ba00dc223931d169611f42618ebe806f19bc32391d3006e19bc32380398b9e2d4201bc2f10d86111c02e8fc900ce3ecc032874d099e588c05880af003600645a5847d04b60504261800b05761644800820b006d003602d8039001a04348e9866f0c8e17242e682fd156e01ec026812b09f21e342cf8091099250c406b40919f8a04ac0868ce506fe3bcca1881dd01ad01368e9866f0c8e17342e4807b021a0bf4048804d1d7d024626484c301ae2044655407b85fa04347e480671f6601943a684cf027202c400d93a7195615ec12d84c30b220994800400d807219bc32385c90b9a016c8e982fd009a00347e480671f6601943a681390162006c2bd825b0b2209948008ffd07b63ffa006c66f0c8e17242e682fd001a120c03d94310e1211b46fa8cef09923d2a03dc66f148e13444f0400d80f6013433786470b92173417e8fc523a604ac00689fb1d7e3a941bf8ed10986504c68083171d5a16743018ec2801b0134095866f0c8e01ec2e485cd05fa474c3178a53141626b443986ff0ebe026c1e4859f012208ec006847b05be2972006c2fd15de126c1ed84bb1d7a291c53284690019026e25a847915de4ffc24d40918cde191c2e485cd05fa1464048859b25890246a0485cd0c5e16c446583b880f74b548e98fc50cde191c026807b025602442e485cd0c5e026c1bf81a503fe123ca5193c30a31026e09582fd019e026c96894a308ba23342cc836f0a31026e09592f705fa4dec258809b091e05044128231299214dc29d9018819f04ac97b82fd0b2e12bc22e937b0282209404d94c908fe12ec529409b94ca02946898e2108fe10ea048c5c90b9a0bf4048846d19de3af2048ca090b921734317809b012213dc2cb8548813712bc968851f24f62334a5184710b3203a428c40918c5e1554b968141091e03fc34884b080f719bc8e98faf2639013633786470b9206ca01cc05b009a4aec98e92030cb200e43cd80908073474c7e2807b0cde0134241805b263a480c04d865925764d043c6803906fe0acc611409ba5ee026c25940918cde011cbbe838a8073016c03d83cd0cde4d0402691d328624aec98e84f90c8e0fa41f2829d04be4cfc30383c1081a03343c6849500723a7c57f817b1dad00e6631906f019e41dc81b907320ea3e142158039072a4f1c83883ab1eb60554048872c819b12545238df515fe07746318eeb1dc63b547788e9d1dde00e4029820b278e0e540ab91a88123014cb97404d849e01ec33793410c8e016c8e9812b019a024497b804d0d860fac1f480db04c2002a026d1d301224bdc066804d00b604ac127807b0cde4d0431796ed01b608ec28c924b1d6a0504015801901da5a6c7568eaf041e3a9c13f95991d35036e7e291d3019a01340a5866f022e0e2c17382e5056d024606691d31f8a01340a5805b0256093c337807b2682036c4fd83bd012210bc5368a0b04963ab2048c117025627ec337864723a60c241f284b5096e122c048846305ca1fa42919537083a142a184c12b06120fbc317866f2682012411e917b0916087c950923f205a1554285841b0bd629ba184c1170cde474c23183ef07825d5441a40db819a016c095824f0cde01ec323934123a61b0c1f583e90016040406d826186122a8206dc00b085e17cc1bd8b2104962b22066cfc500b604ac127807b0cde191c8e9837f019a0fa4937854903920982066c05b00f6093c8e98fc50cde4d04095837f019a08ec21440cd80b601348e98fc500f619bc9a0824f02560dfc1cf96ef078a036c1be8463293a3a9c243800b2a6e1eac0198ead1d623a9412580cd1119121e7e2862f01b21204a9844638a3244d415543c5834a49941cf40db9d8a3f141bf812b0cde4d048e980db0a920f1411d82618a420982220d705226a179a130ca2903fe098428c43c581b60f12214d4cf0a31) (ReplayFast.packedGroup 6 0x1e34241804b279a03d415d80b9240619449b5833928620804162824f05c6038c8c842c5a63a56ac10f9199229d0aee00682bb240602e419b878e85774c7410f95ab233202e421c848328624aec319919d0576003417382c5255e174a15dd5ab263a4cfc10f829b233a012c90186510172120ca1892bb04024dac19c8607279a329c07a82e3049e4acc0c6424f80b229d210fd2030ca202e415d936b017210e495d931d2b56093c8d98ee5226a0aec0fb821e8577093cad592bb2406194405c8439263a50c408b800d05ce1e5c15d85d3242a0b166d883f285775dc41a294c6849f045c90195ab25764c7432880b908720aac159913525f61e5c3cd80af23da1194127800d066e1192127d36b0671087e19a816d1742059c67e4219805e04c20d9c0272f3a06ca098c5730261063611e821f02630a1c13040b9808202743c040b7827a0cba055c50523b501060558041053a54ba020c24f297602ac020856709064e5c14e809d022e0cec09880b9094a4ccc328818d129202dc4b3418d8de2100ca4a41318c66141c9299461117502e6055824f2976466c36540ab890604c404d4041849e52ec2b48483053a027408b80ab25764c7409895ab065201048ca85771bce23ec10c40ab849e52ec2b38569053a0ca409e818d09fe141405594bd149502ae00b80ab017229fc458846f1239063624184a5022e093ca5d85690ace0a74a5e82bb1496063443e42bb849e0ca409e94bb0ad2159c14e8117297a292c9ce8230856f199c32d429d849e027408b8483240656ac384931d267e194432394bb053a457c6f382b71ea616640f242b7822e4e5c78d81e4849f18a418282b729be093a13fd60d0822112c13f42b7ab560ada0bdc17b16510ade18283030602027408b84830c664aec98e84311bcd0a4e08b8483011a4aac02592f484ff0c0c1828031078e15b425c9288836708f49d2409d813a06cc182824fa63a05ce24193cc819b01e4a1b409da5764c740d98301024a012c31493b1008e442c0b981170566535ca188043003a093c901800d0ca219243238321063e4b7c8598551013a4d141e68d9b001a08040668ee0849f06cc98e804b0c524ec4092824e84c33dec2f34255860a0c041ec91c923c9018e9e5942d00c5093e0fb8dfe849b0c3406b41b383664c72102c5710aca15cc08b82310096010c02381251dca08042eb8204846300c4ae48126836706cca5d82310aca045c241863308624e941b48043008e50c409287091dca177ca58821883d3035c0f4926303ba2aaa10cc1f704020cec0cd8ee6836748848e98231297615cc2b882150aca47bc08b84830c66086409f81b308623ecc2eb93a506d20494384933f1e8e02d46e68271192e34f46ea8f2115f906ce8f78117090618cc21893a506d20ddc02181b3106a174c1e083f28433045c10c4231a97615942b991ef022e04f410cc32f2e9e3c6a10ac117090618ccb508963051203dc0bc871f1dc9081619d93890b6e3bec4de41b39176181c38f8ef5024d06be99d8fd6833729ac511409b806a5e7405b809b11a249c449b409b927a00d601a8f6d020204d486c866b12ce5844a0281390afe02c49628ecf17864e7c3188385035e19642be838b074a12040cd818f033a525404d9490835f00d43358101026a43644b39611280a04e42bf961b24063db409a866b12ce4b1416a8ecf178615f41d28c4d17d65beca0381a799ca2cf201ac10121b204d4b0d833b042a00d41809597294e0ca492a938928f204f409f8b76806b04042be8101026a4364b0d833b042a0bac31886270ad2159c96c824d149604f409f97412cd202c43308665040a1944329852b07b2069c901812b035e00d40d9863513c630c4a7b8c3a842b045c2be8255049906ce0d992391536401a0abd1af184d040631881010c4e18a42b185670aca055c901931d0ca21c7c09e8ba882af04042bb85650ac618a4b0d81570cd64e7c5d484af000e0fca0abc56502ae047c62681a5986257dc4f141578ad208dc19d94c48203040400d8237008a012c98e81570cd64b149cf8f6d0a1a586c116863111a259a4207862d05e606945ee96fb186627941888c3c834b0bcc4e596fb0c861e7c3d386f90f060c3408680d70a7e074c799832113f5055e025931d046e006c318822d2c3623440d289cb06760854b7d8156842b592c53496690cc9083e4ed80d6834b0bac02288290349082e328865311d5069619d8f1882af190c3cf87a90df21ca4179830d03d2035c5e5933116550406318961b0202582c0ab88d1270a0c9418f88c882af586c08083bf074e123433c802f2bd6055c0d284b0835f080499d8fd720063fe41b98a2e834b57ac3188d17077e0e9c8f48579022e123433c960b0602586c29583d925720cec98e81a50ca21974aef8201006a082c36183eb27e606bc43781b32472283c244420b87de331c43781b324723cca0d9d33b2eea401a0d2c661265a525c9f983ef198e029cba44157a58a525c11c81399d9e4e7c335863106b620d4157838b01b23e9a080c6311a2e205c018862d0432592c19784ab273d03feae383c301fe19ac9e894b302722224080405f8a62571ca7783c30602017c859832924e65bd412c825728f21a6c19d82931d9a44fa02fc3010a5e14c4ae3805f2c960c04ae394ef0cd64f44a5981391112544a02fc3010956)) (q (ReplayFast.packedGroup 6 0x25120c3c179025e2464061882326320ba44be41798186208c097891900da01ac4b48179263225f40c38109032620444ad41938186208c036806b048a05e603680710d8e46fc98a819d1101030e0618881116a064c4b481b30ee61c4c0bc94ad11f905e6061817911b62204a3780ec836701b40389315033b010c4ad4193818605e446d8193122e23f20c9c12f0186246445a888100da01bca568215238e1c34084822d0e42255c4a24179818622d406188810186264c061817911fa008c4c34179818604bc48c81191289030e09792d502f2030c19e81b2831f04540524179831e030c0bc8193032b01bc0368c850d863b6a0c9c66722521784a58418f82f25744061862f2a6213a40e684e726b616ac316856510f505e606181790cce18bc036807100de52c40c7905d20d2450c8948d152362413c10d819d0f6a411c820906104ca0dcc41b418f818605e4333862f032a065c32d41798cce18bc038806b00de3e6c63191292a6252c427391b11c45030ea98824f02f2063c06181cd0392073c6318d712701063e127818f02f201b4035806f2932064cb80802d07b23dd4a8b94b0832718bc038806b00de3e6c63191e526b6139c015862d0276199c2f8856512de2444454894f1ef21fb20c7caf3049e05e40c795d30dea008c6ed93ad1b39063e0bc806b0326002c631835f0c5e01c403586670cb6063c7c887d500e201ac7d64193837a05e4631819306be18bc15b41bd849e05e41308449037a1bd4011840700960632130c4110dea08640119306849f0d7c31782c882f30d7c317866727ce093c333806d00e205e44788961115252b438892eb0ee24c544a74179849e199c0bc8083011e18bcbb8819d050e0984151813484c35dc414385650c5e01a495982610bce4ef4ae885fb03a25ea2143c66700da01c403795d30be24172127c179011e0d7c7c9894084632374a56888e82f3199c0bc41bd96aa104a0bcc19706be18bc32d412f801a264c097888082d74c543b5932a825f08c441181790ce201ac037835b2442256c1278711031223f414482871e2606f473088b502d604bc08d8e64850f208c036807100d625a498a87730d9e0912127c231104601b403586cd048b4cac45a423182f250d44c34179801a05e43fb4189a95a22d20bccf6d02f200344b488b5043e06244ad421f822a12fc456418982f23db40068969116a01ac3198ccf01b6208c0c48f2111b6157447e421592ea52b2102c59d2cd106ce4348af310b905e6006897c826344dc476818b0f0902ae31d8094812313ec8c540638aa6035a021c0030172045c3199431015602b41b580430a0e333c031809125ee04c4a50808f053e510cbb188f904c104c60488117008650c428380ab199e570431980b9015a0dac2418125024605e4118871f050e3b92048c117008650c428380ab199e570431980b9015a0dac24194752e06024409182310e3e518c09840918a0e50c40d94063822e010ca1885070156333cae08633017202b41b5848300c60244a3a9703043200c409181b3925a577cb8640918156010c6678633017202b41b59431022e120cb208125024605e4071823080c7010c31984830f920e8c46992a2808702ac04891ef008602e4001813b0c6602b41b5811700c622ec2fb8a7d0062040cb8181b326024aec2a841b3aec617dcbac97a70bb5024605c80030121018e05c800301220b6402180db0c6602e405580ad06d604eca188003022e17dcbb185ed23de15ac53e827705360a7c018845d02064a2c19c820100c64ff4437812113423f744ce404381b602b409d80ab2862000c05c84830c66006c00c830b0c5a47bc02182052555010e001813b015602e4056801b00320c2c31980db090618b42b282fd076e50c42368043066a2fea021c0db0906011402192fb048a129206dc0ab022e06cc09d80b901b506ce00b81b2815b02ac056866b199e5072056c0ab0512045c24180ad0a0a4f94533958d107102b60558289022e0d3c055821f28ba000ca18846d02760b6c01185b70ba202e419c81170a0e57040b080ad0c520b0ca0185510106371a056c21f02ca02ac08b94310a0e570497584830c660e841b4821501125634056421f8156120ca0e8651094105ee64882aa8277497400680b9066502ae05c808d001a22fa046c08d0172016408b866b104224f405c8117011a036c02c408d81da50c40018117011a19ac410846d0172120c08b808d0cd62084001817b027602ac00d801906162dbc3199431043e0cdc6d09063200a2ca41628a74843f18b400e801b022e012c0238043298e15d42d092c482f7023405c91fc815702e419b80aa824f20e4580834e8157045c046866b104250c400184830c6623ec114813b223602ac6d0846d071e5df4831821f02f63e82055c1172eaa495c877408da862000c05c83390402066c10f80b9067250c4100819b0156023412781272831093e07b9418811b50c400184830036087c2828293011a109cac68851221102aea18819b040202e419c97030156093a162c111057502aea1880030156087a15dd25918e9093ea1880b90006066c100833900ca3b9a10fc46d1b424232071d2430565000e15d931d043e56ac05c878d01c64c74ad5919900060fdc2bb94ba800710e4a4e931d240619449b583392b56466495d914f0005038ead5821f263a) (q (ReplayFast.packedGroup 6 0x1be400a822d06260424186861d013e4ccc438876d00da01c426f404787fe51442f240158012141400086f9002a04d4a908047080a1db404b40478a0a1be4a90876d1e06011c9998096805b137c438401580d21be400480a1000218cc00a802f005a50f200ac6f90012027c05180152f4a21ea00ac0690002028400a828f006201b4038812301ee01ac9028edf0c6600042f1928a80d701a4000828f006203dc0278371018618ec036806b18c63ddc2f195930671005617a861b002a00040348135119e03bc01880f706a5005617a861b0a0a01a4bd28015119e03be06189cb000201a40158ea10ae608aca1d82410f6617bc07740a3813e013c06180090df20dc431d830f02125e9404a40a18c560bcc18781092555027e0218008812f01b403884df12c1003e09a822d061a0bcc45240098e1a00040348009001e24d40c488e5210e253a007c0090eda01b40389315001e025c4b080010f861c340c0409780e201b43b693150e1a1b24000806b1272225ca56932b11c2136c405400f80e201b43b6931500121c3400080690c62159404b83a329be003a04bc001112e24e4a568186801f421c13c8178801321b4434885300e201b43b6931510e21c34364800100d652b4995885d26fe1fea000c0010f3e1c340b589830c6200043cf86c9009e21fc1ab8197250625e498c881f07462502000c0c3009e0dc402c8bbf098a190c31a87b325aa00240008301001d017e4b784bd129d003e061800f0136017a007cdbb26425502004c63b267e29ca000c0c3009e0dc402c84c50c6a1ecc31d806d00de04bc000822b012e002404f81b30186013c1b880590326193c007409f81862efc038806f232e607486e40098186013c1b88059098a18d418a807100de00240ba81930c9e003c8cb9027240242ba004c0c3009e0dc402c831500120284036807100d601bc7ba905d2092465c2c2825320b2416c82f921b0dcd025e061804f06e2016426286350f6601b4038806f018203142ff82591e0e067482e40018186013c1b88059299a000404b80c11e0d025e0ba94cd22460cba000d4cd025e030c027837100b2131431a87b3062a025c14a90f90002465ca8b85b08003002400080a100da01c46319047209e0a7c12990610dbe099411940978186013c1b88059098a18d43d98315012e028c04f80a100da01c406282cb0bfe19940ce904720c2413c9008265204208fc257906a825f030c027837100b2131431a87b3025e065410d94cd2d3247d484f82a3018203147838c63033b465c1d285b0832b030c027837100b2131431a87b3177e01a4038806f033a193c0ca8175001e0f1c8cb90dd168650242cd8049224221d2007c175001e2be20d9c33b20ad0676061804f06e2016426286350f6601b4038806b00de32540c98e6d1eea417495091e90829064e061804f06e201645df84c50c6a1ecc64a807100de05d45b781032dea00b42479197078639f43d790dc825f4b54061804f06e2016426286350f662efc321863b0ca21954b6691f5025e05d45b7911b2dea345c28383c30ac60f5a097c6550186013c1b88059098a18d43d9806900da01c4035806f1eea4174024841b04fe51ea02fc7ed099625ba027c0c3009e017c3e688490186013c02f87cd0c7e17042da87b311a2017202fc0c3025e18d43d9805f2292047a02fc0c30c6a1ecc31b812f00be4b142fb88d680bf064c06186350f66013c09789cb0c8606740d980c30c7601a4335939f25aa0d9c05c805e836704bc47b819d818618d48a487b2832701b403794ad0e221dc48e3822d033a18540c9812f00da01c44b0939f0a1a13820cec0c30c6a1ecc31d88d12a5d064e7b6812e831352b444d4181915252b447841798eda1c34036807102f20624a56818083131db438688e5295a05e20c0d31511d105e6036807102f1013e3cf870d025e013c0c081930946065c21b85650e1a01b40378189110a0bec44541978eda065c4b284fb1281065e0368071262a010c4aa41938cd60d6c0348983115252b44788a4f05125074bd681970381062638694ad0df222e4a869562830b238415e88e4830321fc43d88570aca15f43cf86f9045a558c429417991364c54450404f809e04ba0b5c11f295a23da027c79f02d6013c429879f023e030c4e5876d00d201b4038866b273e1e6428680d7021a137416e88a1163a1ffa027c79f02d61c34a5680c313961e7c3b6863b00d201b4038817911ee19ac9cf850d10ba1e640fd804f09ba0b744748b1d100d05e6318806906aa0c049d5955f010219ac962939f2b72428c2b1887f1d9a0d420b5c70d115252b44788081130504be430816b0f3e1c34097823128de24520b5c0c3025e272c32192d50172243c25e8906825f223c43088bd018601640348911093e1c3c11890871205030e061812f02d62182061c16b10a6030c0b5806d00d61ef40ed811103021b34393940b104d030e0b580c30ff505ae0bc813b25aa0624061812f00da01c4035816b1142223c3ff80d7113611ec0f0818482d74b540bc86670312030c097806d00e2064c100812b02d6251c05289070fba4c640f081110d8e3efc8df965282d705ac4ae89091ef21f8a0b5c06d00e201ac0b54193a5aa062406188131032203c10f87b6831348d40bc418791c20cb449d41799102264c0bc81870d8e48440c488fd0f86) (ReplayFast.packedGroup 6 0x5bcabf806a82f31674330416b8c622b3a000c0010ce902a600080a8802700040094119839a54c207fc00d0665032ebb3821080af29747bc8e0880a304940b5818101964b540288dad17d608b49b48f8f013633d2028c05706ae01441d180ff11a221f4843805926964e240f240ff824a0e8c96a89231b8a2bd4aae83b11b71015e96a8051024a015c1d180ff1b8a2bd4aae80431b71015e092805125aa36b45f5822d023205e40cb87010f521f343208057175d065eab18a2c82f31314091c79f0df248646a041198c6e05e42e587db032d03fe07f8651032e04d4116936902463e3c0ce40ff81fe18dc0ce40ff823218c431f879f0df24cd432c887d032e159409a822d046a03fc18693c90739065e04d8058824718fc3cf86f9026a5e7411680ff062604241fd41198b662efc2e185b51c6a2eca07fc63f0f3e1be490c8ad70246352a065c16b03024b5402881251b2637b40658e2100863824aab84bd2aba0424589934903a62544685946f1c55032e0218d571c42382425e955d162637b408c86f31396342a02bc4bd00862e8a028c12500a2015c17e8d5706b619ac0cb80ff045a02d441080ca81ff486438087a90c7e03fc33e41978b662efc2da8e351c5103fe32184cb14b9015e02b8051024a03fc0fd81972aba010c6a5419795ae0e8c6a040ff824a015c028835b01fe065c116866b24321c043d481af17322ebc4108ffb1746557454241af8f9a4e3c0cec8d102f1065e335863106b604d486c81898afa189c11482ab05ca259a07fc1250cd6015c1ad806d1b8a0f3c07f822d016a20847fd8db906da555a07fc12524321c0496287a91b9617dca358dc880af0144092922101fe1b64704805714b903fe07f92210db20d6ca1a9085026a08b40c48b7115ae352c2e181228313486438087d7173103fe71586af0945014696a922d00be04940368dcb00a248b402f835b0cd64a7c4b38189273e19ac330845106b64a7c91682112ece1fac3fa8043032603fc04d926a81ff48b407f819584de557a07fc0ff1a162c4c1638a5c83271ac40fb4189a45a19ac1ad929f030b4e7c173867680a348b41ad866b273e1984766845126fa01449e8839111120734b5e80b480a34e7c335866108a248b40c4805f00a106060b5806d1b9a06140c0418986023b320c3c06d1b9a061671881851c59017e02f8716830b10dc4b58df3258a033c9aa8467010e545c210418180da37340b58125030206147168235046e061c7858df2830f36645da8e2d030a0b847058df312d6421c1d182071ab22c5c6e78e26830b04d4716415d82ba1a1c4ab418180da38c20b5c06d02d630f20bcc6350db2026c686416b82d6304461b9369024e2cdc4688c3928d61e9461d86e9026a08b413a416b824a01b40b58c1082eb4da431f416b82d630da0b8d2191f1e335a0b5cc3d02ea05ac0b88ffb183d05d65df85c30b6a45245d9417197ca2a747c785bb023608b4084843d185505ae318816b187a2fd4767809b0db213143cf86f9243208b45f581350afa0e9420f416b83861572092c06d191a326c0928cbb169a05ac5598bd3074632d20b5cc7d05c205ac123867d0cd21f343d4872906f2074c459416b83c2502c39187a128d632d44688cb6824b32ec64d810d169a4b5406b8cb50b863fec559820d05b901b6097806d2c3632d2036c125025e05ac03681710cce3de4b0d92d51c4105c6b0d8a5c82d70034097961b1b2504be0978c8d024a36e451a86671ef24b546e2412f801a35b2093d605180904960218c11131630da091c11b2aba0c4c33e920e81ef1164b1840ef9c021032061cbeb1fc62b2c2be40a3822a375a050c61d2a49027e16985e12eb5025e06b9663049901c65f08f8f179d01be5b585b516d101b6b0d8e0880d705c40b78019024d01a60a9939280bf0d743358a4f0512198c6ed8083069e07349eb404f94ea29340278a63021a017c09080691366279453886310aca0714a6f973d057a2962034c9e5074629c202fca710ff2421c4f2401586760052027c48b0a56293449f8a74805b04240ae4015825608040cd81ae801307fc3f54001818600243cf8015098a18d43d989cb0c860004016804f261621dc26587bc809f030c004879f002a131431a87b3000202e498580c300121e7c00a89cb00be190a016c02d0002030c004879f002a131431a87b30ad63ed406180090f3e005426286350f66013c4e58643000201049858921097a24a2027c001018600243cf8015098a18d43d985f724b6030c00a80090f3e272c32184c50c6a13343d9402d818600243cf8015098a18d43d980010bee4c2c961887710ca44f4413401580121e7c00080c3005a18dc31f85b30b6a1ecc2b58579018600b4004879f0c6e18fc2da87b3002a000416d887a805b20c406180090f3e51ac3d9801500020b6c9c78856802b00243cf80c3002a22e431b87cd10650056004879f0e0a0004061804f002a18dc476863f048216cc66585b50f650056000806d00de22148e3822d026a233a004c09f10a61c34a56801510ba0054004870d000200b41168135030100b638694ad092a1be41898109030a060200ac0090eda1be404f8015045a0c4c18681090c3a4ccc03680710059005600a80c300121db437c8beb03ee141ca90809706b20004034933302d212440928123101a3e5401840158012))))) (q (q (q (ReplayFast.packedGroup 6 0x33cb4b8135247e1764233842080c3002409a914900c218dc31a8be880c319ac331800900c23db43188565229245cc8bd84791f8e0fe431d850d01260cac0284093a9e61362030c05500125e7403080930fc2012ca0c40938012159402a8ffb02d601848a4866b04c60a5c7b6911b2f3a18ec96a80cf091e02c405780310af2012402285d908be0554256863b066e0eec00296fb03b23e8c4d7406180121594318930f0c5901567b6800917d6032c9b091e902ad00263359755001100960d493af03590026012800906ba18ec33580550a12196c3df833728b101569f5805501260184335819303222efc22986630a1a40fc6fa41938126114c03080090cd64bac5df8f6d0322190c3cf87a70f06064caf8853c832738841c980a481270184004866b00aa2efc04981d303ea064496286630a1a244c07989711bea183444340f388ee14fa05ac8350153198c228866080ab00243358055015207ac99c883480ab009431d8337001207d41ae866b070e0b9402a80b5274a142407980c68323010c78b40f38166452c9eb86210cbe112488c4093801202a4049863b258a02cc764844f0ba60fb4a0040a986ba2312049c83504660022030c00903e200249f5809300c2496a049c66b033d018633581f906ba02a427a84612371009696a800906ba0094462802500124e7c03081ef258a07d44898ecf0c7620ac76488870ba602d4239809323220fda030c02500124b14767835d0cd64b8c0548190804b00940c087a70f064e7c2868009258a3b3c1ae8f6d0cd64fac0e18c3f01e607ac054850906ba492c03087ef010a48c41ec40f38c76074cb7d853e804b333c004c009032606dc96a92c50bf600943358f6d25765d5497c835b118a033c22f80f2836f06dc0c0879f004a07dc11686f90377327c90c8d44836f4b540c9863b036e17dc2b593092ec506de012912501ca036c31d8c2313c22f5c5fc92bb274e0ff446a419383263b3c9628bc30cd6259c96a81ff07160d6c62341938cd65d5433586610bfa0024623835b118a3b2441a8383071606dc06f80d987860fba012c025019718ec47d806b01020cda012d39f0a5e5ebc298883506aa19ac1c58f6d253e19dc06c92c5004a064c47d863b04de5a52004c0092589024e10b93d3278a4fc202ac943108d0026004805522c24e7a02ac0092e660bf4b1183dc80130154004835b2e6619ac05480930196180422794008197032c00485f9037607dc0e789431069073e004835b0cd60e2a0ddc5f90012032c049866b06b602a446380c701e74d5404385e10841032e335975481530b3c1c54093888a4b54004835b0cd6145c1c540258cd61ec410880cb107d002696a8bd700aa002417e954717ce30fc7c7822d03ee16ec0848aa12aba50646174009ae66272c9cf92d5004a02a407981b70cb2002404992031b75024e0499098836f4e7c3358009071503ceb9980f3003a0bf403283dc81e70bf4b9980551d9e0f2c1e940a9a7d64b1416792d50a5a009476780552e660bf4054802f079606da054c0f3015106de925980f0f2903ce47d80810602108a054d2c5059e4b5429680251d9e0154b99866b1a2a259c14b85e92496603c9f84025a5aa272cb9982fd10f2131c012405580aa17dc0548c4680ab496c02a40a9af7e0d6c02a85250cd606dc1c582431069015602a82fd0c7619ac33085f7177e133432187a70f0609148fe8bbf0c861e7c37c9549274e37f49b38c4680ab5ccc17e8f6d0cd60dc49cf92c52292143402a8195223603cc2d3832f044e133405440f38cd63db4b99819505fa01549cf914927a20dc40794195a2924e7c3358367182a06548c340f385fa1334286911b28d202a64e58315222e40d4836961921be03cc146812105820b74920405583021e9c3c1939f0a1a452496289cb062a4f447b683712a2612bc0e7955f28d2133488b906d2c32437c012912b03764a1c14682c11d92015438c853d019211540544245956e043401b80d68487149c9cf423fa4324fdc66d42338cd607aa118cc9f27ee33e20d7c1af179d08aeab1921919a505f60be80d683833eec33141ab83822d1204bc6f9012e1d6436481ab157e335467b8c4e8357486462b8aa70356316210fd3cb1f0106ae0d59464842b131c25d8e0a837b06f42b183012f5618c4a6f88e2836715940d942079b12083463d8d8d1af2300c1d1946f1a4a0bdc1038d8f03021e7c37c9391061908366c48d7918060e8c0e68d8f040f072496a80a4839b362402c8135045a337c5be85c31f1e31ea0e4c53327da28940e48d6b0b9e36220e4c0a515c631ec7aa847f03ba04ac1008fe08383320c6284175979e00647f1808b2bca14247fd93690096114c05f865316562f2c0ba82e10f4a1a041524175830205d40e093690c7e18dc5e3417583022f8431b81748383060431d801b1fc614249b4822d0096190c31f8f8f094e4b5468382431a0506f611a828483670d5c3188289159a0b0c843956f29a506be90c8bf0833b1d342be41978bee158c1808bad272d06060c09431030202e42628635033a31040ce8197030202e48a48c42833b065c0c080b91396190c26384cb04e2026c95d93ea832f272c3218181032e026c95d80b90925065e0c080b90155060696a89cb0c8636ec04d8f1682df224401a8c7680d719ac1aa939f236e3db4145929f0a62) (ReplayFast.packedGroup 6 0x57948bc83ff0832542a038c0cb26fe001c31d809506b201c41058fe280e3001c31d80950196018e2b2821c807b001c0098025007618ec04a8beb045a032c96585b300e100ee1ac80cb000e18ec01184db05120b6c01682b10ba62ef419a93d31e6a01149d1818c805b0d64039808301123e4c0b2816103e50096031835f002600b4055803d0076009201ec0cb05fe4492012c0130196009405584fd1be200f401686410f3e1be404980bf0cca17ec118822d0562020c29440bf8bc21992049c0cb09fa37c400384f12cca058c31386630bca17ac9eb8277019e08fc0499548815714ac0124093845a04242354063805a055201ec013004a3d94065402d804a004c0658565005a00f42028fc7026900f60128013019615940168beb1f8e1024318803d1e4e45ea01ed30d04720c2c31684e509d6082c331402d819615941d194df17d608d4295854c804b18ec96a80070026032c012802d01ca0e8c5f58219066a096c1168005080200f403193690c85018e3ce870300c6319c0d58c55194240f45a440638f3e1be4115403d9772340c31f879f0df205f425e8d3f2432326201dd2d50026001c31d80cb125e0f5c7c4863723263bfc31f879f0f521be4394803b097a353c0318de28077035c5a08df4805b18ec003809525aa004c0658565005a00ec2d980930c7e543401e409381964b5431d86371a06341c9d495ea807b1e7c37c817d097a02a201dc0132596032a016d3690026032c321803b005a4b2a01dc79f0df2004c065856525aa54340be402d8c861ea4394879d0e06001c009802d039a02a45f98be317a218dc2dd8f8311da062c01d82be805b190c3cf86f90026032c2b2802d0afa08b40b88bd2805b1e9c3c1879f0eda1d6437c80130196159423d87b9026a08b47e381af07f2075c98a850d02a6004c0658025026a4dbcac885090c6215947e38e0102124b54003863b066a0bac01684b726e6438430790fe805b1e4cadf40258026032c06285fb004a00b401e86312b22254c07795e5247a04d201ec0070026032c2fd8025015600b60628283281e447a012c013019617ec06280c101624b54003912d08ea14240168653007a023ca768024807b1424229801301964b542af803d0aca56444a9857d0436331c3b3930d017d00f696a8c3f25aa004c8928007281a468c5eb8bf9181230bcaab929917cd00b600981ed0195004e04980070c76004ca3780950126161cb788301000e18ec0168beb032e4e14b25402d8aca0d6418096432f6614247f68047018e02148ec96aa8027024c01685650afa05ac049802d07460a5cbce856503021e7c37c822d1f8e101400982f3102e0c340ba401382d600b40c0879f25aa18ec11680930aca0e8c7e3840502be1be40be84bd07f25e7431887a70f061db43ac862d08f24b2c009921902ea026c47185d904365d8a009c499093600f41d181771792216c5fa830d021e00d426f809b05f214440ad8bef0d820ea4009415f8aca06043cf86f917e62f44050d50d243100b60b5800703021ea4394879f005a081c6178d4f00c71be4655921916364872016c16b005a2f5c96a80d7097a024c0c0879f0726057a016c16b03021e7c38686f925aa02841168189187e0a3401680628313001c96a816b014208b42849557021205541af808f29421f22050c1810f3e1be40be81810f3e1be490c89cb17f20c341af808f014105ae96a809303021e7c37c816b045a06ec11681810f3e1be40d7979d0aca18c40038181045a18ec3d286e9139608dc11a8189169231e4170826d0482064c58e88ff0a9a19741828318832710049658191813617620c4c1810f3e1be418682f311c505ae0b58beb25ba327a01ac53d006a4b820b5c1810f3e1be464c8d3f243208b45f58de282971304bed40938126001c31d814b01ca06f42d7414b81ca06043cf86f90746052c5f5415783021e7c37c8beb045a06ba0aac00701550346116830d24320c4c179810903ce52540688d44829708b408f92191a8d04e6bce921906260c349ba82f30365041e0e68b831f1e2b046718b5b023618d42b040cf990231747c18c6e8197001c02c40a997a201567c78be28083140c8a5403588ae1d2a014cf3f00b900262ce92c4800f4b5400380092f3a00a4020803506b618ec33580cf05ce037c0544007805201540208009006a0d6c00380cb24d6087a065c055001200d4003835b0cd618c40c440078052015402080090cd600d42518631046a08dc2d285f1019657ac00383e9100215dc93d830b2c1600c2065d3cb22ba5d22054c337071d00a60208009006a128c31d8029066e1b82014c03505ce0b9433586610cc602a4004805500825d5433b856f122601d4014807300f2200c42f814b24d61b1428b947d0842247202ac0410c7647f2020c03506b600243358041060256e40de8f9e808319ac004803500aa2fac11a80410be25d5449e8138808301549628ecf001200d42518f6d0cd65e742fd80412eaa460202ac66b1eda00247fd911b006a125c31d809b02560154a4a979d2292027e2ec82ec80ab19acbaa8009013600d43188055020e04e202ac229299a103a01ac055006a4aec049c1a5023d0186aae8cd4806b018400491490c765e742b292d5006a1a4a030c00922925e7402a8ffb0c623db431d866b00c20d549cf8661085a52cc1a7862b013e)) (q (ReplayFast.packedGroup 6 0x1bc5ef808900de014c2c0805d299e3d9c17585b9049642e485b89db25aa304a037c2fd00de0e8c03e80231b6901f617e806f07460174673807d05c2472c697407d811235a2037c05305fa017404486670c5e024c0378c771202081c5708d751ad2159484394df1a4209e41b1805080df014c17e86670b0218bc17091cb00de4b54a589531012e01f456894fd03f501f699483571f3e0b4c94f807d069d01be17e82e123963194037811e812f37047c58d308127014c333862f18a633a4561809319da0ba4028836319a24ca42808ce6812733a46298ac302360bf466e82e1118250cc0f08ce70e4253ec37c8cd1210e047c57d8cf112e63702044c00d00a50156aea80d680a7014c03a805480c33e3c21f85ba80ab015460c82fd00aa014c6e9809319e236d41d18afb00c20222049c11f177e3e3c2dd8db5045a04241d197a515f601846e040898172370202ac2fd00aa1594044805303021e7c37c8001212215f2044c05300e22f3203ad4310001015602a8bdf00a601c6021800080ab015402e8053271e1ea4394818b0b8615942be822d1f1e2f340378c6480ab0f3c02980550aca170c03882b518ed01c6003805280df5e748438c8880ab001c66e4053992e014c02a8afc80a7014c17e8ddd00de37541748dcd038a50c46e1406f85fa37742b2863100a60cf40bb8931183601bc6db94df04f101be0378d771836377417e80531b9a05640e2870b1b86027467940539a7a014c60d406f983636dc6ee893100be34f417e86310cd60d6c64b806f15fa02444108dcd06c6370a037c2fd1ff636da02ac3af05f9014e49882fd1bba421c6db403d807a000470c80ff0002497470c403d94a62e9c029803d040d014e000800d1c3100f66f18e17185e000470c8cab28de52646a782a11611001644e93ef006d0006072803d25aa0004002805300c22eea029c03d25aa0004002805300aa0186aae811e80ab00040658bbf25aa001c06b8129013635ba029c63b019606043d487290f3e1be4a0581e101ae046c189809b263d00f600080cb03021ea439492d5000e081c00280a528662eaa002c0130002047c5868001019600f4003863b000a0c04b259389269631c432982d52145001600992d50002032c04d95710c7606043cf86f92a1e49f498f9218800300f400992d5000e001400080a5040e2e9c5848e150b7a18d46354001800a001c96a80530c76004c01e8001066a01545648b2115d22a24342816715b62a8412f822311490156aae811b1a262edcaaa8e328003014c002801325aa015400081fb2aba2b6a000c1810f521ca43d387830f3e1db43ac86f90f3a001400392d500a6004c01e9219243a5b2c116811d021e2c8458c8ae910362a240fb8635097a08bc0d891cf28163d940da8365162611eca328035108a143c1cb800080ab001c31d946f0129014e96a80d7000e004c002803d16a232ac94b8c8124763312002c00525aa18ec2b2803d032215e2002c63b25aa001c2b2803d0026015419a813526f20014116807100c201bc029808905ee45cca84406f8c760cd40028107035501860fd8def27ee018455f4053800e4b54009803d00aa01c409a822d0c76014c90c93f705ee1be4a848721151601bca19965680a71594a6f800725aa004c01e805500e24de431d8335000a014c09a822d2f3a18c406b8b530c861e7c3d387a90f061ca403a8c5504f2025a03ac18b2a66078453c4071826a08b46818bb90c7e1e7c37c817d097a07340548071195a49fc62b868518d101c67c7813880ab01d400980072f3a0c1c0d992d5007a18ec2b28441066a04d48b98005045a02247c7807100aa33dc54940758aca15e42d98075007a463c31d92d5000e1594009857d045a0cd4002809305d60224083807100aa33dc53b90e0812715942be95912f3a18c400992d5210e06cc0bf83570a16196c32e808b869e544cb7f40758026001c144803d0c764b542b2857d0af201d419a923d008a3cca044cbd9178e092c59540758aca15f411685b3041e01c6681863f0f3e1be47c7831300aa046c549403d80264b5431d80e50ac600f403a8071011215f42bc822d0b663e3c68380bd2b3d022604480e5007a01d4003801300e24fec2b186310116450c0c0879f0df218ec09a822d2b5a592a045c5f728561994329835128350226072803d00ea004c2fb80710ac6254c2f6863103be537c53e808903023b1c47181350f3e102ca3b83c7091a095437c80d0811300f42fb8a7d01ca158ca6f807500e24b5431893e9105a16cc179950d0c760c347c787011a0e510203ac5f7258501c631d80e5007a4b5406b80070026530c03880752b9e02246288c770c6e489c8d2408983c2489c0794075a5aa18eca6180e5007a4fec13b8013000e2aac5538f8315520b6c548407181ae001c0c087a70f521e0c394807108b2489c29e407181ae2ab40b79433066100f608f92d500260394065809b076a4b540a58007019606043d38783177e004c01e814b03021e7c58680a3136100f6094955d2a6a081a018c08b0a1205840b2816900ea0d64af29179084a476441793d72de24f7c3148b76804b14240b2807506b24e8c147834926ba00c2009c01325aa009401d83590196001c31d809505d618c4bce92cb1e5e0b5c01e937f278201c40b2816101124e8c91e84428113142421a8fe30116) (q (ReplayFast.packedGroup 6 0x46b204ec051176a026e00085c100c102660308000811301f402d8ab3158e022458b805900422a14049c5c3054d022658a866716263c3454e407d801201f418080891c4e52c4a9880991869022603e80890126078404d8e3128de30f204dc00900a21164180805b296254c428685410f0e1ca41bc812701334f6cbea81e50736168c1a84093962a51bc54e408980b6365ca378c0480fb000405c805103021e9c3c1805b180a30d49ca8a9c80b70034003805a80df0024101405ba5aa389c65d805b1ab230f40378b1680f329f4066406f830e1eb4027405b987a016c180955f28de544c335939f25aa2ea42ac93970329016e003800d1c5a00340038c3d001a001c6f9800d000e32ec58b8033037e389c1ad8d1105ea014433584591042382c10a8bb5061e171437e86ff0efa1d7c3c1849b0a7a186428695190bde38c4b14819902d900ce084811b057a382a010c0210b660c5402c93e9177900860108f8f045a07dc2dd810928320002010c00100862f5a004c0210cae0024318823b008a4c0c10d93f28013002432b803305660222019c6c30043002472780330012195c318802104762abc104807901261604037805b1cae392c308860901325e4203cc033012601bc02d809b1cae392c7288e4d00f2396c2c0862f066e0c549db86e70e86182472e859b00f9026e01980090c6201bc049805b0c5e3a1473d8e751cfe01e474385db1d021604004862f07863a0c16887410cf60cdc18a93b680670024727805b013648fc04e821b260600cc049806f1cae392c7218e5300f2028204ec09b247e016c04e40a18c124bcc72d8e5d0492166c72a409d8caa109c3188b9c81370024727802180de0084049858100b6392472b8e4b0c221824bc980999cb63974373859b0e8601f672a82d11ca5008603e80211c91024e02d80090c6218bc2e986dd1d0e183c74a406f8c6218bc03785d30dba396a037c07d00de016c72d859d1cba182472b407d8012393a037c0091c9e016c3088e5680b7016c03785b307e60f0c03e405b80b601ba03ed77300df01bc724807d0012193c7278e5b012609940bc8e4a8127026472d8e5300fa024c72a80091c9e0f342c0809b1c96456cbc9409b8c9e05e204cc0930c6218bc04c85db1d2d02660298e5507a2394a049ce5b0c6218bc745407d9d1a396a03cc00904d2393a037c0790c6218bc36e807900de0f0c2d983f280f301bc03c83e51cb501e603783f30c5e18c472885d3128601bc00486210cae193c19b833b00f20c8c1c585b101ce071c76440798c4649ca037ce6f1cb6016e318862f2911002603e80930c4a0024193837f00b601bc32a86210c9e18bc31980791f7202642d6407980fa024c3128009064e0dfc02d806f0caa193c317863300f20f0c04cc4af1f92155cae38e5880f3024c004805b027e01bc31886210c5e188c2d884b1059e1a642ed807901c245a400b980e80f30024310806f0b620b3c049805b027e195432b86331cb2391c722812b10d601e41f7405b8012024c312832e801301f403780090126090403e82d90c5e016c1bf8323013239c4735809b009e111c0c087a50dd209ca04dc6550cae193c0a18e5b259e2c9a04cc62f0126016c191806f0c62188c939948880b701bc049807d0caa18c431086570c9e18bc3198e911006272c9a394891c320f0cafa804f022a02640958389014e016c1f8409380fa1efc04482e5030901f6044924d0cae21f4923806f0c9e198cb6687e9301e036403e40898c5e18c43198001189101f631786310bb6522403e40798c42029c3c4406f8c6218bc2e9864f2eaa022403c809300de193c05a40938c6218bc62440898c6218bc36e807d86763a4203cc633000101be318862100ee01e42f5898480a74b54044805300bb1944901405380ba01bc649805329520bf202ec07d00de014c02e809323a635ca049c09305f9017602982fd25ae01f4029805d00de026a02ec05d045a022403e806f00a60bf4b8c829d182d017602e92190df21c8404e82e12bd209c204ec05300de374496b82fc81130bf4044807d00de014c0498c931b7e3724138858d022a4cf404dcd390736305a04bc10902b9024e96b8052811348d4029407d80a6022445f406f811201f45ff808900fa01bc96a8d6e80df0224037807d00a60bf42c0839b1a4209c463b8d6929322b84790812f04a235d203ec05300ba022403e80930e42025ca4c827128164b548d0409781261e44390807d00a60bf402e82e10b720224175940b03a652c44338c190bde1594309845304e2067434195e9152e304c0758f28812701f403785810df2024c60c8bcd05fa09c404b8c0f022a205204bc2fd0aca2f340298667104215f40e5822d2d45024e03e806f00a616041cd8093012e0bf4a6f805329322ab463288930d92199c317827104fa076c3b791d7023e09e4092409780de01f402982fd0b020e6c0498565023d024e029949905fa0174049856515f634ec15082708127014ca4c875905fa199c31794df012634ec46f827900a209c413e8add1a621f2c96a828c81270bf437c80a080fb014c0378581181a0e6c697807d1912014c02e86f9243a09c4150811515e23d846d5407d80a60bf4333805d181a1c8413882e10d0657a4578845b1b5d01be029806f027601bc17e8c190aca0bf4029862f09064c74977857c80df) (ReplayFast.packedGroup 6 0x4aec9b48beb045a2834acf40218042131c02980012576000c5994069ab560002030c00100862caa020cf630009008600092bb00022d2402081f7045a018401081810f3e1be41898109173620f4a4781d516650186003804115122d4401081810f3e1be40308b75243a04444e44061976e2e74280863b015a0252020c07516722edc01081810f3e1be41d18beb045a05f40118bba8043001c0308021109601048218000808300841cc804116c901860108b2d165601060308000804318ec5db8b67012a0084334804080bf0aac0fe82b0806f13b4002402d806e030c016805f011e31240368e3e806f030c0348cc8805b00dc0168d62806f045c66482f7006e00140278e370fbe022c70c402d805a38fa02fcc4901e2262402f8e3e81e303c40488dfe81e333246b1835b0cd600140788b251bfe20841b18e1881e319ac078412586c6001201bc12509fa524c01b8e3e824b312427e8096815b0d5c056408f989238fc3e18dfe80d3358c17b8a711c6e38fc6ff808f164a3c840ee8111000a0c3c27d84050dfe1b340348182811f37fc71f8c491ac60bdc5388e37011e010c70c87df11ea001208bc669189203c60548dfe8117010c624402d9892262416d802d28de293c0b6842f1a360cd40b38bc0806f022c0a98da5024a33246ff8c491eca045c02180051c3200dc0938d62806f023c01b822d2432471c37b86ff0df209dc8df875f0e420abc9b680f105b257b2093d3e50512046e01893a2811704942998c4900da3d946ff406d964a33240218e190236045c002806d05123e2c04588a4824b38dc061cc49022e030c6ff4123822e0222087c47d2f91041e1dc83ef00a503feb1680c681ef0ba40024009801256a2012c0090049010600480408123002404840f380123d12026c009009903be004817a81d700241a840e5801209e2070c0092295034e00485c681a300247c340cf801241fa066c0091d8d032e004965c818b002490b40c3801247da060c0090d7502fe00491e0817b002494640bb8012165205ac00910e902b6004928281570024b9c40a980124532053c0092515028600493c0813b002455d409b80124af204bc0092315024e004917a8113002432d407d801218b2036cb2526ee3324b638d6280b72a3c0fd4059803600742ba4017802e2b9a02bc0092d0218b2019c4fb0009004e2199398800b004c006800500ae36540198c7d00a62dfc2df8a2725aa36442648059040e045422c80a30d6a1d143bf814f07c614f409983b32bdd016600280431809015e002801325ae364a028c35f01a500ce1e68050800b00cc65a800517a60e8c64d403b8992014a019d2d50066004c1b8806d007630d4093805913b900ee0098667000a0e8c7b08deb14863de46ef40339c42004c3338c370086015a009c07d187600cc044803b00262d8c5a6809b00a1004e019803b0112016c0098ce1271e1e7c37c805b0066001460283a300462fac1168096802700cc2e1803b0112001400980c3045a024c31b8f8f0dda2f4c120824b0746100465b4093800a2f941d18cf48077022402d8bb1012a342c019938f0f521ca43ce87030f3e1c3431b805b1b2600ec6ab8685026100ee002803b00650226002805b011200cc0c0879f0df2024c6c98cb528de355c90c822d006e37b2049c0050112008c049409780b631f490c8d26812700141d18c9b00662fac11681230301022601981810f4a1ba44e5805b024e02549c88275166d01f6038803280b7001c019c0331be500de04b83468067001471683a31879003e017828f235d001696a800f000a016c0198c7d15ca349c028807d1b3202240e496cb0dfe1e0c01b8a268113016c028807d1b32364c333890b1b2e30146bd856504f901f602d8c7d0002131c2e088551b26301408482bd1af500ce00780331566078402880a108b232eca98850d0a822d347ae8786806700140078033001e014454282e11352016626480f6806707840288459014200cc02c925f0a860b843bf86f916e22ec459b921d2d9604245d182bd1731016622c84bb27da16cc02c81e128660b8439287270d021e0c5854059974604ec59b40339c5a356461e8df300660784a7d82e11769003e0028a5b00b6364406b8b1103f60a845d74005800a38844af8c351bd6421c7124005801e0164044805b00a2199c22c800518fa2dfc6c985c500fa07244b9811b0976260437e86ff0efa1d7c3c1853d0936143432384790c32568c2e484b10bde55d46ca407d80b600140568c04800b016402883cd0112003c0498581017602240078051013a00145308089001e016404e81e100fa1be49c89562813b228c65a811f1936421c5e94093812632d496b8cb68127001452f92d71c560b6c61b407d8efe0144a9884591105003e044807d00b631646708d0916c650cc39086f91a1e003c6854059811201f402d8059013a024c62c8ce11a1250cc3908d0b0df2003e0078be48127016404e8089014e016c01080a90126035a054d38f0f521ca402d80a9286631f2054c05b01260082053c059013a016c0448d991976389ca198721187a1be40078e2c80b3016c03e80591c610276044807d00b6027463e8d9919c23644aae8021041a01869b48060813b014404e8d091a220784050c459098e201204ec05100b6028404e80211c59028665d80d70c6e170431f81e108b2)))) (q (q (ReplayFast.packedGroup 6 0x8c000961b001a00040b0820705c2199c1f380a503c250cc0b587250e4e1a043c1861326461502011c001174e111c08783e7001a0004b0d812b040e076c052820100763f82010c18f01ad00360068000802b56f42364013a5aa0284236400180060002003d33d2432047437b86ff237e1d7c3c1803528c90016081807c8003001c96a804f006e00040098163004a04540098021012a487437f875f02be57fc0564001805a00dc0008111000a07ec00a836300c500563358014800b010c00a88fb00ba0cda000c013009e00dc08a84bf0002008c1aa88fb273e001428680332bfe1d5c8df936d02a606e2011c12b040205547f040058cd6026a000c037009e12fc051877f022a004c0028001004614fc37f80610a1a1d7c3e58040800b013c01b811500264cf490e86ff0ebe561423c800500e201ec00a4005806615940948135000a109415192b2806f013c00980a5018600dc037802d00c201b40488f2102bd00de0b1801280470454189822d026a0182009c13b027e01a409785650026008c04c82c32f3e03fc01b4023802603dc09280070102008c0938171009e04540f194fa80470204009812f000e025c02380ed022d004e034813f000e008c08b80130132000c0634013825e01a409f946f05b610dc0988335002605440b3808c80470204097835f01960494003802301320bdc3ef804e8103000c09940478cd60d8c023407b8066025a035cef31de2014c776405d86ae0c048e980252abe4eac02e8097273e4b143358fc101e203acb9a85a3016d01769d5828101024712025cb910479010e012804b0282010a025c0710006022c0a781090296205404f86f90e42050c341804e8087023c045804325aa000c08480c3015a027c0a194fc8087010c045800300d64b548a4804702a205d4061808f10e60bd421d86390dee187c0a581592b05011e02d939e8087022c0a78003817200b405c80032832011a001d2030006017428380430afa158c03d40438086012c07a81728087000c05c86cb0afa15e402181790bb201742419321014e024a0bcc0030d9619642be876702bb0c1c10d834a8007000c95d812f0173003445f805d82ba05e44c5805d0b9202e495d84cf286256ac8ff846d020e4894613405d82f20174323417981724aec097415da40602e42828c22823708046cd874f02b9031e0e2813280c7016c3314047808604ba018c4a9020d0096011813b029604bc1ac828b0aca018cb21834d06965bc4023857d018e00c4042802480c70d6414585650afa018c1a4811a80c70d6414585650afa1424475806282eb11ec0614023804600b2039c073258d05c609382e10119008e0118060806f25242be4005825200cc8988005006e00acb93416f879a0eb2029c3d500a505b6261805282d71164029416987a2014a0b2c3df00a505862e2805282af1354285413989aa4792002c4f3000904a620280048203139400240ff88160012078c4e3000903b627e800481cb122c00240db80ee03fa066c2d30a3901e61f384ee80eb0f9c4bb401380264de2036d79d210d001e08f806d0bee0544094808b027200b4843807902ee1594a6f80e502ae059408080f100ea04d481d823501da440400380cc80db059408081290116047c09c802d210e03c42b294df00f23be4036815701b61dcc389931302c1036e094808b023e04e4016908700f23be44a983f902ae001498a804301b50596094808b023e04e4016908701e21594a6f807902ee06fc06b80e50946001428280db0bea013a03cc079011604a40b1c3a30059058688080ec82bf3d94002415d95122d444e48bb71e422dd20adc7df1ef20bdc695409381260c2a02dc52b00090006000805a802b000400a4159800244e2027c001009d055e00082ba82ab00040cd4151800205b20a7c001290d052e0008c4882870004414413f800237fa09dc00111e504e600088b6826700046f44131800233f2097c001185104a60008ca4824f00046c14125800237e208bc001160504460008b1e8213000455241018002321a078c00118e903b60008c6081b7000465840c3800230ca056c0011889027e0008c0a813300046a4409580022ff2048c0011aa5023e0008bec811b00045d0408b80022f7203cc001157901d60008b5680df0004587406980023812030c00100d236a40378d6700d60004027802d00d236a40378d6700c223ec70f92d51c7600845948995066e05448c3810100a501be00080691b5201bc06d8c4c80df00040348da90cd6047c0108b291c3e0494000807100d236a40488e04805b000401640698002047c034806f060201c49ec815300422ca496a8e3b03c2018470f91590d9a1c9c03a406f800201a403c8e3b0cd238140378c4c80f3000408f80211652018468f8e1f12e61be43908075a8662f12038c001189901a6000807100d238ea038c0011ace047c0108b2903c2018470f939b24ea00140a994930a565682030c00100c101a60008d672862000417480050cd2047c0108b2906c6387a030c08d18990086076800180d20002007c7e51a7d001ebce945b013d00060388061004218ec2e180070002025409a92bb045a01d404c83f50e4630045f08a9902ae50cc242800f18421d9c408407580024aec5e7406d80f2254a030c0010086000495d8c268043000401092bb17390086000802100c2) (ReplayFast.packedGroup 6 0x8c09083e501d60d8c15989ab045a35440034011806a025c04d804d25aa022c013801700a6025400880392e4e00940348003006e016c02c807d00ae0c84a3e91f9003a4acc03289fb004604841b189b0804b000c0188097004a0044026809b00725c9c0468017019603bc02cc4ab28ad00c6026809b002200e4b93850d25aa022c01380950006016c0658037011a048c02f85eb02ae105c11693f307f200c4083807d095e0bcc02c408da5aa022c0138017062a01b411d8a9b022e3f547df8fd11fa63f641c68fce80b30c344fd86f7004646fc9704039802e0c14062832e8023005c314832f013602b4026805325aa0254001805b095e032c02c80990aca159c04489670022055c01c9407020d0166026801725aa026c02d8097012a011c046896700b200940589169277e036a046c04700a6025c2ee809b00b6000c96a8095009a032c0448157280e022c01393a701863aa201bd2d50116009c18a810d01ae00dc09284bf20fa3f84822909502261c6a026c01700a602541808663022207040568097065e189c05d80cd2b12161ca884027802e0254001812b004e029c026808d0222161c99c80cd012d0236046804d004e011c04a80030256027461180ed0112068404f409d8142023496a8003004e011c61f8095013a2782050c08d004e011c5eb409f82521092046c003004e011c0958103193e0234001812b012a03840768027008e040c96a803d023637d204ec11b007902360018027008e04ac03fc103148d01360018027008e160c04a80a72a4e04aca8f80170aea03cc08896210be24ad40138047188d009e001952702564b5400b80951f66009c00f810701d611b400a80a9009a047401681a6803f007c02940279f66014c0019527012a009c083803f244a0262013c053000604aca8f92d5012a00e423680a9009a028414881352ec6175200bc053012e167404a82d512ce081411282210056009c1c0809b25aa000c037805b013a19dca8f81390026011c00b808b0196017c08b8a9b1f7e3f4c7ec834117f1005e0298097040a009c04d82d50cee016c037802b013a04e4001951f017e005c083807b81ce03740d1406f812a5d52017d2d5021e04bc08581a2802f01e43618017005e189c04d84e70346547ca9380c080bb04bc05c4043825e02da004d2d501ba01242398103001100ce223809501460d0c03d402f806a034c04b402582122f0a002c1050009006e96a8b388027004c00d8064802b3c740198f248027014c02185d50056009c00d87f10afa4b540128043016600bc1e58107012a004c015801b0436009c057846d00ba005403781292e6a1d6a037c0b3005e010c1e58107004a017400a97710036004404d81010011017632c815c804b014c059802f00860f2c08380af005600bc00d8027008601142ea87f1016a039409c8003025a025496a8025016203a406e846d0346032c06880e30afa086c9488966809f04342238121023a0aa2021c04504ae006c0178027102e00ac44f832f00fa12ac04d403382d23c7a012c0e701be014c083802f003f51f404b400d803e0094672400b80660254006800b1f66013c083803f8b36025a019c00d00163ecc0838033089a113c04f400d808e000c006800b16762e74081812a801b000c05e800b00ba3c3c023858302563c0402182651e463c0479e803f02ee01b4097810b1d460234064807f0d1a1cc4037835f012e0034a4b8f49072a05ba05ec00b2e2a03d404a804f07d25bd202ec00b00ba485405880032e2a547c07d80f904ba02f407a84b480bb002c001805d01b20b34a8f825c801b0034499411b801a056a06dc00d0235000606d8000825f144c000405f801a017a08cc119000101e600680790001049e006854a824b00340f4411d801a0c6a08bc00d09a50446109800080eb00040068074821f003486d410b801a49da084c00d2499040ea4c800081ff00347b940f7801a3b4a078c00d248d03ae0068ade819700341b040c7801a597a061c00d1b3502e6006948a816f003496f40adac4e0002053d1df0001027ead18000813754c40004099931a000204bd4b1000102563338000812700341034091801a2dea047c00d18f1023600682ee811700341004081801a2d1203dc00d170901c62e4800080df1734000406d801a0baa034c5cf0001018e0068c0880c30034597405d8002011cba78f011e4609ac7a685cd00ba5d3c9c482ad05560684095404f8c8e0002022c00d066600d2005c00b0d121bac022400b80c63ffc75e901325e21b0c00540458002018c7ff804f00a6173403080691fe60ae42e78ebd008a08f4104821b04f63fda034c7bb0001018e000800d00c50186030800d00023ffc031c51329163af2030cebd0002003416c804f00a601847f385cd006a018c7f98333062a156c36196c90015018e9c486c3055901860068001009e014c2e782eb15ee3ffa02ec00d05c23022029d3ed0001013e75e80650002014c7ff8035009e406c80b90131d7a4f2c0058169202a04dc7f98645003a01147f3810b0b020532029cfc91d79013e8098165202d011eb0d80008047008c4d34041a046010484b4043808643541358f0f259e1452021c26704ca3d3496790ea808305140a38fde806f008c5584035a4ba0002019c3cb0006549a016c16d00760292011c023007900960298efc8047)) (q (ReplayFast.packedGroup 5 0x5b34026800500121b0c02e80670e9a004c9144009a5aa00040038095014e014c03896cd0012043c05b800b018601aa005c001000a014c038807e801300042238095014e014c038803f024e0052003c001007e014a002c00100a601c44f0400180a6001c004800500021b0c1788079006e59ac4ec4005809a0024003802700a6025403680f1025e042c01780e102060d7c0768139005600141f092f50aca291a000c009009a014c2d98001045a013c00492d50006001c0298103001601a42368a4514823d2a005c009148d000600480070016040c0008047148d0006003800b06be040c00b8009088e4b5404a846d00de348c00682ab010640e4000400b8012111c02980f7001601a404a8099002a3d0400f400b93c20026001800900ea039c96a80790016035c0078011109a12fc0238caa80234b547a58055008e327a007c0070012476403a400ba5aa002403a80e7021e01e40e980070022040c007801b001600a40238b9c803704545cb400f800e00240e9807925aa043c03a80e70022040c0268017012a006c01081150126008c6728343045a003a011c1150076011c01e401b800e00240e9807925aa043c03a80e70022040c013801b008e3afc01e92d5097e37d200dc02d1d7d0046013801700a6004408a800b0036146411d91e900d2007c083401b803605ac0238b3a80234b5402980a501262cd407f83790e4e026c3c1850d093a14fa004c007002200c4001802725aa031c04a803913f600249348023015a025c01781a3004a00cc0308b351ef2006a01cc03900a500c6008800700a600c401cc6c305e259ac01b8c23184e01a406a4037804e513402e86c306be3f2c02880470b1500c601392d5018e005c04a89fb24d2008c0568097005e068c01281490066006c0f1803100c500ce0d1835f2ef201ca018c02725aa031c029806900760244bd2808501264f5c0194025806a026c1908030802300d401392d5000e031c00b80d70022078c040802513f60c84011809b005e068c0a48031809204f4067804a804b4b5406b81e300a61b0c178966b011d0026004802700490026013801700a60bc402189fb0e9e008c056809b034612ac0044011804e4b5400380c700a6025400882f113f649a4011809700f64f5c08f4011800e009c00886c3004b27ec08384af0135004696a80d7004e014c0d1966b004601040b5808f13f60fa400840238232013407e801da6be026a008c10700ba009c26b82e11691001e01a80ad012e004406680390006013404d9727012a0b4ca4b80770a1a4b540458027002e014c02d80cb00b20744044807d0156015c0ab83212052021c4fd8421021a) (q (ReplayFast.packedGroup 2 0x1c0028003001227ec03a80e71e59002601a800100a60c8404b809b095602ea001c001012a029c02680270d8601e40338065015e0064001801d0345000e02e80950002029c00292d500f2000c016874d0d86005c00391052d9a0134033801305320ab40138a9b022e3f82002c0170002001c8828095014e) (ReplayFast.packedGroup 0 0x22809500a6009c0008071014e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34912 : (runProg 6 (evenMask 217) (s34912,get4 s34912 0) p34912).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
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
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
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
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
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
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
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
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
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
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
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
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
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
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3985 := (m.poolC true [11, 25] [2] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3987 := (m.poolC true [11, 25] [4] 0 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4009 := (m.poolC true [11, 41] [2] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4021 := (m.poolC true [11, 47] [2] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4097 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4161 := (m.poolC true [19, 47] [2] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4489 := (m.poolC true [35, 49] [2] 0 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4565 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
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
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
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
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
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
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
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
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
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
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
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
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h4 h28 h30 h46 h54 h56 h64 h76 h84 h90 h95 h98 h107 h108 h120 h127
  have u4 := negOk (f:=f) (i:=4) (fun eq => h4 ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u43 := (R u107 Z2189 107)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u123 := (R u127 (R u121 (R u107 Z3056 107) 121) 127)
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u63 := (R u127 Z3211 127)
  have u53 := (R u62 (R u56 (R u54 Z2774 54) 56) 62)
  have u50 := (R u62 (R u56 (R u54 Z2783 54) 56) 62)
  have u38 := (R u62 (R u56 (R u54 Z2786 54) 56) 62)
  have u22 := (R u62 (R u56 (R u54 Z2787 54) 56) 62)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s34912 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4060 u90 90),(R Z7124 u108 108),(R u1 Z4 1)⟩,⟨(R Z807 u76 76),(R Z4801 u76 76),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨Z1902,(R (R Z5236 u22 22) u38 38),Z1902,Z1902⟩,⟨(R Z2874 u120 120),(R (R Z5743 u38 38) u53 53),(R Z2874 u120 120),(R Z2874 u120 120)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),(R Z4247 u22 22),(R Z7435 u95 95),(R (R Z270 u22 22) u38 38)⟩,⟨Z1051,(R Z4909 u84 84),Z1051,Z1051⟩,⟨(R u57 Z2102 57),(R (R Z5346 u50 50) u90 90),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3335,(R Z6502 u98 98),Z3335,Z3335⟩⟩,⟨⟨(R u65 Z428 65),Z4424,(R Z7761 u28 28),(R u65 Z428 65)⟩,⟨(R u121 Z1274 121),(R (R Z5008 u38 38) u53 53),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u126 Z2388 126),(R Z5467 u50 50),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3570,(R Z6801 u4 4),Z3570,Z3570⟩⟩,⟨⟨(R Z673 u30 30),(R Z4676 u50 50),(R Z673 u30 30),(R Z673 u30 30)⟩,⟨Z1650,(R Z5120 u84 84),Z1650,Z1650⟩,⟨Z2613,(R (R Z5604 u38 38) u53 53),Z2613,Z2613⟩,⟨Z3760,Z6927,Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4114,Z7182,(R u65 Z26 65)⟩,⟨(R u65 Z849 65),(R Z4824 u76 76),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R Z1973 u98 98) u118 118),(R (R Z5261 u22 22) u38 38),(R (R Z1973 u98 98) u118 118),(R (R Z1973 u98 98) u118 118)⟩,⟨(R u121 Z2951 121),(R Z5817 u50 50),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4283 u90 90),Z7517,(R u7 Z309 7)⟩,⟨Z1107,(R (R Z4931 u22 22) u50 50),Z1107,Z1107⟩,⟨(R (R Z2183 u98 98) u108 108),(R (R Z5368 u38 38) u90 90),(R (R Z2183 u98 98) u108 108),(R (R Z2183 u98 98) u108 108)⟩,⟨Z3413,(R Z6718 u4 4),Z3413,Z3413⟩⟩,⟨⟨Z462,Z4475,(R Z7810 u98 98),Z462⟩,⟨Z1370,(R Z5042 u50 50),Z1370,Z1370⟩,⟨(R u127 (R u107 Z2433 107) 127),Z5509,(R u127 (R u107 Z2433 107) 127),(R u127 (R u107 Z2433 107) 127)⟩,⟨Z3615,(R Z6833 u4 4),Z3615,Z3615⟩⟩,⟨⟨Z695,(R Z4738 u76 76),Z695,Z695⟩,⟨(R u65 Z1701 65),(R (R Z5146 u38 38) u84 84),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2651,Z5636,Z2651,Z2651⟩,⟨Z3860,(R Z6996 u28 28),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4158 u84 84),Z7301,(R u65 Z62 65)⟩,⟨Z917,(R (R Z4849 u38 38) u76 76),Z917,Z917⟩,⟨(R u71 Z2010 71),(R Z5293 u22 22),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z5864 u53 53),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z330 71),Z4324,(R Z7590 u28 28),(R u71 Z330 71)⟩,⟨(R u7 Z1143 7),Z4953,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2256,(R (R Z5399 u53 53) u90 90),Z2256,Z2256⟩,⟨Z3445,(R Z6746 u4 4),Z3445,Z3445⟩⟩,⟨⟨(R Z540 u76 76),(R (R Z4539 u38 38) u53 53),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1461,(R (R Z5073 u84 84) u90 90),Z1461,Z1461⟩,⟨(R (R Z2478 u46 46) u64 64),(R Z5534 u38 38),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3649,(R (R Z6861 u4 4) u98 98),Z3649,Z3649⟩⟩,⟨⟨(R u7 Z723 7),(R (R (R Z4757 u38 38) u76 76) u84 84),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u107 Z1796 107),(R (R Z5181 u50 50) u84 84),(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨(R u56 Z2683 56),(R Z5668 u53 53),(R u56 Z2683 56),(R u56 Z2683 56)⟩,⟨(R (R Z3985 u76 76) u90 90),Z7055,(R (R Z3985 u76 76) u90 90),(R (R Z3985 u76 76) u90 90)⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R Z4203 u22 22),Z7347,(R (R Z188 u76 76) u84 84)⟩,⟨(R Z968 u84 84),(R (R Z4879 u53 53) u76 76),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z2058,(R Z5325 u90 90),Z2058,Z2058⟩,⟨(R u127 (R (R (R Z3259 u95 95) u123 123) u125 125) 127),Z6054,(R u127 (R (R (R Z3259 u95 95) u123 123) u125 125) 127),(R u127 (R (R (R Z3259 u95 95) u123 123) u125 125) 127)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4379 u38 38),(R (R Z7693 u28 28) u108 108),(R u71 Z366 71)⟩,⟨(R u56 Z1200 56),Z4979,(R u56 Z1200 56),(R u56 Z1200 56)⟩,⟨(R Z2321 u61 61),Z5435,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3501,(R Z6779 u4 4),Z3501,Z3501⟩⟩,⟨⟨Z628,(R Z4627 u50 50),Z628,Z628⟩,⟨(R Z1547 u90 90),(R Z5092 u84 84),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R u57 Z2522 57),Z5570,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3715,(R Z6892 u95 95),Z3715,Z3715⟩⟩,⟨⟨Z774,(R (R (R Z4778 u22 22) u50 50) u76 76),Z774,Z774⟩,⟨Z1835,(R (R Z5211 u22 22) u38 38),Z1835,Z1835⟩,⟨Z2761,(R Z5710 u38 38),Z2761,Z2761⟩,⟨(R Z4018 u76 76),(R Z7078 u108 108),(R Z4018 u76 76),(R Z4018 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4068,(R (R Z7137 u95 95) u98 98),(R u1 Z13 1)⟩,⟨Z811,(R Z4806 u76 76),Z811,Z811⟩,⟨Z1911,(R (R Z5241 u22 22) u50 50),Z1911,Z1911⟩,⟨(R u56 Z2888 56),(R Z5762 u50 50),(R u56 Z2888 56),(R u56 Z2888 56)⟩⟩,⟨⟨Z290,(R Z4258 u90 90),(R Z7440 u108 108),Z290⟩,⟨Z1058,(R (R Z4915 u50 50) u84 84),Z1058,Z1058⟩,⟨(R u121 Z2119 121),(R (R Z5352 u38 38) u90 90),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3372,(R (R Z6538 u28 28) u98 98),Z3372,Z3372⟩⟩,⟨⟨Z440,Z4439,(R (R Z7769 u95 95) u98 98),Z440⟩,⟨(R u121 Z1280 121),(R Z5015 u50 50),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u126 Z2394 126),Z5481,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3579,(R (R Z6808 u4 4) u28 28),Z3579,Z3579⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z4688 u50 50),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R Z1655 u95 95),(R Z5128 u84 84),(R Z1655 u95 95),(R Z1655 u95 95)⟩,⟨Z2630,(R Z5611 u50 50),Z2630,Z2630⟩,⟨Z3784,(R Z6936 u28 28),Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4124 u22 22) u84 84),(R Z7240 u98 98),(R u65 Z30 65)⟩,⟨(R u65 Z856 65),(R Z4831 u76 76),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1977,(R (R Z5266 u22 22) u38 38),Z1977,Z1977⟩,⟨(R u121 Z2962 121),(R Z5823 u50 50),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4291 u50 50) u90 90),Z7559,(R u7 Z317 7)⟩,⟨Z1119,(R Z4938 u90 90),Z1119,Z1119⟩,⟨(R u107 Z2226 107),(R Z5375 u90 90),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3422,(R Z6733 u4 4),Z3422,Z3422⟩⟩,⟨⟨(R Z488 u76 76),Z4487,Z7825,(R Z488 u76 76)⟩,⟨(R (R Z1390 u95 95) u123 123),(R Z5052 u53 53),(R (R Z1390 u95 95) u123 123),(R (R Z1390 u95 95) u123 123)⟩,⟨(R u107 Z2438 107),Z5514,(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3619,(R Z6838 u4 4),Z3619,Z3619⟩⟩,⟨⟨Z702,(R Z4743 u76 76),Z702,Z702⟩,⟨Z1714,(R Z5152 u84 84),Z1714,Z1714⟩,⟨(R Z2660 u123 123),(R Z5648 u53 53),(R Z2660 u123 123),(R Z2660 u123 123)⟩,⟨Z3864,(R Z7007 u95 95),Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4167 u50 50) u84 84),Z7320,(R u65 Z67 65)⟩,⟨Z924,(R (R Z4854 u38 38) u76 76),Z924,Z924⟩,⟨(R u71 Z2018 71),(R (R Z5301 u22 22) u50 50),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R Z3120 u108 108) u123 123),(R Z5974 u4 4),(R (R Z3120 u108 108) u123 123),(R (R Z3120 u108 108) u123 123)⟩⟩,⟨⟨Z334,Z4342,(R Z7594 u28 28),Z334⟩,⟨(R u7 Z1149 7),(R Z4960 u50 50),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2260,(R (R Z5406 u50 50) u90 90),Z2260,Z2260⟩,⟨Z3452,(R Z6751 u4 4),Z3452,Z3452⟩⟩,⟨⟨Z559,Z4562,Z559,Z559⟩,⟨Z1490,(R (R (R Z5077 u38 38) u84 84) u90 90),Z1490,Z1490⟩,⟨Z2488,(R Z5540 u38 38),Z2488,Z2488⟩,⟨Z3663,(R Z6869 u4 4),Z3663,Z3663⟩⟩,⟨⟨(R u71 Z740 71),(R (R (R Z4762 u50 50) u76 76) u84 84),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u107 Z1808 107),(R (R Z5194 u22 22) u90 90),(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨Z2694,Z5682,Z2694,Z2694⟩,⟨(R Z3990 u76 76),Z7061,(R Z3990 u76 76),(R Z3990 u76 76)⟩⟩⟩,⟨⟨⟨Z194,(R (R Z4211 u22 22) u38 38),(R Z7364 u95 95),Z194⟩,⟨Z977,(R (R Z4885 u53 53) u76 76),Z977,Z977⟩,⟨Z2071,(R Z5330 u90 90),Z2071,Z2071⟩,⟨(R u127 (R u126 Z3293 126) 127),Z6162,(R u127 (R u126 Z3293 126) 127),(R u127 (R u126 Z3293 126) 127)⟩⟩,⟨⟨(R u71 Z370 71),Z4391,Z7716,(R u71 Z370 71)⟩,⟨(R Z1229 u84 84),(R Z4985 u50 50),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2336,Z5444,Z2336,Z2336⟩,⟨Z3512,(R (R Z6784 u4 4) u95 95),Z3512,Z3512⟩⟩,⟨⟨Z635,Z4643,Z635,Z635⟩,⟨Z1564,(R Z5097 u84 84),Z1564,Z1564⟩,⟨(R u121 Z2542 121),(R Z5587 u38 38),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3729,Z6896,Z3729,Z3729⟩⟩,⟨⟨Z780,(R (R Z4785 u76 76) u90 90),Z780,Z780⟩,⟨Z1854,(R Z5217 u22 22),Z1854,Z1854⟩,⟨(R (R Z2769 u118 118) u125 125),(R Z5715 u38 38),(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩,⟨(R Z4022 u76 76),(R Z7091 u108 108),(R Z4022 u76 76),(R Z4022 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4084,(R Z7143 u95 95),(R u1 Z17 1)⟩,⟨(R u1 Z825 1),(R Z4814 u76 76),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1921,(R Z5250 u22 22),Z1921,Z1921⟩,⟨(R u56 Z2897 56),(R Z5770 u53 53),(R u56 Z2897 56),(R u56 Z2897 56)⟩⟩,⟨⟨Z294,(R Z4264 u90 90),(R Z7451 u28 28),Z294⟩,⟨Z1070,(R (R Z4921 u22 22) u90 90),Z1070,Z1070⟩,⟨(R u121 Z2126 121),(R (R Z5357 u50 50) u90 90),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3380,(R Z6562 u28 28),Z3380,Z3380⟩⟩,⟨⟨Z452,(R Z4447 u50 50),(R (R Z7778 u95 95) u108 108),Z452⟩,⟨(R (R Z1312 u28 28) u58 58),Z5029,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2405,Z5486,Z2405,Z2405⟩,⟨Z3595,(R (R Z6814 u4 4) u108 108),Z3595,Z3595⟩⟩,⟨⟨Z683,Z4704,Z683,Z683⟩,⟨Z1659,(R Z5133 u84 84),Z1659,Z1659⟩,⟨Z2637,Z5625,Z2637,Z2637⟩,⟨Z3827,Z6940,Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4131 u84 84),(R (R Z7261 u95 95) u108 108),(R u65 Z34 65)⟩,⟨Z878,(R (R Z4838 u38 38) u76 76),Z878,Z878⟩,⟨(R u7 Z1987 7),(R (R Z5273 u22 22) u53 53),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z5833 u53 53),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4297 u53 53) u90 90),(R Z7578 u28 28),(R u71 Z321 71)⟩,⟨(R Z1127 u118 118),(R Z4942 u90 90),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R (R (R u107 Z2236 107) u108 108) u123 123),(R Z5380 u90 90),(R (R (R u107 Z2236 107) u108 108) u123 123),(R (R (R u107 Z2236 107) u108 108) u123 123)⟩,⟨Z3428,(R Z6737 u4 4),Z3428,Z3428⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),Z4508,(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨Z1427,(R (R Z5061 u22 22) u84 84),Z1427,Z1427⟩,⟨(R u127 (R u107 Z2446 107) 127),Z5522,(R u127 (R u107 Z2446 107) 127),(R u127 (R u107 Z2446 107) 127)⟩,⟨Z3635,(R (R Z6843 u4 4) u28 28),Z3635,Z3635⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z4747 u53 53) u76 76),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R Z1738 u38 38) u50 50),(R (R Z5166 u50 50) u84 84),(R (R Z1738 u38 38) u50 50),(R (R Z1738 u38 38) u50 50)⟩,⟨(R Z2665 u123 123),(R (R Z5657 u38 38) u50 50),(R Z2665 u123 123),(R Z2665 u123 123)⟩,⟨Z3881,(R Z7032 u108 108),Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4182 u84 84),Z7327,(R u7 (R u1 Z99 1) 7)⟩,⟨Z942,(R Z4861 u76 76),Z942,Z942⟩,⟨(R u71 Z2023 71),(R Z5314 u90 90),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u126 Z3202 126),(R (R Z5990 u4 4) u28 28),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4348 u50 50),(R Z7603 u95 95),(R u7 Z342 7)⟩,⟨(R u71 Z1167 71),Z4967,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2266 u43 43),Z5419,(R Z2266 u43 43),(R Z2266 u43 43)⟩,⟨Z3469,(R (R Z6755 u4 4) u95 95),Z3469,Z3469⟩⟩,⟨⟨(R (R Z572 u4 4) u28 28),Z4570,(R (R Z572 u4 4) u28 28),(R (R Z572 u4 4) u28 28)⟩,⟨(R Z1498 u125 125),(R (R (R Z5082 u50 50) u84 84) u90 90),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2500,Z5546,Z2500,Z2500⟩,⟨Z3690,Z6884,Z3690,Z3690⟩⟩,⟨⟨(R Z754 u95 95),(R (R (R Z4768 u22 22) u76 76) u90 90),(R Z754 u95 95),(R Z754 u95 95)⟩,⟨Z1820,(R (R Z5198 u22 22) u90 90),Z1820,Z1820⟩,⟨(R Z2713 u120 120),Z5688,(R Z2713 u120 120),(R Z2713 u120 120)⟩,⟨(R Z4004 u76 76),Z7069,(R Z4004 u76 76),(R Z4004 u76 76)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4223 u22 22),(R Z7402 u95 95),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R Z994 u4 4) u28 28),(R (R Z4892 u50 50) u76 76),(R (R Z994 u4 4) u28 28),(R (R Z994 u4 4) u28 28)⟩,⟨(R Z2079 u120 120),(R Z5335 u90 90),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u126 Z3306 126),Z6342,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4399 u50 50),(R (R (R Z7733 u28 28) u95 95) u98 98),(R u1 Z392 1)⟩,⟨(R (R Z1234 u84 84) u120 120),(R Z4991 u38 38),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R Z2345 u125 125),(R Z5450 u53 53),(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3522,(R Z6788 u4 4),Z3522,Z3522⟩⟩,⟨⟨Z649,(R Z4652 u50 50),Z649,Z649⟩,⟨Z1606,(R Z5107 u84 84),Z1606,Z1606⟩,⟨(R u121 Z2550 121),(R Z5592 u50 50),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3739,Z6900,Z3739,Z3739⟩⟩,⟨⟨Z788,(R (R Z4789 u76 76) u90 90),Z788,Z788⟩,⟨(R Z1867 u98 98),(R (R Z5224 u22 22) u38 38),(R Z1867 u98 98),(R Z1867 u98 98)⟩,⟨(R u56 Z2831 56),(R (R Z5728 u38 38) u53 53),(R u56 Z2831 56),(R u56 Z2831 56)⟩,⟨(R Z4031 u76 76),Z7100,(R Z4031 u76 76),(R Z4031 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4095,Z7164,(R u65 Z21 65)⟩,⟨(R u65 Z840 65),(R Z4819 u76 76),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1954,(R (R Z5254 u22 22) u53 53),Z1954,Z1954⟩,⟨(R u57 Z2945 57),(R Z5777 u50 50),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z303 7),(R Z4274 u90 90),(R Z7484 u108 108),(R u7 Z303 7)⟩,⟨Z1075,(R (R Z4926 u22 22) u38 38),Z1075,Z1075⟩,⟨(R (R Z2157 u46 46) u58 58),(R (R Z5363 u38 38) u90 90),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z3386,(R Z6713 u4 4),Z3386,Z3386⟩⟩,⟨⟨Z458,Z4463,(R Z7798 u98 98),Z458⟩,⟨(R Z1363 u28 28),(R Z5036 u50 50),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R (R Z2427 u43 43) u63 63),(R Z5494 u50 50),(R (R Z2427 u43 43) u63 63),(R (R Z2427 u43 43) u63 63)⟩,⟨Z3610,(R (R Z6829 u4 4) u28 28),Z3610,Z3610⟩⟩,⟨⟨Z689,(R (R Z4734 u22 22) u76 76),Z689,Z689⟩,⟨(R u1 Z1672 1),(R (R Z5140 u38 38) u84 84),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2643,Z5630,Z2643,Z2643⟩,⟨Z3835,Z6969,Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4142 u84 84),(R Z7297 u28 28),(R u1 Z42 1)⟩,⟨(R (R Z911 u84 84) u90 90),(R (R Z4843 u50 50) u76 76),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u7 Z1995 7),(R Z5287 u22 22),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z3033 57),Z5845,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 Z326 71),Z4315,Z7586,(R u71 Z326 71)⟩,⟨(R u7 Z1135 7),(R Z4947 u90 90),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R u107 Z2241 107) u123 123),(R (R Z5393 u53 53) u90 90),(R (R u107 Z2241 107) u123 123),(R (R u107 Z2241 107) u123 123)⟩,⟨Z3437,(R Z6741 u4 4),Z3437,Z3437⟩⟩,⟨⟨(R Z518 u43 43),(R Z4523 u38 38),(R Z518 u43 43),(R Z518 u43 43)⟩,⟨(R (R Z1445 u76 76) u84 84),(R (R Z5066 u22 22) u84 84),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2463,Z5527,Z2463,Z2463⟩,⟨Z3642,(R (R Z6854 u4 4) u95 95),Z3642,Z3642⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4753 u76 76) u84 84),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1789 u43 43),(R Z5173 u84 84),(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨(R u56 Z2673 56),Z5664,(R u56 Z2673 56),(R u56 Z2673 56)⟩,⟨(R Z3976 u76 76),Z7041,(R Z3976 u76 76),(R Z3976 u76 76)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4196 u22 22),(R Z7335 u98 98),(R u71 (R u65 Z125 65) 71)⟩,⟨Z961,(R Z4866 u76 76),Z961,Z961⟩,⟨(R u56 Z2047 56),(R Z5319 u90 90),(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u126 Z3209 126),(R (R Z6014 u4 4) u108 108),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4356 u53 53),(R (R Z7648 u28 28) u108 108),(R u71 Z362 71)⟩,⟨Z1182,Z4972,Z1182,Z1182⟩,⟨(R (R Z2316 u46 46) u61 61),Z5424,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3488,(R Z6766 u4 4),Z3488,Z3488⟩⟩,⟨⟨Z609,Z4582,Z609,Z609⟩,⟨(R u126 Z1536 126),(R Z5088 u84 84),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R Z2505 u108 108),Z5564,(R Z2505 u108 108),(R Z2505 u108 108)⟩,⟨Z3708,Z6888,Z3708,Z3708⟩⟩,⟨⟨Z769,(R (R (R Z4773 u22 22) u38 38) u76 76),Z769,Z769⟩,⟨Z1826,(R (R Z5203 u22 22) u90 90),Z1826,Z1826⟩,⟨(R (R Z2717 u84 84) u120 120),(R (R Z5694 u50 50) u53 53),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,⟨(R Z4009 u76 76),(R Z7073 u95 95),(R Z4009 u76 76),(R Z4009 u76 76)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4228 u22 22),(R Z7413 u28 28),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1044 u22 22),(R (R Z4905 u84 84) u90 90),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨Z2083,(R (R Z5341 u38 38) u90 90),Z2083,Z2083⟩,⟨Z3322,Z6442,Z3322,Z3322⟩⟩,⟨⟨(R u65 Z421 65),(R Z4408 u53 53),(R (R Z7739 u28 28) u95 95),(R u65 Z421 65)⟩,⟨(R u57 Z1244 57),(R Z4996 u50 50),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u126 Z2380 126),(R (R Z5458 u38 38) u50 50),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3564,(R Z6795 u4 4),Z3564,Z3564⟩⟩,⟨⟨Z653,(R Z4659 u53 53),Z653,Z653⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5115 u84 84),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2607 u98 98) u118 118),(R Z5598 u38 38),(R (R Z2607 u98 98) u118 118),(R (R Z2607 u98 98) u118 118)⟩,⟨Z3754,(R Z6923 u95 95),Z3754,Z3754⟩⟩,⟨⟨Z800,(R (R Z4794 u76 76) u90 90),Z800,Z800⟩,⟨Z1871,(R (R Z5229 u22 22) u50 50),Z1871,Z1871⟩,⟨(R u127 Z2865 127),(R Z5736 u38 38),(R u127 Z2865 127),(R u127 Z2865 127)⟩,⟨(R Z4044 u76 76),(R Z7118 u28 28),(R Z4044 u76 76),(R Z4044 u76 76)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4064,(R (R Z7128 u28 28) u95 95),(R u1 Z7 1)⟩,⟨Z808,(R (R Z4802 u38 38) u76 76),Z808,Z808⟩,⟨Z1903,(R Z5237 u22 22),Z1903,Z1903⟩,⟨(R u56 (R u54 Z2882 54) 56),(R Z5745 u38 38),(R u56 (R u54 Z2882 54) 56),(R u56 (R u54 Z2882 54) 56)⟩⟩,⟨⟨Z287,(R Z4248 u22 22),(R Z7436 u98 98),Z287⟩,⟨Z1053,(R Z4911 u84 84),Z1053,Z1053⟩,⟨(R u121 (R u107 Z2112 107) 121),(R Z5347 u90 90),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨Z3337,Z6506,Z3337,Z3337⟩⟩,⟨⟨(R u65 Z430 65),(R Z4427 u38 38),(R (R Z7764 u28 28) u108 108),(R u65 Z430 65)⟩,⟨(R u121 Z1276 121),(R Z5010 u38 38),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u126 Z2390 126),Z5468,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3572,(R (R Z6802 u4 4) u108 108),Z3572,Z3572⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R Z4679 u50 50) u53 53),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1651,(R Z5122 u84 84),Z1651,Z1651⟩,⟨Z2619,(R Z5606 u38 38),Z2619,Z2619⟩,⟨Z3762,(R Z6928 u108 108),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4115,Z7197,(R u65 Z27 65)⟩,⟨(R u65 Z851 65),(R Z4826 u76 76),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1974 u118 118),(R (R (R Z5262 u22 22) u38 38) u50 50),(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R u121 Z2952 121),Z5818,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u7 Z310 7),(R Z4284 u90 90),(R Z7529 u28 28),(R u7 Z310 7)⟩,⟨Z1108,(R (R Z4933 u22 22) u53 53),Z1108,Z1108⟩,⟨(R (R Z2186 u98 98) u108 108),(R (R (R Z5369 u38 38) u53 53) u90 90),(R (R Z2186 u98 98) u108 108),(R (R Z2186 u98 98) u108 108)⟩,⟨Z3415,(R Z6726 u4 4),Z3415,Z3415⟩⟩,⟨⟨Z473,Z4484,(R (R Z7812 u98 98) u108 108),Z473⟩,⟨Z1375,(R (R Z5043 u50 50) u53 53),Z1375,Z1375⟩,⟨(R u107 Z2434 107),(R Z5510 u38 38),(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3616,(R Z6834 u4 4),Z3616,Z3616⟩⟩,⟨⟨Z699,(R Z4739 u76 76),Z699,Z699⟩,⟨(R u65 Z1703 65),(R Z5149 u84 84),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2652,(R (R Z5639 u50 50) u53 53),Z2652,Z2652⟩,⟨Z3861,(R (R Z6997 u28 28) u108 108),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4161 u84 84),Z7302,(R u65 Z63 65)⟩,⟨Z919,(R (R Z4851 u38 38) u76 76),Z919,Z919⟩,⟨(R u71 Z2012 71),(R (R Z5294 u22 22) u53 53),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),(R Z5954 u4 4),(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z331 71),Z4330,(R Z7591 u28 28),(R u71 Z331 71)⟩,⟨(R u7 Z1145 7),Z4954,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2257,(R Z5401 u90 90),Z2257,Z2257⟩,⟨Z3446,(R Z6747 u4 4),Z3446,Z3446⟩⟩,⟨⟨Z547,(R (R Z4540 u38 38) u53 53),Z547,Z547⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R Z5074 u84 84) u90 90),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R (R Z2480 u46 46) u64 64),(R Z5535 u38 38),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3651,(R Z6864 u4 4),Z3651,Z3651⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z4758 u76 76) u84 84),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u107 Z1799 107),(R (R Z5183 u53 53) u84 84),(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨(R u56 Z2684 56),Z5670,(R u56 Z2684 56),(R u56 Z2684 56)⟩,⟨(R (R Z3986 u76 76) u90 90),(R Z7058 u28 28),(R (R Z3986 u76 76) u90 90),(R (R Z3986 u76 76) u90 90)⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z4206 u22 22),(R Z7357 u28 28),(R Z190 u84 84)⟩,⟨Z969,(R Z4881 u76 76),Z969,Z969⟩,⟨Z2061,(R Z5327 u90 90),Z2061,Z2061⟩,⟨(R u127 (R (R (R Z3260 u95 95) u123 123) u125 125) 127),(R Z6062 u28 28),(R u127 (R (R (R Z3260 u95 95) u123 123) u125 125) 127),(R u127 (R (R (R Z3260 u95 95) u123 123) u125 125) 127)⟩⟩,⟨⟨(R u71 Z367 71),Z4382,(R Z7695 u28 28),(R u71 Z367 71)⟩,⟨(R Z1203 u22 22),Z4981,(R Z1203 u22 22),(R Z1203 u22 22)⟩,⟨Z2325,Z5438,Z2325,Z2325⟩,⟨Z3503,(R Z6780 u4 4),Z3503,Z3503⟩⟩,⟨⟨Z629,Z4631,Z629,Z629⟩,⟨Z1554,(R Z5094 u84 84),Z1554,Z1554⟩,⟨(R u121 Z2535 121),(R Z5575 u50 50),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3725,(R Z6893 u98 98),Z3725,Z3725⟩⟩,⟨⟨Z777,(R (R (R Z4780 u22 22) u53 53) u76 76),Z777,Z777⟩,⟨(R Z1843 u4 4),(R Z5212 u22 22),(R Z1843 u4 4),(R Z1843 u4 4)⟩,⟨Z2764,(R (R Z5711 u38 38) u50 50),Z2764,Z2764⟩,⟨(R Z4019 u76 76),(R Z7086 u95 95),(R Z4019 u76 76),(R Z4019 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4079 u38 38),(R Z7138 u95 95),(R u1 Z14 1)⟩,⟨(R u1 Z814 1),(R (R Z4807 u50 50) u76 76),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1914,(R Z5245 u22 22),Z1914,Z1914⟩,⟨(R u56 (R u54 Z2890 54) 56),Z5766,(R u56 (R u54 Z2890 54) 56),(R u56 (R u54 Z2890 54) 56)⟩⟩,⟨⟨Z291,(R Z4259 u90 90),Z7442,Z291⟩,⟨Z1060,(R Z4916 u84 84),Z1060,Z1060⟩,⟨(R u121 (R u107 Z2121 107) 121),(R Z5353 u90 90),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨Z3373,(R Z6542 u28 28),Z3373,Z3373⟩⟩,⟨⟨Z444,Z4440,(R (R Z7771 u95 95) u98 98),Z444⟩,⟨(R Z1282 u90 90),Z5016,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2396,(R Z5482 u50 50),Z2396,Z2396⟩,⟨Z3589,(R (R Z6810 u4 4) u98 98),Z3589,Z3589⟩⟩,⟨⟨Z679,(R Z4695 u53 53),Z679,Z679⟩,⟨(R Z1656 u95 95),(R Z5130 u84 84),(R Z1656 u95 95),(R Z1656 u95 95)⟩,⟨Z2632,Z5612,Z2632,Z2632⟩,⟨Z3789,(R Z6937 u95 95),Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4126 u84 84) u90 90),Z7241,(R u65 Z31 65)⟩,⟨Z859,(R (R Z4832 u50 50) u76 76),Z859,Z859⟩,⟨(R u7 Z1981 7),(R Z5269 u22 22),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2963 121),(R (R Z5824 u50 50) u53 53),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4292 u50 50) u90 90),(R Z7562 u108 108),(R u71 Z318 71)⟩,⟨(R Z1124 u118 118),(R Z4939 u90 90),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R u107 Z2228 107),(R (R Z5376 u50 50) u90 90),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3424,(R Z6734 u4 4),Z3424,Z3424⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R Z4489 u50 50),(R Z7828 u108 108),(R (R Z489 u76 76) u90 90)⟩,⟨(R Z1391 u123 123),(R (R (R Z5057 u22 22) u84 84) u90 90),(R Z1391 u123 123),(R Z1391 u123 123)⟩,⟨(R u127 (R u107 Z2439 107) 127),(R Z5515 u50 50),(R u127 (R u107 Z2439 107) 127),(R u127 (R u107 Z2439 107) 127)⟩,⟨Z3620,(R (R (R Z6839 u4 4) u28 28) u95 95),Z3620,Z3620⟩⟩,⟨⟨Z703,(R Z4744 u76 76),Z703,Z703⟩,⟨(R Z1734 u38 38),(R (R Z5153 u53 53) u84 84),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R Z2661 u123 123),(R Z5653 u38 38),(R Z2661 u123 123),(R Z2661 u123 123)⟩,⟨Z3866,Z7017,Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4168 u50 50) u84 84),(R Z7322 u28 28),(R u65 Z69 65)⟩,⟨Z926,(R (R (R Z4855 u38 38) u53 53) u76 76),Z926,Z926⟩,⟨(R u71 Z2019 71),(R Z5305 u22 22),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R Z3121 u108 108) u123 123),(R Z5978 u4 4),(R (R Z3121 u108 108) u123 123),(R (R Z3121 u108 108) u123 123)⟩⟩,⟨⟨(R u7 Z336 7),Z4344,(R Z7595 u28 28),(R u7 Z336 7)⟩,⟨(R u71 Z1158 71),(R Z4962 u53 53),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2261,(R (R Z5408 u53 53) u90 90),Z2261,Z2261⟩,⟨Z3454,(R Z6752 u4 4),Z3454,Z3454⟩⟩,⟨⟨(R (R Z567 u4 4) u28 28),Z4564,(R (R Z567 u4 4) u28 28),(R (R Z567 u4 4) u28 28)⟩,⟨(R (R Z1495 u95 95) u125 125),(R (R Z5078 u84 84) u90 90),(R (R Z1495 u95 95) u125 125),(R (R Z1495 u95 95) u125 125)⟩,⟨Z2489,Z5543,Z2489,Z2489⟩,⟨Z3665,(R (R Z6874 u4 4) u108 108),Z3665,Z3665⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z4763 u76 76) u84 84),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1814,(R (R Z5195 u22 22) u90 90),Z1814,Z1814⟩,⟨Z2695,(R Z5683 u53 53),Z2695,Z2695⟩,⟨(R Z3992 u76 76),Z7063,(R Z3992 u76 76),(R Z3992 u76 76)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4212 u22 22) u38 38),Z7377,(R u7 (R u1 Z195 1) 7)⟩,⟨Z983,(R Z4887 u76 76),Z983,Z983⟩,⟨Z2074,(R Z5332 u90 90),Z2074,Z2074⟩,⟨(R u127 (R u126 Z3294 126) 127),Z6226,(R u127 (R u126 Z3294 126) 127),(R u127 (R u126 Z3294 126) 127)⟩⟩,⟨⟨Z386,Z4392,Z7725,Z386⟩,⟨(R (R Z1230 u84 84) u120 120),Z4986,(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨Z2339,Z5446,Z2339,Z2339⟩,⟨Z3517,(R (R Z6785 u4 4) u98 98),Z3517,Z3517⟩⟩,⟨⟨Z644,Z4644,Z644,Z644⟩,⟨Z1574,(R Z5100 u84 84),Z1574,Z1574⟩,⟨(R u121 Z2544 121),Z5588,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3733,(R Z6897 u108 108),Z3733,Z3733⟩⟩,⟨⟨Z782,(R (R Z4786 u76 76) u90 90),Z782,Z782⟩,⟨Z1863,(R (R Z5218 u22 22) u53 53),Z1863,Z1863⟩,⟨(R (R Z2770 u118 118) u125 125),(R Z5725 u38 38),(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩,⟨(R (R Z4026 u50 50) u76 76),(R Z7097 u28 28),(R (R Z4026 u50 50) u76 76),(R (R Z4026 u50 50) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4091,(R Z7147 u98 98),(R u1 Z18 1)⟩,⟨(R u1 Z827 1),(R (R Z4815 u38 38) u76 76),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1922,(R Z5251 u22 22),Z1922,Z1922⟩,⟨(R (R u56 Z2903 56) u64 64),Z5772,(R (R u56 Z2903 56) u64 64),(R (R u56 Z2903 56) u64 64)⟩⟩,⟨⟨Z295,(R Z4268 u90 90),(R Z7452 u28 28),Z295⟩,⟨Z1072,(R Z4922 u22 22),Z1072,Z1072⟩,⟨(R u121 Z2128 121),(R Z5358 u90 90),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3382,(R Z6594 u95 95),Z3382,Z3382⟩⟩,⟨⟨Z453,Z4451,(R (R Z7787 u95 95) u108 108),Z453⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z5030 u50 50),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R (R Z2422 u43 43) u63 63),(R Z5488 u50 50),(R (R Z2422 u43 43) u63 63),(R (R Z2422 u43 43) u63 63)⟩,⟨Z3596,(R Z6815 u4 4),Z3596,Z3596⟩⟩,⟨⟨Z685,(R Z4715 u53 53),Z685,Z685⟩,⟨(R u1 Z1663 1),(R (R Z5134 u53 53) u84 84),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2638,(R Z5626 u50 50),Z2638,Z2638⟩,⟨Z3829,Z6941,Z3829,Z3829⟩⟩⟩,⟨⟨⟨Z35,(R Z4135 u84 84),(R Z7263 u95 95),Z35⟩,⟨(R (R Z887 u22 22) u50 50),(R Z4839 u76 76),(R (R Z887 u22 22) u50 50),(R (R Z887 u22 22) u50 50)⟩,⟨(R u7 Z1990 7),(R Z5275 u22 22),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z5838 u50 50),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4299 u53 53) u90 90),Z7581,(R u71 Z322 71)⟩,⟨(R Z1128 u118 118),(R Z4944 u90 90),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R (R (R u107 Z2238 107) u108 108) u123 123),(R Z5390 u90 90),(R (R (R u107 Z2238 107) u108 108) u123 123),(R (R (R u107 Z2238 107) u108 108) u123 123)⟩,⟨Z3430,(R (R Z6738 u4 4) u28 28),Z3430,Z3430⟩⟩,⟨⟨Z493,(R Z4514 u38 38),Z493,Z493⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z5062 u22 22) u38 38) u84 84),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨Z2454,Z5524,Z2454,Z2454⟩,⟨Z3637,(R (R (R Z6844 u4 4) u28 28) u108 108),Z3637,Z3637⟩⟩,⟨⟨(R u7 Z710 7),(R Z4749 u76 76),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1765,(R Z5167 u84 84),Z1765,Z1765⟩,⟨Z2666,(R Z5658 u38 38),Z2666,Z2666⟩,⟨Z3955,Z7037,Z3955,Z3955⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4191 u22 22) u90 90),(R Z7328 u108 108),(R u7 (R u1 Z100 1) 7)⟩,⟨Z943,(R (R Z4862 u50 50) u76 76),Z943,Z943⟩,⟨Z2030,(R Z5315 u90 90),Z2030,Z2030⟩,⟨(R u126 Z3203 126),(R (R Z5998 u4 4) u98 98),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u7 Z343 7),Z4351,(R Z7623 u108 108),(R u7 Z343 7)⟩,⟨(R u71 Z1171 71),(R Z4968 u38 38),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2267 u43 43),(R Z5420 u38 38),(R Z2267 u43 43),(R Z2267 u43 43)⟩,⟨Z3470,(R (R Z6760 u4 4) u108 108),Z3470,Z3470⟩⟩,⟨⟨Z599,Z4571,Z599,Z599⟩,⟨(R (R Z1499 u95 95) u125 125),(R (R Z5083 u84 84) u90 90),(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩,⟨(R Z2501 u108 108),Z5549,(R Z2501 u108 108),(R Z2501 u108 108)⟩,⟨Z3691,Z6885,Z3691,Z3691⟩⟩,⟨⟨Z758,(R (R Z4770 u22 22) u76 76),Z758,Z758⟩,⟨Z1821,(R (R Z5200 u22 22) u90 90),Z1821,Z1821⟩,⟨(R (R Z2714 u84 84) u120 120),(R Z5689 u53 53),(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,⟨(R (R Z4006 u38 38) u76 76),Z7070,(R (R Z4006 u38 38) u76 76),(R (R Z4006 u38 38) u76 76)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4224 u22 22),(R Z7403 u98 98),(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R Z995 u4 4) u28 28),(R Z4896 u76 76),(R (R Z995 u4 4) u28 28),(R (R Z995 u4 4) u28 28)⟩,⟨(R Z2080 u120 120),(R (R Z5336 u53 53) u90 90),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨Z3317,Z6394,Z3317,Z3317⟩⟩,⟨⟨(R u1 Z398 1),(R Z4400 u50 50),(R (R Z7734 u28 28) u95 95),(R u1 Z398 1)⟩,⟨Z1235,Z4992,Z1235,Z1235⟩,⟨(R Z2346 u125 125),Z5452,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3524,(R (R Z6789 u4 4) u108 108),Z3524,Z3524⟩⟩,⟨⟨Z650,Z4654,Z650,Z650⟩,⟨Z1614,(R Z5108 u84 84),Z1614,Z1614⟩,⟨(R u121 Z2551 121),Z5593,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3741,Z6906,Z3741,Z3741⟩⟩,⟨⟨Z794,(R (R Z4791 u76 76) u90 90),Z794,Z794⟩,⟨(R (R Z1868 u98 98) u108 108),(R Z5225 u22 22),(R (R Z1868 u98 98) u108 108),(R (R Z1868 u98 98) u108 108)⟩,⟨(R u56 Z2832 56),(R Z5730 u38 38),(R u56 Z2832 56),(R u56 Z2832 56)⟩,⟨(R (R Z4036 u53 53) u76 76),Z7102,(R (R Z4036 u53 53) u76 76),(R (R Z4036 u53 53) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4097 u50 50),Z7165,(R u65 Z22 65)⟩,⟨(R u65 Z843 65),(R (R Z4820 u50 50) u76 76),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1959,(R Z5256 u22 22),Z1959,Z1959⟩,⟨(R u57 Z2946 57),(R Z5779 u53 53),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4275 u90 90),Z7486,(R u7 Z304 7)⟩,⟨Z1103,(R Z4927 u22 22),Z1103,Z1103⟩,⟨(R (R Z2159 u46 46) u58 58),(R (R Z5365 u38 38) u90 90),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z3388,(R Z6715 u4 4),Z3388,Z3388⟩⟩,⟨⟨Z459,(R Z4469 u38 38),(R (R Z7799 u98 98) u108 108),Z459⟩,⟨(R Z1364 u28 28),Z5037,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u107 Z2428 107),(R Z5497 u50 50),(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3611,(R (R Z6830 u4 4) u95 95),Z3611,Z3611⟩⟩,⟨⟨Z691,(R (R Z4735 u76 76) u90 90),Z691,Z691⟩,⟨(R u1 Z1674 1),(R (R Z5141 u38 38) u84 84),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2645,(R Z5632 u50 50),Z2645,Z2645⟩,⟨Z3854,Z6976,Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4144 u84 84),(R Z7298 u95 95),(R u1 Z43 1)⟩,⟨(R (R Z912 u84 84) u90 90),(R Z4844 u76 76),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u7 Z1996 7),(R (R Z5288 u22 22) u53 53),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3071,(R Z5848 u53 53),Z3071,Z3071⟩⟩,⟨⟨(R u71 Z327 71),Z4316,Z7587,(R u71 Z327 71)⟩,⟨(R u7 Z1137 7),(R (R Z4948 u53 53) u90 90),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2253,(R Z5395 u90 90),Z2253,Z2253⟩,⟨Z3439,(R Z6742 u4 4),Z3439,Z3439⟩⟩,⟨⟨(R Z519 u43 43),(R (R Z4531 u38 38) u50 50),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z5067 u22 22) u50 50) u84 84),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨Z2472,(R Z5528 u53 53),Z2472,Z2472⟩,⟨Z3644,(R (R Z6856 u4 4) u98 98),Z3644,Z3644⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z4754 u76 76) u84 84),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1790 u43 43),(R (R Z5174 u53 53) u84 84),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨Z2674,Z5665,Z2674,Z2674⟩,⟨(R (R Z3978 u76 76) u84 84),(R Z7043 u28 28),(R (R Z3978 u76 76) u84 84),(R (R Z3978 u76 76) u84 84)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4197 u22 22),Z7336,(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z964 u84 84),(R Z4876 u76 76),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u56 Z2050 56),(R Z5320 u90 90),(R u56 Z2050 56),(R u56 Z2050 56)⟩,⟨(R u126 (R (R Z3210 u118 118) u125 125) 126),(R Z6022 u4 4),(R u126 (R (R Z3210 u118 118) u125 125) 126),(R u126 (R (R Z3210 u118 118) u125 125) 126)⟩⟩,⟨⟨(R u71 Z363 71),Z4363,(R Z7650 u28 28),(R u71 Z363 71)⟩,⟨Z1187,(R Z4973 u50 50),Z1187,Z1187⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z5425 u50 50),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3489,(R Z6767 u4 4),Z3489,Z3489⟩⟩,⟨⟨Z620,Z4583,Z620,Z620⟩,⟨(R u126 Z1541 126),(R Z5089 u84 84),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R Z2506 u108 108),(R Z5566 u50 50),(R Z2506 u108 108),(R Z2506 u108 108)⟩,⟨Z3710,Z6889,Z3710,Z3710⟩⟩,⟨⟨Z770,(R (R Z4774 u22 22) u76 76),Z770,Z770⟩,⟨Z1829,(R (R (R Z5204 u22 22) u53 53) u90 90),Z1829,Z1829⟩,⟨(R (R Z2718 u84 84) u120 120),(R Z5696 u50 50),(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,⟨(R Z4010 u76 76),(R Z7074 u98 98),(R Z4010 u76 76),(R Z4010 u76 76)⟩⟩⟩,⟨⟨⟨Z247,(R (R Z4231 u22 22) u50 50),Z7421,Z247⟩,⟨(R (R Z1046 u22 22) u53 53),(R Z4906 u84 84),(R (R Z1046 u22 22) u53 53),(R (R Z1046 u22 22) u53 53)⟩,⟨(R u57 Z2089 57),(R Z5342 u90 90),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3326,Z6450,Z3326,Z3326⟩⟩,⟨⟨(R u65 Z422 65),Z4414,(R (R Z7746 u28 28) u98 98),(R u65 Z422 65)⟩,⟨(R u57 Z1248 57),(R Z4998 u53 53),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u126 Z2382 126),(R (R Z5460 u38 38) u53 53),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3566,(R (R Z6796 u4 4) u28 28),Z3566,Z3566⟩⟩,⟨⟨Z654,Z4666,Z654,Z654⟩,⟨Z1643,(R (R Z5116 u38 38) u84 84),Z1643,Z1643⟩,⟨(R Z2610 u98 98),(R Z5600 u38 38),(R Z2610 u98 98),(R Z2610 u98 98)⟩,⟨Z3756,(R Z6924 u98 98),Z3756,Z3756⟩⟩,⟨⟨Z804,(R (R (R Z4795 u53 53) u76 76) u90 90),Z804,Z804⟩,⟨(R (R Z1894 u38 38) u53 53),(R (R Z5231 u22 22) u53 53),(R (R Z1894 u38 38) u53 53),(R (R Z1894 u38 38) u53 53)⟩,⟨(R u127 Z2866 127),(R (R Z5738 u38 38) u50 50),(R u127 Z2866 127),(R u127 Z2866 127)⟩,⟨(R Z4055 u22 22),(R Z7119 u95 95),(R Z4055 u22 22),(R Z4055 u22 22)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4066,(R Z7132 u28 28),(R u1 Z9 1)⟩,⟨(R Z809 u76 76),(R Z4803 u76 76),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1905,(R Z5239 u22 22),Z1905,Z1905⟩,⟨(R u56 Z2884 56),(R (R Z5748 u38 38) u53 53),(R u56 Z2884 56),(R u56 Z2884 56)⟩⟩,⟨⟨Z288,(R Z4255 u90 90),Z7437,Z288⟩,⟨Z1054,(R Z4913 u84 84),Z1054,Z1054⟩,⟨(R u121 Z2115 121),(R (R Z5348 u53 53) u90 90),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3339,Z6514,Z3339,Z3339⟩⟩,⟨⟨(R u65 Z431 65),Z4430,(R (R Z7765 u28 28) u108 108),(R u65 Z431 65)⟩,⟨(R u121 Z1277 121),Z5013,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u126 Z2391 126),(R Z5469 u53 53),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3574,(R Z6804 u4 4),Z3574,Z3574⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R Z4680 u50 50) u53 53),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R Z1653 u95 95),(R (R Z5123 u53 53) u84 84),(R Z1653 u95 95),(R Z1653 u95 95)⟩,⟨Z2620,Z5609,Z2620,Z2620⟩,⟨Z3763,Z6932,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4116,(R Z7217 u28 28),(R u65 Z28 65)⟩,⟨(R u65 Z853 65),(R Z4828 u76 76),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R (R Z1975 u98 98) u118 118),(R (R Z5263 u22 22) u38 38),(R (R Z1975 u98 98) u118 118),(R (R Z1975 u98 98) u118 118)⟩,⟨(R u121 Z2953 121),(R Z5819 u53 53),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4286 u90 90),(R (R Z7535 u95 95) u108 108),(R u7 Z315 7)⟩,⟨Z1113,(R Z4935 u22 22),Z1113,Z1113⟩,⟨(R Z2187 u98 98),(R (R Z5371 u38 38) u90 90),(R Z2187 u98 98),(R Z2187 u98 98)⟩,⟨Z3417,(R Z6731 u4 4),Z3417,Z3417⟩⟩,⟨⟨Z484,Z4485,(R (R Z7813 u98 98) u108 108),Z484⟩,⟨Z1381,(R Z5045 u50 50),Z1381,Z1381⟩,⟨(R u127 Z2435 127),Z5511,(R u127 Z2435 127),(R u127 Z2435 127)⟩,⟨Z3617,(R (R Z6835 u4 4) u108 108),Z3617,Z3617⟩⟩,⟨⟨Z700,(R (R Z4740 u38 38) u76 76),Z700,Z700⟩,⟨(R u65 Z1704 65),(R Z5150 u84 84),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2655,(R Z5641 u50 50),Z2655,Z2655⟩,⟨Z3862,(R Z6999 u28 28),Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4162 u84 84),(R Z7303 u108 108),(R u65 Z64 65)⟩,⟨Z921,(R (R Z4852 u38 38) u76 76),Z921,Z921⟩,⟨(R u71 Z2013 71),(R Z5296 u22 22),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z3115,(R Z5958 u4 4),Z3115,Z3115⟩⟩,⟨⟨(R u71 Z332 71),Z4332,(R Z7592 u28 28),(R u71 Z332 71)⟩,⟨(R u7 Z1146 7),Z4956,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2258,(R (R Z5403 u50 50) u90 90),Z2258,Z2258⟩,⟨Z3447,(R Z6749 u4 4),Z3447,Z3447⟩⟩,⟨⟨Z550,(R Z4547 u38 38),Z550,Z550⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R Z5075 u84 84) u90 90),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2482,(R (R Z5536 u38 38) u50 50),Z2482,Z2482⟩,⟨Z3653,(R (R Z6865 u4 4) u108 108),Z3653,Z3653⟩⟩,⟨⟨(R u71 Z733 71),(R (R Z4760 u76 76) u84 84),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u107 Z1802 107),(R (R Z5188 u53 53) u84 84),(R u107 Z1802 107),(R u107 Z1802 107)⟩,⟨(R u56 Z2685 56),Z5680,(R u56 Z2685 56),(R u56 Z2685 56)⟩,⟨(R (R Z3987 u76 76) u90 90),(R Z7059 u95 95),(R (R Z3987 u76 76) u90 90),(R (R Z3987 u76 76) u90 90)⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(R Z4207 u22 22),(R (R Z7358 u28 28) u108 108),(R (R Z191 u76 76) u84 84)⟩,⟨Z971,(R (R Z4883 u50 50) u76 76),Z971,Z971⟩,⟨Z2067,(R Z5328 u90 90),Z2067,Z2067⟩,⟨(R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127),Z6122,(R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127),(R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127)⟩⟩,⟨⟨(R u71 Z368 71),Z4383,(R (R Z7701 u95 95) u108 108),(R u71 Z368 71)⟩,⟨Z1210,Z4983,Z1210,Z1210⟩,⟨Z2332,(R Z5439 u53 53),Z2332,Z2332⟩,⟨Z3505,(R Z6782 u4 4),Z3505,Z3505⟩⟩,⟨⟨Z631,(R Z4635 u53 53),Z631,Z631⟩,⟨Z1555,(R Z5095 u84 84),Z1555,Z1555⟩,⟨(R u121 Z2538 121),Z5579,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3726,Z6894,Z3726,Z3726⟩⟩,⟨⟨Z778,(R (R Z4782 u22 22) u76 76),Z778,Z778⟩,⟨Z1850,(R Z5214 u22 22),Z1850,Z1850⟩,⟨(R (R Z2766 u118 118) u125 125),(R Z5712 u38 38),(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩,⟨(R Z4020 u76 76),(R Z7087 u98 98),(R Z4020 u76 76),(R Z4020 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4082,(R Z7140 u95 95),(R u1 Z15 1)⟩,⟨(R u1 Z817 1),(R (R Z4809 u53 53) u76 76),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1919,(R (R Z5247 u22 22) u38 38),Z1919,Z1919⟩,⟨(R u56 (R u54 Z2891 54) 56),(R Z5768 u50 50),(R u56 (R u54 Z2891 54) 56),(R u56 (R u54 Z2891 54) 56)⟩⟩,⟨⟨Z292,(R Z4260 u90 90),(R Z7448 u28 28),Z292⟩,⟨Z1064,(R (R Z4917 u53 53) u84 84),Z1064,Z1064⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z5355 u90 90),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨Z3375,(R Z6550 u28 28),Z3375,Z3375⟩⟩,⟨⟨Z447,Z4442,(R (R (R Z7772 u95 95) u98 98) u108 108),Z447⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z5017 u53 53),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2401,Z5483,Z2401,Z2401⟩,⟨Z3591,(R Z6811 u4 4),Z3591,Z3591⟩⟩,⟨⟨Z680,(R Z4696 u53 53),Z680,Z680⟩,⟨(R Z1657 u95 95),(R Z5131 u84 84),(R Z1657 u95 95),(R Z1657 u95 95)⟩,⟨Z2634,(R Z5613 u53 53),Z2634,Z2634⟩,⟨Z3823,(R Z6938 u98 98),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4128 u84 84) u90 90),Z7243,(R u65 Z32 65)⟩,⟨Z864,(R (R Z4834 u53 53) u76 76),Z864,Z864⟩,⟨(R u7 Z1984 7),(R Z5270 u22 22),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R (R u121 Z2964 121) u123 123) u125 125),(R Z5826 u50 50),(R (R (R u121 Z2964 121) u123 123) u125 125),(R (R (R u121 Z2964 121) u123 123) u125 125)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4295 u90 90),(R Z7568 u28 28),(R u71 Z319 71)⟩,⟨(R Z1125 u118 118),(R Z4940 u90 90),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u107 Z2230 107),(R Z5377 u90 90),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3425,(R Z6735 u4 4),Z3425,Z3425⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R Z4491 u50 50),(R Z7844 u108 108),(R (R Z490 u76 76) u90 90)⟩,⟨(R (R Z1392 u95 95) u123 123),(R (R Z5058 u22 22) u84 84),(R (R Z1392 u95 95) u123 123),(R (R Z1392 u95 95) u123 123)⟩,⟨(R u107 Z2440 107),Z5519,(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3632,(R (R (R Z6840 u4 4) u28 28) u98 98),Z3632,Z3632⟩⟩,⟨⟨Z704,(R (R Z4745 u50 50) u76 76),Z704,Z704⟩,⟨(R (R Z1735 u38 38) u50 50),(R Z5155 u84 84),(R (R Z1735 u38 38) u50 50),(R (R Z1735 u38 38) u50 50)⟩,⟨(R Z2663 u123 123),(R Z5655 u38 38),(R Z2663 u123 123),(R Z2663 u123 123)⟩,⟨Z3868,(R Z7023 u108 108),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R Z87 u98 98),(R Z4172 u84 84),(R Z7324 u98 98),(R Z87 u98 98)⟩,⟨Z938,(R (R Z4857 u38 38) u76 76),Z938,Z938⟩,⟨(R u71 Z2021 71),(R (R Z5308 u22 22) u53 53),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R Z3123 u108 108),(R Z5982 u4 4),(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4346 u50 50),(R Z7596 u28 28),(R u7 Z337 7)⟩,⟨(R u71 Z1161 71),Z4964,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2262,(R Z5410 u90 90),Z2262,Z2262⟩,⟨Z3456,(R Z6753 u4 4),Z3456,Z3456⟩⟩,⟨⟨(R Z569 u28 28),(R Z4565 u50 50),(R Z569 u28 28),(R Z569 u28 28)⟩,⟨(R (R Z1496 u95 95) u125 125),(R (R Z5080 u84 84) u90 90),(R (R Z1496 u95 95) u125 125),(R (R Z1496 u95 95) u125 125)⟩,⟨Z2490,Z5544,Z2490,Z2490⟩,⟨Z3670,(R Z6876 u4 4),Z3670,Z3670⟩⟩,⟨⟨(R u71 Z746 71),(R (R (R Z4764 u53 53) u76 76) u84 84),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1818,(R (R Z5196 u22 22) u90 90),Z1818,Z1818⟩,⟨Z2700,Z5685,Z2700,Z2700⟩,⟨(R Z3996 u76 76),(R Z7064 u108 108),(R Z3996 u76 76),(R Z3996 u76 76)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4215 u22 22),(R Z7393 u108 108),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z992 u28 28),(R (R Z4889 u50 50) u76 76),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨(R Z2077 u120 120),(R Z5333 u90 90),(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u126 Z3302 126),Z6246,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z387,Z4394,(R Z7728 u108 108),Z387⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z4987 u53 53),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R Z2342 u125 125),Z5447,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3519,(R Z6786 u4 4),Z3519,Z3519⟩⟩,⟨⟨Z646,(R Z4650 u50 50),Z646,Z646⟩,⟨(R Z1575 u63 63),(R Z5103 u84 84),(R Z1575 u63 63),(R Z1575 u63 63)⟩,⟨(R u121 Z2547 121),Z5590,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3735,Z6898,Z3735,Z3735⟩⟩,⟨⟨Z783,(R (R Z4787 u76 76) u90 90),Z783,Z783⟩,⟨(R (R Z1865 u98 98) u108 108),(R Z5220 u22 22),(R (R Z1865 u98 98) u108 108),(R (R Z1865 u98 98) u108 108)⟩,⟨(R Z2771 u125 125),(R (R Z5726 u38 38) u50 50),(R Z2771 u125 125),(R Z2771 u125 125)⟩,⟨(R (R Z4027 u50 50) u76 76),(R Z7098 u95 95),(R (R Z4027 u50 50) u76 76),(R (R Z4027 u50 50) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4092,Z7153,(R u65 Z19 65)⟩,⟨(R u1 Z828 1),(R Z4816 u76 76),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1923,(R (R Z5252 u22 22) u50 50),Z1923,Z1923⟩,⟨(R u57 Z2940 57),(R Z5774 u50 50),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z296,(R (R Z4270 u38 38) u90 90),(R (R Z7457 u95 95) u108 108),Z296⟩,⟨Z1073,(R Z4924 u22 22),Z1073,Z1073⟩,⟨Z2136,(R (R Z5359 u53 53) u90 90),Z2136,Z2136⟩,⟨Z3384,Z6682,Z3384,Z3384⟩⟩,⟨⟨Z456,(R Z4455 u53 53),(R (R Z7791 u95 95) u108 108),Z456⟩,⟨Z1341,(R Z5032 u53 53),Z1341,Z1341⟩,⟨(R Z2423 u43 43),Z5489,(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3608,(R Z6816 u4 4),Z3608,Z3608⟩⟩,⟨⟨Z686,(R Z4716 u53 53),Z686,Z686⟩,⟨(R u1 Z1666 1),(R Z5136 u84 84),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2640,Z5627,Z2640,Z2640⟩,⟨Z3830,(R Z6942 u108 108),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4138 u84 84),(R Z7288 u108 108),(R u1 Z40 1)⟩,⟨Z897,(R Z4841 u76 76),Z897,Z897⟩,⟨(R u7 Z1992 7),(R Z5285 u22 22),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z3020 57),(R (R Z5839 u50 50) u53 53),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4307 u90 90),Z7583,(R u71 Z324 71)⟩,⟨Z1129,(R Z4945 u90 90),Z1129,Z1129⟩,⟨(R (R (R u107 Z2239 107) u108 108) u123 123),(R (R Z5391 u50 50) u90 90),(R (R (R u107 Z2239 107) u108 108) u123 123),(R (R (R u107 Z2239 107) u108 108) u123 123)⟩,⟨Z3433,(R (R Z6739 u4 4) u95 95),Z3433,Z3433⟩⟩,⟨⟨Z514,(R Z4515 u38 38),Z514,Z514⟩,⟨(R (R Z1442 u84 84) u90 90),(R (R Z5063 u22 22) u84 84),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2459,Z5525,Z2459,Z2459⟩,⟨Z3639,(R (R Z6846 u4 4) u28 28),Z3639,Z3639⟩⟩,⟨⟨(R u7 Z713 7),(R (R (R Z4751 u22 22) u76 76) u84 84),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1787 u43 43),(R Z5170 u84 84),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R u56 Z2671 56),(R (R Z5659 u38 38) u53 53),(R u56 Z2671 56),(R u56 Z2671 56)⟩,⟨(R Z3974 u76 76),Z7038,(R Z3974 u76 76),(R Z3974 u76 76)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4192 u22 22) u90 90),Z7330,(R u7 (R u1 Z101 1) 7)⟩,⟨Z954,(R Z4863 u76 76),Z954,Z954⟩,⟨Z2035,(R (R Z5316 u38 38) u90 90),Z2035,Z2035⟩,⟨(R u126 Z3205 126),(R Z6002 u4 4),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u7 Z344 7),Z4352,Z7625,(R u7 Z344 7)⟩,⟨(R u71 Z1174 71),Z4969,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2295,Z5421,Z2295,Z2295⟩,⟨Z3471,(R Z6764 u4 4),Z3471,Z3471⟩⟩,⟨⟨Z603,(R Z4575 u53 53),Z603,Z603⟩,⟨(R u126 Z1530 126),(R (R (R Z5084 u53 53) u84 84) u90 90),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R Z2502 u108 108),Z5559,(R Z2502 u108 108),(R Z2502 u108 108)⟩,⟨Z3696,Z6886,Z3696,Z3696⟩⟩,⟨⟨Z761,(R (R Z4771 u22 22) u76 76),Z761,Z761⟩,⟨Z1823,(R (R Z5201 u22 22) u90 90),Z1823,Z1823⟩,⟨(R (R Z2715 u84 84) u120 120),Z5691,(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,⟨(R (R Z4007 u38 38) u76 76),Z7071,(R (R Z4007 u38 38) u76 76),(R (R Z4007 u38 38) u76 76)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4226 u22 22),Z7405,(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R Z996 u4 4) u28 28),(R (R Z4899 u53 53) u76 76),(R (R Z996 u4 4) u28 28),(R (R Z996 u4 4) u28 28)⟩,⟨(R Z2081 u120 120),(R Z5338 u90 90),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨Z3319,Z6406,Z3319,Z3319⟩⟩,⟨⟨(R u65 Z415 65),Z4403,(R (R Z7736 u28 28) u95 95),(R u65 Z415 65)⟩,⟨(R u57 Z1239 57),Z4994,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2347 u125 125),(R Z5456 u38 38),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3547,(R Z6791 u4 4),Z3547,Z3547⟩⟩,⟨⟨Z651,Z4655,Z651,Z651⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5109 u50 50) u84 84),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2556,(R Z5594 u53 53),Z2556,Z2556⟩,⟨Z3750,Z6920,Z3750,Z3750⟩⟩,⟨⟨Z798,(R (R Z4792 u76 76) u90 90),Z798,Z798⟩,⟨(R Z1869 u108 108),(R Z5227 u22 22),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R (R Z2851 u53 53) u63 63),(R (R Z5732 u38 38) u50 50),(R (R Z2851 u53 53) u63 63),(R (R Z2851 u53 53) u63 63)⟩,⟨(R Z4042 u76 76),(R Z7103 u108 108),(R Z4042 u76 76),(R Z4042 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4103,(R Z7167 u108 108),(R u65 Z23 65)⟩,⟨(R u65 Z845 65),(R Z4821 u76 76),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1965,(R (R Z5258 u22 22) u38 38),Z1965,Z1965⟩,⟨(R u57 Z2947 57),Z5781,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4276 u90 90),(R Z7491 u28 28),(R u7 Z306 7)⟩,⟨Z1104,(R Z4929 u22 22),Z1104,Z1104⟩,⟨(R (R Z2161 u46 46) u58 58),(R (R Z5366 u38 38) u90 90),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3390,(R Z6716 u4 4),Z3390,Z3390⟩⟩,⟨⟨Z460,(R Z4472 u38 38),(R Z7801 u98 98),Z460⟩,⟨(R Z1365 u28 28),(R Z5038 u53 53),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u127 Z2430 127),Z5501,(R u127 Z2430 127),(R u127 Z2430 127)⟩,⟨Z3613,(R (R Z6831 u4 4) u98 98),Z3613,Z3613⟩⟩,⟨⟨Z692,(R Z4736 u76 76),Z692,Z692⟩,⟨(R u65 Z1698 65),(R (R (R Z5142 u38 38) u50 50) u84 84),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2646,Z5633,Z2646,Z2646⟩,⟨Z3858,Z6990,Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4148 u38 38) u84 84),(R Z7299 u98 98),(R u1 Z44 1)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R Z4845 u53 53) u76 76),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u7 Z1997 7),(R Z5290 u22 22),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R Z3092 u58 58) u64 64),(R Z5855 u50 50),(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z328 71),Z4319,(R (R Z7588 u28 28) u95 95),(R u71 Z328 71)⟩,⟨(R u7 Z1139 7),(R Z4950 u90 90),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2254,(R (R Z5397 u50 50) u90 90),Z2254,Z2254⟩,⟨Z3441,(R Z6743 u4 4),Z3441,Z3441⟩⟩,⟨⟨(R u107 Z535 107),(R (R Z4532 u38 38) u50 50),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨Z1447,(R (R (R Z5069 u22 22) u53 53) u84 84),Z1447,Z1447⟩,⟨(R (R Z2475 u46 46) u64 64),Z5530,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3645,(R (R Z6858 u4 4) u98 98),Z3645,Z3645⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4755 u76 76) u84 84),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1791 u43 43),(R (R Z5178 u50 50) u84 84),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2675,(R Z5666 u50 50),Z2675,Z2675⟩,⟨(R (R Z3983 u22 22) u76 76),(R Z7044 u95 95),(R (R Z3983 u22 22) u76 76),(R (R Z3983 u22 22) u76 76)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4199 u22 22),Z7337,(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z966 u84 84),(R (R Z4877 u50 50) u76 76),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R Z2052 u38 38),(R (R Z5321 u50 50) u90 90),(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R u127 Z3245 127),(R Z6026 u4 4),(R u127 Z3245 127),(R u127 Z3245 127)⟩⟩,⟨⟨(R u71 Z364 71),Z4371,Z7676,(R u71 Z364 71)⟩,⟨(R u56 Z1191 56),(R Z4975 u53 53),(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨(R (R Z2319 u46 46) u61 61),Z5431,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3491,(R Z6768 u4 4),Z3491,Z3491⟩⟩,⟨⟨Z621,Z4623,Z621,Z621⟩,⟨(R u126 Z1542 126),(R Z5090 u84 84),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2507,Z5567,Z2507,Z2507⟩,⟨Z3712,Z6890,Z3712,Z3712⟩⟩,⟨⟨Z771,(R (R Z4776 u22 22) u76 76),Z771,Z771⟩,⟨Z1830,(R (R Z5206 u22 22) u90 90),Z1830,Z1830⟩,⟨Z2757,(R Z5703 u53 53),Z2757,Z2757⟩,⟨(R Z4011 u76 76),Z7075,(R Z4011 u76 76),(R Z4011 u76 76)⟩⟩⟩,⟨⟨⟨(R Z268 u22 22),(R Z4235 u22 22),(R Z7430 u108 108),(R Z268 u22 22)⟩,⟨(R (R Z1047 u22 22) u53 53),(R Z4907 u84 84),(R (R Z1047 u22 22) u53 53),(R (R Z1047 u22 22) u53 53)⟩,⟨(R u57 Z2091 57),(R Z5344 u90 90),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z3328,Z6470,Z3328,Z3328⟩⟩,⟨⟨(R u65 Z424 65),Z4415,(R Z7752 u28 28),(R u65 Z424 65)⟩,⟨(R u57 Z1253 57),Z5000,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u126 Z2384 126),(R Z5462 u38 38),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3568,(R Z6799 u4 4),Z3568,Z3568⟩⟩,⟨⟨Z657,Z4667,Z657,Z657⟩,⟨Z1644,(R Z5117 u84 84),Z1644,Z1644⟩,⟨(R (R Z2611 u98 98) u118 118),(R Z5601 u38 38),(R (R Z2611 u98 98) u118 118),(R (R Z2611 u98 98) u118 118)⟩,⟨Z3757,Z6925,Z3757,Z3757⟩⟩,⟨⟨(R Z805 u76 76),(R (R Z4797 u76 76) u90 90),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R Z1897 u53 53),(R Z5233 u22 22),(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R u127 Z2868 127),(R (R (R Z5739 u38 38) u50 50) u53 53),(R u127 Z2868 127),(R u127 Z2868 127)⟩,⟨(R Z4058 u90 90),(R Z7120 u98 98),(R Z4058 u90 90),(R Z4058 u90 90)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4067,(R (R Z7133 u28 28) u108 108),(R u1 Z12 1)⟩,⟨(R Z810 u76 76),(R Z4805 u76 76),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1909,(R Z5240 u22 22),Z1909,Z1909⟩,⟨(R u56 Z2885 56),Z5761,(R u56 Z2885 56),(R u56 Z2885 56)⟩⟩,⟨⟨Z289,(R Z4256 u90 90),Z7439,Z289⟩,⟨Z1056,(R Z4914 u84 84),Z1056,Z1056⟩,⟨(R u121 Z2117 121),(R Z5350 u90 90),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3341,Z6526,Z3341,Z3341⟩⟩,⟨⟨Z436,Z4431,(R Z7768 u28 28),Z436⟩,⟨(R u121 Z1279 121),Z5014,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u126 Z2393 126),Z5471,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3575,(R Z6807 u4 4),Z3575,Z3575⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z4687 u50 50),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R Z1654 u95 95),(R (R Z5127 u38 38) u84 84),(R Z1654 u95 95),(R Z1654 u95 95)⟩,⟨Z2623,Z5610,Z2623,Z2623⟩,⟨Z3764,Z6935,Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4123 u22 22) u84 84),Z7232,(R u65 Z29 65)⟩,⟨(R u65 Z854 65),(R Z4830 u76 76),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R Z1976 u98 98) u118 118),(R (R (R Z5264 u22 22) u38 38) u53 53),(R (R Z1976 u98 98) u118 118),(R (R Z1976 u98 98) u118 118)⟩,⟨(R u121 Z2961 121),Z5821,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4288 u90 90),(R Z7537 u95 95),(R u7 Z316 7)⟩,⟨Z1114,(R Z4937 u90 90),Z1114,Z1114⟩,⟨(R (R Z2188 u98 98) u108 108),(R Z5374 u90 90),(R (R Z2188 u98 98) u108 108),(R (R Z2188 u98 98) u108 108)⟩,⟨Z3420,(R Z6732 u4 4),Z3420,Z3420⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),Z4486,(R Z7823 u108 108),(R (R Z487 u76 76) u90 90)⟩,⟨(R (R Z1389 u95 95) u123 123),Z5049,(R (R Z1389 u95 95) u123 123),(R (R Z1389 u95 95) u123 123)⟩,⟨(R u127 Z2437 127),Z5513,(R u127 Z2437 127),(R u127 Z2437 127)⟩,⟨Z3618,(R Z6837 u4 4),Z3618,Z3618⟩⟩,⟨⟨Z701,(R Z4741 u76 76),Z701,Z701⟩,⟨(R Z1706 u98 98),(R (R Z5151 u50 50) u84 84),(R Z1706 u98 98),(R Z1706 u98 98)⟩,⟨Z2658,Z5645,Z2658,Z2658⟩,⟨Z3863,(R (R Z7005 u95 95) u108 108),Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4166 u50 50) u84 84),Z7314,(R u65 Z66 65)⟩,⟨Z922,(R (R (R Z4853 u38 38) u50 50) u76 76),Z922,Z922⟩,⟨(R u71 Z2016 71),(R (R (R Z5299 u22 22) u50 50) u53 53),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R Z3118 u108 108) u123 123),(R Z5970 u4 4),(R (R Z3118 u108 108) u123 123),(R (R Z3118 u108 108) u123 123)⟩⟩,⟨⟨(R u71 Z333 71),Z4340,(R (R Z7593 u28 28) u108 108),(R u71 Z333 71)⟩,⟨(R u7 Z1148 7),Z4958,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2259,(R (R (R Z5404 u50 50) u53 53) u90 90),Z2259,Z2259⟩,⟨Z3451,(R Z6750 u4 4),Z3451,Z3451⟩⟩,⟨⟨Z553,Z4559,Z553,Z553⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R Z5076 u84 84) u90 90),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2484,(R (R Z5538 u38 38) u53 53),Z2484,Z2484⟩,⟨Z3661,(R Z6867 u4 4),Z3661,Z3661⟩⟩,⟨⟨(R u71 Z736 71),(R (R Z4761 u76 76) u84 84),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u107 Z1805 107),(R (R Z5193 u22 22) u90 90),(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨Z2686,(R Z5681 u50 50),Z2686,Z2686⟩,⟨(R (R Z3988 u76 76) u90 90),(R Z7060 u98 98),(R (R Z3988 u76 76) u90 90),(R (R Z3988 u76 76) u90 90)⟩⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),(R Z4208 u22 22),(R Z7360 u28 28),(R (R Z192 u76 76) u84 84)⟩,⟨Z974,(R Z4884 u76 76),Z974,Z974⟩,⟨Z2069,(R (R Z5329 u38 38) u90 90),Z2069,Z2069⟩,⟨(R u127 (R u126 Z3291 126) 127),(R Z6130 u28 28),(R u127 (R u126 Z3291 126) 127),(R u127 (R u126 Z3291 126) 127)⟩⟩,⟨⟨(R u71 Z369 71),Z4384,(R Z7703 u95 95),(R u71 Z369 71)⟩,⟨Z1222,Z4984,Z1222,Z1222⟩,⟨Z2334,(R Z5443 u38 38),Z2334,Z2334⟩,⟨Z3506,(R (R Z6783 u4 4) u28 28),Z3506,Z3506⟩⟩,⟨⟨Z632,Z4642,Z632,Z632⟩,⟨Z1556,(R (R Z5096 u50 50) u84 84),Z1556,Z1556⟩,⟨(R u121 Z2541 121),(R Z5582 u53 53),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3727,Z6895,Z3727,Z3727⟩⟩,⟨⟨Z779,(R (R Z4784 u76 76) u90 90),Z779,Z779⟩,⟨Z1851,(R (R Z5216 u22 22) u50 50),Z1851,Z1851⟩,⟨(R (R Z2767 u118 118) u125 125),(R (R Z5713 u38 38) u53 53),(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩,⟨(R Z4021 u76 76),Z7090,(R Z4021 u76 76),(R Z4021 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4083,(R (R Z7141 u95 95) u108 108),(R u1 Z16 1)⟩,⟨(R u1 Z823 1),(R Z4813 u76 76),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1920,(R Z5248 u22 22),Z1920,Z1920⟩,⟨(R u56 (R u54 Z2894 54) 56),Z5769,(R u56 (R u54 Z2894 54) 56),(R u56 (R u54 Z2894 54) 56)⟩⟩,⟨⟨Z293,(R Z4263 u90 90),(R (R Z7449 u28 28) u108 108),Z293⟩,⟨Z1067,(R Z4919 u84 84),Z1067,Z1067⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z5356 u90 90),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨Z3376,(R (R Z6554 u28 28) u108 108),Z3376,Z3376⟩⟩,⟨⟨Z450,Z4443,(R Z7777 u95 95),Z450⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z5019,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2403,(R Z5484 u53 53),Z2403,Z2403⟩,⟨Z3593,(R Z6813 u4 4),Z3593,Z3593⟩⟩,⟨⟨Z682,Z4703,Z682,Z682⟩,⟨Z1658,(R (R Z5132 u50 50) u84 84),Z1658,Z1658⟩,⟨Z2635,Z5615,Z2635,Z2635⟩,⟨Z3824,Z6939,Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4130 u84 84),(R Z7244 u108 108),(R u65 Z33 65)⟩,⟨Z866,(R Z4836 u76 76),Z866,Z866⟩,⟨(R u7 Z1986 7),(R (R Z5271 u22 22) u50 50),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z5830,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4296 u90 90),Z7572,(R u71 Z320 71)⟩,⟨(R Z1126 u118 118),(R (R Z4941 u38 38) u90 90),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R u107 Z2233 107),(R (R Z5378 u53 53) u90 90),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3427,(R Z6736 u4 4),Z3427,Z3427⟩⟩,⟨⟨(R Z491 u90 90),Z4494,(R Z7845 u108 108),(R Z491 u90 90)⟩,⟨(R (R Z1393 u95 95) u123 123),(R (R Z5060 u22 22) u84 84),(R (R Z1393 u95 95) u123 123),(R (R Z1393 u95 95) u123 123)⟩,⟨(R u127 (R u107 Z2444 107) 127),(R Z5521 u38 38),(R u127 (R u107 Z2444 107) 127),(R u127 (R u107 Z2444 107) 127)⟩,⟨Z3633,(R (R Z6841 u4 4) u28 28),Z3633,Z3633⟩⟩,⟨⟨Z705,(R Z4746 u76 76),Z705,Z705⟩,⟨(R Z1736 u50 50),(R Z5165 u84 84),(R Z1736 u50 50),(R Z1736 u50 50)⟩,⟨(R Z2664 u123 123),(R Z5656 u38 38),(R Z2664 u123 123),(R Z2664 u123 123)⟩,⟨Z3875,(R Z7031 u108 108),Z3875,Z3875⟩⟩⟩,⟨⟨⟨Z88,(R (R Z4176 u53 53) u84 84),Z7326,Z88⟩,⟨Z940,(R Z4860 u76 76),Z940,Z940⟩,⟨(R u71 Z2022 71),(R Z5313 u90 90),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u126 Z3200 126),(R Z5986 u4 4),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4347 u50 50),(R (R Z7601 u95 95) u108 108),(R u7 Z338 7)⟩,⟨(R u71 Z1165 71),Z4966,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2264 u43 43),(R (R Z5413 u53 53) u90 90),(R Z2264 u43 43),(R Z2264 u43 43)⟩,⟨Z3458,(R (R Z6754 u4 4) u28 28),Z3458,Z3458⟩⟩,⟨⟨(R (R Z570 u4 4) u28 28),(R Z4567 u50 50),(R (R Z570 u4 4) u28 28),(R (R Z570 u4 4) u28 28)⟩,⟨(R (R Z1497 u95 95) u125 125),(R (R Z5081 u84 84) u90 90),(R (R Z1497 u95 95) u125 125),(R (R Z1497 u95 95) u125 125)⟩,⟨Z2495,(R Z5545 u50 50),Z2495,Z2495⟩,⟨Z3689,(R (R Z6879 u4 4) u108 108),Z3689,Z3689⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z4766 u76 76) u84 84),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1819,(R (R (R Z5197 u22 22) u38 38) u90 90),Z1819,Z1819⟩,⟨Z2706,(R Z5687 u50 50),Z2706,Z2706⟩,⟨(R Z4002 u76 76),Z7068,(R Z4002 u76 76),(R Z4002 u76 76)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4216 u22 22),Z7398,(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z993 u4 4),(R (R (R Z4890 u50 50) u53 53) u76 76),(R Z993 u4 4),(R Z993 u4 4)⟩,⟨Z2078,(R (R Z5334 u50 50) u90 90),Z2078,Z2078⟩,⟨(R u126 Z3303 126),(R Z6310 u28 28),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u1 Z389 1),Z4396,Z7732,(R u1 Z389 1)⟩,⟨(R (R Z1233 u84 84) u120 120),Z4989,(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R Z2344 u125 125),(R Z5448 u50 50),(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3521,(R Z6787 u4 4),Z3521,Z3521⟩⟩,⟨⟨Z647,(R Z4651 u50 50),Z647,Z647⟩,⟨(R Z1579 u63 63),(R Z5105 u84 84),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R u121 Z2548 121),Z5591,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3737,Z6899,Z3737,Z3737⟩⟩,⟨⟨Z787,(R (R (R Z4788 u38 38) u76 76) u90 90),Z787,Z787⟩,⟨(R (R Z1866 u98 98) u108 108),(R Z5223 u22 22),(R (R Z1866 u98 98) u108 108),(R (R Z1866 u98 98) u108 108)⟩,⟨Z2825,(R Z5727 u38 38),Z2825,Z2825⟩,⟨(R Z4030 u76 76),(R Z7099 u98 98),(R Z4030 u76 76),(R Z4030 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4094,(R Z7163 u108 108),(R u65 Z20 65)⟩,⟨(R u1 Z830 1),(R Z4818 u76 76),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1952,(R Z5253 u22 22),Z1952,Z1952⟩,⟨(R u57 Z2941 57),(R (R Z5775 u50 50) u53 53),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z302 7),(R (R Z4271 u38 38) u90 90),(R Z7479 u108 108),(R u7 Z302 7)⟩,⟨Z1074,(R Z4925 u22 22),Z1074,Z1074⟩,⟨Z2151,(R Z5361 u90 90),Z2151,Z2151⟩,⟨Z3385,(R Z6694 u108 108),Z3385,Z3385⟩⟩,⟨⟨Z457,Z4462,(R (R Z7792 u95 95) u108 108),Z457⟩,⟨Z1358,Z5034,Z1358,Z1358⟩,⟨(R (R Z2426 u43 43) u63 63),Z5492,(R (R Z2426 u43 43) u63 63),(R (R Z2426 u43 43) u63 63)⟩,⟨Z3609,(R Z6818 u4 4),Z3609,Z3609⟩⟩,⟨⟨Z687,(R (R Z4733 u76 76) u84 84),Z687,Z687⟩,⟨(R u1 Z1669 1),(R (R Z5138 u38 38) u84 84),(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨Z2642,(R Z5628 u53 53),Z2642,Z2642⟩,⟨Z3833,(R Z6961 u28 28),Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4139 u84 84),Z7293,(R u1 Z41 1)⟩,⟨Z909,(R Z4842 u76 76),Z909,Z909⟩,⟨(R u7 Z1993 7),(R (R Z5286 u22 22) u50 50),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z3022 57),(R Z5841 u50 50),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4308 u90 90),(R Z7584 u108 108),(R u71 Z325 71)⟩,⟨(R u7 Z1132 7),(R (R Z4946 u50 50) u90 90),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R (R u107 Z2240 107) u108 108) u123 123),(R Z5392 u90 90),(R (R (R u107 Z2240 107) u108 108) u123 123),(R (R (R u107 Z2240 107) u108 108) u123 123)⟩,⟨Z3434,(R (R Z6740 u4 4) u98 98),Z3434,Z3434⟩⟩,⟨⟨(R Z515 u43 43),(R Z4516 u38 38),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R Z5065 u22 22) u84 84),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨Z2461,(R Z5526 u50 50),Z2461,Z2461⟩,⟨Z3641,(R (R (R Z6852 u4 4) u95 95) u108 108),Z3641,Z3641⟩⟩,⟨⟨(R u7 Z714 7),(R (R (R Z4752 u76 76) u84 84) u90 90),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1788,(R (R Z5172 u50 50) u84 84),Z1788,Z1788⟩,⟨(R u56 Z2672 56),(R Z5661 u38 38),(R u56 Z2672 56),(R u56 Z2672 56)⟩,⟨(R Z3975 u76 76),Z7039,(R Z3975 u76 76),(R Z3975 u76 76)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4195 u22 22),(R Z7333 u28 28),(R u71 (R u65 Z115 65) 71)⟩,⟨Z958,(R (R Z4864 u53 53) u76 76),Z958,Z958⟩,⟨(R u56 Z2038 56),(R Z5317 u90 90),(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨(R u126 Z3206 126),(R Z6010 u4 4),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4355 u53 53),(R Z7628 u108 108),(R u71 Z361 71)⟩,⟨(R Z1177 u95 95),Z4971,(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨Z2310,Z5423,Z2310,Z2310⟩,⟨Z3472,(R Z6765 u4 4),Z3472,Z3472⟩⟩,⟨⟨Z606,Z4581,Z606,Z606⟩,⟨(R u126 Z1535 126),(R (R Z5086 u84 84) u90 90),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R Z2503 u108 108),(R Z5560 u50 50),(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3707,Z6887,Z3707,Z3707⟩⟩,⟨⟨Z768,(R (R Z4772 u22 22) u76 76),Z768,Z768⟩,⟨Z1824,(R (R (R Z5202 u22 22) u50 50) u90 90),Z1824,Z1824⟩,⟨(R Z2716 u84 84),(R Z5693 u50 50),(R Z2716 u84 84),(R Z2716 u84 84)⟩,⟨(R (R Z4008 u38 38) u76 76),(R Z7072 u28 28),(R (R Z4008 u38 38) u76 76),(R (R Z4008 u38 38) u76 76)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4227 u22 22),Z7406,(R u71 (R u65 Z232 65) 71)⟩,⟨Z1023,(R (R Z4904 u22 22) u84 84),Z1023,Z1023⟩,⟨(R Z2082 u120 120),(R Z5340 u90 90),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨Z3321,(R Z6410 u28 28),Z3321,Z3321⟩⟩,⟨⟨(R u65 Z418 65),(R Z4407 u53 53),(R (R (R Z7737 u28 28) u95 95) u108 108),(R u65 Z418 65)⟩,⟨(R u57 Z1242 57),Z4995,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u126 Z2377 126),(R Z5457 u38 38),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3563,(R Z6793 u4 4),Z3563,Z3563⟩⟩,⟨⟨Z652,(R Z4658 u53 53),Z652,Z652⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5113 u84 84),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2590,Z5596,Z2590,Z2590⟩,⟨Z3752,(R Z6922 u28 28),Z3752,Z3752⟩⟩,⟨⟨Z799,(R (R (R Z4793 u50 50) u76 76) u90 90),Z799,Z799⟩,⟨(R (R Z1870 u98 98) u108 108),(R Z5228 u22 22),(R (R Z1870 u98 98) u108 108),(R (R Z1870 u98 98) u108 108)⟩,⟨(R u127 Z2862 127),(R Z5733 u38 38),(R u127 Z2862 127),(R u127 Z2862 127)⟩,⟨(R Z4043 u76 76),Z7113,(R Z4043 u76 76),(R Z4043 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4107 u53 53),(R Z7168 u108 108),(R u65 Z25 65)⟩,⟨(R u65 Z847 65),(R (R Z4822 u53 53) u76 76),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R Z1971 u98 98) u118 118),(R (R Z5260 u22 22) u38 38),(R (R Z1971 u98 98) u118 118),(R (R Z1971 u98 98) u118 118)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z5784 u53 53),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u7 Z308 7),(R Z4282 u90 90),(R Z7512 u28 28),(R u7 Z308 7)⟩,⟨Z1105,(R Z4930 u22 22),Z1105,Z1105⟩,⟨(R (R Z2162 u46 46) u58 58),(R (R (R Z5367 u38 38) u50 50) u90 90),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3412,(R Z6717 u4 4),Z3412,Z3412⟩⟩,⟨⟨Z461,Z4474,(R (R Z7808 u98 98) u108 108),Z461⟩,⟨Z1369,Z5040,Z1369,Z1369⟩,⟨(R u107 Z2432 107),(R Z5504 u53 53),(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3614,(R Z6832 u4 4),Z3614,Z3614⟩⟩,⟨⟨Z693,(R Z4737 u76 76),Z693,Z693⟩,⟨(R u65 Z1700 65),(R (R (R Z5144 u38 38) u53 53) u84 84),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2649,(R Z5634 u53 53),Z2649,Z2649⟩,⟨Z3859,(R (R Z6992 u28 28) u95 95),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4150 u84 84),Z7300,(R u1 Z45 1)⟩,⟨(R (R Z916 u84 84) u90 90),(R Z4847 u76 76),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u71 Z2007 71),(R (R Z5292 u22 22) u50 50),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R Z5858 u50 50) u53 53),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z329 71),Z4322,(R (R Z7589 u28 28) u98 98),(R u71 Z329 71)⟩,⟨(R u7 Z1141 7),Z4952,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2255,(R Z5398 u90 90),Z2255,Z2255⟩,⟨Z3443,(R (R Z6744 u4 4) u108 108),Z3443,Z3443⟩⟩,⟨⟨(R u107 Z538 107),(R Z4535 u38 38),(R u107 Z538 107),(R u107 Z538 107)⟩,⟨Z1458,(R (R Z5071 u22 22) u84 84),Z1458,Z1458⟩,⟨(R (R Z2477 u46 46) u64 64),(R Z5532 u38 38),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3647,(R (R (R Z6859 u4 4) u98 98) u108 108),Z3647,Z3647⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z4756 u76 76) u84 84),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u107 Z1793 107),(R (R (R Z5179 u50 50) u53 53) u84 84),(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨Z2676,Z5667,Z2676,Z2676⟩,⟨(R (R Z3984 u22 22) u76 76),Z7053,(R (R Z3984 u22 22) u76 76),(R (R Z3984 u22 22) u76 76)⟩⟩⟩,⟨⟨⟨Z180,(R Z4200 u22 22),Z7338,Z180⟩,⟨(R Z967 u84 84),(R Z4878 u76 76),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2057,(R Z5322 u90 90),Z2057,Z2057⟩,⟨(R u127 (R (R Z3258 u123 123) u125 125) 127),Z6030,(R u127 (R (R Z3258 u123 123) u125 125) 127),(R u127 (R (R Z3258 u123 123) u125 125) 127)⟩⟩,⟨⟨(R u71 Z365 71),Z4376,(R Z7683 u108 108),(R u71 Z365 71)⟩,⟨Z1199,Z4977,Z1199,Z1199⟩,⟨(R (R Z2320 u46 46) u61 61),Z5433,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3500,(R Z6773 u4 4),Z3500,Z3500⟩⟩,⟨⟨Z625,Z4624,Z625,Z625⟩,⟨(R u126 Z1546 126),(R (R Z5091 u38 38) u84 84),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u57 Z2521 57),(R Z5568 u53 53),(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3713,(R Z6891 u28 28),Z3713,Z3713⟩⟩,⟨⟨Z773,(R (R Z4777 u22 22) u76 76),Z773,Z773⟩,⟨Z1832,(R Z5210 u22 22),Z1832,Z1832⟩,⟨Z2758,(R Z5709 u38 38),Z2758,Z2758⟩,⟨(R Z4012 u76 76),Z7077,(R Z4012 u76 76),(R Z4012 u76 76)⟩⟩⟩,⟨⟨⟨(R Z269 u38 38),(R (R Z4239 u22 22) u53 53),(R Z7434 u28 28),(R Z269 u38 38)⟩,⟨(R Z1049 u53 53),(R Z4908 u84 84),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R u57 Z2100 57),(R Z5345 u90 90),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3333,(R Z6494 u28 28),Z3333,Z3333⟩⟩,⟨⟨(R u65 Z427 65),Z4422,(R (R Z7759 u28 28) u108 108),(R u65 Z427 65)⟩,⟨(R u57 Z1254 57),(R (R Z5006 u38 38) u50 50),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u126 Z2386 126),Z5466,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3569,(R Z6800 u4 4),Z3569,Z3569⟩⟩,⟨⟨Z663,(R Z4675 u50 50),Z663,Z663⟩,⟨Z1649,(R Z5119 u84 84),Z1649,Z1649⟩,⟨(R (R Z2612 u98 98) u118 118),(R (R Z5602 u38 38) u50 50),(R (R Z2612 u98 98) u118 118),(R (R Z2612 u98 98) u118 118)⟩,⟨Z3759,Z6926,Z3759,Z3759⟩⟩,⟨⟨(R Z806 u76 76),(R Z4799 u76 76),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1900,(R Z5235 u22 22),Z1900,Z1900⟩,⟨(R u127 Z2869 127),(R (R Z5741 u38 38) u50 50),(R u127 Z2869 127),(R u127 Z2869 127)⟩,⟨(R Z4059 u90 90),Z7123,(R Z4059 u90 90),(R Z4059 u90 90)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34912 ok34912)
