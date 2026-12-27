import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1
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
private def s34045 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1116978478555529244) (lf 90117) (lf 90117)) (node (lf 1302679) (lf 1035940074951065628) (lf 1302679) (lf 1302679)) (node (lf 57729796874309) (lf 7822320309438543102010) (lf 57729796874309) (lf 57729796874309)) (node (lf 7449927759) (lf 828759098391920660) (lf 7449927759) (lf 7449927759))) (node (node (lf 13490069641) (lf 13691346996) (lf 13490069641) (lf 13490069641)) (node (lf 57727649128487) (lf 112163608395816) (lf 57727649128487) (lf 57727649128487)) (node (lf 16040845519) (lf 8486511190180933402696) (lf 16040845519) (lf 16040845519)) (node (lf 3318163) (lf 6494019610548032061466) (lf 3318163) (lf 3318163))) (node (node (lf 3288604689) (lf 981890281211904064) (lf 3288604689) (lf 3288604689)) (node (lf 864788446912544912) (lf 981894681473007688) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1558297154224275530) (lf 828752500516749320) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3309867) (lf 891813892429758502) (lf 3309867) (lf 3309867))) (node (node (lf 12416360585) (lf 85765396955164) (lf 12416360585) (lf 12416360585)) (node (lf 1532087) (lf 981901273039798324) (lf 1532087) (lf 1532087)) (node (lf 1153045214564843680) (lf 7305604284502109274124) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3211615) (lf 1044949475108126800) (lf 3211615) (lf 3211615)))) (node (node (node (lf 1335429) (lf 109960491499560) (lf 1335429) (lf 1335429)) (node (lf 10805813393) (lf 9150620974244193681436) (lf 10805813393) (lf 10805813393)) (node (lf 1044949476249747592) (lf 1053962172055109690) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 860209) (lf 8781559987581718446100) (lf 860209) (lf 860209))) (node (node (lf 95117487743109) (lf 837769590141796363) (lf 95117487743109) (lf 95117487743109)) (node (lf 102815948431523) (lf 1117009263874179112) (lf 102815948431523) (lf 102815948431523)) (node (lf 941365585509941392) (lf 128658297159782) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 3293453) (lf 7674755346455666966554) (lf 3293453) (lf 3293453))) (node (node (lf 1812111379) (lf 1008916274136809483) (lf 1812111379) (lf 1812111379)) (node (lf 169328347856932) (lf 1035947772606201946) (lf 169328347856932) (lf 169328347856932)) (node (lf 14832853205) (lf 7305703361494888349704) (lf 14832853205) (lf 14832853205)) (node (lf 3391803) (lf 8191264187117543702566) (lf 3391803) (lf 3391803))) (node (node (lf 120407060603027) (lf 954857689472204828) (lf 120407060603027) (lf 120407060603027)) (node (lf 17248559265) (lf 7379535399074901999670) (lf 17248559265) (lf 17248559265)) (node (lf 15571108004) (lf 7453277316283856453644) (lf 15571108004) (lf 15571108004)) (node (lf 3457393) (lf 8560226107782356140102) (lf 3457393) (lf 3457393)))) (node (node (node (lf 2483101701) (lf 100067101990966) (lf 2483101701) (lf 2483101701)) (node (lf 11476967587) (lf 105557411659816) (lf 11476967587) (lf 11476967587)) (node (lf 8634058124478226456714) (lf 1008918479602712640) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 7986798647) (lf 8560054944608236683286) (lf 7986798647) (lf 7986798647))) (node (node (lf 647185) (lf 1035927978913873974) (lf 647185) (lf 647185)) (node (lf 103915460010125) (lf 123156845822004) (lf 103915460010125) (lf 103915460010125)) (node (lf 14698569923) (lf 1053968771272458330) (lf 14698569923) (lf 14698569923)) (node (lf 3277079) (lf 1071957877122252832) (lf 3277079) (lf 3277079))) (node (node (lf 46732801187861) (lf 136353133191288) (lf 46732801187861) (lf 46732801187861)) (node (lf 12282290327) (lf 128655074705460) (lf 12282290327) (lf 12282290327)) (node (lf 12913153249393756454942) (lf 891787498916200456) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3342661) (lf 909828291610361904) (lf 3342661) (lf 3342661))) (node (node (lf 1279039888305586188) (lf 1116978477548339228) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 1017928978064261315) (lf 8043681236124437119030) (lf 1017928978064261315) (lf 1017928978064261315)) (node (lf 128108608413863) (lf 5903633724897170210836) (lf 128108608413863) (lf 128108608413863)) (lf 3383707))) (node (node (node (lf 188423) (lf 126455381057638) (lf 188423) (lf 188423)) (node (lf 25841275035683) (lf 1035927976698888232) (lf 25841275035683) (lf 25841275035683)) (node (lf 7449747535) (lf 1053968769527627840) (lf 7449747535) (lf 7449747535)) (node (lf 2105583) (lf 6125039693076896153626) (lf 2105583) (lf 2105583))) (node (node (lf 1695883) (lf 981886979388424203) (lf 1695883) (lf 1695883)) (node (lf 1450159) (lf 954865387127341114) (lf 1450159) (lf 1450159)) (node (lf 14966907031) (lf 7674512142180183867400) (lf 14966907031) (lf 14966907031)) (node (lf 3277089) (lf 792723700276658212) (lf 3277089) (lf 3277089))) (node (node (lf 1252030385236402182) (lf 128657491288154) (lf 1252030385236402182) (lf 1252030385236402182)) (node (lf 12550758555) (lf 1035933474257109044) (lf 12550758555) (lf 12550758555)) (node (lf 53332689952801) (lf 6493920523659648335884) (lf 53332689952801) (lf 53332689952801)) (node (lf 3375445) (lf 108863999754308) (lf 3375445) (lf 3375445))) (node (node (lf 8117414157133615939724) (lf 1053944577855537180) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 15503794375) (lf 8265123229802647207990) (lf 15503794375) (lf 15503794375)) (node (lf 7047028777) (lf 828750302298767380) (lf 7047028777) (lf 7047028777)) (lf 837755301926486044)))) (node (node (node (node (lf 155655) (lf 11543863336) (lf 155655) (lf 155655)) (node (lf 35736342749213) (lf 8265096193911231774748) (lf 35736342749213) (lf 35736342749213)) (node (lf 57729259970569) (lf 9150485882748046737466) (lf 57729259970569) (lf 57729259970569)) (node (lf 131407411994831) (lf 8560081965106489327636) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 221195) (lf 119855827861556) (lf 221195) (lf 221195)) (node (lf 57727112224777) (lf 128656282812456) (lf 57727112224777) (lf 57727112224777)) (node (lf 6510223439) (lf 1117021363871088712) (lf 6510223439) (lf 6510223439)) (node (lf 3547567) (lf 7453250302382673575962) (lf 3547567) (lf 3547567))) (node (node (lf 10805715085) (lf 1035933476740448320) (lf 10805715085) (lf 10805715085)) (node (lf 105564995944592) (lf 1117002670294368328) (lf 105564995944592) (lf 105564995944592)) (node (lf 121510733439179) (lf 738665111585325064) (lf 121510733439179) (lf 121510733439179)) (node (lf 3244337) (lf 999900283486847014) (lf 3244337) (lf 3244337))) (node (node (lf 101165137297544) (lf 900805692213231644) (lf 101165137297544) (lf 101165137297544)) (node (lf 1499295) (lf 1117009263874179124) (lf 1499295) (lf 1499295)) (node (lf 6913024035) (lf 6125039685380314759180) (lf 6913024035) (lf 6913024035)) (node (lf 3342687) (lf 1044957171689521246) (lf 3342687) (lf 3342687)))) (node (node (node (lf 1335431) (lf 116553870016523) (lf 1335431) (lf 1335431)) (node (lf 123705863938193) (lf 102266124582952) (lf 123705863938193) (lf 123705863938193)) (node (lf 1486237360290619402) (lf 9150593969139103825978) (lf 1486237360290619402) (lf 1486237360290619402)) (node (lf 974931) (lf 8781695095570539806740) (lf 974931) (lf 974931))) (node (node (lf 95118293049477) (lf 900819990092513334) (lf 95118293049477) (lf 95118293049477)) (node (lf 129205167022243) (lf 1035951066443415592) (lf 129205167022243) (lf 129205167022243)) (node (lf 1728595) (lf 8486484175180238897236) (lf 1728595) (lf 1728595)) (node (lf 3244303) (lf 936833390794637338) (lf 3244303) (lf 3244303))) (node (node (lf 12013707411) (lf 1117002667811340360) (lf 12013707411) (lf 12013707411)) (node (lf 1499191) (lf 128657894244448) (lf 1499191) (lf 1499191)) (node (lf 15101305037) (lf 891813890416492552) (lf 15101305037) (lf 15101305037)) (node (lf 3522875) (lf 8560289140584953397286) (lf 3522875) (lf 3522875))) (node (node (lf 8043492070650799079562) (lf 128654404452380) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 141300197630113) (lf 8264979114614571089974) (lf 141300197630113) (lf 141300197630113)) (node (lf 1892455) (lf 101164465717260) (lf 1892455) (lf 1892455)) (node (lf 3391859) (lf 1044946171204403274) (lf 3391859) (lf 3391859)))) (node (node (node (lf 4630618117) (lf 105564659515403) (lf 4630618117) (lf 4630618117)) (node (lf 12013854883) (lf 119852807651368) (lf 12013854883) (lf 12013854883)) (node (lf 114912724082829) (lf 8043735284817523802176) (lf 114912724082829) (lf 114912724082829)) (node (lf 206716307161176) (lf 1044936278686892054) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 385031) (lf 128655074705419) (lf 385031) (lf 385031)) (node (lf 846771849111306380) (lf 837769597792239670) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 48933972254741) (lf 1117021365481701472) (lf 48933972254741) (lf 48933972254741)) (node (lf 3195163) (lf 7674755349754201849888) (lf 3195163) (lf 3195163))) (node (node (lf 10182981059645083369476) (lf 1008922873824018516) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 16711688377) (lf 112162668757044) (lf 16711688377) (lf 16711688377)) (node (lf 15101321435) (lf 8560199052099731406856) (lf 15101321435) (lf 15101321435)) (node (lf 3260743) (lf 1044936280431722544) (lf 3260743) (lf 3260743))) (node (node (lf 103914386186389) (lf 7822239228152575868956) (lf 103914386186389) (lf 103914386186389)) (node (lf 11953868501719538221060) (lf 9150485880549023481910) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 1071984270166999238) (lf 8559964871516177481748) (lf 1071984270166999238) (lf 1071984270166999238)) (lf 85764591550475))) (node (node (node (lf 1237127) (lf 136350985551883) (lf 1237127) (lf 1237127)) (node (lf 88859811084653856798556166) (lf 900822184887795752) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 6375989319) (lf 1035940077903855688) (lf 6375989319) (lf 6375989319)) (node (lf 2105593) (lf 7305631313796454940698) (lf 2105593) (lf 2105593))) (node (node (lf 1433759) (lf 1035930175722176523) (lf 1433759) (lf 1433759)) (node (lf 16040452267) (lf 128655344107578) (lf 16040452267) (lf 16040452267)) (node (lf 14899789974) (lf 7453160220494521352200) (lf 14899789974) (lf 14899789974)) (node (lf 3162407) (lf 936838887815807012) (lf 3162407) (lf 3162407))) (node (node (lf 1302679) (lf 1117012563684425818) (lf 1302679) (lf 1302679)) (node (lf 12685107373) (lf 954873077803057204) (lf 12685107373) (lf 12685107373)) (node (lf 1585320401457250336) (lf 7453151215494289850380) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3539285) (lf 127555697705028) (lf 3539285) (lf 3539285))) (node (node (lf 2214846491) (lf 7822284264148849655836) (lf 2214846491) (lf 2214846491)) (node (lf 1646665) (lf 8486511180285328752694) (lf 1646665) (lf 1646665)) (node (lf 16712016073) (lf 7674566191972782178324) (lf 16712016073) (lf 16712016073)) (lf 954848891969896476)))) (node (node (node (node (lf 548875) (lf 100059182333963) (lf 548875) (lf 548875)) (node (lf 10625612834976808796176) (lf 8265123215508996046876) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 57730333745161) (lf 128656552181818) (lf 57730333745161) (lf 57730333745161)) (node (lf 16040911055) (lf 1071957876316946452) (lf 16040911055) (lf 16040911055))) (node (node (lf 1269899) (lf 126452897726516) (lf 1269899) (lf 1269899)) (node (lf 10920940892388331929608) (lf 123158993305640) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 114912858317001) (lf 1117009269511618644) (lf 114912858317001) (lf 114912858317001)) (node (lf 3227913) (lf 7453277323980437848090) (lf 3227913) (lf 3227913))) (node (node (lf 11879456905) (lf 112163608395783) (lf 11879456905) (lf 11879456905)) (node (lf 3557187619) (lf 15705145516) (lf 3557187619) (lf 3557187619)) (node (lf 122610245001371) (lf 7453232278088559411208) (lf 122610245001371) (lf 122610245001371)) (node (lf 3473717) (lf 909818389160558630) (lf 3473717) (lf 3473717))) (node (node (lf 50031738724379) (lf 1008892084880736284) (lf 50031738724379) (lf 50031738724379)) (node (lf 21475368992) (lf 1117012562409111604) (lf 21475368992) (lf 21475368992)) (node (lf 1859747) (lf 7453205258689818394636) (lf 1859747) (lf 1859747)) (node (lf 3514795) (lf 1044946171204288580) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1597579) (lf 126452897726504) (lf 1597579) (lf 1597579)) (node (lf 15101075617) (lf 116559775957032) (lf 15101075617) (lf 15101075617)) (node (lf 120410282221763) (lf 7822320312737077985344) (lf 120410282221763) (lf 120410282221763)) (node (lf 679987) (lf 8781343815899115896854) (lf 679987) (lf 679987))) (node (node (lf 6346382602072256233604) (lf 112162400985142) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 8633913990596238000266) (lf 136355146301480) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 6107586579) (lf 1053965472334872660) (lf 6107586579) (lf 6107586579)) (node (lf 3178773) (lf 7453232291282698944544) (lf 3178773) (lf 3178773))) (node (node (lf 14161207443) (lf 119860458373131) (lf 14161207443) (lf 14161207443)) (node (lf 1396180759362289686) (lf 837769590141796404) (lf 1396180759362289686) (lf 1396180759362289686)) (node (lf 14832738461) (lf 1044936277747367944) (lf 14832738461) (lf 14832738461)) (node (lf 3440961) (lf 909820588183814186) (lf 3440961) (lf 3440961))) (node (node (lf 1286173) (lf 864776894657495068) (lf 1286173) (lf 1286173)) (node (lf 5033730115) (lf 918839889314185270) (lf 5033730115) (lf 5033730115)) (node (lf 65428391780423) (lf 7453376395475658784780) (lf 65428391780423) (lf 65428391780423)) (lf 3424633))) (node (node (node (lf 9463472261) (lf 13691617419) (lf 9463472261) (lf 9463472261)) (node (lf 8338730055520019054755) (lf 136347495333928) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 114362968260748) (lf 9150539929242110165056) (lf 114362968260748) (lf 114362968260748)) (node (lf 17181909176) (lf 891795195497594902) (lf 17181909176) (lf 17181909176))) (node (node (lf 81605370723245044590002182) (lf 864793387331960843) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 3288719399) (lf 954863188104085558) (lf 3288719399) (lf 3288719399)) (node (lf 14765695186) (lf 5903588682303826657288) (lf 14765695186) (lf 14765695186)) (node (lf 3375389) (lf 828753601907441700) (lf 3375389) (lf 3375389))) (node (node (lf 10537312389) (lf 128657088217099) (lf 10537312389) (lf 10537312389)) (node (lf 172627285393450) (lf 1035930175722176564) (lf 172627285393450) (lf 172627285393450)) (node (lf 15101321375) (lf 8560226073697495678984) (lf 15101321375) (lf 15101321375)) (node (lf 3195211) (lf 7453376415266868084784) (lf 3195211) (lf 3195211))) (node (node (lf 88521223348365) (lf 1053942378832248860) (lf 88521223348365) (lf 88521223348365)) (node (lf 12027628456416746422278) (lf 1035940076695896118) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 1071983720075411622) (lf 6493947549655459119124) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 85765396856839))) (node (node (node (lf 40134925950981) (lf 100064886702132) (lf 40134925950981) (lf 40134925950981)) (node (lf 1035923583015338118) (lf 1008908577555300392) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14027448519) (lf 8265096218100487585864) (lf 14027448519) (lf 14027448519)) (node (lf 17249018049) (lf 7453223280784909303834) (lf 17249018049) (lf 17249018049))) (node (node (lf 1187857) (lf 1116994970222805003) (lf 1187857) (lf 1187857)) (node (lf 1450033) (lf 954868685662224448) (lf 1450033) (lf 1450033)) (node (lf 66526426865737) (lf 6125012661583527231496) (lf 66526426865737) (lf 66526426865737)) (node (lf 3309863) (lf 828759099599880230) (lf 3309863) (lf 3309863))) (node (node (lf 10805764245) (lf 1117015861950873696) (lf 10805764245) (lf 10805764245)) (node (lf 12684992669) (lf 128656282812468) (lf 12684992669) (lf 12684992669)) (node (lf 141302345490641) (lf 8559955859918876213260) (lf 141302345490641) (lf 141302345490641)) (node (lf 3277145) (lf 1044943977549987910) (lf 3277145) (lf 3277145))) (node (node (lf 6375596059) (lf 1053947876390469660) (lf 6375596059) (lf 6375596059)) (node (lf 40136939708425) (lf 1117021362663129142) (lf 40136939708425) (lf 40136939708425)) (node (lf 131407411765419) (lf 7674584206371291693076) (lf 131407411765419) (lf 131407411765419)) (lf 981870486713761803)))) (node (node (node (node (lf 77978150488493595035746308) (lf 102263909990440) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10625756967207516209168) (lf 8486511165991677591580) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 128107132035209) (lf 8486457139288823463994) (lf 128107132035209) (lf 128107132035209)) (node (lf 7449944145) (lf 7674737328758622568468) (lf 7449944145) (lf 7449944145))) (node (node (lf 9887580933094851559428) (lf 15704612916) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 1342097980609806346) (lf 981901273039798312) (lf 1342097980609806346) (lf 1342097980609806346)) (node (lf 114912724066449) (lf 1117012568046501978) (lf 114912724066449) (lf 114912724066449)) (node (lf 3178765) (lf 101165405241370) (lf 3178765) (lf 3178765))) (node (node (lf 14027202705) (lf 981894678989979720) (lf 14027202705) (lf 14027202705)) (node (lf 12282388627) (lf 1035944474071318612) (lf 12282388627) (lf 12282388627)) (node (lf 999920078253801626) (lf 7453250292487068925960) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3408183) (lf 7674737338654227218470) (lf 3408183) (lf 3408183))) (node (node (lf 85232590957989897410068490) (lf 94568469397532) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12953526449) (lf 128658296324148) (lf 12953526449) (lf 12953526449)) (node (lf 15772442819) (lf 7453232280287582666764) (lf 15772442819) (lf 15772442819)) (node (lf 3539303) (lf 127550328864836) (lf 3539303) (lf 3539303)))) (node (node (node (lf 7158066364012550996100) (lf 136348502523944) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 2617548835) (lf 15704883240) (lf 2617548835) (lf 2617548835)) (node (lf 129207314800843) (lf 1053952276852965440) (lf 129207314800843) (lf 129207314800843)) (node (lf 1728691) (lf 828753600967917590) (lf 1728691) (lf 1728691))) (node (node (lf 139275) (lf 981884780365135883) (lf 139275) (lf 139275)) (node (lf 103915460059301) (lf 109962706092084) (lf 103915460059301) (lf 103915460059301)) (node (lf 14295916691) (lf 1117021364676395092) (lf 14295916691) (lf 14295916691)) (node (lf 3326229) (lf 7453277327278972731424) (lf 3326229) (lf 3326229))) (node (node (lf 1220629) (lf 15705145355) (lf 1220629) (lf 1220629)) (node (lf 12416639127) (lf 954863182198259764) (lf 12416639127) (lf 12416639127)) (node (lf 53332690034719) (lf 74772696825864) (lf 53332690034719) (lf 53332690034719)) (node (lf 3547567) (lf 8560199070791429079082) (lf 3547567) (lf 3547567))) (node (node (lf 18143888187405) (lf 981870486713958428) (lf 18143888187405) (lf 18143888187405)) (node (lf 14161600707) (lf 8486367065097252634678) (lf 14161600707) (lf 14161600707)) (node (lf 108203214782563847118569510) (lf 8560199054298754662412) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (lf 3539321))) (node (node (node (lf 11074117765) (lf 119858311290970) (lf 11074117765) (lf 11074117765)) (node (lf 11611185315) (lf 112162400288808) (lf 11611185315) (lf 11611185315)) (node (lf 1695823) (lf 9150566950839874437184) (lf 1695823) (lf 1695823)) (node (lf 2105533) (lf 8781559988681230073878) (lf 2105533) (lf 2105533))) (node (node (lf 1433745) (lf 112162669420602) (lf 1433745) (lf 1433745)) (node (lf 7449468967) (lf 128655075672118) (lf 7449468967) (lf 7449468967)) (node (lf 14765695124) (lf 5903624711100845686792) (lf 14765695124) (lf 14765695124)) (node (lf 3522845) (lf 7453250307880231714852) (lf 3522845) (lf 3522845))) (node (node (lf 1237015) (lf 1008926172627337306) (lf 1237015) (lf 1237015)) (node (lf 12685107371) (lf 112163071459380) (lf 12685107371) (lf 12685107371)) (node (lf 1826975) (lf 5903624713299868942348) (lf 1826975) (lf 1826975)) (node (lf 3211601) (lf 8191264192615101841456) (lf 3211601) (lf 3211601))) (node (node (lf 121506572181645) (lf 918836589034422300) (lf 121506572181645) (lf 121506572181645)) (node (lf 12027736546106338197510) (lf 8265096208204882935862) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 66527500754985) (lf 7453178241490100633620) (lf 66527500754985) (lf 66527500754985)) (lf 819740897712504843))) (node (node (node (lf 79791760605864921497911300) (lf 105557411659787) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 26940786663461) (lf 954868679756480552) (lf 26940786663461) (lf 26940786663461)) (node (lf 14966972619) (lf 8265123239698251857992) (lf 14966972619) (lf 14966972619)) (node (lf 3195139) (lf 7453232287984164061210) (lf 3195139) (lf 3195139))) (node (node (lf 5435957261) (lf 112163071459339) (lf 5435957261) (lf 5435957261)) (node (lf 4362477609) (lf 128655746760768) (lf 4362477609) (lf 4362477609)) (node (lf 1549304248956297288) (lf 693629115311538184) (lf 1549304248956297288) (lf 1549304248956297288)) (node (lf 3162411) (lf 7674638259462424887334) (lf 3162411) (lf 3162411))) (node (node (lf 12416458903) (lf 1117019160754192486) (lf 12416458903) (lf 12416458903)) (node (lf 1581239) (lf 123158993305652) (lf 1581239) (lf 1581239)) (node (lf 1153045214564942032) (lf 6125012663782550487052) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3440987) (lf 1044946176573243466) (lf 3440987) (lf 3440987))) (node (node (lf 14966595743) (lf 8265042150715703230492) (lf 14966595743) (lf 14966595743)) (node (lf 57730333745223) (lf 8265006138411358617658) (lf 57730333745223) (lf 57730333745223)) (node (lf 130857655943338) (lf 7674593213570546450452) (lf 130857655943338) (lf 130857655943338)) (lf 1035913683047514123))))) (node (node (node (node (node (lf 155653) (lf 1116978477548142603) (lf 155653) (lf 155653)) (node (lf 14966579351) (lf 128656551936028) (lf 14966579351) (lf 14966579351)) (node (lf 44535120437257) (lf 8043681238323460374586) (lf 44535120437257) (lf 44535120437257)) (node (lf 7449927727) (lf 7453277320681902964756) (lf 7449927727) (lf 7449927727))) (node (node (lf 900799099506311300) (lf 116557292929076) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 57727112241161) (lf 954873077803057192) (lf 57727112241161) (lf 57727112241161)) (node (lf 1712209) (lf 1053965471529566280) (lf 1712209) (lf 1712209)) (node (lf 3449251) (lf 828755800259641370) (lf 3449251) (lf 3449251))) (node (node (lf 5436088337) (lf 1008911878707740736) (lf 5436088337) (lf 5436088337)) (node (lf 105564995961004) (lf 1008916279237279816) (lf 105564995961004) (lf 105564995961004)) (node (lf 1558297154224275482) (lf 738665110243147784) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3326251) (lf 909828290939273254) (lf 3326251) (lf 3326251))) (node (node (lf 12416458889) (lf 819740897712603164) (lf 12416458889) (lf 12416458889)) (node (lf 1532079) (lf 1008922871206674484) (lf 1532079) (lf 1532079)) (node (lf 1153045214430625952) (lf 7453178237092054122508) (lf 1153045214430625952) (lf 1153045214430625952)) (node (lf 3244383) (lf 1071971072872398928) (lf 3244383) (lf 3244383)))) (node (node (node (lf 1597573) (lf 13691314216) (lf 1597573) (lf 1597573)) (node (lf 12953329821) (lf 1117021360918298652) (lf 12953329821) (lf 12953329821)) (node (lf 127557309112456) (lf 9150566947541339553850) (lf 127557309112456) (lf 127557309112456)) (node (lf 663601) (lf 936830092259754004) (lf 663601) (lf 663601))) (node (node (lf 95118293082253) (lf 837769595577647158) (lf 95118293082253) (lf 95118293082253)) (node (lf 129204227498147) (lf 1008926169741606952) (lf 129204227498147) (lf 129204227498147)) (node (lf 1008921229322190992) (lf 1117019165116268646) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 3326221) (lf 909811793030365210) (lf 3326221) (lf 3326221))) (node (node (lf 1812127763) (lf 1035937874518523976) (lf 1812127763) (lf 1812127763)) (node (lf 169328347856916) (lf 128657491591258) (lf 169328347856916) (lf 169328347856916)) (node (lf 14832853197) (lf 7453277314084833198088) (lf 14832853197) (lf 14832853197)) (node (lf 3440955) (lf 8560199068592405823526) (lf 3440955) (lf 3440955))) (node (node (lf 120409073885339) (lf 981879287236476956) (lf 120409073885339) (lf 120409073885339)) (node (lf 106115557171361) (lf 918836590779252790) (lf 106115557171361) (lf 106115557171361)) (node (lf 15571108004) (lf 101164465553420) (lf 15571108004) (lf 15571108004)) (node (lf 3482023) (lf 1044943972181147718) (lf 3482023) (lf 3482023)))) (node (node (node (lf 4630585349) (lf 102266124582919) (lf 4630585349) (lf 4630585349)) (node (lf 12013838499) (lf 109955995041832) (lf 12013838499) (lf 12013838499)) (node (lf 8634058123378647646346) (lf 1035940077366984768) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 2039929) (lf 7453277321781414592534) (lf 2039929) (lf 2039929))) (node (node (lf 253963) (lf 1035927976698888203) (lf 253963) (lf 253963)) (node (lf 846773498580123812) (lf 126455380754484) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 14698569875) (lf 9150621008329054142554) (lf 14698569875) (lf 14698569875)) (node (lf 3293463) (lf 909815090625675296) (lf 3293463) (lf 3293463))) (node (node (lf 46732801122309) (lf 981901276059746388) (lf 46732801122309) (lf 46732801122309)) (node (lf 828762948696850582) (lf 1116992771199516724) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 1576312652513787934) (lf 8560181037701221892104) (lf 1576312652513787934) (lf 1576312652513787934)) (node (lf 3162439) (lf 936849889374634032) (lf 3162439) (lf 3162439))) (node (node (lf 88521223397525) (lf 6863008536317934354460) (lf 88521223397525) (lf 88521223397525)) (node (lf 46734143692867) (lf 8265042165009354391606) (lf 46734143692867) (lf 46734143692867)) (node (lf 131407143526599) (lf 6493929535256949604372) (lf 131407143526599) (lf 131407143526599)) (lf 85771235328007))) (node (node (node (lf 319495) (lf 15704883211) (lf 319495) (lf 319495)) (node (lf 56628540153895) (lf 128655074705448) (lf 56628540153895) (lf 56628540153895)) (node (lf 5302214727) (lf 9150620994035402981440) (lf 5302214727) (lf 5302214727)) (node (lf 2105567) (lf 6272613645666841002010) (lf 2105567) (lf 2105567))) (node (node (lf 1302663) (lf 981886982677020730) (lf 1302663) (lf 1302663)) (node (lf 16040468655) (lf 981886984891613242) (lf 16040468655) (lf 16040468655)) (node (lf 14899888326) (lf 666607517547266056) (lf 14899888326) (lf 14899888326)) (node (lf 3326241) (lf 909828290805055524) (lf 3326241) (lf 3326241))) (node (node (lf 10256632915856606773254) (lf 128657490919435) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 102816351084699) (lf 128655745876020) (lf 102816351084699) (lf 102816351084699)) (node (lf 53332287299617) (lf 828743704692031500) (lf 53332287299617) (lf 53332287299617)) (node (lf 3391829) (lf 111063023042628) (lf 3391829) (lf 3391829))) (node (node (lf 8117414155484147122316) (lf 9150422815860589019164) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 15503777987) (lf 8486484158687564480566) (lf 15503777987) (lf 15503777987)) (node (lf 66527500509225) (lf 720657308803399700) (lf 66527500509225) (lf 66527500509225)) (lf 864776894657298439)))) (node (node (node (node (lf 286727) (lf 9060122664) (lf 286727) (lf 286727)) (node (lf 53330676293663) (lf 8486457122796149047324) (lf 53330676293663) (lf 53330676293663)) (node (lf 57730333810761) (lf 954875283671515194) (lf 57730333810761) (lf 57730333810761)) (node (lf 131407411994799) (lf 909828289731313684) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 352267) (lf 119852807651339) (lf 352267) (lf 352267)) (node (lf 57727649128457) (lf 1117002666804314152) (lf 57727649128457) (lf 57727649128457)) (node (lf 6510223433) (lf 1008922878454530132) (lf 6510223433) (lf 6510223433)) (node (lf 3383707) (lf 7674611231267590848538) (lf 3383707) (lf 3383707))) (node (node (lf 11879456909) (lf 128655746490432) (lf 11879456909) (lf 11879456909)) (node (lf 1466419) (lf 116561924161620) (lf 1466419) (lf 1466419)) (node (lf 121510733373595) (lf 828753600028393480) (lf 121510733373595) (lf 121510733373595)) (node (lf 3375413) (lf 1044936279760633894) (lf 3375413) (lf 3375413))) (node (node (lf 101165808402568) (lf 112160655343644) (lf 101165808402568) (lf 101165808402568)) (node (lf 864793395251757214) (lf 1008926169741606964) (lf 864793395251757214) (lf 864793395251757214)) (node (lf 1892579) (lf 828750301761896460) (lf 1892579) (lf 1892579)) (node (lf 3408225) (lf 936857579513495620) (lf 3408225) (lf 3408225)))) (node (node (node (lf 1597575) (lf 123154362794024) (lf 1597575) (lf 1597575)) (node (lf 123708011454621) (lf 105564659515432) (lf 123708011454621) (lf 123708011454621)) (node (lf 12175256455500754599946) (lf 9150620990736868098106) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 974899) (lf 6272586621870053474326) (lf 974899) (lf 974899))) (node (node (lf 112710479093893) (lf 900819990360948790) (lf 112710479093893) (lf 112710479093893)) (node (lf 6862972516324592599178) (lf 128657893621800) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 6107603027) (lf 1053962173799940180) (lf 6107603027) (lf 6107603027)) (node (lf 3260687) (lf 7453223284083444187168) (lf 3260687) (lf 3260687))) (node (node (lf 14161191059) (lf 1117002668079775816) (lf 14161191059) (lf 14161191059)) (node (lf 30239992635415) (lf 1117015864433901664) (lf 30239992635415) (lf 30239992635415)) (node (lf 15101304989) (lf 909828288926007304) (lf 15101304989) (lf 15101304989)) (node (lf 3350935) (lf 7453277332776530870314) (lf 3350935) (lf 3350935))) (node (node (lf 8043618172539944263818) (lf 1116987276057837596) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 9445602263833815416992) (lf 1053944579600367670) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 61029942616135) (lf 1044936278015803404) (lf 61029942616135) (lf 61029942616135)) (node (lf 3252619) (lf 1071967769371279434) (lf 3252619) (lf 3252619)))) (node (node (node (lf 2483200005) (lf 109962706608200) (lf 2483200005) (lf 2483200005)) (node (lf 15235080355) (lf 123151745187880) (lf 15235080355) (lf 15235080355)) (node (lf 121509793849485) (lf 8265096213702441074752) (lf 121509793849485) (lf 121509793849485)) (node (lf 206716307046488) (lf 1071957876451164182) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 385055) (lf 128655075401782) (lf 385055) (lf 385055)) (node (lf 846773498580074636) (lf 864791195556511798) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 1531272257522516036) (lf 1117021365884354662) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 3244315) (lf 8191264183819008819232) (lf 3244315) (lf 3244315))) (node (node (lf 10537312403) (lf 1008922874092453972) (lf 10537312403) (lf 10537312403)) (node (lf 136352328261814) (lf 954865381221548084) (lf 136352328261814) (lf 136352328261814)) (node (lf 1843423) (lf 8781559980984648679432) (lf 1843423) (lf 1843423)) (node (lf 3293511) (lf 891809487940780080) (lf 3293511) (lf 3293511))) (node (node (lf 121506572230805) (lf 8043600157037493141532) (lf 121506572230805) (lf 121506572230805)) (node (lf 1459212463387459588) (lf 954875283403079734) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 1071984270166999206) (lf 6051225691885624573972) (lf 1071984270166999206) (lf 1071984270166999206)) (lf 85771235426332))) (node (node (node (lf 1368199) (lf 136350985707640) (lf 1368199) (lf 1368199)) (node (lf 88859811120685952352403462) (lf 112162668757032) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 7449731143) (lf 128656552296520) (lf 7449731143) (lf 7449731143)) (node (lf 2105569) (lf 7453205266386399789082) (lf 2105569) (lf 2105569))) (node (node (lf 1695903) (lf 128655343173643) (lf 1695903) (lf 1695903)) (node (lf 1433767) (lf 1116994973712973882) (lf 1433767) (lf 1433767)) (node (lf 122059885166742) (lf 7674521149379438624776) (lf 122059885166742) (lf 122059885166742)) (node (lf 3211559) (lf 828755801064947750) (lf 3211559) (lf 3211559))) (node (node (lf 1499287) (lf 1035951068658057312) (lf 1499287) (lf 1499287)) (node (lf 12685107357) (lf 981894675969933364) (lf 12685107357) (lf 12685107357)) (node (lf 1585320401054597152) (lf 7674512144379207122956) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3178841) (lf 130854232637508) (lf 3178841) (lf 3178841))) (node (node (lf 2214846487) (lf 8043645193033766928412) (lf 2214846487) (lf 2214846487)) (node (lf 44535120453701) (lf 1053965470321606710) (lf 44535120453701) (lf 44535120453701)) (node (lf 136355080093896) (lf 720657310145576980) (lf 136355080093896) (lf 136355080093896)) (lf 954848888546885643)))) (node (node (node (node (lf 286739) (lf 100064886702120) (lf 286739) (lf 286739)) (node (lf 10625756950164884652048) (lf 8486484144393913319452) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 128107132035271) (lf 1117004870257147962) (lf 128107132035271) (lf 128107132035271)) (node (lf 16040911023) (lf 909808493555908628) (lf 16040911023) (lf 16040911023))) (node (node (lf 1400971) (lf 126450682724363) (lf 1400971) (lf 1400971)) (node (lf 1400875) (lf 126457528238120) (lf 1400875) (lf 1400875)) (node (lf 123709085573325) (lf 1008926176989413466) (lf 123709085573325) (lf 123709085573325)) (node (lf 3260681) (lf 8560081968405024210970) (lf 3260681) (lf 3260681))) (node (node (lf 14026940553) (lf 112163608911944) (lf 14026940553) (lf 14026940553)) (node (lf 3959873587) (lf 136353133461624) (lf 3959873587) (lf 3959873587)) (node (lf 120410684874907) (lf 7674593206973476683784) (lf 120410684874907) (lf 120410684874907)) (node (lf 3506485) (lf 936839987327434790) (lf 3506485) (lf 3506485))) (node (node (lf 50031738740763) (lf 1035913683047612444) (lf 50031738740763) (lf 50031738740763)) (node (lf 175926222913568) (lf 1035951066443415604) (lf 175926222913568) (lf 175926222913568)) (node (lf 15772475619) (lf 720652912099065868) (lf 15772475619) (lf 15772475619)) (node (lf 3539297) (lf 114355115524164) (lf 3539297) (lf 3539297)))) (node (node (node (lf 1335443) (lf 126453166161960) (lf 1335443) (lf 1335443)) (node (lf 123708011454609) (lf 119858310889512) (lf 123708011454609) (lf 123708011454609)) (node (lf 129206375243971) (lf 8043681241621995257920) (lf 129206375243971) (lf 129206375243971)) (node (lf 1666396739890462770) (lf 7453205264187376533526) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 7526974222789667537028) (lf 954863185621057590) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 8633913991695749628042) (lf 100067101294644) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1745107) (lf 9150593983432754987092) (lf 1745107) (lf 1745107)) (node (lf 3195157) (lf 747685504979615776) (lf 3195157) (lf 3195157))) (node (node (lf 12013756563) (lf 119860458774618) (lf 12013756563) (lf 12013756563)) (node (lf 12416639155) (lf 864791188308672564) (lf 12416639155) (lf 12416639155)) (node (lf 8265136760400524181660) (lf 1071957875511640072) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 3473729) (lf 7674755355251759988778) (lf 3473729) (lf 3473729))) (node (node (lf 18143888236565) (lf 900805692213329948) (lf 18143888236565) (lf 18143888236565)) (node (lf 5033746499) (lf 7822284278442500816950) (lf 5033746499) (lf 5033746499)) (node (lf 61029808136231) (lf 7674755338759085572108) (lf 61029808136231) (lf 61029808136231)) (lf 3449251))) (node (node (node (lf 10000343173) (lf 116559775957003) (lf 10000343173) (lf 10000343173)) (node (lf 1351717) (lf 837769590141796392) (lf 1351717) (lf 1351717)) (node (lf 990906280989769868) (lf 8265123235300205346880) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 16712007864) (lf 7674755344256643710998) (lf 16712007864) (lf 16712007864))) (node (node (lf 1187979) (lf 900822189115768890) (lf 1187979) (lf 1187979)) (node (lf 7449485359) (lf 981884785868357686) (lf 7449485359) (lf 7449485359)) (node (lf 120960574963860) (lf 7453115184498247565320) (lf 120960574963860) (lf 120960574963860)) (node (lf 3391773) (lf 7305658340891777351716) (lf 3391773) (lf 3391773))) (node (node (lf 14295474325) (lf 128657088667732) (lf 14295474325) (lf 14295474325)) (node (lf 172627285393434) (lf 128655343173684) (lf 172627285393434) (lf 172627285393434)) (node (lf 1827035) (lf 1044909887320686600) (lf 1827035) (lf 1827035)) (node (lf 3244363) (lf 891809489148756016) (lf 3244363) (lf 3244363))) (node (node (lf 103914654638221) (lf 9150404801462079504412) (lf 103914654638221) (lf 103914654638221)) (node (lf 98531217785703672605851654) (lf 128656552149046) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1908841) (lf 828747003763834900) (lf 1908841) (lf 1908841)) (lf 85765396856843))) (node (node (node (lf 40134926016521) (lf 102263641554996) (lf 40134926016521) (lf 40134926016521)) (node (lf 1035927981061849222) (lf 1116994970222805032) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 14966989007) (lf 8486457146985404858440) (lf 14966989007) (lf 14966989007)) (node (lf 17248821441) (lf 6272640667264605274138) (lf 17248821441) (lf 17248821441))) (node (node (lf 1140957193) (lf 1116994971498381370) (lf 1140957193) (lf 1140957193)) (node (lf 35737416622121) (lf 981890283426496576) (lf 35737416622121) (lf 35737416622121)) (node (lf 66526963769417) (lf 6272586614173472079880) (lf 66526963769417) (lf 66526963769417)) (node (lf 3326247) (lf 792724798446108710) (lf 3326247) (lf 3326247))) (node (node (lf 10134659209) (lf 1117015860944044043) (lf 10134659209) (lf 10134659209)) (node (lf 864795044787617948) (lf 1117002666804314164) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 123710025113761) (lf 8781316788803793485836) (lf 123710025113761) (lf 123710025113761)) (node (lf 3342681) (lf 936859785516154954) (lf 3342681) (lf 3342681))) (node (node (lf 6375596055) (lf 9150449837458353291292) (lf 6375596055) (lf 6375596055)) (node (lf 48933703852103) (lf 7379562422871689527354) (lf 48933703852103) (lf 48933703852103)) (node (lf 129207851638955) (lf 6494001592850987663380) (lf 129207851638955) (lf 129207851638955)) (lf 1008892084880637959)))) (node (node (node (node (lf 1106053) (lf 105562176487464) (lf 1106053) (lf 1106053)) (node (lf 10805829789) (lf 1053965468576776220) (lf 10805829789) (lf 10805829789)) (node (lf 127557309112518) (lf 1053958873520177210) (lf 127557309112518) (lf 127557309112518)) (node (lf 7449944113) (lf 7674755343157132083220) (lf 7449944113) (lf 7449944113))) (node (node (lf 9887580933094851559428) (lf 136348502523956) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 1342104577880973322) (lf 1008922871206674472) (lf 1342104577880973322) (lf 1342104577880973322)) (node (lf 123709085556881) (lf 1035951073288568928) (lf 123709085556881) (lf 123709085556881)) (node (lf 3195149) (lf 1044936278955327514) (lf 3195149) (lf 3195149))) (node (node (lf 7674638256168252833928) (lf 981894679258415176) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 12550824099) (lf 128657088938068) (lf 12550824099) (lf 12550824099)) (node (lf 990912328639266970) (lf 8560054936911655288840) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3424567) (lf 891803991590617126) (lf 3424567) (lf 3424567))) (node (node (lf 102815008792731) (lf 819749700650844188) (lf 102815008792731) (lf 102815008792731)) (node (lf 12953526433) (lf 1117019159478976564) (lf 12953526433) (lf 12953526433)) (node (lf 15772442787) (lf 747674509863337996) (lf 15772442787) (lf 15772442787)) (node (lf 3285391) (lf 909835982286176326) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1089541) (lf 11543150603) (lf 1089541) (lf 1089541)) (node (lf 2885984291) (lf 136350985551912) (lf 2885984291) (lf 2885984291)) (node (lf 129207314768067) (lf 9150485886046581620800) (lf 129207314768067) (lf 129207314768067)) (node (lf 15168323762) (lf 7453232285785140805654) (lf 15168323762) (lf 15168323762))) (node (node (lf 139271) (lf 981884783653765174) (lf 139271) (lf 139271)) (node (lf 95119232770189) (lf 13691617332) (lf 95119232770189) (lf 95119232770189)) (node (lf 1794259) (lf 8486511200076538052698) (lf 1794259) (lf 1794259)) (node (lf 3162391) (lf 792721501253402656) (lf 3162391) (lf 3162391))) (node (node (lf 46731190509587) (lf 15705145483) (lf 46731190509587) (lf 46731190509587)) (node (lf 101717107859607) (lf 981884780365135924) (lf 101717107859607) (lf 101717107859607)) (node (lf 1576312652513886286) (lf 1044909887320522760) (lf 1576312652513886286) (lf 1576312652513886286)) (node (lf 3178821) (lf 8781559999676346351658) (lf 3178821) (lf 3178821))) (node (node (lf 1279039888305635348) (lf 1008892084880834588) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 15235342531) (lf 1053947878135300150) (lf 15235342531) (lf 15235342531)) (node (lf 128108608643271) (lf 8781559983183671934988) (lf 128108608643271) (lf 128108608643271)) (lf 3187075))) (node (node (node (lf 11074183301) (lf 123156845821963) (lf 11074183301) (lf 11074183301)) (node (lf 11611185285) (lf 954863182198259752) (lf 11611185285) (lf 11611185285)) (node (lf 5436465227) (lf 8486511185782886891584) (lf 5436465227) (lf 5436465227)) (node (lf 1810621) (lf 936831191771381782) (lf 1810621) (lf 1810621))) (node (node (lf 1695889) (lf 954865384644313146) (lf 1695889) (lf 1695889)) (node (lf 11142328842871013457958) (lf 1116992774689718326) (lf 11142328842871013457958) (lf 11142328842871013457958)) (node (lf 14967005383) (lf 6124985639985762959368) (lf 14967005383) (lf 14967005383)) (node (lf 3178785) (lf 828759099465662500) (lf 3178785) (lf 3178785))) (node (node (lf 10256632915856606773254) (lf 1035947770123173978) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 12685107355) (lf 954868679756480564) (lf 12685107355) (lf 12685107355)) (node (lf 1843297) (lf 6051198665889813790732) (lf 1843297) (lf 1843297)) (node (lf 3244369) (lf 8560199074089963962416) (lf 3244369) (lf 3244369))) (node (node (lf 6936696433977169445004) (lf 7822257242551085383708) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 113812943986883) (lf 8486457137089800208438) (lf 113812943986883) (lf 113812943986883)) (node (lf 57731273269289) (lf 693635712381304852) (lf 57731273269289) (lf 57731273269289)) (lf 819740903416971292))) (node (node (node (lf 9740205152082650513412) (lf 105562444922932) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 22542605918217) (lf 981890277923356712) (lf 22542605918217) (lf 22542605918217)) (node (lf 16040714443) (lf 8486484168583169130568) (lf 16040714443) (lf 16040714443)) (node (lf 3227907) (lf 7674593216869081333786) (lf 3227907) (lf 3227907))) (node (node (lf 2214731785) (lf 954868683179196480) (lf 2214731785) (lf 2214731785)) (node (lf 11215908654132681310224) (lf 1116998272247857216) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 1794139) (lf 8559982879317617229832) (lf 1794139) (lf 1794139)) (node (lf 3195179) (lf 792724799788285990) (lf 3195179) (lf 3195179))) (node (node (lf 12416376969) (lf 136355146301451) (lf 12416376969) (lf 12416376969)) (node (lf 1581231) (lf 126457528238132) (lf 1581231) (lf 1581231)) (node (lf 1013431976714698912) (lf 6272586616372495335436) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3490139) (lf 1071967774337515594) (lf 3490139) (lf 3490139))) (node (node (lf 10671579287) (lf 8486403079600620503068) (lf 10671579287) (lf 10671579287)) (node (lf 48933166964745) (lf 8486367067296275890234) (lf 48933166964745) (lf 48933166964745)) (node (lf 129207784521898) (lf 747678907909849108) (lf 129207784521898) (lf 129207784521898)) (lf 1035913685531148316))))) (node (node (node (node (node (lf 286725) (lf 1116978478823964700) (lf 286725) (lf 286725)) (node (lf 1826975) (lf 1117004868243882012) (lf 1826975) (lf 1826975)) (node (lf 57730333745221) (lf 8265042167208377647162) (lf 57730333745221) (lf 57730333745221)) (node (lf 1648378493358686254) (lf 7674638249566820237332) (lf 1648378493358686254) (lf 1648378493358686254))) (node (node (lf 1138699) (lf 116553870114827) (lf 1138699) (lf 1138699)) (node (lf 26940786647049) (lf 1008916274136809512) (lf 26940786647049) (lf 26940786647049)) (node (lf 53331750412361) (lf 9150593976835685220424) (lf 53331750412361) (lf 53331750412361)) (node (lf 3482023) (lf 765696603612069914) (lf 3482023) (lf 3482023))) (node (node (lf 5436219409) (lf 1008911876090232843) (lf 5436219409) (lf 5436219409)) (node (lf 97318457409680) (lf 1035937877001551944) (lf 97318457409680) (lf 97318457409680)) (node (lf 1558297154224209946) (lf 7305649318299359805448) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3522863) (lf 936849888703545382) (lf 3522863) (lf 3522863))) (node (node (lf 87970997764232) (lf 837755296490520604) (lf 87970997764232) (lf 87970997764232)) (node (lf 1532063) (lf 1035944469373550644) (lf 1532063) (lf 1532063)) (node (lf 1859683) (lf 693631314334793740) (lf 1859683) (lf 1859683)) (node (lf 3277151) (lf 127555697705048) (lf 3277151) (lf 3277151)))) (node (node (node (lf 1138823) (lf 13691346984) (lf 1138823) (lf 1138823)) (node (lf 15100813469) (lf 11543150632) (lf 15100813469) (lf 15100813469)) (node (lf 1663051) (lf 8486511182484352008250) (lf 1663051) (lf 1663051)) (node (lf 7047094321) (lf 8560226080294565445652) (lf 7047094321) (lf 7047094321))) (node (node (lf 112710479126669) (lf 864791188308672523) (lf 112710479126669) (lf 112710479126669)) (node (lf 129205167038635) (lf 1035947767908483112) (lf 129205167038635) (lf 129205167038635)) (node (lf 1008921229322158224) (lf 136355146989688) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 3162383) (lf 8191264180520473935898) (lf 3162383) (lf 3162383))) (node (node (lf 10134659219) (lf 1035937874786959432) (lf 10134659219) (lf 10134659219)) (node (lf 1387137825643986964) (lf 1117012565899018330) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 14832853149) (lf 792708307113869320) (lf 14832853149) (lf 14832853149)) (node (lf 3473723) (lf 8781559997477323096102) (lf 3473723) (lf 3473723))) (node (node (lf 120409073868947) (lf 1008900885000749084) (lf 120409073868947) (lf 120409073868947)) (node (lf 106115557105825) (lf 7822257256844736544822) (lf 106115557105825) (lf 106115557105825)) (node (lf 1851556) (lf 891813890684928012) (lf 1851556) (lf 1851556)) (node (lf 3506545) (lf 8191291228506517274698) (lf 3506545) (lf 3506545)))) (node (node (node (lf 1409392645) (lf 102266124582923) (lf 1409392645) (lf 1409392645)) (node (lf 15235063971) (lf 13690634280) (lf 15235063971) (lf 15235063971)) (node (lf 8634058124478159274122) (lf 128656552230976) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1693419988264484952) (lf 8560081966206000955414) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 385035) (lf 1035927979182309430) (lf 385035) (lf 385035)) (node (lf 792728653582860428) (lf 15704883252) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1744981) (lf 1117021365079048282) (lf 1744981) (lf 1744981)) (node (lf 3326231) (lf 936836688792551456) (lf 3326231) (lf 3326231))) (node (node (lf 10182836931262867980292) (lf 981901273039798283) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 12953526455) (lf 864793387331960884) (lf 12953526455) (lf 12953526455)) (node (lf 1576312102422429726) (lf 7674755336560062316552) (lf 1576312102422429726) (lf 1576312102422429726)) (node (lf 3211591) (lf 101166881636400) (lf 3211591) (lf 3211591))) (node (node (lf 88521223397517) (lf 7084369465202851627036) (lf 88521223397517) (lf 88521223397517)) (node (lf 11953868501719538221060) (lf 8486403093894271664182) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 127008828350631) (lf 7453160227091591118868) (lf 127008828350631) (lf 127008828350631)) (lf 9060024331))) (node (node (node (lf 581639) (lf 15704883339) (lf 581639) (lf 581639)) (node (lf 56628540203047) (lf 1116992771199516712) (lf 56628540203047) (lf 56628540203047)) (node (lf 6375989323) (lf 1117021363334217792) (lf 6375989323) (lf 6375989323)) (node (lf 1958111) (lf 828750302701420570) (lf 1958111) (lf 1958111))) (node (node (lf 1433735) (lf 1008908580172857402) (lf 1433735) (lf 1433735)) (node (lf 11745452199) (lf 1008908582655885370) (lf 11745452199) (lf 11745452199)) (node (lf 14899888278) (lf 8559955857719852957704) (lf 14899888278) (lf 14899888278)) (node (lf 3195173) (lf 1044936279626416164) (lf 3195173) (lf 3195173))) (node (node (lf 12282159251) (lf 128657491320922) (lf 12282159251) (lf 12282159251)) (node (lf 846779546229620890) (lf 1116998268757737524) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 1585320401457315920) (lf 666609715228344332) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3424597) (lf 114361557975108) (lf 3424597) (lf 3424597))) (node (node (lf 8117414157133615890572) (lf 7379562406379015110684) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 15503843527) (lf 1053962171786674230) (lf 15503843527) (lf 15503843527)) (node (lf 16712016103) (lf 7305631310497920057364) (lf 16712016103) (lf 16712016103)) (lf 864776894657298443)))) (node (node (node (node (lf 155659) (lf 9328558120) (lf 155659) (lf 155659)) (node (lf 53330676293661) (lf 1053958871506911260) (lf 53330676293661) (lf 53330676293661)) (node (lf 48933703852041) (lf 981896881435787322) (lf 48933703852041) (lf 48933703852041)) (node (lf 16040943823) (lf 101165002588180) (lf 16040943823) (lf 16040943823))) (node (node (lf 614411) (lf 119856096297012) (lf 614411) (lf 614411)) (node (lf 10920940892388331929636) (lf 116561923440680) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 6510223377) (lf 1035944476218802260) (lf 6510223377) (lf 6510223377)) (node (lf 3178761) (lf 765696604954247194) (lf 3178761) (lf 3178761))) (node (node (lf 14026940557) (lf 1116998269764829248) (lf 14026940557) (lf 14026940557)) (node (lf 3691421747) (lf 119860459044954) (lf 3691421747) (lf 3691421747)) (node (lf 122610245066955) (lf 747672309497905160) (lf 122610245066955) (lf 122610245066955)) (node (lf 3391797) (lf 1071957877524906022) (lf 3391797) (lf 3391797))) (node (node (lf 101165808386184) (lf 954848888546983964) (lf 101165808386184) (lf 101165808386184)) (node (lf 1581121) (lf 1035947767908483124) (lf 1581121) (lf 1581121)) (node (lf 1925347) (lf 720652910756888588) (lf 1925347) (lf 1925347)) (node (lf 3440993) (lf 108857557303364) (lf 3440993) (lf 3440993)))) (node (node (node (lf 1204363) (lf 123151745089547) (lf 1204363) (lf 1204363)) (node (lf 12953329809) (lf 109962706092072) (lf 12953329809) (lf 12953329809)) (node (lf 120410416455883) (lf 1117021362931564602) (lf 120410416455883) (lf 120410416455883)) (node (lf 811091) (lf 7453178242589612261398) (lf 811091) (lf 811091))) (node (node (lf 112711552835717) (lf 112162400952374) (lf 112711552835717) (lf 112711552835717)) (node (lf 8633859947400709554314) (lf 128658296324136) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 5704933443) (lf 9150566961834990714964) (lf 5704933443) (lf 5704933443)) (node (lf 3293455) (lf 6494001599448057430048) (lf 3293455) (lf 3293455))) (node (node (lf 10403111059) (lf 116561923440651) (lf 10403111059) (lf 10403111059)) (node (lf 65424633159703) (lf 1117019162968784998) (lf 65424633159703) (lf 65424633159703)) (node (lf 14832804045) (lf 936849886690279432) (lf 14832804045) (lf 14832804045)) (node (lf 3375425) (lf 8560081977201117233194) (lf 3375425) (lf 3375425))) (node (node (lf 8043618171440365453450) (lf 819740897712701468) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1597507) (lf 9150422830154240180278) (lf 1597507) (lf 1597507)) (node (lf 61029942616103) (lf 1071957875780075532) (lf 61029942616103) (lf 61029942616103)) (node (lf 3375481) (lf 1044949469739286608) (lf 3375481) (lf 3375481)))) (node (node (node (lf 4630683653) (lf 109962706092043) (lf 4630683653) (lf 4630683653)) (node (lf 12013887651) (lf 126450682724392) (lf 12013887651) (lf 12013887651)) (node (lf 121510062301325) (lf 8486457142587358347328) (lf 121510062301325) (lf 121510062301325)) (node (lf 141303956185273) (lf 909809593067536406) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 647199) (lf 1116992772206690358) (lf 647199) (lf 647199)) (node (lf 1433647) (lf 900819992575541302) (lf 1433647) (lf 1433647)) (node (lf 1531272257522515988) (lf 5460866824533992112136) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 3277083) (lf 8560199065293870940192) (lf 3277083) (lf 3277083))) (node (node (lf 14295408787) (lf 1035944471588290644) (lf 14295408787) (lf 14295408787)) (node (lf 1531963) (lf 981886979388424244) (lf 1531963) (lf 1531963)) (node (lf 15101321375) (lf 936823495189987336) (lf 15101321375) (lf 15101321375)) (node (lf 3342663) (lf 909823886718697520) (lf 3342663) (lf 3342663))) (node (node (lf 103914386186381) (lf 8264961085922410414108) (lf 103914386186381) (lf 103914386186381)) (node (lf 1459212463588810756) (lf 981896881167351862) (lf 1459212463588810756) (lf 1459212463588810756)) (node (lf 1044962122311188646) (lf 6125012668180596998164) (lf 1044962122311188646) (lf 1044962122311188646)) (lf 94568469200907))) (node (node (node (lf 1630343) (lf 100064618266676) (lf 1630343) (lf 1630343)) (node (lf 127005875298467) (lf 954865381221548072) (lf 127005875298467) (lf 127005875298467)) (node (lf 7449862223) (lf 1117004871196672072) (lf 7449862223) (lf 7449862223)) (node (lf 2105537) (lf 720660608680460314) (lf 2105537) (lf 2105537))) (node (node (lf 1695919) (lf 128655343837242) (lf 1695919) (lf 1695919)) (node (lf 16040452263) (lf 900825490133680192) (lf 16040452263) (lf 16040452263)) (node (lf 53332287332425) (lf 8559964864919107715080) (lf 53332287332425) (lf 53332287332425)) (node (lf 3227943) (lf 7453250308979743342630) (lf 3227943) (lf 3227943))) (node (node (lf 12282159251) (lf 1035951066443415563) (lf 12282159251) (lf 12282159251)) (node (lf 12953559213) (lf 1008916274136809524) (lf 12953559213) (lf 12953559213)) (node (lf 123710025212113) (lf 666609716570521612) (lf 123710025212113) (lf 123710025212113)) (node (lf 3211609) (lf 909835988728627270) (lf 3211609) (lf 3211609))) (node (node (lf 6375612447) (lf 8265006121918684200988) (lf 6375612447) (lf 6375612447)) (node (lf 48933166964805) (lf 9150593966940080570422) (lf 48933166964805) (lf 48933166964805)) (node (lf 131407411962059) (lf 828752501322055700) (lf 131407411962059) (lf 131407411962059)) (lf 954848892238331932)))) (node (node (node (node (lf 548883) (lf 102263641554984) (lf 548883) (lf 548883)) (node (lf 10625756967207516225564) (lf 1053962170041843740) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 114912455614601) (lf 8043735281518988918842) (lf 114912455614601) (lf 114912455614601)) (node (lf 1076488969238724782) (lf 936830091722784788) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 1663115) (lf 126453166161972) (lf 1663115) (lf 1663115)) (node (lf 32438747488291) (lf 15705145384) (lf 32438747488291) (lf 32438747488291)) (node (lf 123709085573321) (lf 1035947774753685594) (lf 123709085573321) (lf 123709085573321)) (node (lf 3293449) (lf 909828290133966874) (lf 3293449) (lf 3293449))) (node (node (lf 11879587985) (lf 954873081225707592) (lf 11879587985) (lf 11879587985)) (node (lf 12550856883) (lf 981901278542774356) (lf 12550856883) (lf 12550856883)) (node (lf 999920078253867210) (lf 747672310840082440) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3522869) (lf 91265371242534) (lf 3522869) (lf 3522869))) (node (node (lf 85231410240267290920763402) (lf 128653329760284) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12953559225) (lf 128657893621812) (lf 12953559225) (lf 12953559225)) (node (lf 15504007363) (lf 7453223273088327909388) (lf 15504007363) (lf 15504007363)) (node (lf 3424615) (lf 999913472794427460) (lf 3424615) (lf 3424615)))) (node (node (node (lf 1597587) (lf 15704580136) (lf 1597587) (lf 1597587)) (node (lf 8265006124671624773776) (lf 123156845821992) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 129207314784459) (lf 8265042170506912530496) (lf 129207314784459) (lf 129207314784459)) (node (lf 1859795) (lf 8781370837496880168982) (lf 1859795) (lf 1859795))) (node (node (lf 7527046280383705464964) (lf 954863182198259723) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 97318390292645) (lf 102266124582964) (lf 97318390292645) (lf 97318390292645)) (node (lf 14698586323) (lf 1053968770869805140) (lf 14698586323) (lf 14698586323)) (node (lf 3227925) (lf 7453250305681208459296) (lf 3227925) (lf 3227925))) (node (node (lf 14161240211) (lf 123158993657952) (lf 14161240211) (lf 14161240211)) (node (lf 101717107957927) (lf 900819985864507444) (lf 101717107957927) (lf 101717107957927)) (node (lf 1826911) (lf 891787497708224520) (lf 1826911) (lf 1826911)) (node (lf 3506497) (lf 909820589123387434) (lf 3506497) (lf 3506497))) (node (node (lf 18143888236557) (lf 112160655441948) (lf 18143888236557) (lf 18143888236557)) (node (lf 5570617411) (lf 8043645207327418089526) (lf 5570617411) (lf 5570617411)) (node (lf 108203214782563847118798918) (lf 909804096448970764) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3473785))) (node (node (node (lf 11074084997) (lf 116559776407636) (lf 11074084997) (lf 11074084997)) (node (lf 10773132748219717271556) (lf 864791188308672552) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 120960038027404) (lf 8486484164185122619456) (lf 120960038027404) (lf 120960038027404)) (node (lf 140754200363192) (lf 8191264178321450680342) (lf 140754200363192) (lf 140754200363192))) (node (node (lf 1187975) (lf 112162669387834) (lf 1187975) (lf 1187975)) (node (lf 3154468903) (lf 1008906383632629814) (lf 3154468903) (lf 3154468903)) (node (lf 14295908500) (lf 5534689829625983565832) (lf 14295908500) (lf 14295908500)) (node (lf 3440925) (lf 7453232293481722200100) (lf 3440925) (lf 3440925))) (node (node (lf 14295408773) (lf 1117009264881107028) (lf 14295408773) (lf 14295408773)) (node (lf 172627285327898) (lf 1116994970222805044) (lf 172627285327898) (lf 172627285327898)) (node (lf 14967070927) (lf 5534689831825006821388) (lf 14967070927) (lf 14967070927)) (node (lf 3342667) (lf 7674755358550294872112) (lf 3342667) (lf 3342667))) (node (node (lf 121506840682637) (lf 7084387479601361141788) (lf 121506840682637) (lf 121506840682637)) (node (lf 12027736542807803314182) (lf 1117004869988712502) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 8121032807) (lf 693635711039127572) (lf 8121032807) (lf 8121032807)) (lf 85771235524636))) (node (node (node (lf 9740061023700435124228) (lf 102258474123275) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 1035927981531652230) (lf 900825483422728232) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 16040730831) (lf 1053958874459701320) (lf 16040730831) (lf 16040730831)) (node (lf 3162371) (lf 828753601236353050) (lf 3162371) (lf 3162371))) (node (node (lf 2214731789) (lf 900825487650652224) (lf 2214731789) (lf 2214731789)) (node (lf 4362477615) (lf 1008911881190768704) (lf 4362477615) (lf 4362477615)) (node (lf 1549291054346960968) (lf 7453178234893030866952) (lf 1549291054346960968) (lf 1549291054346960968)) (node (lf 3424553) (lf 7305703377987562766374) (lf 3424553) (lf 3424553))) (node (node (lf 12416376981) (lf 128658296324107) (lf 12416376981) (lf 12416376981)) (node (lf 12953542839) (lf 116561923440692) (lf 12953542839) (lf 12953542839)) (node (lf 123709890896033) (lf 7453160222693544607756) (lf 123709890896033) (lf 123709890896033)) (node (lf 3359067) (lf 111063023157322) (lf 3359067) (lf 3359067))) (node (node (lf 10805829787) (lf 7822320292945868685340) (lf 10805829787) (lf 10805829787)) (node (lf 57729796874311) (lf 7822284280641524072506) (lf 57729796874311) (lf 57729796874311)) (node (lf 130857656139978) (lf 828753600833699860) (lf 130857656139978) (lf 130857656139978)) (lf 1008892084880637963)))) (node (node (node (node (lf 1138821) (lf 105562444922920) (lf 1138821) (lf 1138821)) (node (lf 15100813471) (lf 9150593952646429409308) (lf 15100813471) (lf 15100813471)) (node (lf 114362699792520) (lf 9150539925943575281722) (lf 114362699792520) (lf 114362699792520)) (node (lf 7449747505) (lf 8191264177221939052564) (lf 7449747505) (lf 7449747505))) (node (node (lf 1206973497100812292) (lf 136347495333899) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 102816082665643) (lf 1035944469373550632) (lf 102816082665643) (lf 102816082665643)) (node (lf 123709085524113) (lf 128657894506592) (lf 123709085524113) (lf 123709085524113)) (node (lf 3244301) (lf 936833390257668122) (lf 3244301) (lf 3244301))) (node (node (lf 1204243) (lf 1008916274136809479) (lf 1204243) (lf 1204243)) (node (lf 12550824083) (lf 1117009267364134996) (lf 12550824083) (lf 12550824083)) (node (lf 999919527894007962) (lf 828759097586614280) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3522871) (lf 7674755353052736733222) (lf 3522871) (lf 3522871))) (node (node (lf 120407194837147) (lf 864785696924631068) (lf 120407194837147) (lf 120407194837147)) (node (lf 17248559289) (lf 136355146301492) (lf 17248559289) (lf 17248559289)) (node (lf 15638225061) (lf 828755799320117260) (lf 15638225061) (lf 15638225061)) (node (lf 3309935) (lf 8560199086184591867974) (lf 3309935) (lf 3309935)))) (node (node (node (lf 872488965) (lf 11543863348) (lf 872488965) (lf 872488965)) (node (lf 2886000675) (lf 100059182432296) (lf 2886000675) (lf 2886000675)) (node (lf 8043708269824413548682) (lf 954875284074168384) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 8121147495) (lf 8560036930209727168534) (lf 8121147495) (lf 8121147495))) (node (node (lf 253969) (lf 1008906381149601846) (lf 253969) (lf 253969)) (node (lf 97318390243469) (lf 116559775957044) (lf 97318390243469) (lf 97318390243469)) (node (lf 1728707) (lf 1053965472737525850) (lf 1728707) (lf 1728707)) (node (lf 3211543) (lf 909828290536620064) (lf 3211543) (lf 3211543))) (node (node (lf 46732801122323) (lf 136353133158520) (lf 46732801122323) (lf 46732801122323)) (node (lf 12282388647) (lf 1008906378532012084) (lf 12282388647) (lf 12282388647)) (node (lf 12913153249393756454942) (lf 7453376393276635529224) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3195205) (lf 8781587021274110623786) (lf 3195205) (lf 3195205))) (node (node (lf 1279039888305635340) (lf 1035913683047710748) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 14161633475) (lf 918844287360761910) (lf 14161633475) (lf 14161633475)) (node (lf 131407277777095) (lf 936825694213242892) (lf 131407277777095) (lf 131407277777095)) (lf 3219847))) (node (node (node (lf 738671712145571973) (lf 123156846174304) (lf 738671712145571973) (lf 738671712145571973)) (node (lf 94569074278532) (lf 981884780365135912) (lf 94569074278532) (lf 94569074278532)) (node (lf 5436465223) (lf 1053965470992695360) (lf 5436465223) (lf 5436465223)) (node (lf 17181671612) (lf 1044917583902081046) (lf 17181671612) (lf 17181671612))) (node (node (lf 1302667) (lf 954865381221548043) (lf 1302667) (lf 1302667)) (node (lf 11879702699) (lf 900822191598796858) (lf 11879702699) (lf 11879702699)) (node (lf 14967005335) (lf 6493920521460625080328) (lf 14967005335) (lf 14967005335)) (node (lf 3211553) (lf 7305703376888051138596) (lf 3211553) (lf 3211553))) (node (node (lf 1252017190627065862) (lf 1035947767908483083) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 12550824107) (lf 981890277923356724) (lf 12550824107) (lf 12550824107)) (node (lf 53332690018385) (lf 6124985642184786214924) (lf 53332690018385) (lf 53332690018385)) (node (lf 3260753) (lf 8781560002974881234992) (lf 3260753) (lf 3260753))) (node (node (lf 8117288054694580748428) (lf 8043618171436002656284) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 13490512067) (lf 1053958873251741750) (lf 13490512067) (lf 13490512067)) (node (lf 8121032777) (lf 8559982885914686996500) (lf 8121032777) (lf 8121032777)) (lf 837755301658050588))) (node (node (node (lf 9740205152083120300038) (lf 109960223064116) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 57727112241189) (lf 1035933474257109032) (lf 57727112241189) (lf 57727112241189)) (node (lf 14966972615) (lf 1053962172994633800) (lf 14966972615) (lf 14966972615)) (node (lf 3252619) (lf 747682206444732442) (lf 3252619) (lf 3252619))) (node (node (lf 3288473609) (lf 954868679756480523) (lf 3288473609) (lf 3288473609)) (node (lf 106114751783085) (lf 112163609215048) (lf 106114751783085) (lf 106114751783085)) (node (lf 52232909840411) (lf 7453205256490795139080) (lf 52232909840411) (lf 52232909840411)) (node (lf 3244331) (lf 8560081975002093977638) (lf 3244331) (lf 3244331))) (node (node (lf 10805747849) (lf 136355146457208) (lf 10805747849) (lf 10805747849)) (node (lf 1581215) (lf 15705145396) (lf 1581215) (lf 1581215)) (node (lf 1153045214564941984) (lf 828747003226963980) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3539291) (lf 114361558040656) (lf 3539291) (lf 3539291))) (node (node (lf 1302683) (lf 1053952274437046300) (lf 1302683) (lf 1302683)) (node (lf 57729259986953) (lf 9150449853951027707962) (lf 57729259986953) (lf 57729259986953)) (node (lf 1071985919098699946) (lf 8560036929110215540756) (lf 1071985919098699946) (lf 1071985919098699946)) (lf 128653329661963))))) (node (node (node (node (node (lf 548869) (lf 11543052299) (lf 548869) (lf 548869)) (node (lf 1318945) (lf 8043735265026314502172) (lf 1318945) (lf 1318945)) (node (lf 48933166948361) (lf 8486403096093294919738) (lf 48933166948361) (lf 48933166948361)) (node (lf 16040943847) (lf 792714904183635988) (lf 16040943847) (lf 16040943847))) (node (node (lf 106507) (lf 116557561364532) (lf 106507) (lf 106507)) (node (lf 57727649128485) (lf 1035937872303685672) (lf 57727649128485) (lf 57727649128485)) (node (lf 5436465225) (lf 1053968770064498760) (lf 5436465225) (lf 5436465225)) (node (lf 3514795) (lf 7305676349792728727578) (lf 3514795) (lf 3514795))) (node (node (lf 9731940489) (lf 1035933474257109003) (lf 9731940489) (lf 9731940489)) (node (lf 105564995960976) (lf 128656283631688) (lf 105564995960976) (lf 105564995960976)) (node (lf 1558295504352788506) (lf 7453223270889304653832) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3178801) (lf 101166210547750) (lf 3178801) (lf 3178801))) (node (node (lf 101165808402580) (lf 864776894657396764) (lf 101165808402580) (lf 101165808402580)) (node (lf 1499311) (lf 128657088217140) (lf 1499311) (lf 1499311)) (node (lf 6913024067) (lf 8781343810401557757964) (lf 6913024067) (lf 6913024067)) (node (lf 3318163) (lf 130854232637528) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1204359) (lf 116557292929064) (lf 1204359) (lf 1204359)) (node (lf 106113677893777) (lf 100067101294632) (lf 106113677893777) (lf 106113677893777)) (node (lf 1486230763019452426) (lf 1053965470590042170) (lf 1486230763019452426) (lf 1486230763019452426)) (node (lf 1657385142991847472) (lf 8781587009179482718228) (lf 1657385142991847472) (lf 1657385142991847472))) (node (node (lf 112711552868493) (lf 864791193341919286) (lf 112711552868493) (lf 112711552868493)) (node (lf 129205167055019) (lf 1117012562409111592) (lf 129205167055019) (lf 129205167055019)) (node (lf 1008921229187940496) (lf 8265123246295321624660) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 3211535) (lf 8560199061995336056858) (lf 3211535) (lf 3211535))) (node (node (lf 10403094675) (lf 128656283328584) (lf 10403094675) (lf 10403094675)) (node (lf 169328347742228) (lf 1035951071141085280) (lf 169328347742228) (lf 169328347742228)) (node (lf 15101305045) (lf 101164197117960) (lf 15101305045) (lf 15101305045)) (node (lf 3506491) (lf 936839987864404006) (lf 3506491) (lf 3506491))) (node (node (lf 6862900449933387776138) (lf 1035922482765021212) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 106115288670369) (lf 8043618185729653817398) (lf 106115288670369) (lf 106115288670369)) (node (lf 1900708) (lf 909828289194442764) (lf 1900708) (lf 1900708)) (node (lf 3359091) (lf 999910174259609674) (lf 3359091) (lf 3359091)))) (node (node (node (lf 2483134469) (lf 102266125246522) (lf 2483134469) (lf 2483134469)) (node (lf 11476983971) (lf 116553870114856) (lf 11476983971) (lf 11476983971)) (node (lf 121510062301387) (lf 1117004870659801152) (lf 121510062301387) (lf 121510062301387)) (node (lf 206716307161192) (lf 909828289865531414) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 647179) (lf 128655075369014) (lf 647179) (lf 647179)) (node (lf 846773498580123788) (lf 136350985551924) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 48933972369429) (lf 9150621011627589025888) (lf 48933972369429) (lf 48933972369429)) (node (lf 3162395) (lf 7453376406470775062560) (lf 3162395) (lf 3162395))) (node (node (lf 10182981046450943836164) (lf 981901276328181844) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 16711622839) (lf 900822184887795764) (lf 16711622839) (lf 16711622839)) (node (lf 15101321435) (lf 8191264170624869285896) (lf 15101321435) (lf 15101321435)) (node (lf 3227975) (lf 999900284157935664) (lf 3227975) (lf 3227975))) (node (node (lf 86322065875085) (lf 7379517370382741323804) (lf 86322065875085) (lf 86322065875085)) (node (lf 1459205866317692932) (lf 1053952276181876790) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 131407143297191) (lf 7674521155976508391444) (lf 131407143297191) (lf 131407143297191)) (lf 126452897726475))) (node (node (node (lf 1122439) (lf 136350985674872) (lf 1122439) (lf 1122439)) (node (lf 88858040197222780681601030) (lf 864793387331960872) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 7449731147) (lf 981896882375311432) (lf 7449731147) (lf 7449731147)) (node (lf 17181819102) (lf 720660607338283034) (lf 17181819102) (lf 17181819102))) (node (node (lf 1695879) (lf 1008908580441292858) (lf 1695879) (lf 1695879)) (node (lf 1433771) (lf 1035930180420157498) (lf 1433771) (lf 1433771)) (node (lf 14094483606) (lf 5903633718300100444168) (lf 14094483606) (lf 14094483606)) (node (lf 3227941) (lf 891802890871013412) (lf 3227941) (lf 3227941))) (node (node (lf 1237139) (lf 1117012562409111563) (lf 1237139) (lf 1237139)) (node (lf 12953559227) (lf 112163608395828) (lf 12953559227) (lf 12953559227)) (node (lf 1585320401457315872) (lf 7305577262904345001996) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3490133) (lf 12348751940) (lf 3490133) (lf 3490133))) (node (node (lf 1302559) (lf 918839887569354780) (lf 1302559) (lf 1302559)) (node (lf 8486430125394151096454) (lf 9150566945342316298294) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15638257865) (lf 7453205263087864905748) (lf 15638257865) (lf 15638257865)) (lf 900805696441352220)))) (node (node (node (node (lf 286731) (lf 100064618266664) (lf 286731) (lf 286731)) (node (lf 53330676293649) (lf 9150539909450900865052) (lf 53330676293649) (lf 53330676293649)) (node (lf 57729796874249) (lf 1008918479200059450) (lf 57729796874249) (lf 57729796874249)) (node (lf 16040943791) (lf 1044936278552674324) (lf 16040943791) (lf 16040943791))) (node (node (lf 1155211) (lf 123154631229492) (lf 1155211) (lf 1155211)) (node (lf 89464347790445215167578120) (lf 119860458373160) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (node (lf 12396644407632502259728) (lf 128657089200212) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 3211529) (lf 8191120065332397817882) (lf 3211529) (lf 3211529))) (node (node (lf 10805715081) (lf 1116998268757737483) (lf 10805715081) (lf 10805715081)) (node (lf 3959857203) (lf 123158993928288) (lf 3959857203) (lf 3959857203)) (node (lf 122610245066907) (lf 7305658325498614562824) (lf 122610245066907) (lf 122610245066907)) (node (lf 3424565) (lf 891803990382641190) (lf 3424565) (lf 3424565))) (node (node (lf 1269787) (lf 981870486713860124) (lf 1269787) (lf 1269787)) (node (lf 21475369008) (lf 128657490919476) (lf 21475369008) (lf 21475369008)) (node (lf 1859779) (lf 7305631306099873546252) (lf 1859779) (lf 1859779)) (node (lf 3490145) (lf 1044943972181000260) (lf 3490145) (lf 3490145)))) (node (node (node (lf 1335435) (lf 123154631229480) (lf 1335435) (lf 1335435)) (node (lf 15100813457) (lf 13691617320) (lf 15100813457) (lf 15100813457)) (node (lf 129206509478091) (lf 918844288031850560) (lf 129206509478091) (lf 129206509478091)) (node (lf 811059) (lf 693636811892932630) (lf 811059) (lf 811059))) (node (node (lf 112711552966797) (lf 112162400288779) (lf 112711552966797) (lf 112711552966797)) (node (lf 8633913991695816810634) (lf 1117019159478976552) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 6107586627) (lf 8486511196778003169364) (lf 6107586627) (lf 6107586627)) (node (lf 3326223) (lf 828753601639006240) (lf 3326223) (lf 3326223))) (node (node (lf 12013723795) (lf 119860458741850) (lf 12013723795) (lf 12013723795)) (node (lf 1396180759362289702) (lf 136355146727544) (lf 1396180759362289702) (lf 1396180759362289702)) (node (lf 14832803997) (lf 101164197281800) (lf 14832803997) (lf 14832803997)) (node (lf 3408193) (lf 909828291207708714) (lf 3408193) (lf 3408193))) (node (node (lf 8043618172539877081226) (lf 837755296490618908) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 4765294659) (lf 7379562420672666271798) (lf 4765294659) (lf 4765294659)) (node (lf 57731273252903) (lf 909804095509397516) (lf 57731273252903) (lf 57731273252903)) (node (lf 3408249) (lf 1071971067906162768) (lf 3408249) (lf 3408249)))) (node (node (node (lf 4630814725) (lf 13691617291) (lf 4630814725) (lf 4630814725)) (node (lf 15235113123) (lf 15703900200) (lf 15235113123) (lf 15235113123)) (node (lf 120960239378634) (lf 1053958873922830400) (lf 120960239378634) (lf 120960239378634)) (node (lf 17181909224) (lf 936831191234412566) (lf 17181909224) (lf 17181909224))) (node (node (lf 647215) (lf 1116992772475125814) (lf 647215) (lf 647215)) (node (lf 3288719403) (lf 112162401255478) (lf 3288719403) (lf 3288719403)) (node (lf 1531270608053633044) (lf 5682227753418909384712) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3326235) (lf 8781559994178788212768) (lf 3326235) (lf 3326235))) (node (node (lf 117108525670547) (lf 1035944469373550603) (lf 117108525670547) (lf 117108525670547)) (node (lf 32439015923739) (lf 1008908577555300404) (lf 32439015923739) (lf 32439015923739)) (node (lf 15101321423) (lf 8191291192222633558024) (lf 15101321423) (lf 15101321423)) (node (lf 3162443) (lf 96762929381424) (lf 3162443) (lf 3162443))) (node (node (lf 121506572230797) (lf 8486322014807327686684) (lf 121506572230797) (lf 121506572230797)) (node (lf 1630279) (lf 1008918478931623990) (lf 1630279) (lf 1630279)) (node (lf 1071984270166769830) (lf 6272586620770541846548) (lf 1071984270166769830) (lf 1071984270166769830)) (lf 94568470110236))) (node (node (node (lf 1122313) (lf 100059182432267) (lf 1122313) (lf 1122313)) (node (lf 819750800901554310) (lf 981886979388424232) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 14027448523) (lf 8043735289215570313288) (lf 14027448523) (lf 14027448523)) (node (lf 17249018081) (lf 8781370839695903424538) (lf 17249018081) (lf 17249018081))) (node (node (lf 7600842271574581133446) (lf 1116994971229945914) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 1958063) (lf 112163072344128) (lf 1958063) (lf 1958063)) (node (lf 66526963769429) (lf 5903651732698609958920) (lf 66526963769429) (lf 66526963769429)) (node (lf 3260711) (lf 765703202024013862) (lf 3260711) (lf 3260711))) (node (node (lf 12282224791) (lf 128657893621771) (lf 12282224791) (lf 12282224791)) (node (lf 12953559197) (lf 1035937872303685684) (lf 12953559197) (lf 12953559197)) (node (lf 123710025212065) (lf 8191020978444014092300) (lf 123710025212065) (lf 123710025212065)) (node (lf 3227993) (lf 936857586492899398) (lf 3227993) (lf 3227993))) (node (node (lf 2080595991) (lf 8486367050803601473564) (lf 2080595991) (lf 2080595991)) (node (lf 57729259987013) (lf 9150620988537844842550) (lf 57729259987013) (lf 57729259987013)) (node (lf 131407411962027) (lf 7453223277486374420500) (lf 131407411962027) (lf 131407411962027)) (lf 981870489734168604)))) (node (node (node (node (lf 548899) (lf 102258474024971) (lf 548899) (lf 548899)) (node (lf 10625756967207516225552) (lf 9150566931048665137180) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 128106595147913) (lf 8265096210403906191418) (lf 128106595147913) (lf 128106595147913)) (node (lf 909361) (lf 7453376399873705295892) (lf 909361) (lf 909361))) (node (node (lf 1155085) (lf 15704580148) (lf 1155085) (lf 1155085)) (node (lf 10994520702000933650442) (lf 136353133035560) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 123709085556937) (lf 128657491853402) (lf 123709085556937) (lf 123709085556937)) (node (lf 3326217) (lf 936849887898239002) (lf 3326217) (lf 3326217))) (node (node (lf 14027071633) (lf 954873077803057163) (lf 14027071633) (lf 14027071633)) (node (lf 12282388643) (lf 1008922876307046484) (lf 12282388643) (lf 12282388643)) (node (lf 999920078253867162) (lf 8560036922513145774088) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3359031) (lf 7453376409769309945894) (lf 3359031) (lf 3359031))) (node (node (lf 85232590831888008332066826) (lf 1116978477548240924) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12953559201) (lf 1117015860944044084) (lf 12953559201) (lf 12953559201)) (node (lf 15504007331) (lf 828753600296828940) (lf 15504007331) (lf 15504007331)) (node (lf 3457383) (lf 1044949469739221060) (lf 3457383) (lf 3457383)))) (node (node (node (lf 1597603) (lf 15704612904) (lf 1597603) (lf 1597603)) (node (lf 1335331) (lf 126455380754472) (lf 1335331) (lf 1335331)) (node (lf 129206509461699) (lf 8486403099391829803072) (lf 129206509461699) (lf 129206509461699)) (node (lf 1859763) (lf 7453223278585886048278) (lf 1859763) (lf 1859763))) (node (node (lf 7527046286980976582794) (lf 954863185889493046) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 97318390292621) (lf 105564659515444) (lf 97318390292621) (lf 97318390292621)) (node (lf 14295916739) (lf 9150621005030519259220) (lf 14295916739) (lf 14295916739)) (node (lf 3277077) (lf 828759099197227040) (lf 3277077) (lf 3277077))) (node (node (lf 7748434236364146507923) (lf 126457528238091) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12416639143) (lf 112162400288820) (lf 12416639143) (lf 12416639143)) (node (lf 53332690034767) (lf 936823494653018120) (lf 53332690034767) (lf 53332690034767)) (node (lf 3522881) (lf 8191264189316566958122) (lf 3522881) (lf 3522881))) (node (node (lf 15944730714125) (lf 954848888547082268) (lf 15944730714125) (lf 15944730714125)) (node (lf 13624729795) (lf 8265006136212335362102) (lf 13624729795) (lf 13624729795)) (node (lf 108203214782563847118798886) (lf 8191264172823892541452) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3506553))) (node (node (node (lf 10000375941) (lf 119858310889483) (lf 10000375941) (lf 10000375941)) (node (lf 1315073083908046852) (lf 900819985864507432) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 120960239378572) (lf 1053962172457762880) (lf 120960239378572) (lf 120960239378572)) (node (lf 2105565) (lf 8560199059796312801302) (lf 2105565) (lf 2105565))) (node (node (lf 1302673) (lf 112162668757003) (lf 1302673) (lf 1302673)) (node (lf 7449468971) (lf 1035927981396901942) (lf 7449468971) (lf 7449468971)) (node (lf 120960574963860) (lf 5682263782215928414216) (lf 120960574963860) (lf 120960574963860)) (node (lf 3490077) (lf 747687704002871332) (lf 3490077) (lf 3490077))) (node (node (lf 954848892909928580) (lf 1117009263874179083) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1414162721943142426) (lf 900825483422728244) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1827023) (lf 5682263784414951669772) (lf 1827023) (lf 1827023)) (node (lf 3178833) (lf 909823887658270768) (lf 3178833) (lf 3178833))) (node (node (lf 103914386137229) (lf 7379535384781250838556) (lf 103914386137229) (lf 103914386137229)) (node (lf 12027736546106405347334) (lf 8043735279319965663286) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 7047274537) (lf 7305604288900155785236) (lf 7047274537) (lf 7047274537)) (lf 819740903148535836))) (node (node (node (lf 9740205138888510980100) (lf 102263909990452) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 8486322024707295297670) (lf 112163071459368) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 13893198023) (lf 9150539933640156676168) (lf 13893198023) (lf 13893198023)) (node (lf 3187075) (lf 747682205102555162) (lf 3187075) (lf 3187075))) (node (node (lf 3288473613) (lf 900825487919087680) (lf 3288473613) (lf 3288473613)) (node (lf 35737416572945) (lf 1035933478955040832) (lf 35737416572945) (lf 35737416572945)) (node (lf 1549304248486494280) (lf 7674539163777948139528) (lf 1549304248486494280) (lf 1549304248486494280)) (node (lf 3457321) (lf 7453277330577507614758) (lf 3457321) (lf 3457321))) (node (node (lf 10805764233) (lf 1117019159478976523) (lf 10805764233) (lf 10805764233)) (node (lf 1581243) (lf 119860458373172) (lf 1581243) (lf 1581243)) (node (lf 141302345375905) (lf 8559964867118130970636) (lf 141302345375905) (lf 141302345375905)) (node (lf 3391835) (lf 999910180299456586) (lf 3391835) (lf 3391835))) (node (node (lf 1319071) (lf 8043681221830785957916) (lf 1319071) (lf 1319071)) (node (lf 44535120453641) (lf 8043645209526441345082) (lf 44535120453641) (lf 44535120453641)) (node (lf 130857656139946) (lf 7453232284685629177876) (lf 130857656139946) (lf 130857656139946)) (lf 1008892087766876188)))) (node (node (node (node (lf 1204357) (lf 109960223064104) (lf 1204357) (lf 1204357)) (node (lf 123708011454623) (lf 1053968767111708700) (lf 123708011454623) (lf 123708011454623)) (node (lf 127556839325832) (lf 8265123232001670463546) (lf 127556839325832) (lf 127556839325832)) (node (lf 860241) (lf 8560199058696801173524) (lf 860241) (lf 860241))) (node (node (lf 1206980094371930122) (lf 136348770959412) (lf 1206980094371930122) (lf 1206980094371930122)) (node (lf 129204361732267) (lf 128657088217128) (lf 129204361732267) (lf 129204361732267)) (node (lf 1008921229322191048) (lf 1117015866581385312) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 3260685) (lf 7453376403172240179226) (lf 3260685) (lf 3260685))) (node (node (lf 1543675923) (lf 1008916276754251848) (lf 1543675923) (lf 1543675923)) (node (lf 837769598262853778) (lf 1008926174841929818) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 15101305051) (lf 792708305771692040) (lf 15101305051) (lf 15101305051)) (node (lf 3359035) (lf 909818390100131878) (lf 3359035) (lf 3359035))) (node (node (lf 102814874558611) (lf 112161730035740) (lf 102814874558611) (lf 102814874558611)) (node (lf 12953460897) (lf 7084387493895012302902) (lf 12953460897) (lf 12953460897)) (node (lf 1900770) (lf 7453250294686092181516) (lf 1900770) (lf 1900770)) (node (lf 3441009) (lf 936857580050448454) (lf 3441009) (lf 3441009)))) (node (node (node (lf 1409359877) (lf 100067101294603) (lf 1409359877) (lf 1409359877)) (node (lf 11208532131) (lf 102258474123304) (lf 11208532131) (lf 11208532131)) (node (lf 8634004080183119200394) (lf 981896881838440512) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 8121147447) (lf 7453250300183650320406) (lf 8121147447) (lf 8121147447))) (node (node (lf 385041) (lf 1008906381418037302) (lf 385041) (lf 385041)) (node (lf 103915728511117) (lf 119858310889524) (lf 103915728511117) (lf 103915728511117)) (node (lf 1728659) (lf 9150593986731289870426) (lf 1728659) (lf 1728659)) (node (lf 3227927) (lf 1044936279357980704) (lf 3227927) (lf 3227927))) (node (node (lf 46731190509573) (lf 136353133035531) (lf 46731190509573) (lf 46731190509573)) (node (lf 12282388631) (lf 1035927976698888244) (lf 12282388631) (lf 12282388631)) (node (lf 1576312652513886238) (lf 7674737322161552801800) (lf 1576312652513886238) (lf 1576312652513886238)) (node (lf 3227973) (lf 101166881472560) (lf 3227973) (lf 3227973))) (node (node (lf 1279038238836817932) (lf 128653329858588) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 15235375299) (lf 7822320307239519846454) (lf 15235375299) (lf 15235375299)) (node (lf 131407277777063) (lf 5682272796012252938260) (lf 131407277777063) (lf 131407277777063)) (lf 3416479))) (node (node (node (lf 73735) (lf 126455380754443) (lf 73735) (lf 73735)) (node (lf 1368103) (lf 1008906378532012072) (lf 1368103) (lf 1368103)) (node (lf 6376005711) (lf 9150593972437638709312) (lf 6376005711) (lf 6376005711)) (node (lf 17248936159) (lf 8560289131788860375062) (lf 17248936159) (lf 17248936159))) (node (node (lf 1433739) (lf 954865384912748602) (lf 1433739) (lf 1433739)) (node (lf 11879702695) (lf 112162669690938) (lf 11879702695) (lf 11879702695)) (node (lf 14161600663) (lf 7453151213295266594824) (lf 14161600663) (lf 14161600663)) (node (lf 3244321) (lf 7453277329477995986980) (lf 3244321) (lf 3244321))) (node (node (lf 1252030384766599174) (lf 1035947770391609434) (lf 1252030384766599174) (lf 1252030384766599174)) (node (lf 12550824091) (lf 1008911876090232884) (lf 12550824091) (lf 12550824091)) (node (lf 53332690018337) (lf 6272559594774731063308) (lf 53332690018337) (lf 53332690018337)) (node (lf 3342673) (lf 936845485422542896) (lf 3342673) (lf 3342673))) (node (node (lf 8117414157133615939732) (lf 8264979100320919928860) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 13893181639) (lf 9150539923744552026166) (lf 13893181639) (lf 13893181639)) (node (lf 8121032745) (lf 6125039689778361270292) (lf 8121032745) (lf 8121032745)) (lf 837755296490422283))) (node (node (node (lf 13490004101) (lf 13690634251) (lf 13490004101) (lf 13490004101)) (node (lf 26940786663433) (lf 128655745876008) (lf 26940786663433) (lf 26940786663433)) (node (lf 16040714439) (lf 9150566955237920948296) (lf 16040714439) (lf 16040714439)) (node (lf 3260675) (lf 8560036932408750424090) (lf 3260675) (lf 3260675))) (node (node (lf 5435957257) (lf 954868683447631936) (lf 5435957257) (lf 5435957257)) (node (lf 106114751766673) (lf 954873083708735560) (lf 106114751766673) (lf 106114751766673)) (node (lf 50033349713947) (lf 7674566185375712411656) (lf 50033349713947) (lf 50033349713947)) (node (lf 3260715) (lf 101166210383910) (lf 3260715) (lf 3260715))) (node (node (lf 12416458901) (lf 94568469299228) (lf 12416458901) (lf 12416458901)) (node (lf 12550856879) (lf 136353133035572) (lf 12550856879) (lf 12550856879)) (node (lf 9445746397716005126304) (lf 693631312992616460) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3162463) (lf 999913478834339920) (lf 3162463) (lf 3162463))) (node (node (lf 14966579355) (lf 9150485866255372320796) (lf 14966579355) (lf 14966579355)) (node (lf 48933703852101) (lf 918844287629197370) (lf 48933703852101) (lf 48933703852101)) (node (lf 1957999) (lf 7453250299084138692628) (lf 1957999) (lf 1957999)) (lf 128653330571292))))))
set_option maxRecDepth 524288 in
private def p34045 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1b1e3dd86c681330b4407b809920a141ae3d586e704ad1a96080808d2152158c83586a4a247042c1835121868a0c1a88fc09103fe444a88ec17309cd1aae0b2813681a30344355879b0f0a14f288dc06700aa020a88cc6ab01a142a622d90a8a22f105c0415115823211c407751138232444623980ee8dd31ba404e510f85c60c1a35bc79b0d6d44363a1868ca2171b243a25109876610aa883c2d520a1441608c8746a2071d143a8c7bd0ea11d1e04982dd01dd110604a84408d53034435286a90f761eac346874700ee001c1e84445812a1112880c06b05be03ba87fc403091d43f603e90af042d43ee01e809ca1f3036c18350f7a15a1bf233ec0fd08c619f2879d0f301a143d602f83f707ad43ce35490ad00f11abe35780d082bb017c0ae50f1824a055a864d0ad0eb519f614583fd00be19f282ac6a501a11ea682a82688de31efc3d486328133026486486f0a1df017c13d804100e943b602f807720ef41dc346508d81f609fc1688694a0c3017c021840900ed1a5602f86950f0e1bc41338013000a418234ac05f0d2a1b0c84650eb81ae03a4183506d8d7e1b2a33cc3af08ba0064068906d0cf11c063c38700a0e3024c83850e981da129239fc7ab0e7d439e12082c68e9b1cac3a650e587320c1a374c6e901a1438e02c82bb21c3090412e46a78d4e03427ebc0d1091e3f5c35250dfa1820e4a180c10b060143768578210a0fb08fc83e50db80be03cc04c807721b342b434e47a180d61e8214bc08b052d435e14686f70f69435624285648e431efc39050d38d7e1b7a868c79b0dfd433e08a8306a19b1d7c39586a2a1971c04864c7870d41431e0788306a18b042c15e8300a1870b7c183509d811e042c15e909ca1831ec439850bf857a0c1285ec2df04dd42ee38886f78f461bda3d0c2df0f41418e25385668eef418c37e472d8f7e1dda38fc71f0f821cb485cc2f9071d40d681a871e8f631ecc3d846ad8d5a03423b1c7bf0ec542de18783228e0f1be438382fa8d170e3c345871ea16b0c3c19046b38d661ef434750b388ea03ba340c1070d01429e18790a68df70a64068906d0df542c63dd86f88ddb1eac37650af8dbe42b63d58690a13f018c13f909ea15701840ae416380c2058a854c10501a1429e190902906a542963e0871ea1470c84850d03d0c8d427e01f80748d371ef434d509d80b202c2848c08b00c608f484882990dd6426e3de86faa133018c848508383d206d4068809b0dd31a943dd86988d03023c02880b08cef1ba437886770d021a343a59082a12f1aa4068467d81a21a9435486770cfa1a343a39083a10601e284ac7ab0e8d424e37887870e95424611e8268a11f0ecc1ec508d80ea000c0ad508b80aa3f92844c095210f11bc0775085a10a034235fc7ab0d7d421635f87ab0d51058e06886a90cfa1afc0b15083800e0f4a840c7bb0d75419e0309066a0ff01d4827c0d1209e1a3283ec2eb00d60cdc137507b8f361b3282ed05d0dd141e60f7815aa0ef19dc35d815ca0eb1eec37446c98f7a1b22839c09305ce41c612082b28e871eec3a1506f81a21aa433e874707a141b63de86a6a0d719dc834c6db042506ae04881aaa0cf048c832c0d10d52418e33e86bf02b91b06360879b0ddd41860ad807520bf1aec82ec7bb0d19416e36e90598f7a1aca829c09320a53fc604a8ff0a0af1a0437850558de2034434086aca0a70b9c15741af812206ba828c23d04cd06be09681aea09f1eec352504d80d60bac3d0c23f04dd1a1634287a0a097008c01b825ca09302440d75047879e139a807c4f309161774807471d8a5a1342344c6890e3940a6814871ea08b0924125863a844f0dbc29882268d0f13343b386490d0e1eda821c16b068541060528456a07f06440dd501ba0361c7a81ec7af0e1b1efc38646838f621a0c398838ea0771e3c34390398e6a0e4281bcff300711a2e345872ca06b1a2c3968390a0670e4419890318e5a1c5e3e08716a05f08341c8502d896640ae297815309a51c3e38783910d061cc2814c7c10e15409e186902584c60cba3b2c7b30ec91dd63ba87c10da1408e099863aa0431dec3c88726a03f1f043ba501d8eea406e3e087aca0331a0c38d8330a02f1b5480ac7b30e1d089e11380a503c1404e1b7865ca0230b9c15544b1895612c41e280190e761eec33a500f8c8a40362b284a78f621ecc3c6449f893e036c253500b848609041b2500986ca024c12082e70559401e12082b905553f561db8fd4a00b025423b83b708891c1e3dd8706a0070da41b250018cda3ffe1b6865c9a87102c1f98d429ffb1d247fdc79b0d813fe61f38ff78b7618ea7fac0e101ce00e27f9c243048a18ea7f8c47908893fbe24080ee9fdb18d427246558ce219523bfc7bb0efd3fae29484569fd3035407182349fcf2bec1b48bfc9fcb019c20c80829fc715cc7f0c47309493f7e07482349fbb019c08880829fb704541d383069fb3123c3a18fd78f761d5a7eac09508ee10f22bbc5770aea19722b8c5710ada19727e8c4711fa13f4e0338471082a0f9a7e8c41509493f3e2988fcd86e219727e5c5310cb93f2612382aa9f8f14a432e4fc58b8e3ed27e1c12b026a077a7e0c495093a03ba7dfc13503513ef62f184f30c953eee31f86489f7312dc25c80389f6f0c4c1a84fb5848e0b9413b4fb384c60a327d8c48b193d) (ReplayFast.packedGroup 6 0xb3c3738298890b002c76a84851a55454e3ab848ea29b016408482c103a602c2242c48519bd450e22f846121b7351c3328d4a9c2f3fec8554485824208f416782990dfa1afc0bc848519d11b9e11e86fd0dce385a78fc2ef01dd3b560058e3b847a0b3c14c86fd0d7e060c705812102ee12147234e178096095a383ce1f0c4a16bc70d84151c2d12160f790aa8017436c75884850e0e344478181011daa366400581b5007a05d404d8e3b0d3a3c46091915a9dab1c1c688828b1e460a1408082cf1da90e761ce91429dab3c0c76a8df702ea38ec78f91530d1a45348aa80769dab3b548ac8f1f229a00fc09080770d1e41640a384c91e21456678181b1036637dc0ba8e3b02463c7c8a9868d22b2001414c86fd22b71afc0ae5159a2b201dc2068f1ca2b3016408680b101660b042268f110cba101c1ce864d00ee0d2c3468329210241e278bc12b0c751c1e78187070302002a3e5c34d05370e341c5400b859e04046cc81b522a207a40458df705360484022809b0d3a1a6434f86b50d8e42c43708147028a065c14c8213095642d4005870b0e9e407c29b85008e0f023c0838f16890b436c75884850e0e3442384c09b22ae1a72383c7cb1e050bee167808b05f61c1c384800522af42b403a47cb82021f2c6fb81751c76454c346807522ab010c7885153824644fe840815ca1ef103478f4f2584760104790c29921ee01d23e5c05f020207a4167808b0366048401f80750d1a1a4c363874f0dc2065c10985371e42199430b8f24890b436c758810103d20b3c045913f1b3206d4781817b030238ec6fb81db00c201143e5809b1e2e1a6434f811301021d3c3708f1d131212141095151808e08ec865c09b21960a6289fceb1011e041c7818f17820207a4167808b02f638ec0308123227e3b5488d8f1720c944fe167823b225b1ddc14c4f179e2e0814790845f2259436e89f8d9901ee436c688803d1e0605e40bf8e3b1bee07bc09181b701361a748a7c6bf215544fe89f914b1bee3c0c1948339030638ec68880fd007e41e47fd869300ee3c7c8a6c4071e21452e0bf8f02a29307c43a7514780ea451682f9078a27f436c688913f050a0a2c76a8f031e460e6c8a381d303aa45128a3c39b00b204240fb80b1016608d41608529228b19748a1c64d069544fe89f8f02a28319a4328513fa1b6344407e913f02fe37da89fc179222e38ea89ec66b0a96199a88bc03f024207bc88ac07522131a3487fd081215543f619790fb8e2e1c2a86dc1831e0542460bd8e3ea11f105c88d508d8d1e1a6c04d50838aee129282ad09b05313fe68838d438dde3fec83c47c1a1260f4a3dfc05f21f91c1e16787068133021c04c46e9810e1ba23d4c0630f5112c607a9082895f12bc25847bd80da3fe233ec08d0cf919de03286768f7703fc87f47b3811a44223d5c465211d1e9e04390da8f4701b488b479d80da44520aec1eb02b91e6e0f5908c8f2f021c87d479585aa42423c8c05b04b91e3e2068d4280f3017c03c407580be01d203dc05f00f501de02f807680fb017c03e419581120652133c06304cd0276043809c8533022c14c41978112065a0ccc08903310f5603283d487a701941e94427811a109a1e8c06507a10f6603283d887af01941eb426b80c609aa134c06304d1057e030815e82c301840b0415b80c2056a214c08d0851026e043809a813f021c04f442b811a10aa3c4c7b30f291c6e3d9871a8deb1ecc37a46d38f7e1b4a33dc7ab0cf51dbe3d5876e8dcf1eac37346b58f561ad23a7c7bb20a919d63dd86748e731eec3a742db8e720b6a39bc7390e6d1ca639c87288e2b1ce438a46d98e721b623c3c7910f1d1dee3c8877a8ecf1e443b346d78f221b5a3c2c7a30f2d18ce3e086328e571cac3c447738e561dca3afc72b0ebd1d0639587408ee31e1c3ce473d8f361e12382c79b0ee11b863cd86e08dcb1ef439e467f8f7a1b92319c7a70c650b6e38282da803319fc00c467b8cf6006233ac6750031437607d805f21b9441e0319106a0f3048c0309078a26b07a489a50bd80d642f2808c0932021401e04990069fa3044c7e84fe3822e3f8a21ec095087902d604780b49f8b01ac7e2426f80d609ba21fc095087d110e04a844284ef01ac13b427380d609ca138c06b04e109d603582748567024c15942ab81260aaa156c09305590abe04982ae9f93024c7e442b181260ac21f3c06d07cd02ce04780b28163023c05840b7811e02da041c06701053efe0488fbe835302440d441a78122069a0d6c09103593f7602a8fdca117044c8454fb580d63ed289dc66b0cb944e617790b29e2f019c22c80ef05de3c94230846b1e2d1c1e38382988df3040411e808905a21be286ed0dd00e944de66f81b719a50a6e0458d991bee04840db829aa26b022409081b3032943f62b1840d21f9427e2cc80388d231a443d5870905f51be684f868d0f761be414c41dd81fa427a0edc1dd0cb6076a835d06b0df944ce89981b5036635a2899cd91036e379a898c5371eed44be339836d1f8d0a6e14d8194a25b11a478bcf1d082a3c5a895c1831e5d44960459124a25306046ec512783063a523bbc0610eed1aee09181ef0d1a1eec35d815ca0ef048c366c1ef01fa018c83b909e85371b343cd86ff0535449637e8298a1a3434436650a9822e1282828cf4104fe34aa3aac72b0ea9)) (q (ReplayFast.packedGroup 6 0x1d3470e4d3da1b608f403182cf0eee38b413f8cf51a8a12140f481051a7938b686d823d00c61ddc17d81011c5a0bec86d8e211f5205d40f48101047a018c1678299090e1bf47888e529f5307a4080823d00c6121c37c8e1a85f7436c3bb82fb19ea45bc7354e2d99ea3a847ce8dd902ea38b40f584869f3b08f41679170890f0b3c04582990dfa426c85686a7090e01f270ec079000e0f423bbc10700a238743bb8ef71d223cac031823d0112060c75c81811c063d5c0d9812101063d3420a804d09921adc7a847778eee3a240c18eb503d206040bd8dff1e6a38fc0d981211c3d3e462af82131cab434c8554e1f9caa3cc26f3c6f30e9a0f523bbc2cf21b608f46f381831cd606040bd8dd91c5a047c14c81eb0eed379e86d823d00c6022c70e8051020e01bc2428e210502020c0c08419082a387c7d48f911f3a06cc6f350db801639e270ec10700ce023c70e8ef71d223cac7aa806305aa022474f818303023ae47018f5703d2040c86d4e9f88be3a7c1028f589d3f116423080ef05de3d7270ec10700ce023c70e8eed1d123ccc03182d10112041474f818303023ad46ff8f3503d2436e0d985630e9e41a274fc45f1d3e081479b4e9f88b2118407782ef1e75387602881071c3a39e47508063047a020c0c1817b1cd638b40f58105059e022c14c909b0c4a1a9c753845d082e3a7a70ec2cf0116041c033808f00161214031823d020206040bd829903d21bf437f909b0d7e41ec3708e1d0d4d41462429051001541b62648146a0a304040f4823d00c60b3c045879505321bfc84d907b0dc21a9c7058601036604847bd8213032e19948984fab8912084a7d3d00b04b93e960d881569c43002c2428e2103d206040ba8ce91d9b048c6a5c23d059e44b269ec08f011634f437d4d4781161bea69ec45908be11742308d471a7a352c102806d1e3d38860f4823d059e3884083810d19be35140d9812122ee3b32710c101047a018c167808b1c42337c0d981210ddb396414c463384261b7c35a86ed0cf642642c386329e4342ac83681969cb307a437e86ff21361afc83d86e10d4e065c10985371a8e19946a5846b215634f42708ce89caf0b3c04582992136450c3534e21811e08f4167817b1c420a6272ac04d0992051c87f86b09c43019c08081e900c60b3c04586fd0dfe426c35f86ed20f61b84353909908b2387471081b30242084c0cb85370dce395c10290ab1ca9395e03380ef05de42ac71b8e59211616b472b4e21a2ba371270ec1e91c3a06cc0908213032e14dc71082051f4a158c7d34e2188b203bc1778e2108c2158c7d54e21a156394a70ec4591c36117c2308e1d1c42081478f4ecd81ae036408081e900c60b3c0458ecd07160e3410886db0e9e187422f90da9d9b0ca419c8ff919d10a6e194829a9bcf013426481210d6f0ebc0a386b700311216005823d059e0bec13f84851bce364467e8ebd01ee0a6438086a1030245526f3c28104fe09e411e8de702fa05fc8284de7859e379c6d38e0b01ee06dc761c0452195379e16782990e021a84761810501ee379c6698d95211636e2761c18322b5379e0c18d44890b0a0413f8279047a018c167808b090a33f47558ebd1d9a041c0288083030205ec84584171bce38cc7648ec31d8e04840f78f20890b1214084828104f208f403182cf011641447718f7900a205f40bb80832116382c72384171ee63d8c09081ef1eda3c86082804d0cf112160bf827f047a060c0bc8ce919be0484167829903de1dda17dc00b047a0b3c24280fd05f63c846c882990e021a843cb4db788be11848bd8db6a30301d401e8da6a2ff08f483a90b104ce0a5c1949175869a0e2a790c2fb090a03f4005823d059e45d40bf8da7007a3c828bec73d0a8545ee3328dbaa2eb1214709800a85f70bec00591751d7a0b3c0ba8e3303de45e6091823d225945de1a690d1832a434414b517585f61214005823d059e45c46f351739d92118422f8ecf0cca3b2a17dc48505f6002a83bd0ad00f10bee0fb80fd047a0b3c83b914d22de45cc0e882fb05320e3437e90ad00fa04247ba9165081a3dca8b9d16f047a0b3c7059171a2da0772319c1450c66051a8b7c17f1c2708f41678e1322db1a348b5d0b1053141de8b48ee322d205fc0bc8def20ee38da709c0fd03ba01d40218e12a2d303f41678f248c6742d425686330e15459e1c5915985de199a835cfa90b5e3e6a71dc3af07a5121624280bd001641ac67e823d059e0a6437e8ebd0d7e06040bd8de71c7638ca835c00b22b241aa8b2c577046941ae11e916520d6337a8b2c2cf05321bf435f80bd024234ac0bc90ab19d145660be91590015458e7bc865d0b5a45863308f7aa2b308f416782990dfa1afc05e81770306382c7238e3b824242aa242c00b047a0b3c2428e3b19fa0a6438086a122b245566c8913322aa379a71dc23d059e38ec14c86fd0e021afc350915b02e233a48afc1ef22bb048c855515b99a644dc8aa8cde9c7705f471d5155808a026a242c48522aa33f48acc1811d7945560be906b82fe34aa242c00b090a33f411e81071bce023c16786e71d5641ac82a9158a0d7019c11e8063059e022c3ca829920d61c048aa515980c6022c0f382050d4e3b2c22f84691d923b1c20a911aa2ab1ab40f78e3302f63af2835c4590c0203bc1778ece9dab41ac14c46e7847a) (ReplayFast.packedGroup 6 0x36be0058f031b4304446a5c3991a470b8418347bf85c20814889479585c2044485f4701840a121237cc23b1da91b362c985fa853712cc38e421184220a6c83c46a18ac6123a01dc3af07a1002e01d800b1e8119e6100806922711806109809b0d361b72005c03b00163cba243c33f0c7512161778fee869f16342fd42fb8d6a1a72005c03b1d2a002c11e82d105f60a6438086a101ee12140da809e85f700ec74a803b1b4e1214005803b05f634ac0f48679069e09fc08082d11c8e080424380d90d99121e100827f22d23b8c02b8101047a022c1688063090e3dcc7108601016206c40eb8f630086437403a838d0d1a1a4c83a874f22fe1b8484c845905de084c8b18f7b0ab611ac25284131ed9180611e808b05a2018c72682990f2a426c353860122c1121e08084868d9b04347b987bf1ee919e637c8e0a85f719e417d8003090a002c01d86cd03d2352a17dc03b05f601347b14679807619e4366800b069e121233cc051020e12140f48101001608f404582d100c600ec82882fb050204840418f790832105c7b98f630cf23db2366c1731c8d0d3e0f48ecc85f7382c01dc2fb00763bdc7488f2b1b420b5411e86cd1d7206d41a7832d1a4536563638196869f06046d08ef705aa3a4475c81b501ea454470180451dee0b540f4823d024243441a7916b1e211b367958e911b42060c69186cd02fe380a366c2d5047a06dc196c03d01e6432a01dc2fb00160b44366810100763a246c1823d05321bf4856832d19ea09fc384c03d00e90cb61688e891b0608f4894810103723b0a01dc03b065a367c01e81b504fe040438446ed861e0d42196c2d1047a1bb401e832c8ddb09fc08086f91ad205d46ba81230dda010c6d746ed9ca601d201dc03b1a321bb48484d3da16a40a41a846ed8076367c0da8d19030237fc373cf35024607a470f463382ea35a2195c329071500ee11e810105a200ec13c828106561b9c3768633036a1dde14c87010d42027a383c1131fc91b9e168823d04f20a04195800303d244b235bc52d09a50cae080832d19a636e46ca8633211636cc0f48207024636d42b18e55030244cc109403b847a040410382d100c60cac37386ed00761ada376ccd319d201140ba8cde8d6f060435b80450c651b9e195823d05a20cb4669863382f635d2195c23d0202081c168806306561bb43bb803b8302044c01d8fe505a244cc31986e7008a1e54383911b1bdd1b9e3738d688ddb048c044810119a606d43764777830208f416880630d6e0114373c04d1b5d1ade103913303d202240808e1b05321bfc84d86e11f561a9a319d151009635a2195c123047a022410382d100c60cb4669818122660cac6b481130dce365488d84151b5e36d46d884c90d6d0cb608081b521950cae7fc832d0656048c11e81e90112040410382d100c644cc86890cb1b6635a43738db50ac618ca366c00b05a20bec3668e891b0639ac11e80f705321c0435081830f2e33d2366c00b05f612146cf8eb50306346413f80f70d9a05e471f46cd807a01d4256c68d073b42048af400b9cf2002c77642fb811e1ddc17d8ef71d223cac6918063047a0b5404486cd1d7207a407d839d1eaa0434256827b1a7a384c7218069040205d47018121036643441a78f110e9e116407782ef1eba11b42358f5909c23d42709c12301f607a470990ec9e231ac436d814504223b7e1908e9f8e1a3966397838e895b043407d81e901120b5411e8063011e34f403a868d0d1e1b1c83a90b10e9e41648839099052e116418986411cb2390c1988069040205d438c80ef1c061cb417781210366051c7ae8675032e12b423685009cb3048c88a4d3d80863d321cec0fb03d234f472181751c0600fc0d9839d00ee1a4c3708f571caf158c1094d3d85aa45e2366ce9101123cac16a823d00c607dc084839b02f205fc7218e0303de048c01f86cd1cae09ec1418edf1eb645348b281b121a20d3472c8d3d01da11c423a838b1ea23d7419485b30d8342ac360826a9cb3104c7a88f4d075e42ac7fd80189caf07bc0918e13221201ea709cf57080e3d3269ec10921051b3608482d500c6023c7aa80ff0d9a01dc346874f1d3e11740368f508d9b3d541cec40d1ead0bee3bb82fb1dda3a2468c806305a209fc07e86cd1bfe015c0ba8e3f03de048c0bf8eb50f360ca469e8f33021a38846a48ed91c263ce41ce8e4d0162075c32e4e1382ea38fc07e827f221201f42088f349a9344248774d3d82ea38fc74481ef011234f4230845f1e76199479b4d3d8e9e1a3403e8d07881a3cd2366c0fd1d1202241688063024200fc3668eb503d206cc0ee868d0d1e1a4c363874f20b21b8489a8197028a051c109830f06a212ac29b87270ef61402366ce89024205e43668e3e85f71ddc04582cf21b6018c11e8d3d021a0bec13c827f0502341c67a8d4900b212140808e131c420a6467a817519d2048c02c86fd0d7e41e4194839d1c9a02c40d88e589c9b0b0432e4e21821a076422680b29c270b3c67a8cdf03660484080808b0dd90bee86d877705f6384c67a8f9d1c9a3762709c2fb21b638847098e4d82ea040411e82cf05321bf485686bf00ea000c021815d1c9938b610381849a7b436c11e80630eee34f407881091c5a09fc67a8d4519fa07a472b47bf8f7e10341c6807d22fe1a32729d13f0d1938763a786af0d1a))) (q (q (ReplayFast.packedGroup 6 0x23a44498ea1861e0d5a74ac2410559394e0448087041a06f2723c47b0c29390e25585069c6f018c3a5909520ae425c00782689c67023c08480ee9c3f0c7c709c01f04b9089e298822706de03bc04781e09c17148c28d4e03822e394a6ffc3d3221a01e26fbc1f9022e44426ecc0610f563ff40ad4dc58b2617d26ddc0f700921ba26dbc52b03c936d602183f107a636ce88680769b6336c47a984071e9536c61f883fb1e9d36be6dd85b31b61369e02880b29b2312ec28a4d4b83f604b40d345818a1e3efa2bdc5810cae15ea6a4c4b31fe534ae25d851f0a8e145268cc12703ea070c0d34d1181f2012404e4cfd834e06ac09a851499eb04641824ce99fe61e4266fc59b213d334e2e1863a8f2b14bc32e43a98cde1972196c54b0af108461dd83b90c75002e0058211065a1e5468c80fb01fe3ad41d48f328f2b0cb410880bd0f2a334c0c08f2e99a73ad47448dff024206cc797817b1c7e387c79a4795865a44aa1d4c39f05c23512196c211065a002c07f80fb07523b2475e877785c20e646a243a981e2384a1d2c3a9074a197237fc47107cd0cb610880f11a22002c1968cf50dfe360c07a8f2a8dff37dc3ca8e7100a203c48938e6b02063a8437f827d1fca3a9a37fc7951ce2376402587951ce202fc37c432d84223444196800a8dcf12cc268432d865a1b9c695817519d2048c11e80bd0dfd1b9e0b980bf017a0604761432d847a02fc373832d226e334c07a8cfd1b5e3c72196c32d0eee369c07a8ebc8eef0cb40bb8da71c8636bc72346e78dce337c69580bf017a048411e877719d21bfe8a780bf22491b9e04782e1047a030405e80bf01e2019c0288e13065a3af404183e9030e080437387bf0f3a10647bb8e0b060e06cc14c838d0dfa1bfc84a86e1042a157c7cd906b07ad1b9e75e81031ee50cb61cc82e1218d0846688800b04220cb43738f2e9a0f12ac28046e785c23a241cc8d4904f63b648628d451b3e3ccc01e8d4b1bfe1b9c68387a69aeb1a7c04d4d4b9a9209ec76c839905c243146cf8d451e663a240db8ecd1e6135267448d4b1bfe35246cf803d00ea1a3c34d86e7013535266ff81751c7e048c0f7839905c243146a48ed89a9700fc03a868d0d8e3a2488b8e3f02f23b5475a834d22691b9e0da817f1d6918ce11c90ef20ba099a196c2111d12002c68c8f2f030237fc79b8eb5036605ec3738e3e84233444005823d05aa0844170832d0c66360c01e8e9507323d346a2c119060d18ce19682e10c6609ec7388e9507324312319c32d1d2a0b841cc90c51ce20b54792432d85c235140f4832d1d7a0454701432d9a8a07a40f7863304f6352c16a823d1aea3644719832c9aeb35140f481ef0c6609ec6a58179047a0b546ba8f41065a06dc6e24d4b9a963b8c6da8ebc8c6735140f881e905aa36cc3198eb11b223b2c01e80750d1a41d484c86651d9e16cc2708ec68c6736cc3198d4503ce0b8416a839f1eb536ce3198d451b663d44085808f03e207a406681e705c20b547588ecb00d23d6424287bf08fa3b3c7648ec70b660fdc33b90989b6707a40f382e105aa43bc346917f073e3af2319cd4503de07a40f382e105aa0e648bf868d21de01d401e803f1a9618cc6ba4d4b87320b848628e3702f23aaa6a2c2d5047a018c7ab8d4b1b4e36cc08a8d449b670b84183839f1a8b351475e4d4b9a8e352c08c8db31a8a046408a91729b6736dc6d94f5d88be1d3a7add17f0d1a46027abc2d51eae1a3411e916a9eb301a410080ee9eaf042c17090ef22460e6485f8ee29eab0b848914f519b6a3b8a7a6cf4d1d4210347514f4da2da01da766c03d08063ae2719d1331d9a35d40da8e329d9b05d47668da69e8305fc7234f3ba0620e3a6a2c1b506590846688800b0422351467a4f378222384a6a2c11105c235141834f2b9c2639aa6a2c3991d29084616a823d0422035c088810b022a04646698cfd1a8a06d40f48f2b19d234ac0ba8ed519be0d3409090d09e5707a417082d5047a022c031812321a20d34795838b065241e47fd914322313cae1cc8d2a8df70e641c5421184221bea78ecce91a561dde0ba8ed519be0d3414b86ff20f644d40bc8cfc8df7352c695421185c21bec04b8e13042208040bd877702e6076c78e81e91d793c7616a8067047a022c031834f05321ffc84d80ef08b21a9a3bbc17b1d99084670982d5047a3ac43bb8ecd0422081472381231d7a3dd47c88f769e23420483442119c2608f416a8eb10eee3b3472382e105aa08f409190d1069a3af414c86fd0dfe1afc37082109def16342cf4ecd836a3af23bbc097030244cc3bb4e43836e05f470546fb85aa08f47218ecd0df636440f48173226635a409090d1069a369c76ac20105c20e6419c838a8df7080417082d5047a018c0bd8ebd03d21bea766cd4b1d620b54761c23d05321bf435f915d1c8d3ac60f481ef1c65390e0bb8e429b5f07dc1cf82e105aa08f40f7812321a20d341c583291b5e41e2721c1f705c2060c72382d5047a018c0f78da70df7019c045808f01de116437d4df783023a526d7d0550d7934460058e791b5e34447218d99007a0b846fb8eb1060e046478e90f70f4d3ae684680769d630e647814df7836a06dc758914b1bed394e2b982349c87002c08582e121ca3c0a709c2e11c070e7c1834def840a0e2a6dcc52d0cb936d61cf82e12189) (ReplayFast.packedGroup 6 0x21942fd85f90c6a1614332851d01be00bc13780950122024c005863f06261fdc38c87210de20d4c27f885891631a1c3ed88810626196c0ac80df01a602540478093060a0b24129834f0fee1c6438683211131220604a8093069e232a3fbc63f06611f6e458868702b222044b687db11760c4c89987f7117e18fc89c48b78e421c623edc0dd01be0e2c3ed87f78ce608c447947db910225b4012868702b2023c048894702f21f6c3fb88b71b511fde0ac896d20661f6a3f6c19102b240623edc7db0fee1fb4277863f062644e24a3c88112da0094343914b0fb622dc0c88946a29725b48a5903382b240ca4a3c08f0122251c6ed514b8c7e0c4c3fb87ed0faa12ac2778fbb0f5e1c3437890b52287161489fc2530b4944e6198864921f71a243dc50d99fba0eaa819c63f0626064480cc35320321c8a4a3ce6d037236124a0c02d003a055a479c54b0af9238e25284529163025404884bb0a3522060168025003a1b9c0ab4819807a089e03b90d90f2d009640c80dd0d0e056407080df004a023c048838b0446089c0ed81391162220431f83130646236687d8330917f251c2778958916f22dc27788be914718fc18990329033236440c865906e2228a46cc08f012205e40ba81da914719444354819811e0244451817102f220640f148a3811e02440ed81e102ea206632b85310ca22502343c08f012220643f088d902ea05c434388f30ca2195c32c81e08d0f20643f088d902e204e481688df1146023c048863f22720784292852b11c6239c25584ef0d0d44e640c87e101ba037c1b7838a91b320643f088d906e2211a46cc08f0122078c29888d8a26b050443b4819914644d4899913711e618fc0ac88190bbe191c3d6871706620c3443b51378ce2194289ac0dd01be44d44798349071544d6451863f10ee0c340ba817b02f2037c017881904de44e489a8cd9064644dc6ef5139903221dc0479139036606d41918ccd226e357289cc81910ee44e489ac141226944e60488cd70646373489bc71505061ee43234d93836e364a89acecd11bd44ce06e80df0715383625d85530a3936a67068e99036e36a2898c2e5048e09c2896c2df225144ae126824f0c7544a611f8270a24f046425151258b660f5a88bc08d08ca1d3a88ac55d0a85444e0fe8361034d441e08a90ff83ee03ba87bc11521db07e40774f679ece100c7be50e585ba0ad486ec2410555436e0fb82e1073e0e2a869c4ab0a0543461ee8038a18b01a486250cba10a03bc04883649b6736cc1e850c789f21dcc34b50c580da13a285fc47f0ccd427e08b81091ad5424627e842aa11b0b841c5506d809a41b2842c09305ce03ba841c23d053141ee2fb9004a0f30bac13741d383a61972359c40709921acc03b506b82660d7c2a99048a0d3047c0918d568d671acc0a350658a96139282ec133209141563978390a0a30184832500783de453c36581949ff308ec14b4fef8cd6199a7f2c2ff06da029c1634fab859e08ec14c4fa988d616ac1e94f9d81da036c138802101053cc623b8f3082c307ac84281609f3707f41b082e707153e461b090108613042c05a4303861203641814f77a02a1cc27bac531015e07927b6c3ab0f7e160a7b1c52b0af93d6e338865c9eaf149c2684f518bd2193a7a6c97509a13d0625a84d09e6f0ba48034f35821a128a799c67106921942798c3b707cd3cbe08680b49e57148425a84d69dc705ac2754ecd89661352758c6730af125d631a859e92db12cc269495d8e46405485b494f854a400a49bc58d0be9241e29184350a29230e3c58564912705ac272485f8ef21d9426647f98f5e19223c6c78b0f1a1d8c3d884cd0c521922114c937045219b4483866b12da230c39386d71ca61fe432b885f12ea02bc449895d086a1152449c22911861c9c3bd8723202a195c044808d1dc6141c7218631129e135c09c8323112525de2c8858f0071230e46189770aa625724bbc2291186197c044808b1dc6217c4ba858d0c7617dc18582a51d61230e114866912ee19ac4b68089011a3b344ae8f2b129e390c27787790f62230a795cecd12ba3b8c1148f258cae1342474c4330071230e114866912ee3eec4618f25070223a2792c08901160d5c78ec62b0c913b8e114866b12da19a44bb866d120e196432b8089011a12a428387790efa1cb43b286d90f16394c3fc893710be02bc76c84b3129d3b6627784cd0272079422b8ecf840e120c2b54ecd92ea12ec11486570a2a10d449b4ecb83463aae25d85169d4f17fc3334229926e08a43be87291d5625b4294885f0cba022404583691d4d3b1e1b4865c9d6b43041c847c785de1852114ceab12da3ad4763895d045224da216c141037d08a6755896d0a92199c1778229086a10b430a42299d5625b42a4866705de1f1c042851904521854764c4750af108a60fe866705de183432e80ef06b6126c67e82290afd3b1e755896d1d6a02240468e430a0e253c25484d09d6b0224046851f0a4e3b1a755c089011a3ad475587270ef63b22755ceb51d561fe429889369d573ad4044808d1d56241c72986d1203e3b2649b85230a5a3b1e4ae8e43129d3ad676388e91d6a1fe4044808b10be40044498907061e394c1ab90a50da13b1e32e836910bd3b0e15285f69d7b1dec2824eb58cba0dc442f4eb186ae23a2755c08901160d541bb88e89d4f)) (q (ReplayFast.packedGroup 6 0xfa407380d500ce252427891a31a720fac8d051a3a33e1e3c4b8894909e246641f883f7234546668cf878f12e20fa407380d500da019c8cd894909e235047c68403233146b63a490951ff6425c00690aaa33f156c8cf51a1894a35328cfd19f07d2039c06a84a5234146ae2c585a0a35318d427351a189161e3c03391a11a99469e2f591a58b161692258c0890961467e8cf83fb07e2122c8d1c3e901ce03542528f92a33f122c1f4878f233e468627984ed233625528cfc0e701aa01b48ccc4a51f3d3d9638683269cd30fc47b242fb83720bea6c7d1991cd206dc6c75199837206cc6c046b789661ada833c4350be9372e057845699df07bc8334cd78f5e1c341904cd19b96192a667cccf19b233340da8cd6999f333c66881b719dd333e0dc81b3199d0bee04d82fb028d465e7568d289bff005c0028dfea313010c03b8f61878e1b943474ead87ee100c7b04d138d1a1d0c1e8478f8f1e344c8a08349068e19a43278ead105617a4245881e9d5b01b40359189232e0fdc7568f1aa32f01ac0338ead1a29462607280d500d63ab42f488f5060e0be477d478fa3423ccc3c78f19868e45023c7cd13090601b40338f190f1d212e1868ede8f1f212c3c78d12a30b1c343978ef985f20e4a3c7c06d00ce3ab43c788a904c6461c4914ead8bca462424591989097344c241806d00ce3c6477c80e501aa01ac47a891f0ac619a418382f912263ab47f48fcf109536d61d78db49e3317a42104ed39da60a1477a4ef980da01ac03383f3081a343a689d1411e6619a43278347230a46848cf80e501aa01b40358067232e17a46898f19060e0fec77c82f911e94686334864f105646842f4881ea34313b48cd8826a33f46248cf85e5233213b48cd894ca33f16a4131919909da466c45951898bca17a48c45185a18a19a43278f330bd246128cec27904f634928c2c6690c9e039c07280d500da01ac0338307094a35347938f9f1ebe09fc3328faf0b6646128cbc0e701aa465a8cdc06d00d212cc2735199917a098c4b551978bd212928cac6e50789464e45e896b04c620aa7bac3711ee946463868322a31f19a4327518d8a4a1972704ce0919ba0a0c6f9518b927642da76dc27f04f63b6a8c4c8a904c6248a8c3c06d00d6162c2e651858bca20c28c1c6930e920fdc1e8800700ed460616887a88cef19dc134517ba0620e428bcc52503c945de1d783ed07a145ce11c917185b209a28b7c75322db1cfc1e35077891e41dc3ad51699fea0f9a8b1c47f07cd45862c985fca2bb1704894515b824206dc0cb450f8a1e41228aad04504dd453e1b58fca833313f40cc514d897a0efc31d513785aa09aa790c1ef024606cc7905133820e020a7ffceb50c953cde119849b0afd3b5623d85ed077e10fa706c06b04e200bc0774de18eea06f26e9c63d0c89251e259863a928319cc7ff48ed8c5218ac4a348c583ee421245dc58d069e3cdc2fa48718b16210242ec58d053e17da42ac371015e0b1a366c09501261b3232acd0b1dfe0fc478044ff89fe44dc32a883d04620db404a808f01260d3c16382c905e2094c4be88c50c8e1ebc3da870d0dee42d443888951f662032419c5df0baa20ca428c58b108f0f842e64655812a024c32a85df069e20da32ac4ff0ba61954343483d812a024c1a788ec8463211c118883d10d521062f3859e907b19c427f86509013125c2c147cf812a024c1a744538a62114a118c4ff1082202442a88bb0f9e0c4c31f808f005a0074048885110ba20f40ab81410462233e6f08dd3036a358a42cc51f1c19214604a809309de19243d7885110b21bc42c285fb10c9216604a8091095212ac7058858917718fc1b78dbf10ba22ec25589410a4a216245dc4ef011e024432487af0ec6133409c81e30a622142404c08f0122233c42c880922aa22ec42083130c7e064476a4dcb8f5e1c3485b48bb8f9e0dbc89944ff86921a1c8a7914d1082037c017826f0732456c27f88ba9283025404884a90956146c42c48bb812a023c22a885089ff0c4c31f84ff22aa215227fc7cf101200740178091098a25048ae84ef10ba08c427f825d107a06440a088bb1ba209e46e5515d907a050419187150f7219222b3c78d0acd456e420863f06de36fc89c885d10aa13bc32487af0ec6088c047809103c2076c29281391b5221628aac52d10a145460478093058d453e423914d86da023c0498399058d452e1868322a273023c048852f2267054c0f14dbf86de023c0488dbea067149c4b64ed59daa0d4a462c63f0c7a231280cc7b91b813b5639187b11b81383604a80910a9214626e0c5df0c8d36fe295822b03c136a625584cc919f02540488521119d34ae6df8d55036a37024a3c4cd064624ee38a8768919f12d428d47ed803a1f6e017825c8d0f0254049834f12f9009604780930591002e04780930d0e009400591330fb61fb476a8349113e20144b48191214e094c162886a8fdb44cc3438025001619b43ed9137100a233c4b4831303220d4c393877b0fda18a4320850312f214d4333860712f91fb63438025001644cc89b8805119e0c4c3ed87ed12d122fe18382c49177023c0488e611b9a06e46bc48b1858e037c06983069103162c31d47f7812a024c1a7893a8fb702540488e0c89ff025442c8d2b10b9002e3ed86871102196c0ac8095011e024c04888b1058e) (q (ReplayFast.packedGroup 6 0x2db42788b82a61b13cc61848e397b213c45e140e7811e025406980e111c500ae06a80e70056129422751f1806e008c2c791f0a6171104984c47908f64bda983c5dd0bbe290a982c5dd16d94c0e336865ca6030dac97e8039033e4bba97fc5611ebd4bf618d831d00714bee11081e5020e061295ed2bd08a94bd622a810d09494b8e0a3905b042540262ee864a9e7b17943294e479fe6097230bc4ab254d0efe97a83bf1652391c58d8b2f259e26a21dfd2f506d60efc29281a30a2e18d431c90090b490efe59483771c8e2c6c5978af909de4a1c0a18617088a0efc2cf85a50ba6094c941830d07022b6230bc0ed08de11ec971838115b23eec3d786830e1a0be417a86170c464b4c37c8f3ca5eb3d0497a52f98636164431d4f418a423d02723cf471c8d4bde33486669c8f19a433383831c8d4bd680284b309c54bce02b80b0a5e304e479552ef86ca0b9c15650c1841a4302976c40b080a0fe47c55063a0c61922975c315128d4ba629084b500b6135a971d2e305594b9e3418646a5ab0bc496a52e5877a138a820c53120814b8e2c892648ff30c3437887f8a5c3008485e52df879e16d259fc63d167d4b76323864b0c7a4b6e2778b92a5b313c427789f8a5af144c31d4cd799ae3eea96ac20707254b4e1868320a5a304e494352cf89de4b360a09286a597016405952c985e20b0a963c4ef250f23b494352c584a60c82961c3b708ee10fa80ed01d1c854b0680181fd0351335e1868cd6a57f11bc252529381b2036c9494eb785f23ada95ec44508de115a253c4a70c894aee80e8506a57300d422252b786da3d6a95ac20d091615aa494c949125123d64a488f4924f252449352b3a34e169a958d02106ad4abe16e82b2a55b03a4075929291871cb446152ab8226020a954c18f1d414a9e2778ed90c954a96277864aa53f1264077402b80564a7a951c4bd0071437e86f8648a543086c077529f81ce111294ec3bf08893b6629887af0f6e1d8c3c38ed8a53719b433352998b161742814d0290dd94a5e23d82e925253a660c88e98a52b0efc2cf5293856600dc2225291897e00e2947c16b09d14a3627784f11905374e2ea8dd2a5171774322528983f604b40d452878c92493e3d7870d0ec6493a942c11709494a0e66b864aa50311ec93fd14d08893d1e2f291c49d6f3d0c75b85611e8d3d967b287aea4e70504939527d80720c7493dc4bf0c7549e631a86aaa4ef05b493ac4bf026d49ce1069271a2963dde7bb8392a1830e4c86086469ecf3d9c697526fa02a1de2936c2ff059549ae2b584a70c9549a675090292169499e3118392a4cb09042d25263892e15e2930ceb51f75497e12d85a4a4bb07d4077525ba02a452a0b0c06102c121f64a4887ca4b30b7418347e792921f9a48ac9491229495e12382e50565495606c80d7056600cc0d35253824e055a928c1f50469493e26686310645493627684ef16e541de07f9076a49703d4300409980c602628e5c0f52395460e07f9182a49312ec449524781f6084a88ac45f22294916102906a9bb307cc6ec4485811e12128e7c121239d011e023809c833307c40cc4f63844a3d8a892c46b2249490e07c809aa20f0b8488352418cd623ca803c123200d1ece23187b28f5701943d55237807a1e9a19ac525246d09261248334a40b116c902523f83fe47ca8ebc04523ad372e2988dca9fb70b8c7ed4ecb8a4a3b2a701c1f91c051e8e08887a28f2f03cc3cb523d8b6608a2287c1ff0a1d48ee3378650a2670144899458183fe1602710c0571c413f261728fc8a47316cc33b52378346146291ac5170c720d92919c08901163a82918c2e901dd48be2ea8646a45b1794327522b847e09ba914c2df04e91aa63548001002236ca19ac33504e5489e11f8272a44b084437f522380220f42910c58d0b41487e07e8676a43b18e41a1521ba0be01da90cc3af07a9485e08680b69bff11ec17485f10c2919de6ff8676a26f08f489b52158976154c27152138aa63aaa6c9c05b02ad36166c28d931cd9134e29384d2a42317542ef8a86a41f0444183520d86ca0ad4804450f826a143a242c067020e1212905c051083244ca6d3c1071b4d482625a8516a40f165c01c5205876210aa901c5bd22c5476e09a851320913b4e769827f23b548060278401078d47fe2cc84330be947f601f80fd00e945c62d99170a3f714c40f251f9838a06a28fbc4ab099547d63c3856aa39701148e55181847246028f9c511035147a60f591e8a3e309742d251ef86523e6a8f6c10320a136160dc81b31b0947ae3358582a3d30404828432d8cd60cb28f3c3930ad61e1c39a43a3874619728f2c1eb23c7047c85551e183e642aa8efd0c10c95477629784d88fdf14c43f751db84f63b728ecc0690309475e0dc80f5013547563c78970a3a7019c03491d1827206128e7c045036e051a8e6c6b50d95472e0dc8600a393011407a82faa38f18d426b45cd80da01ac2e651c58b16167a8e1c53d0e561b128e0d17d0e9146fe3dc864aa37b01b4034863509d546ee85586c50e56150a8dcc63909d546de29a90c4a07b191c81e8322a36b03f413f82d123671d3c828868d000601d28d8c23d0f51426616a90988c6709ec31951af87da34828c0c2792301468e2598f56a34307ac10b519fa142452a4a4c9492333152c8624949a33646648cf878f12e2) (ReplayFast.packedGroup 6 0x17c87953e1807e04840d980fb032e4e5c03b53df83e6478a9eec46922ed4f6e22e9176a223044c033820522214f6604982e501dd4f5e23183b307a14f5609081e9032d3ae62038eb8a7a70abc155824f0be9491e2af81ed248d4f46096923e8d6700fc35953cf87420e5c32e53cd875e0fb49dc53cb821a11bc22480b3004610f29e4c58d0bed4f1e831872ea413148490453c581fa01e29e1c69300ed47562c98ec2a28f03cc01e9146a32717c421f50638e4225aa694c141229525ae1878352923f13bc831490380da01a425d855309d522f668585b31a5120ae45e882a91cb0c4c19748bd917a252448f85e7230e22f68ea896b0bae23942ff806d00ce18f44a48dc1123e1ed434288bd12060be4313897189061072472d1d512e24f0c45ec96b0c7a37043d6871706f222f48c9832f06260ddc47251c7a38e16929e1c949123e01ac03685e70b9d25c6035806d12e217440368069235125c648182f912d61e3c4b893c18c7a1a0c6e053bf8b8e4d8a931c52924c5460e22e9182a69f02bc9a752978be24a5a242c2050909011e07b8046a2b319a48ac53878a3e4e1a99fc525267d4ef63379324a2cb04348b2517f85aa45fa8d6c06123590bee02282faa7770ebc9dcc4c907911f062d987c122e14ede201804300ed4ed6377869300ea00141344db3a3060fdc7fd815d002a000c6d953b3811233ba7bbcf77216d0bf617f82fd01dd4ec62a5857a918f2f4c29488c724814eb60c885029d93050485b48cb822e42ca463c54b03ee19ac33382ef275a232c463822f1d9203ba9d7c6210725405e80b90b69d6b3ad432353ad8a522f4a9d5c37d06f603ba946d28d18ea13cc65853a985960b2417e82b2a4db028c93653a78bee3f242e853a5811e025422a53a39e621bfc22753a182da139c9b984e4a73f4d9c93d416582ca0d0a9cec10701694e6e2c7859ea733002c0c553978d921a3a5f6c4ab099d238e4718beca72b164412c85a0a72707d482453918342052c0f1538f83ee076a9c6c31520851aae0a586aaa717097411f9042a71324544a484ef123d4e1e2a38eaaa70b020c0c253838122024c1b25381a6ce428a99fc1a1267d4bfe16e82e30bed3aee97f8ebaa4870124921537f83fa4122709c0331c2530066008c0509e2305a600c4ef18014df654d8263195d4dee855800d0e9d4de617382b2a6db0ef421e413180d204c495148e391c613cc9b653778e1e0c82697cd2f1e8a09fc783537585d609c29b9c47d07cd4dc60ce8516a6df252476d881ea6db2efc5e184ef17914d5e9b3863a9db74d5c6808edb1da130062798c00a6d704c431d5369840a13a2581cb0309de2bfa9b3c31726cd4d865848b2b09da2c729a6c4bb26994d5e9b09356a6cf0c6401c53659292207a9b1c2ed04e146d603191b4a6c30a1413c8d0aa6bf34c47a4827f1e154d7625f83190c754d6e0f281e3043641229acc16b112613a425e83e6a49b0c3c9414453815e114a5f6cbed17bd317e9268c3b18a213b462f524da49a13c42778c34a6af3bc476d8d1c8d53019435453558a560ea278bc1291e2d4d4e09a863aa54308849505351a46a3bc41418d1ca69f14c422a534d8a4a14521e0c4bd07814d2e187830d17514d265f485d714bd499e39792670ad14d1e31d812f09cd4d1617c8626a63f4c7c313533f8986145a0b7c16f09d548d6140828b1a152d465a88a3f04c62cc285dc3710b1a0a942fb90bb034614943329234a177163415285f70bf611ec99f843d1faa19949724fb3a1763eca9a1cfb321760c829a0c37126794cfe1bb858d054a17ec04a85f706e202bc298925f10aa10cc16482e304b20c1c06a81150072067c0f0533d8a5644ea99dc41d0bd54ce62989000a66f0dc405182ff058d23ce339822b11e54cd6295822524813d8e337854b1ec5217e255885f0a054cce3a88758a40f18ec2ca9206a66318c4281532f85362d62753c5351d4d4336866848ea65b407c869532b8aae199a3fcc63f0ff14ca60c781dea64f1a9c3a89204a64b0d1c32845b784c616da1edc3db07814a7e2ab83df09d11246248929ea647098c77d53218bd2463a98fc6850e654c762e9918ea63717fc29a92f6a63312f41ee83c0a62f230c280530188f21102977c4bd0c754b762378440a58b41643a251f185f228ca014c0290cd2453c58851bd86164b12851c4bb0c75403623c843e9d97162c7654fa785da09ba765c3e10b91211e2c585e7108d3ade806864887cb077c0f18109016900a60148b10877f17ac2cf4029805200ae2a98eca80532cbc0158531229e47c498792bd011e428c2d2859f04ba00a4052836b1f4e066c1c180ef0922113c2128663038a063c1c088710ba619b481683e5077e4b743d7872d1c862c8a1f2c34b0606469c1f28a4716b63adc5c143e58b3e174c1f250a38b224c0433191bc87cb169412983e5214500ae298802b24264c3c1b592eea62b13bc2788b02a5df4bbc989cfa70b490f961868bdc8057068c298802b07c9469e31f863d17b50f960d1930f07ca167c2d3859104b90f960d1930f03360dac298914f0bd6469c12e8037063608fc1c18661257a4a6405283e521954c4629880ab08ad4c3e298802301564af25f6cbed09da2f22986c30d0c7e0cba977c6370b224bba926d30d18952da65b48b73172e13b45c44b69a61e49342798b68a61f))))) (q (q (q (ReplayFast.packedGroup 6 0x10546b38d65075e11aca5587c10e92004c70b54fb80ce53cca7b8419082a35c4274828129f31efc6b054f78226446c6ad82791ac61ddc6b0537b80aa356c13c8d61295a358c0c18d5904fa35c40318d650046480c6b982d926f61ddc6b5537b9aaa07ac6b6810307fe158c230848f0eb61d5c35f937aa9eb105c2e08f9d07cd53ce00e809501a620cc6b48d71010610646b58417263a359aa78c067022203baa77c1791ac5441616882d51ac244146af54ed8c4a35c298ed4d3263953ae6b794e98c3a52ca98ec10308b635b4350931d0eb5505e16682cf05a20b4c6af8d5d282e35caa73d4d31ac20414142804100f21a343a194e51ae611ec9eb8d68a9cb18746b054e3821e427c66694d3050a0104a6b54df848e08fca6f836d059153861cc8d62a9bf091c11f90c3058953762308d728b4708fc6ad94dd0042020c20b824b0b455376125824704a6036c08781130222358416294dd082e168aa6ecd6d1ad635642b1803707ce52942e0857b1ae20a1c51a511188d244446b754db8c3a35aa1d3d0cf074e358aa6cc6251ac1535e07f8078a9ab060c6b154d387e635b2a68c46b07ad4b869708082a99f48ac6ad54cd866e358a8d8c08b2361532e19494c99abe3e6c6ab54c7811602346af8d6908de4212a62d08b2987186c6b854c1850209e413f8d711ab6333430e908b1ad552fe08282d904fe0fdc91c511188c611746b48d6b012a4442a5ec511200952e60f594b8a97713846b754b989c235528fdc36b23f552de0bd94b5999a52c61fd8d6c89bb1374a58541f8cca427c6dac61d1ae513760f68d6f09ba36d4a0f8d5c9b6b13846b3817b199a36d4a59c6651ae536d623585b3296636d46b254b381f652c60bc8d58a95f008c38354ad82f6358aa55c5b3075e11ac1ec42558476095414b94a992ba25aaa53c37101460792732ce651a720fdc7c94e6587d60fc46a648cf9cca233aa52c4db2089528e2778b5f09de05044f654a198a227cc0a08b64a93f2bc457a84ef15f552760b48188a6e314949b849538a62113a3ffc7ff12a6050444c549b80460f9a40cc0f31031526602b8156a6bf1d649a8c751084d400e22492c29dcb41448d68d31802a0f42680cd011dca3c2c13d8d309a03400c141827d1a01400e76882891a1538260fe90029bfb4d449af4cdb9c12336c672827f1bf9524609981a699b752441408cdaa92f10047cf4dd7841a40fa419cdd710e220ca6ebcdd7292e177c41054978bba375a419c8331bad406e7dd901b1f6d376e6c28ddaa92b1f3c41b54938a5a4e92a48c283051637ca9c1c367270540868108506a2c302540499160a63b42549eb4d89836e36226ebc7cf263a25f26c7cd8f1bad523e91591aaa91b174c327548b836a084a885c5a907b11eae3d5910b0331512e2c9944a8a3b12ec28e5489806e00d418f54878b165132a42c52d238d520e01a84c11c16501428a54818b1a00d4152831d1d860d3c801847b034a10f2a3fc2c928fb042c059547b8b2209642d254798aa6199aa3bc2b70d0151d61ef84e6a8e7047c0af547189c21072a37d1950d1d51b631f90a125a51e663448798a8d7503403b546981f601da17dc0f5023e0beaa33c7430ed55196224810d08de1282a31c22b0af951861e784e2a8bf0b44134545d8d36475a8e5c1ed2395516e638814113f151663a1873aa8af03fc9db421d843a15342be54558c7e3ad29e6c04d2799514e2c985f68b6f19042db54518b26181c2fb544f824e48fa964cfb7071e0a4c964479586e21e5269ec30f1a79513617285d0a897181c2e4539fa73e00e219ac4350669172e30385caa89312ec9b64e5f83de07c472f544785f228c268bc28704f2345aa22c05f01fa0b3c88c5443a81e0a143485441896650fe0b584e6a87b148432e52e3823e07ac971543b8a3e14ac0d454398cb60b1a8b7c3b122de109a9cec051273950be2598892a5af4b5c1b254258c7e3702732d42f1cca5092a1bc6eb0d36011aa1ac1270256145aa19c52f09ad50c604982e9119550be0dc9424a85b06e40d98d78a47311ac91c542b874e443a7b0c04307623d840798078a8530ba415951358c82399e13188e48d171a2c7db4e298af2045c2be4d8d8b5e16cc7144d7f9afe06dc0d98d8c9aff35fc0dc8e669baf375c6b34dcd9b9a35726f5d13511bd377e01180829bb735b46ed81b51bd5375e6f281b51bad37366e681b51bbd509e6b28d5d1ace11ac11c83af07da1f02a12cd8b036635f2732c1b71cc9508e02a8e46a81f0104a075421851601f2a0fc2eb22a9507613f93b4a83741141385419a2560aaa67ec1fd06c233f2a0bc2470b7e09c2a0ac53d023a504e27d81a8a82344ac808540f850a01d2a06c6930e0a13d2a05c03d00ed502606b80eb0941501e1898352a80b07fc0d35403811602246bd54018e821a8a9ffc37126a94ff60898419094a44cc24f846f08a9160e33785829caf040c72b53fb8b1617942d042e5848e0b9413750c38222430a9fcc41501051ea600880170f514fde25984e48d430fcc35053f5886a382a9f9c2ed04e94fc60b5818aa7df11e421e53ed8c721392364c53d032e1b243c053eb887614529f4c4bf09cd3cd62248f34a7cf19bc32753e58aa64d3290fc2d1243d421e153829d0051074e0fa8091022e421a027c1d503a500661d8804f00314f8e0e381a8a1e7) (ReplayFast.packedGroup 6 0x17f634b875f0f75092ea528d6f049635b42ae8d73048e00dc01085fd07ce0fa46b290c320f612ec82250c388c235a486183b126bd17f606d847707be17f4a8d80831999546e2ae840d227a320aa8cc46108d6119c6b58d671ad202543ce551786f20c1a88ad11500ed4f1613f93c4a9ef15840f68d6708ba47046b65415812a03a423c897125c30b84a7852938e9a35948be93db1acd45f61f48563243245f46b7845f091d45f6a768db507d2158c1039219090601b41788417199a046c6b293b70d2e1d7c8619171812a1c02861d2191ad2116c247509388fe03a417194f1003a20cc3d18d708d4b11fca6a8d5900ce03a417786a51ac20444a789293106635c2352c063011a07b422f8563243203a416886a50d5e33bc82881b10e5650546ab46efa9aa356420c811907f235bc0f680e900ce53cc8598d7308da020c6b2908b1ab616a48618d5d04720b648498d671fa24dec2ad826922fa1bba849d4f7212645c2861c1190832430c97083451ac542ce17190b2a9f709e41408d5b211635c2a5cc7771ac5424e84994aa9bbf44c41388d5f046e363616b829887f335b412a8d671bbe35c41fc8d8d0cca48066b08d710c3635ca6c6c06708e6044c0748d71106603bc6b3910105c635746c685cf2a2e2a1a6efd4d51ab2019c6ef8d6129e61efa6efd08b022611cc12a8d6700ce03a46b283af07da377c6b4809501de358ca0b94d51ab204041788d5b02f635540f5906b08d635cc17682e91aba0b1413c8a2ca0d746b41e84ddf84aa359c6b283ed282e53546ac8101011a118c6b1817b1aaa07ac772425584aa008c6ef8d710e0e244601187a31ac2505ca6a8d5902020edc6b4808d1aca35ac228845b1ada158c1ff848f12221d5ca5c874e9bbf09541db8d691aca0eb46ef8d6b08b635ac200921929aa35646b68563091e1d6c39f92011ab63f74a6c4ddf84aa044c6ef4255a6e609546ae85c70b8235cc6b8861920d635aaa59c0e9059a0b4ca8c506b8226446c8d5425588fa13846aa84db26e603a4a7d8d6b2966486412a8d710b7a1ef46b982d9276641ac6ab4255a96653ec6b5847d29aa356407488332a2e095416682d12a3353c46b04255a6e616a42708d5503d648648d893b31abe09546ab54b3a9f635ac23094b2aa2f09f41408d5b1fba3582a7dc4e12966004ea6a8d591aaa07aca7d8012a22b10346b65069a76e3592074c0e91ad6079c10081fd040a35548348d6f1ada42ac362872b2229486607f81032a3d33d6a6a8d588b4715842a1430587d600ea0aec75f091d03a607486c52a3103a63a6830501d235c40ae8ccd0b4635741f484151ace35942d79218860b057466680d72236169c074c15d199a53546ac85a31aba03a46b082d1020233d2074c41901d6035c07483051a8a1294897940899eb05746668419040a35bc88c952919e94466234952b1acd33d60ae8ccd0b46357403181e722323feca568d552a2e079c855415d83ee08040fe8d591aaa41a467a8ffb02b933d6a8d8d71040a35bc1008d5503fa41a40fb8d5901f654b467a8d672a56355c04485a31aba018c0f3869321de356ca919118aa5711b42328d732a5635a2a91c5a31aba03a416a82d12a4533d60fe8d57011207dc6ac80fb040a35bc1008d5520d2168c6ae81e701d211a48f091b519de3fec6b082d50d26357c8778cf51ab554b61f48d650086486c8f0552b876e480aa91cd5f1ac233d615a8cf4aa37548c07d951aaa4735b42d18d5d05061044a915529811207f46ab5527a2560acaa91d5232a4b1a3403e5523a10207dc10081fd1ab23554834815caa43040407e951f9ab25354666551983ce08040fe95191aa9168e10085a2aa3b010c6b24e2d8b8209c22d1c5a31c5a546e0fb8d58aa3341a485545a3a9aa061c19b820501d209bc2d1816909d1545e0fe9068aa2b533413a5513860a3582a88d2191ac94da61009368aa1f1b143a683d6a38347049ee4161a35a058404580111abe0f642d49130aa1b0ad4182550b80da20cc07782e129f94486172811105be44846b1550988b6541e1d88426aa0b0bb423f8614aa0711743ad909522ed540620a8ddf1fa553fe30c8d6aa9fb186c6b054e78de61d3490c54bb8c4a35aaa57c21107cd510e2048d64a5270bbc901847f006203ba360c00d001e1b026a1cd4304d549566b980d908c211ac23684671ad6359c6b78d6928a60f8480285471fc10d060f583411aa94396a6c8d6a8f9704646b5845d08be52ec6b346fb859e510c3e582968c6707cc0f68d551ab205dca738ccc867b1d0ca668fc51f6a359c2d485bf07ae0ff46b8425586c2143c036820508fa421407882e704aa358408890e5199a356c19e8d5d0c660ca437d8d62867b0b94898833d0b8b171431d51739ac641f46ad47c1822635ac0888d61082e53b212ac3610a1e11f4102908504aa35a42889293209217cc811425584aa0d84287847d040a42146b680f100c2116c04691190dc20d8404985630d4a085c0d8838d222649547cd801f006a164c9ab425580c23cc49b98d69006a35b488981b10d49004e16c81130f82004c6b3847104aa45cc2d485ad1fa652bc6b8425580ce1bac377909b0cfe3fec8558003024641a488d81fd210a356c12a8d5ea2e745cc88d8d5a80270b642d980130e9752ac6b240138e921d2c7fd90572156004c13447c187d2)) (q (ReplayFast.packedGroup 6 0x1a9c84d82831ac60ca42e283591ae619946b786cf1abe0a2c6ae823d02ce35541ac8d7303de032c01a80e90cc215142a184fb09fa35a421e8297069a0e2c1cd83951ab219742b084471ad51b3e0b38d5506b235cc6b086651ade54840f780cb0112018435686af0e5600d42a284fb09fa35a42f884448d5b0d646b980051ace11a4302c6651add0a0e6b085c5051635740028d6702ce3554013802d01d20a0c22c845d222203bc84f8ccd0f363562141cd612a420a0a2e2c35905de35ca1acc28b1aba059c6aa81ef011200146b380cb0b6611ac1ac85c51ac233d43e08ccc8b8b0b841acc0051ace0a2c6ae85b3023a009c01680e906b2171407892192a4203bc6b58d6108e611bc6b18d6f1ad20e648ba87aa8b8b059c6aa828b1aba00146b3846b03de032c04480610d5a1dc42d9860486b300146b3846b051635742d981671aaa07bc04480cb023a0ca40b180051ace059c6aa811d004e00b407480f1243203bc6b5847308de35bc6ec8d68851700cc17594cd04dd0a0e0b38d55011207bc08e80cb02c5099e1d983d8800b171466682670b52001419481671aaa032c01a8027005a1b3c6ae8d63050602f40f981eb03de35bc6ac8d5708fa0e6c09981351f36441c6af8d61047a09fc13490750d1a334c03e428382ce355400286cf1aba358c2e28ccd0516099c2d4832900c2032c01a801f004e00b407487c11c2e35843ce83991ad60e2c90c92fd20be0a0c6b885bb0b7a18ec6b981351aae02241ac505f806a00b4013801f02ce001406582670b520a2c2e28ccd0f820ca40748d631c2e35841cc838b25fa1e746b592192362357c7cd92749c2f059c6aa85c5199a099c2d480cb023a548413f8e1727691f0617082e71ac2357ca90827f23611b3e1338005065200cc2e385c1217a48022e2c26707c2059c12a84bf09c90a2e1458ccd08b2099c013802d01d21714077908505de49522e2c7c1022609546b5845f1add0a2e2e2845904ce0014194802d006603a436780d920be35c414582831ac244046ae505f8b8216f46ae8d7304fe11846b094b91ad51b3e074826f1aba0a0c13f8d711ac216f4a8c8d728b8b171406080cd04ce16a40b38d550196047403e90ab1ff64ed46ae85c10d9d171606681671aaa0474884426782ce355408e803504ce0f9c8778d6b082a33342e280cd018242ac82f90608b8b00d413383e721de35ac20a8ccd1aca010c0b384131ae20fa46aa811d004e00b407491051ade07cc85585c51ff603c407e869301de358403d82df05063572882d0ef1ad6009c01694f9006a099c1f390ef1ad6105466684131ae2059c6aa8027005a03a4a9085c503d6356484f87012a1635ca877c26702ce3554013802d0e8e35bc87781eb1ab2441ca748d60a1df059c8778ccd2432355408e90ab21e73fec3499068a1df00d41338d6d07ce059c6aa811d29aa105c6ac8d7103d618648558d730d8a424c3af917d1ac11d1e25f81670a6a13922e2c03504ce0f9c1f481671aaa032c08e90ab20a23fec00093c284cf059c6aa80cb023a116423e847708e235bc6b48d6b03e6023490c9050800b059c6aa80cb023a001422c847d08ee11c46b78d691ad607cc046921902c5001600f8267000a35ac2e292ab199917162e28d612a4200d413383e70b52032c6b691051ff61a4ca0e8d5d0b8235c420894208b8b00146b5803504ce0f9c013802d01d243cc08c879d21661d1c92a4005806a099c1f385a9019648642e28d6f1ada09546669181220a10346b086c31ff643bc82b86931aba01dc002826aa30344147fd86932301171690c803504ce0f9c2d484bf02ce3554065811d03e6117c0b180890d82355c6ae81330b89099e8828ffb0d26483466682671aba43bc6b0952120c235ac8c0d52120d141862098d7120c23592877c03301d243cc16f90ee84cf483466691051ff61a4c361905707d2032c8c082671ac20304879520da20a1b143af94d5082a35646b58d6d25263584879909329b9099e1f480cb04ce0a0c6b8841320d235aa133c26700f1460613f93c504cf0014133510582ce355408e815ea1e70b840b38d550196047401a8027005a03a4077879d29e203c408a8d6b199a35640f5815b02c63fec04480010d26355c03b8133026a0fa420787bd1ae143bea8c8d730b8e09c283bc32904e533d6a9085b32302356c30e94c51ad5334e1f487bd0d9f510c6b84541aa3a43ca1acc6ad0ee2181216cc3391ac50ab62f6863a8333009c01680e901e2486407784751ad5032e06594cd01960b34019826e819702fc166811d006a007c013802d01d2357416c82d105aa35cc6b08d5f220a35ac065910729e2356466682ad069a4bf41b083591aae15049068d5b0cca1854020827b1ade158436784c3088a35a4877939703311b3e0678cd31ace0fdc83b45419aba0b546af82ad006a00b4013801f05b235cc01985ef24f90ab66ae82d11ac203a401682cd0196009c07782d51abe0b646b98033056640442f782ff26ba0e2a065cd5d05b235cc23d8d6908fe359c1d984811ade009c8828d6b05aa357c1688d61019e032c06480c5059a0474019860d055a0acc15a834d06c2356c6ab823909fa066436586cf0cf61cac0208541199a158467a510585b235cc074847522094d7e2f7863aa1870ce426e415d82ba1a5a822cd65199a157422f9219276e) (ReplayFast.packedGroup 6 0x35c4419806701d2173c6b5847501de359417682e907de0ebc6ae8d5f0502379c84c45cf802653b21fcc0131ae20fe413e8d67002635c42e78d5d0b5e05846b9883300ce03a41e98d610c4a0a046b5847501de359417483ef1abe539c84c43d384fa359c0b08d73002635c441994d51ab2019c074819905c637646b580ef1ad2486422e83f509020ecc6b783d30ac23f62352c75b091d173e0b08d73002635c4419806701d20bb49b185c901de11d46b594df0c4a544a2e4c0131ae20fe6088811321c909f60098d7102c235cc8498d6104fa044ca5d427d82c235cc23f80131ae220cc03380e91e3d05860098d7102c216a42d58d6704fa53fa1a0c0831f3a526a13ec1132a0105860098d7102c235b41a08d5d07f2356c13e942687f30fe46b594c51ac236846b1459585ba54321a0c595045205846b3846b002635c46b283ef075e0f4c3a6806529aa35648988d5f05ae17241a086af2a42358489686a48b9344c40098d712452489c6b082c51ab60a1c51b459582c2004c6b885ff1066019c00285cf0dde015411f80390b2a1722377c5ff002605842e78d710d4a4484a7e46a5802635c46ad81611ace11ac6b283ef075e0f4c3a2909b1abe08ec6c6416182c211c46b583f980262a1a0b0c0131ae253f40098d71106603a49704013802635aca568d5507f235cc0b08d67082e16f49018f31006e24446b493bf1ade35743528d6c82c305846b09417002635ac90c94d51ab252b46aa8d6d04ab11740f583f304aa004477243f982c2358400994da84ab0fcc67a4161a9aa3564a79825502c235ca12ac0131ad653546ac80e9212637646b3931d1ad105866b2811129aa3564a7980131ad60fe404180231ada158c1ff81611ace0954a7a857b1bbd05860098d6b1ada0ffc230921929aa3564a568d5503d60f3c98e83af20d6058427443f99aca004c6b594d51ab2105c6b394f7263a35bca0a8d6882c335a423c94b2802752b420c83f90026358437784e8802705842e982ad1ae652b420c81130106008ca7a801282c3505ca9085d3055a35cc20c94ad1aaa53546ac83f91ade11b40f58d670e0e00848d68d6529560ebc6ae83d90b5241dc0b046ef88e21064377949b0f45377e542937b1ab9376623d82e329e133d60f5906a99df11741f58e3a99a7359c6ae82d100ca486422c861d1ae611ec2408d691ade02341d994d320de07b46ac94d5199a4f5c3a6869700f918ce1788d7308f635a42408d6f29a60ecc04680652432116411f82471ab6357c167863320dd2a1e30c8d708497092c71648d9880e35b23d5d4cd24511bee34690b101b244a46ad80f101d20cdc13b8fb5046e1bec6af47a984fe5484856807c8027004c6ae47718b1a169203cc04105a6548491c80791aba1a3403590b101d20b4c7d592391abe4f646ae46cf87761692156c6cf1ada35c42de8d670b521dc40898ccd297235843d48d5d04fe1eac90f82ad0c091b3e3b88113199a52e46b08d711ac61b3c3d48d5d04fe35644658d6d11b2104c6b38d650cca35bc15681ed0abe470246cca870bd606141a38a4302b2295c18683230c822362465c7ab1ad91ea606c85bf2a291dc623a8d7101d21ea46b88d63297235843b888cb199a0b4403186cf1ab2548423a80e91aca010c17791d901de334c04881e91aad334e23a80e901de531c065907e91971c1c20c802302f6480c1fc84e88ee311d407487711aba09fca7d8ccc8d9f11d407494d5022e3334367827f0f5335743b8c2ed0b7e3832367cd6d022e548423a87711196357c34690b10f52357417686ce919753543e0cccd00fa1eae2038d648f5303a4177839b22fd1dc6a6a8ccd01d250c403689491ace01f488693d71ad237fc3a5c5a92a211b3e074806b0b7e4f648948d5f1f56356a356c4a10a521292133d0b10bfe03a417582671abe1ab46b385c122ba356c7d58d6104e200bc125879d1ad5099e23391310e8616a42e082671acd1ab623383b30e86442c17590b11bbd17168248d56888b07b488b43a781d2104c6b8883300da11b46b984651ad203046b2804307d201e434986e10d1a03346b688cb09223564961855f0be2085c6af838d22fd0ab62348d6708264462145c1590309066608c90b281970014017801d006202544198d691ae2118c6b385bd082645a2002c035000a359c0cc8d57026604d4065845908d611a42318d731ade35a428882ad0889032e0658d730e8e1812065c7471ade1ab42e281991aae00146b381671aaa032c08e8027005a03a41458d61223e35ac1d38d5903d636cc66694f108f235a40469050874f1ab414583a71ac10a2e0028d67051635742d987471ade1ab42e281671aaa032c013802d29820a0c0f58d5929aa37dc66694bf1ad51ab61458d5d000a359c1778d730b660b841738d611abe530484c86f30e9a1d2a2e2c027005a03a4078921901de11cc6b54545a5363e6a1cac5f128510d662d994c1050738dc3d483d883330a0c1ac8d7302ce355404480051ace032c013802d01d20b8c0cc839501de04646b5845d19dd0e561ac8d7302ce35540f78089000a359c03080cb08b211ec23a86af1ad235ac3a6839485070d646b981671aaa07bc04480051ace01840658d612a421ab4357874d050611ec23a8d691ad60e561d994d307a10a0e6b0952102ce35540f780cb0112018435686af0e56))) (q (q (ReplayFast.packedGroup 6 0x3640098ccd000a03a4045808d0112030c000800d1abe35a46ab8075048e0d84889868d1f224124840850b02b6529c9e7832a8197099c03c80f105b23584065838d0d22099c03c80f10026333403a824b00020e9a065c2d91ac2099c1ac83a700f205846aa81eb1ab2032c84f424b80f205846aa81eb1ab2092c84f43a785b235840b08d55002646d4666435982c2355403c80f10026333404580890186357c6ab91ef0d290b6613381611aaa01e40788013199a04546ac81eb0d2a358c1948399055a022c04494c8855b05846aa8079022a35640f580f10026333402f91b284cf05846aa807901e2004c666805f04fe35846b18119022a0e646b58d5903d6099c3a7868d055a000c828426782c2355403c81151ab207ac04580892996099a156c07901e2004c88a8ccc850308fc03c826981b209ba133c079023235ac0b08d5501e2004c666800d21e6056a0b0c2d902c209a46ae416180f2058408c8d6b04ce359c6b684e11ade004c822426784ce1d0c03c8161022a04646b580f1002633341fb845d224a4f5c1eb8d731ad216a46ff8d5f05aa1aa426e818c84d3099c3a1807902c204646b580d9002633343d585a922aa137c6b387cb21e9099e346807902c204646b580f1002641a4666424b81e2004c6668d6d081a01f20b0c013199a35840b08d5d04fe35b4125868d00f203c400987c0849735b40098ccd049610341338d6a8497092c6b384e11ade35b40098ccd1ac205846ae807901e21ea43ad82671ad6117c2ae848e84cf1dfc1258d6709c235bc6b68d6102c235741688013199a09fc03c80f101b2017c08b8d5903da157c2228d690a8614fc23683a709f635cc79886072009092e6b081611aba0b440098ccd04fe092c346874320ea0f4c140826704d2005c1ea4281802601e4a77811a8497004c6668d6102c2357413f807901e235b41fd807c82c301e406c816b02c2359c26f915482c305ac6b0807901e203640098ccd02c21a34a0794ce82c305ac6b0807901e203640098ccd0e86358ca5b922b1ab6503c3a586fa80f30ab41258d6b050201e46aa80cb83e653aa03cc24b1ad6032c0b08d6700f235741409521002633342708d6d1ade10342ae87a90d490ab61568d5f0126092c6b581611ace01b414080e906b203bc1748db486b30a040b08d67049635ac23f8db4855b092c6b580cb050201e46ae82d10026333413f952100be022c84b90ad1aca0a0e021840329ad092e12581611ace01b423880e9055a20cc78f424b8026333414080791aba09fca908d650086092c8ab875284970a0c0b08d6708e20d642d483e7075a092c6b480cb084d0fe60f58d5886b3092c6b481611ace11c4074806d06b242146af80791aba08f4065828105a2004c666827f000a4264375909b0ea20a5c1a6842909f6064c2e24359850201e46ae82d12a42092c6b4808d00263334065827f11961502141cd7302c2359c14084132985092e6b981611ace11c40368013199a0a0403c8d5d04fe03a4842950b1abe35c42098f310b5242646b2907500861a3446c93c4819705846b3806d050201e46ae8013199a09fca9080e908b242146af824b1ad6032c1418d7308ce35946b480431e6201d4209868d1ae241d42d690988497092c6b781611ace01b4230845b1ae645c46b4428381d205846b3806d019635cc2338d692112116484292548197092c6b781611ace01b40658700849705846b3806d01d2117c23684651ad635cc6b482ef2111058612580cd02c1092e03c8d5d049635ac133828105a2004c666827f2a4252c433b42678b660fe20b0c16100d20a0c23182671ad10a0e1258d6b050201e46ae82d10026333413f952105060d641fcc5af055a35ca133c24b1ad6004c66680e9211252c41258d6b050201e46ae82d10026333413f9521247235cc15682e90b5e357c84c86f320ea1d3434683d5000e4f120b0c24b1ad60f3c14080791aba0b440098ccd04fe548413385a907f235cc15685d3106605842348d6f0e0246a42e643f9850201e46ae82d12a420fe2133c28100f23574168952104ce35cc1fcc46b06b1099e1258d6b050201e46ae82d10026333413f9521055a16bc1fe867d1ad237fc6af909920ea5492125c3cf050201e46ae82d10026333413f952101d252fc66983f708ba35cc1338d5f01260ba407780691aaa0fe43e2824a84cf01e46ae8013199a0a0413f94bf1ae60f3c66982ef04ce0fe46aa8f590122355c0f8860487f307cc302426780f23574045845d002633341fb828105a209fca90824b80be387203cc2eb00d60a040098ccd01d2092c6b590891ad2099c6b38079050a45ca133c24b1ad601ac074847101de00c44198d710b82104c37f4079849635ac03582810026333407482671ade11cc0778833055a35cc1fc83e900f2356c8949161106d0fe60098ccd29622082133c013199a52c41258d6b00d60a04a9083f91ae20ab46b98013199a099ca9243f98502004c66680e9106603bc23a8d730b560b4c33e83f91ac5092e14082f1049653646b8424b8502092c2df8db48497092c6b3828105e203a4a7282710c663832125c5c104961704074847f1c190fe686181f31aa90a061408d6087a7004ca5a4281a9c2348a13ec2e50f420b220b0c3fd0ced004e1fc85a90b92004c1e98d60802717241fc85a904fa359c0b08d730026) (ReplayFast.packedGroup 6 0x7a457f4837822e20da69fc1e927c114fe021853e84ab040c12a4d358862520a68bc2851a2d3476045944499eb045ca154cef86de49b23d5c1190f5522663398898845f1274117430588ba0c121acc55b06b1171e2e395048b97164c2e54ccd81e6502a5cec46f1e692e660d993d496fb14a45be454f8cd6153a1fec1c307f92e560439402835f07ec0d74b8f86da4ea25c3c3b725c92026294880896fb19cc79b4b71a386478a5b1c5f50bf611fc9184b53a2b647348e74b4180b640da57fc0f529152b16034809103f63f02527c5111fe1254e17485f11d2905860b08e6507f60fcc1f68d3682c305844a9840707fe34fa4a9cf8b081a34d20b0c1611f19232e8cb8f6e889f14a424b844e912f0bac13a47cb8aca1404241842512a5185e30b8b630f961ee439b90b9149d1f2e4658897173a1f2c5ca8ccd254a2e1a543c20d23cd232e46588978cd22df444b8fcf158926fe2919212912f185c5b187cb172a26fc10688970c9e293c17c91e7091617a45b848978f962e543348f5116e213b444b46178c2e225e6668b868c2f185c3e58b9509de2bfa30bccef173a225c6778b9d16fa2a1c4df8b41171e2b143e58b950cda0dbc05787950c2e2e1a5a0ccef173a2a1c4df8b7d0a6200ac25d85530a2e2d4c1bc818f16822e643d78721280d33be54389bf16fa334e298836f1eb52a1e5be8cd30f5e3ccc5ce8a870c7e0de45a04cd38e422b148008523171e0de41bb8b4105b22d4a666c29b16f92e6631f8a8695ff3ccc5ce4a87a516374c5b88871173125963a68cee92c3055426a45818b02139a4afc26d04a1256e339852b06de3db2488c52922751f2e2a587ca91b312ac6d4850302724ca23e5c66b0f95232e44b8b9c913314aca3148978bbe293a3e5c899112e1f2c714857d0af2199c41bc47501951f2e2948b7c8f8b032c89e416182c23e7a0ddc14103751f06291843108a91eae23a84a48f53181c6e247a18b26165c15946f5825e0c7a357ce131b251a56a4482108d230c3c192434386860baca0d42d98322501a148c2910d220b64357869522820d1c2f285e915722b34582838f04c61904186867d8e621c6c19742d985b213bc37a867d15e11bd616c84ef05222bfc34885d30bce2c64359c63d25cd0b66563855b05b2527c9b086910d66094c3b88b2e8d672cbc3b885e7165a28ec18186b315b60d2c91382631de11ace3598e9f21691ace1c08aea85b3156c9b085e7158e1a4459685d3165e0b6456d830d0ee228ec12993428d230a4434886b309de156c37a949f0f422b6c16cc16b068a21ac4338b2f0b1a169482582d926ce4e2a3d0c2910d221acc2ad84ef26c228ec563830d165e179c2c685a5165a094c320826321fa0c823cfc717065d1d2e320832e8df70e9c2fb46f58d2213bc14886b305f228ea377c55324911ace34a82f90d5f17a451646a98aa612ec48346959e6617a4576469185222bfca238af10bd219f651885d30cfa2c6455e869106f22b42348cb1d0c7a191c3d6871704c64c3233ec2910bce2bfa148c55b07d213b427993611e662bc4a2384ed0ab613cc1f49361091645047998347060617945188ad107d2174c58c864104c60a442ff8b1b279224dc1728f311dea0fb477942918c4e1e7c37a878905220fec2dc467780920f14a00809a8c674c94628461383d6084a2dfc5bf27e5153e2a786110ccd181627284e302da43422e7c7210e5a4cc41a945cd88ce541a2e4c2eb1bdd171627a876b0ede1d0c36f83d1019a030410945af88d2157c1e8946709e916ae3a2868f07a2030403b454188ca157c29e453f880e491c857946889bb395c82d906c894f0484359449b88ca4242230c05b00b2078a22cc1f7046a03641c540dd81a6037411a444582564a8a220c2a5290242ec9604429824e06a21fec12703ea06a21fcc05701650ac601b82ab05620ba48ff43f79a3a3d0c2018f3e87af0d8428743d5854a0da416443d38bbe370417c90d6855b0d645518359055a18fc5f0837918a60e0460f863d197618ac17c838f197a1cbca298721074f0a4c1a84359855a44f20efc37103bd0cae25e83e309cd087632c865b04390b6602d805503110ab615682d9065632f2117c22f0af50cae195833d8a52325a195c66b0c22184c31f896512c22f942a583891c5203ba16cc2ad0c7a3302156c63d0c7e181c307860d12be2f8c65d895b0a9619ac1c480ef055a32542948578855b18f424d8c94851715640b74289a62e159431484a6850311bc224844084cf025423c90ec8497125c7f5424783fe41220b1d3630bed058673284031a81056e2cc92ee81d30a942fd40cf886a17ea065c2ef21fd01e609393e2808307f49c7401382063d72002c161002606140028079022a35841678d5f05a635cc1688d5d019e004c6668041067a1a32020c079022a35840208d67000a0b446ae94e322e5010600282cf1abe0b4c6b982d11aba53347e2400580f20014065909f08be118402040cb802605841458d54808318146b940058196357400294cd02c2355403c80f101b2004c6668275209a356c14282891ac235c408c81150b8235ac6ac8db31acd00160b08d5500820fe402081611aaa07cc6b780cb1aba00141568d61283e01e2020c0cb1aba00140b08d5500f203c40098ccd00be41fc001804102c6356c1948280800b05846aa807901e2)) (q (ReplayFast.packedGroup 6 0x1ee438687210e6e42d41a88d5b071d0a2e27781470b8e0c3c16281390b860dc422c89cb0ff6192c94187b70f720a2c3c387370aca188c1c747fb8b860dc42ec88711425116627785c7061e11642ef928288b3050c0a383e908b2177c25584ef0c961ebc3db87630e5a1e1c8fb85010aca116c8b744598272190c04c837106d20db432c85350ff60d2c8b3845902d2061a3fdc139051714d412984ef02d6224c9478fed097a0f84145864b1ffe1ee410385610e6e061c0c2838f066e3f4c13c8f268517174c2d0414786e2051c0a088770b86171c187828b13ee177432592830f5e094c39087fb0b860dc43218a150bd648823fdc37114022852145c371028e05043f388770272171c18782c509560a1c94182530ff646941454a018c0e0e9ca2947fb8c96094c3d7863d0d121bc2145c5c306e20da432d89cf0ff628043b885a50c6a163c2c893a3257a0a2c05681ab1c1a00e2143c5dd06e2177c4c441478cb604e44b68371050e27d42ee88770c961ee439b87af0e42171c187928300960a1c4b58351071e048411d82cf028e45ac3584287850e21dc2e1865b027225b41068c1b18de33b62ee8ffe9837171c43982878cb604e44b685c70132170c1b882871836329c0c88a089837026432d813912da0dc4a2d88770b8e0c3c0a088df2506276612987711435237e2f18990850f026432d813912da21dc2e182870b8d228e1a78cb0850f429c4b588370e461c9c39087b10dae1dec397864b0c920e3c1438629055a0404281850703da11942a187810e561a6c37191d7042610b454d48778cb604e44b685c70132170c1b8887728b613c46538a09032225ac390872f071e0be454d48778cb604e44b685c306e2171c27784f313ea31bc439c20d107b064441bd3c707212036311856a8f8b196c4b645c78272196c4b685c68d87177493545c786d2171c1b882c51b420da443b887306e2358c3618b488b8f0da41b882c51b42171c0a087dd0fc227844ec86c38b1a4d742d2925f04b223a445d45c786d20dc432d836d065a171c1b4837113b6026460b820d14da177c8ef8ef88b8f0da41b882c50272196c4b68da101321f145a5816b11be236c2e18c1b0b1a4d742d282b904b6096445d85f7007211ec2198dd2858b02641b88369058a171c36187c589de277c0a08b4e8d87171c32d836d06d20dc4162832d01321f140a086c3169d1f162e1836906e227744d784ab19ae450c3fc46898b0a16922e3c65b06d20dc416281390b8e25b44ed45c78cb60db41b48371058a0cb431f83290272190c04c896d182e08343e286470d1205a422c85c68d130ca41b4836d0cb21a2432d836d06d20dc4162832d0c3e15a43c98737275d1f16162809906d20db41b8865b065a305c3dc8737205d1b0e10692608d1314d48b3432d827227545a2814112da2fd2162c36d06e20264162832d2946170c31f86490f5e1c84344814105b22d72344c37106da26c44f88cd7065f163489f432d858a0c4c09c865b06da25b45ad832d0f5e509453c432d8e1a0c841298771189d0b16189863f06da0cb43908fb7280e0b141c888a30e62457c38d86bd065e426c16a9082858b0c4c31f86430d860cc4344871b0f721cc416246c3840e0ca409c81590b8f0d2c0c3432d8c7e1cbc3d782c5871e1884323421d96aa36cc4f1409981320da41b6865b0cb207762a5924103ee459a04cd1a306d2170c1b8821d035605ac41e83290ab6196c32c87c50a9644f41969241070e38a4862889309d23fb4a18847f106e38cc84485fb003a20cc30a85c70b5216f41f0921d19ea020c16282531a8602648538cfb1cfe09fc40640999cbe04840ee815f19da35dc7208e3d007e09fc0db809883bb1b0c3628ffb20ae1cac3498d6d03ba44dc68d4d6d9e5235bc7914d439dfa3a4c7228f2d05aa350a672c2f9132d336e0c88cad02822e423e2c54b06d2170c1b8821d035605ac32c836d0cb615e4714857d218a224c2748fed08e235b425f816b065244f41c387c5210a38cc00e88330bf6055c30a85c7000a0f842de80831bba33946e4830719b6451a4ebcf5113ad20f61b4883d0a9637da71bc0350046055a706c63724f137de71b865b0cb215e4714857d218a38346fb84e89c6f0dc432d816b234638746c6c01b004e019c6c64e1d9ad244f270bd373235138360bc857c9bef11c43e24d65832205046b24de784b6169a6efc4130b3d35ae6b586de9bb32e7c6948b449ba73f549b684e69b6b18cc5b28c592942357a175c4e705d648726d9c1411839368659889c302822e926c6c157031135ce2a591669ae3104c9014d6f89fa119429e4d6d8cb242241db8fd5200a498c14f85f70c161bfa6b5c6bf22bd1c2607987089a8708f46a14d69865a20dc9204d679b5206443b08767214a1edc78e83529abf462c6d44d5981ea0272679c9e509da27b21a1c6370685170e1b883690b86357a3cdce811cc639cc715879b19e517b69fe84568b8712ec32d86590aa651e49098d59070e145423d8d4b0bda170c2754d5f86d20db432d86590aa6357c9094d65a02e06ea6b1c617183727840a08c1a9ac3496c36a42ed8976154c17645c38b8618526afc1fd22cd35768cd8d4085db3aac6a584e484ef3ed413b82ed2791356e16786f89ab312ec909863b03fa52426abc6392a4d35562ab90be9a8305340aa803895ff) (q (ReplayFast.packedGroup 6 0x287214ac65906e204ec14a922d13810a5632c836d06e204ec14a82db13a60bdc4e98ce51096094c8d542f786e204ec2e9865906da0da414a89e319ca1a2c1c782930e66179c51194530d0a27fc2ff848b0c4d0b6e32c922c852b48b44f941498c7e40f209fcd5507cd04ee14a813f02920c3c09d85c3216e1c2c85282f705b6131c81e82ad03220d4a263c5dd05290b6e85b87150f720b6a17bc13f0276052485b87150f720a5404c8371041e0bdc7de92c713190bde46f8a0909e2192a16dc4f320110a5632d86e7027e04ec0a482db216e1c4c36b82950b860dc42638dd705ed131e09d813f052a0dc49638149216e1c543dc89f510e2282c54f898c85ef4b1c85b870d0e5e40bc50342db8b860db41b88295027e052409d865b0dce4b1c85b870b214a31244f482c5832225aa14ac099027e052409d85c3216e1c543dc8295058a064463c887119762a7c55142c5827e04ec0a490b70e2a1ee404c837113f221c450c8a9f13210a5609f813b29520522105c70b214a25aa0a4c20b09660da404c814905131c74607420b827e0da404c81490276305c9438c0104160da42f38c2514e22a7c3d78c270e1a09862c6913f064d082e77b8c268293082c1b88369041e04ec09f814909de276c1308c190c7a29b42ec82f9218109861b4820f027604fc04c820b029221c4600414986e20da494389db041a0522105c20f06d204fc09d836d258e2fd20a4c1490726437c397862b23210526310820d0c961edc3c3880c827f04ec04c85c306d20db432d813f02922d3c5a28b4d04161b9c5a5420b841a051c3b487370721052604c85c30c8604ec0a48b8b041e2e0c10587610f5a36a45b4887104c1082e32d85c3013204ec09f8149041e2e2c5c184ab0322407c8528e430a06501c2128535167a082c3d786d3037e025c22a8b788417082c144928e8417190c5b4820a85130f84130cb93153e292a105d3050c9505262e1814904160a6c5bb420b827e170c1b6814916ba083404c813b1702306c3c6856b0c3e3ffa0a4c13f06da04ec1b4865903220524106820b041e2d6c277885e841f196c373420b841a14d42af8d6716b612cca1784e502bf05a48b34149a07e1b5436b87650e6a051c1c8932f16b5051e2778da8827f02641b889bb027e13bc4db829b136904fe1b88099137626040a387af1f7a2a7c09f89b2828f196c1b8813b0b8626e43b18da90dce26da0a2c10f223504ee145809906e2051c1b6813b1066223c43d88870faa08342778ffe82770da41b885c30f8a04ec14380990c860a2c0a38b6906da171c09c865b0cb205ac0a48207030a0a548998d8513621f4c4db89b313761f444c085e31f7a082c10787af0f721d8c3fd91f7024201341e18145136a1ac422a84570cea10942418261051105263e2816b06d20dc42e182870132190c145814716d20db42e382c505b60a5474c81911cda38bc0c1811f02be33e435e8ffb007e41643498149098e0bdc6768b5685ef064417b8ced16d90bde0c882f700ee33b62f187fa85ef03fc17b8a86898f00fc5208a4b23fa01d407f8a8685b7051c04c864305162da41b8836d136233b44d9429596ba2e2c4dc8b6b149208342f18ffe84c314d429b86670e9e17fc179829504c20b6a09dc13901320dc41b6813b00ce01a47f4818482771f1414580990b860dc40a3836d0b8e196409d8c1b19ea2e0c4dd8a4b098e064468d8a9f10e22e4a68dc7af0f6a1c8439687850a0614d49478667079e0f842ff8b9306a618f42ec8cfb8c5e16d267ac4ef16b626dc523820d03220e4439787310e421ec41a98cb58c56370260dcb8b09de2e0209dc28b0132051c2e1837118362e0c4dd813b1715306e1458371028e0db465a8c1b16b626dc523820d1ffe17644388b84996b170c1b8814706da2d744dc8a49041a3ffc2ec8c5f90e22e3260dc1390f8a05ac1b8814706da171c09d89b11836192c3fd8fff0f5e04841038763030a47dc02681450d621d0c840915f1cba106420b8e5b060a394260dc14706e226042ec813f90e226f209dc7c502d64a7c2e183710b8e0b141b4813f027606441f48387071203bc0d580f1010238bc67c921b02bd1fee255864b0f5e1c8439685031c8614d42128fed06aa0a4c2fd86168f8b051c1628371135a0a2c59c836d01322ccc59e820d09de3ffc2ef8a3c850f07f40d541478272196c4b680990b860db41b881470b8e190c1438c4913d206443e28c5f10e229e462685d90c7a191c83187ae8f8b0db40a382870b8e1f142c68c4e8f8b16942cf82530ba64932143c36d06e2051c0a0828704a61dc44f8428786da0dc40a381410132528c2e390b50e2a1ee43258649050e18f443889ee851704e43e241478516050432d8139028e25b42e387fb04a642d438a870d0f721cbc8178099153621c46578a9f8c7a17643234a01841a3be23fdc1470ff627662f391aa8ff70a2c0a081390cb625b43fd85d324422a7c2ec8cb48ff7196c4b680990ff621de3b88a9e8ff71fec39887b10c8e18f43b88cb48ff73be410684598ee232c2145c3710cb604e40a3896d0b8e0a2c4c68871141618f42ec86470f5e1c3485a82530ee22832145c09906e2051c2e3828b1322177c22c87af0c8e18f44388a1888b302641b8870d13b242d2145c14309de051c2e3837105161164438899288b30c3c31e86490f5e) (ReplayFast.packedGroup 6 0x1c7431a85a48277063c41b40f78546166c128409981ee0dc409d8099028603dc04c813b06e22814511858d24be08745108801100a0da44f1819304b222ec4cb843300720ae49ae89d282871dc45114099813204ec2e180f7035a0da40a18c290cb608243738cb2841332fc0ddc19104163b220a1c13b0b8603dc0c981ad06d208340a181bb0412461455341bb837606440c9820d027603dc1b48a73230a06b41b481bb032204ec07b814302820c9c1298771185906ee0d68143032608340dd820f8dae40e2104cec91845050e1078193041a04ec2e180f7035a0da4656883d183903de0c981ad043a0da432d86590dce050c1048265041a03dc17b8c1914da4c945d2830d0c82098c33e839085ef06b40c98143041221cc13240f7841a35940a084ab041a0bdc389870d0dae1d9c39781c1037636a42678393012e03dc0c784ed0092194404e88190d3a1afc8af832d02fe05e40c18cd4865b0cb40ba818119cd0cb6695817b19b10bde0a0820d22964c945298f5105ee2e82132c19306e219641b4821d264a09941968f51138d0cb619683530572275a1a9cf5113f50cb67a8898884cb196499282090326050c1b8865b06d2087437381ad065a26143e4898d1326260c18784ed06a619046af87190e5e1e2c4728331027a0e3c1c8826523d214dc86a432d8cb24c940c983710cb60da410e86e7065a0d4c39790b886a708242558659264a0dc41b4821d035a1c341a989c325a6094c3b889e086a71c3418790b504a616943b885850de227443208a1e865b282c4ed82b9139108260c985c306e219641b4821d04122774509898f264a272c15cd1350e361cc485c42098286196c1b4821d0dce064c2e18209182a32a454c820d0cb24c943b28bd68413050c0c9820d0b8619641b481ad264a082414ac70f1d9108265d38a6f05f249ca0a1c5c301320dc432c865b06d208743738193035a050c65d8c1f154628446538ec90e161c5c89a932517c1050e32c865b0dce050c4ef8c17184a0504992934b17520c8c320870b14e21c5c81241438cb208245048a190956050c99289cd216e264438587172269050e3fa87f3061e050c09e9325139a19044c891350e321c6c38687210de21cc49698fb70b12161c33d86fd1f560e3a104c65903220824657932517b225ac3918a9b0e3644d2104c191095605046b28ec904121c2c389901f0dae1d9c7218503085a133c23280491ab2150c3bf8698832706b404c85c306e20da41b6865b03262fe462989ed03221b9c6258ec90e161c4c80f86d71c8610b4212809708aa31020c9c1930b860db432c865b06d20dc410e813b18b21b9c6248bf718aa27ac0d68a7b264a2ed43208ec90e161c5c73342758bd63bda0c9c6590cb60db409d81930dce18cc32d836d06d20dc410e819304ea1b9c5fa8191189a06b45d9864112d61c8c38d8e6714f109d637389e8832702641b68371035a0da432c819309da09d415c82951ea233ca15ccf5117e50a560c88d651d92157c996870a84eb0db409d8fe7035a0dc44f98191098a5284145896a832706b410e813b0b860dc41b4836d04ea064c7f3819113e5064e32c836d06e2170c10e81ad0132196c1b48295027609d40c8932513de27142558f5113ca122c4c382631abe050c3f1819313e2279c2c685e308aa115c2d28425085e188415c9227262e12947778d9b1df614dc07882cf0dd10a56992832c84eb131432d865904ea1c6414a93251b6a3f9a14ac295065b27541968dd905b324ec6d442959abe05044f789c50c82399c4c342758e421d8c6d4896b065906b610e80990b860dc41b4836d0cb6196414a86e705b22d6c5ae8b5f0cea4c947a88b57091613b40d688c321a506b65998b611482098c33a8535035a39f48ac827485b3196c1b48371052a1b9c04c85c306da1f1432c82d9264a28f45258a49147e08340c884c685b31964992948d05f21f4472c872106a62e2c16c8b3c86a70be410683930e661cd434287871ea20d4c24587d58c4e4c6c2b4435396d606441a947d1969e2d2c1068f51168e0bde27682f68f8b0da41b889af043a26f414a865913020be499289ad0f1b3cec89a4765a2f644d233acb5d136206445a24353936608341a945cfa80e22dc89a41ad835a06ac9448135006a03ac1f384ea86a72d1c5ab84c716690a561b680990276170c5c88b9706e227045b2820d052a415216dc29b16d10a561b48b5506e227040c887210e5a0d4c1aa86310526141c212834f0c2d087632c821d052a14d433a8666852b04ec16d8369043a2d5414a85c3172206441b68b6501322e5c10685cf20a91d860ff81aa8ceb181c30b428b8e461c9c3b286d70ef636a40dd855f21a508761b6813b05b608747f382950b8631640c8865912d61c9c63286070cce371429a84251d790876107821d013204ec2e182db052a0da41458c291846307410686750e5e0e4c17c8a728ceb1d8c6d484ed10e23022145d0b70e1642944b58191197e083438790b6843b026409d83710b860b6c14a83690cb604e40a08675041a0a2c10e8cdb106d19d64b68cb2898f40d4a03429590e20dc409d865b052a1f9c26388050b164d745118a0524be178c2d2845504b223a2310d2ff1a89178e16085a48b8f0614041811102263d7a263c659264a0a5217bc2f90916479a14ac65906e2026409d8295245a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xb1a3f3d44b1faa1ea23eec0990cb91f5e31b86650bed04de18e8167026d0c0697f83008f1f1e3c1b093f48f1f10d433285f8866b241c19a86350a4610d40678cfd0a31159e00d87d127d600e208cc51f02310e8e31d82238036337a08cc01b10b235a408c42198aa60d4a0a3c60723a904662a48fee80db148c32e406b8c0e199a034d03b0ad5019e08a9258804f0464880401ba3321e3c00d80271072120c0339365092e208a033c06b10560de48cd880f104e18fc27791b71d6d009e013806d00ce1072013d3650037006c49491992336006c0358949004e0de44544027922a4e24862806b10fa4b343f3822306de3eec3d7872d0ec6252429a89031232236429889128037240c8cc821900d60d14415919b0036226c441886d111213bc7dd87af0f6e1d8c3c38147027201b4034806712e1006e8cc802710560e8c2b387130f0e01b403390c50a6a10742418569040e006c298893c8acf01ac1d18567216e0ddc4774567874608640358345119a255469488010446474a1d1c21900d60d1401391991056159ca1283a3128624bc27792cd0fdd159e45988ad09de4b3429887d687474664013821900d60d1441587af0e1a202c2b390b50746094c31f863d13b223022b3c8db11aa13bc96685310fb90e8e3d7872d0e1a01ac8db882b00da01a403390b7027206142738207044612a448f93ad0fd108668cd806b00d224341118d8c804f466c10c401b80d2019c013801b0acd086610c806b00d2019c013801b0cda206c0ab83a30309206e03482191b19202e1bb806a843301ac3369012842b086405e8214860f149c89d41538a661972072c5e927cd038e22e83d081ab13ec21e406b9036202c17c8e9f00d603540718153068e226c187838111dd035640d80e302a60d1c035889b1016039406a830700d2019c190832304a604e44338185040e3be43978721070223bc1a8829313a501ae405881f0ba601ac0a9881b00d2019c418889105f229b441a87af0f721cdc77c82070e1a4744191483580da01a432584e92882152c469894c9063206c405881585f24f02405c81f0ba601ac0718153068e20e440588310c7a191c3d7870d106a094c85a8381102920d63b88834903f28fc40f48d389de20aa035c06d00d601a427491a90cca174240fc81f143e249a40fc0e302a60d1c4948949103e234c2f5894904a6206c03580671a2e46ac9e0892291a7038c0a9887d068e24a44a4881f16ca461c4918a9f0f5e1c3485a838111a52d962e9881b01c6054c43e83471252252440f82f91dbe29b631592e6947f01b4033841e82930c340a449f986e202bc1654971830a3b3c20e4153947e054a47dc0bd00ed159e0ab818482a70d2c071c97101c620ac536856711f601b4035806900ce13a448689f90a6a081c09c888309ce4874459863f061a452c81e87130ba61e1c21084830ad1038e07180d500d2019c4fc818b02a608d24b8d19b12e129b62b3914112aa019c034818b13f2054c8d18fe88acf4504536889b0ace20ac26289708acf2d94277806d00d213a44fc85350272159a5b2c207121929b6034806714da04e40c4497180d2019c4b84a6d90364504262806d00d601a403390c50a6a29b40c58d8d040e089441584e7243a23348a587130e1a1e1c9334a6da18a4b1c2a5882a92e32d940c548fb91f624360348067031523ee8a0892900d2019c4b8891511f64e2443e92d1031123ee47d8949115246648a0892912e2081c40d938910fa3eec3dc873719ae0e4c12982f1121925c6103894914da22a44b889f896cb08946c64a6d80da51024b8c139228224a431f881b00d6019c43e830d207a49c491a9364921b01ac033936e91f701a4035921d00da152c77148f59a3e46bc692481b903628fc48685df236e23d40368067218a152c415919b11f613bc32587b70f0e25c42b24a3fa3321e3a50fc06d00d6164c508c6070ba1281e1428d1493f3019c034818893e70c4c1878b3c93cf17a432786571e99276e2c8823f0b41275e73390fb153d2756029808293a7026416149b58122497249dcdab03723afa474c099059509a694d838a84930154124808301b244a4134834123890fbe1f7949691873e647d183eb1f5909a611f8055049209a404180d300ce230c43948dfa8b20f1a461c055049208fc0b582689177021c0468d82916f143423c936c910f543c855487389ce46a431c883690bf022c043808d1b3d20f617c897e89af3ee426b4837a5de4e7a124c23f04924dd2406c3af100b46543a24249849247123fdd1a90b3d1fd626485ae85d7350426a42498fea08fc2f3827101be489c1a0805500ce1674175824909ce4bbc94847f58bce05ac91343c9899201341e447f3809a4eea3f1c63b0fa3130c260803884a3351407682508f8b17a477b47658256364a387cd930b491ba6074847b1d8519f62cd82a30bed18ce3198e3503d238c2319c1ef03d639ba310c369054a0b1a0d2c47b232504de0d284c3026d0d0620b94f50b8200dc1a080d904e1178e04491488b8707f41af94908b13035c07584a48b0f16642cd8d408a87385c7f6426984d2020a29bc14b03b50d4e25d84e485730ae40ed432d9ffa457a03ac03f01f601d217bc3031e850ae68bc81ae84cb022c167909684a30464252421d85222c5a105c7b322064f5a104c2a5279106b605792bc8327) (ReplayFast.packedGroup 6 0x34e2485c90b233a342413f8ee092173bec5038ed691e703cc07d8d8a91df345478a83f11e350a1620383fb1b620a1477348cb919623bc7348d2c91df3ab41f58d26918f0b8c30a48b182fa43620a7d493029d00ae01588c7116200ac5f587ff13a2185c967829b17b922c60158bd28fff1ffc01588c68fff00ac56c802b17a62fac8168bdd09de2eec54486170c96246494387b90c6204e439b88ef25051fe624b8dca8d1342d45d3401b8036471a305c9a902822c6a015c02b0c2e18fc54486470f5e1c343d687171aee2be22f6c09300bb023c458402b8bda00ac31f8a890c2e0c346c1860b207a01743fc86891ac51fe631f86470f721cdc3d687170f5e1c84386946d061a40f40258fb7071e35b46ad468986d2244202ec63f1512182c32387b90e6e185c186903d0bda360c02e8141026f40bc658405d8c7e2a2430586470f5a1c5c3d787210c2e51b4129830d005640f42f68d83141a286c277805d13c2501c93081371a85017601585ed0c2e360c5068a1b061a2a2431f903d0ffe04e4a368253026e017450a460b8bda185c0158d83061a18fc54489f10c16313a2f6c02b0c7e2a2432387af0e1a185c2f6863f1512191c3d7870d0c2e452c09c8ecc8bdb280c6948c8e805718fc54485ed0c8e1ebc3dc870d0e6e00ac486861680574cd42f6863f1512191c3d787b90e6e1c841b8902d193a323c30b946d04a64b2409b8c97005630422f6c5ed0a56242c41145ed951240b46278c5d09de18fc3228c4506e202bc76c84ab18ae1eb438b87f888635214a3d801b84b6006a09bc4ef0d11017625d8523026e23cc97c85a7086200e405685ed00b936d68998d0a9b67094ca364d918a460bb23fcc02b0ff2154c25d84e502b20cc2428c5e710a1363609884e880ff01fc02e4d89857611426c2d407036651526c1d49328f621ca48cc371015e4a9a3fcc30d12311a2625586890ff135de5448d6d147135be2c589469adb18fc96992e704f24c326b4c2532565019e4fc806709ad359e16492af059535961318b609a873c84198491986262d1233fc5591231095e33f82569a83028c0774d3582064b8a581c0f3160526d62c589b493af18f44eb46c1818a1b022d1c45f0b451a8608186a09a57179c76545838a56160a68dc5231a6922ee04488ba9607012475c46c983e21b222a0c1ed0a811b0606186c0802707b400945a383da168a350c45d0d41006604680188a3f4d84581931509e62c5a19ec51f0679077633581dc90730e141c18838955b155c44d485190a23e9c7654309857a0c221cdc54b073615ea4c9c5d50bbe264a544ca890bbe17545564a8990e22a2268bca4b09de291a24ac495093a226a134c47308ea09a23e3c7c7227933f60778f590ab2139267ccdcd285a36247304b3f8c7e2cfa0a7c635029e22b215cc2b903092e1696d8b8497b72fa42778bda99eb016c01c4cf382ce26d251fca3f05852506293894099db04241634ce7821a4b2a544c5dd0bbe2a22672c52b10452df62a58b7d1135337e7f8866699b7042c1fc4cd9a7920d3c16fc60d08790b0689882de84972444160824a9953016402d81e4983f00e45a0c8ad25dd29362ef8a4c94db20cc2e98ef7183e32a40b5929f14da44f41c3861494db307c2e98ef714da2d0253ec5df14f92d062ea8ca094db307c1bc8ca90dde05ac94f85d31dee167c94e8b41269e177c5364b418b3e164431a85a71dee2d04987825c99ab12fc9d04ca99832307e2c58aa98ba6167a479c5531b2115fe29588f28927124c2bf4a4d8baa29324adc5df0baa256c5544a7d8baa29f216fc27105be0b0a536c5d514da2aa260dc0d901da128a60cc5dd2421053e0a7943296cb16349ae4163a262058a5b1c8ad0b3d2d06357942302d6224c2118e0303092a7678b818894db29344c992cf153928fe96582c69067174c9cd88330b3e287e31a859105d5274e0c48145030d26d62c7854292ef036c075823492e3147c32e495b89de2a724aad3d30bf114769a68d4b0a39253625a863a92930e1c077494381320b22439c52d09a214b425b8d5d09b105b60b6887282cb0c640b248d98cd6236249ec883106d24be1f0944a925312f44624927887617d2466c371113302bc29881e08c17050481e422b845636fc46688988c13182430580ee9247378428348d991b2199a48fc0d91fbd24662ab80ee922b046c44d491386de14bc98148ef84a623ba486d2d32296094c09c88ee920f236497b4903886a1ea2477cf7525aa27e23f7c371015e4d6a26bc3710fdd010602091668037006c26b48db803626d2439c01b10e51f8e00d87e28fa3006c3e848d9803635a241bc01b106d0bae00d82ea8b0f006c2c348d580362d02469c01b16c5233600d895a84cf006c133444580361112462c01b240d181600d86049183006c844419980360662065c01b019522ce00d9356915b006c4bb48a9803649f217ec01b05f9226e00d93aa83a7006c0e9489180364a82444c01b2701220e00d93668923006c248487d80364bf2436c01b1189219e00d90f690b3006c84248398036432a41ac01b220d20c600d8e328e03006c38047bf80361efa077c01b01dd00e600d80389057006c7dc48278a52208e00d8e1c903f088c761481b871e0a4c17888548b0708942c1480f89b65062405c593274d200630386fa8fdf02bc16447e9a0e2)) (q (ReplayFast.packedGroup 6 0x4fba7adc1b51b553d56654825c86df0dbc3368fca9ea31dc49874f4d915a16927a1d029216d3cfe2f293e69e77094c6dc807e9e6f08340a08f768e3f1c7c3764f3584b6096401c46f584861bd203ec0fb00f908e611c943704f2517a2e4c5bf0b913cb626d87bc9e47253c31b80e886af0c3c0c88f23051610941ab8293069d39f612c852d1cfa35742184f29a37a251a791c14103221a449378e429c130cd42c682a524be104443e894f1c123efc31d4f218ce63f1a78fc7bb2666481278ec0d901ae0e2a3ddc45b0f753c6e089810708a134c61af905c88d342043a184691a62478278ac4470cb93bf6875908c9deb0be44ce4d679ace3d5416145c98b924bda687c2851a1e0fb468f4ef381da43e2777c263134d3b768a6843c89ab20ac26a4d0f9a1e3b72773c4751ad93b9623a92f69dc73c042348f08847b018c11e4ee1841a15aa76fd47b1a8f3b5c7ab42d58e1e3b7a11ec23d05aa351a3ebc035015e1f043eb4d6d9ada4bda76fc9d30b493b6607e91889bcf4e546f38038971f008412d80ad0ee22e3a76bc63524be20aa676cced147d3b4e7f98d2c9d9f148c95b4ecba8820f746ae4ebd8b1a497c0674eb98cd23f3a75bc31924ed12d625a92e91c8d3ab62c6906691a711dc4694163847e058a755ccb70282288274fcb1d028226aa08dc0a702350fd61fa849e886f06445c843db886e0f6a74cc433269d34b68958d2c9d2b124420e4e93885e2552304c6090bed3a060b593f113aa061a22bd1332236044c22b4e7d8a5a10442198e6f85761152736c2a309ad39a6219803893b714c41b5865d0346276a28cc525267e1462733c4330b324c62732c4992081398695c90489073514417285ca87ab0da415283d5015a029c208808f10fa0d9441c8ddd085e17e272fc5930c0e51441f0944c9cb31f3c4134e358ce634345be4e0b935238a458d4d3b8e72454a19ac43501d218d419a4d0981320dca682ce351acd33ce27d8fd48aa3051c2a84cd58f6e13cc8fa4c458f9e3112378c03519a9165e2cb86f08fdf166469d47d78a621fba3c7c58b19e5159e1ae87d68a3314642b343358f1e0cd2145c1410515257e3368d0c917f13c471446ab8c0e44f22c2d4892299146604880950a3101fe8d2807e82a30dc48c6407f9a0a3424705895f0b0a05442d28635117e01fc7e68663112501fe2d285910c6e18d43b8837100fe22b435581cf1acd05461c0858480ff02a40a8807e9a0b161468287711c66185c650863d0c8e1ebc3868e591d9938d602b8e349cb304e485b83811821376625982ea9a0b34242c28d05013205ac37785330cba16943318fec9a0b16143b8866b0f8e152c6aa928e991f3b4c6878d049407163c2d2495f86f216121a1c63506851ffe78b870e8de30c5c4af4409881241222c2c5850ee22f4a2c2c5850c8b1dc454a431386260d5a2c2ce591c7a0c3431f8a031cbe1dc43ff86451b821ebc2bf85a50b0a323c31f84ef1bb232f2322c771191e38cc31f86450f5e38f418685a50b0a1bc472f87710956325a72fcd09140614943b890010ffd39761b7866d231939668168a0295fb05cc57e4e29828223b4927864494071dc45e987711c52323c719863f0c8e1ebc3868e3d0ee234a45014e3d8ee2185a714cd091c7a0db42d286350b1e16444b08e2905d5382e32192b29a131dc45884afd9c76139a3e8cd0915f9033e21a80cf054600e43e890231c15394625f93469c8b196c16546f985aa1be2508c58d1c762842585cb0b09e22bf2720c58d128d38f63b8802a9c7716f47ea89369c6b34b41fc80d9056538ce2e9922115112dc60f98b7088a7351428984529bc7378c51d4e318922115a717c5bb235122fe049808f01a6037c45f4e29812634b270ec7cf1bb9385e1c489489c1b306c6a24e038f5217aa6fbcf3122c617e26f2cfbf251213926c6cd8d09c5343e7698d0f04f234826f1c2f915f537862c986070b963fdc2e84545a8a2181c2a24ddd8c1e1834077430980b20c226ecc4ab0de1375e89593789bab181c17294529b9b0d5c7218dc9852610941a749db886a148c9fa85190c6a197c83344c7841a131a139c273140e276a6dfc83d130d363e2e98d8b9dee2a226bfc37b21b906b629881ac8aa319ac303945300d60a7c2a84d77871203ba6b6d1590c29356e2fd85f50c1e437216fc2df0bf515462a8838a9aa74fbc3334d5185ce350e2fb85f90b3210f269dc4371a7318342fa4927921a024c111892700712f6e245916e85db18f431f8bda82bf154c17682190cae057a684c4f3161d0d960fe8364918725dc94243f5a57e1152158c599056234221f7c3ef25da34e47cb83f31f1d0fbe46183ef1f260fd47c64d3987fe0fb47d04d2da8fe0b0a48cc5fb123217d2693cfb118d934569b993ec9a1b18349954d09886617ea667c479253532762ab84ea98bb0844273441188660d3a205c6cd15b110260ff84e8880310242008411080a102c69b4c458b1a234a5eed13d08ea1f1a56cc5931251103e6c78ccf07e235fc002840f036a3752494d27b125200e250acf3122c624da207cde307e23792204c4010812101c1ff8d50881334ec2068f968803103c20484010806354a204cd4d08123eb223fc47f2535281e17285bf27911c7638e94931055278668783ed1a19246617482aa921b17dc2fc80950445103e7cc8f93081e) (ReplayFast.packedGroup 6 0x11e1de8f05044e3c240d286251d5e1b8c6cb8227008e3c22312c3bd1e0a089c784845f01e21892371c3bd1e0a089c784845f01e2042475786258ac207b429e872b0dc6084a229c1b908a5089e1de8f051dfe189468594570d1a1d0c84083051e0213841138e388d470ff427d8511240a3c0a312ceff117a0ef478280f1020e043c3128d971d5e3c042708f071c72158c0f587d71bea014c351869d0d3e1afc3b786e122be13d43098e75098a06c492946a3877a344478246259dfe041c6cb8049077a3c1418287450ea21a6c3124227807a457c9228e74807b089c6cb83bd1e0a042c778803d0c3a199478642278d46089a229c4531be91a8e783803d117a0ef478280f101ae041c0878d971d5e158c77f86a3036206e40da8df51cea114c21487579e0613ec22d8d3b24091a8e0838d97077a3c1477f8f07021e3abc2b188bd01e2490c34f86a30dc21d7c24780cd1cad18960838d97021e3abc8eb8df501e2035c04d8625036206d427d86a5885239d2312c0f101ae475c04d87b310350e563a18304807b0ef47828f09034a00f2141c6251e1506962ae8f06807b3c240d28f010506365c01e8eaf008f043c68583bd1e0a117c45e80f1091e1d6434d8796807b021c03283bd1e0a117c45e80f1007a004c8a9403d8eae0ef4782845f117a00f468581111de20b3c775896b0eb61d6484a869b008e4f5c781404781e2011c7688241072a0d844bc809e807b0ef4782845f117a03c4352803d117a42b4a3447579e1a1f047788111022a01943ab83bd1e0a117c45e80f10c061a9445e909529a11d5e685803d1d5e021c1de8f05117a004c3469468850706947808f0905063c0c1d981071a160ef478288bd1dfe010c3dd916d0eb50a0e1de8f0508be22f4078815d077a3c1422f88bd01e2123c0848eaf00ca0ef4782845f117a1d6c3ab90950506488c009428382163bc406d82d3059e3c3477585f10506453421f428382163bc41678eeb05a63c340838d0b077a0a0c78241a5877a3c14784845f11e6247478183b713f2365c083810b1a163bc416982cf12d63c34775875b034a42b4141c0a712a63bfc76d828293f33c241de8f0508be27e4351875f12d527e678488f3123a3c0c1db80d30f2e342c088810f1de23abc16982cf1e1a3bac0d285f1200a011c8eb85231da237d4a1a824119e925e60da8e74923b0ef4782845f12d61d643a883bd1e0a542477f48f3877a3c14784845f11e6365c083810912d6342c75783bd1e0a22f4078891c92d722f41de8f0501e2123a48ec05f0eb61d5c8568013000201da479c8f31d5e043c113cd0b007a22f4078822691e73c240f68087077a3c1422f88bd01e23f5c10388bd077a017c68580810af6247245ec3bd1e0a3c1c456c3ff1dfd2266778861d1e19206e6fa84531e051fe63bf85a28faf06e478891e48f830ef430e8f048e3f187477845499032365a229c1b1036a39d409391f2877b3c1c089810d1b2e045c7578eff1a1600f420394690d1e1a6c0898d0b021a365c1bfc03d01e202721b1c3611dd50b766f792f6853b19a48a741e383c60a4c954422581520b2a0ccc0ab08a9019e1298e328063387430a402780623dd41b88899024e08940489339015e06c403384d710aa096c79a88ad1b9643ac77983ad27361f046a2802703324124845934f20f617441bf802b053a09441f485e9069601b440d88bd11e6462491b8da2853b4ce4033885509ae3bcc1b8803111320244875825b1eea049c6e58027115a3cd49a780af0f82066483d85d127361fe49ff85ea80cf00c47ba83711132049c1128091015e019c79a87c1269e45341b192ad20b9019e0188f7506e2226409382250122019c9878f4c80cf27e416e8371006222647ba8127044a4ce40d184532a4d00c60188067044a163478b42259d32163492f87cf1e6a39b401c4067806242ec3eb8066835b41749a9406786e214c405781e300621f3c2c68549026a408a018cdcb267214c49d2803100ce02bc29883711e6a4e440d640318442086c1129339015e14c41b881b100624e6c2c787c1269e169480288c108de422c1fa871f07d221c41de829d10aa0e04880910f069600ac036881b117a48dc6d285b31b2d206e69992371b590ef61de9005006a4d6c0b884e68e3f17a49428dca8a934ce479a806687233b24385901f214a390c6e48ea080db2cb41c8806d185625e46518e0919950e460368c2b165a42ec665406d965a0e440368c63173604ec651439180da318c38f8bef173628842a48cc7041a131c1c881910e5e330c38690b702723cac755454994421c7c5f78b9b1f1a501c0c7819119861524904896b196d1c7e38f8cca827704ec09c90b70e161c34852872f10361bb209dc531015e0dc47ba81e3040e04ea38fcebd070e2e6c0368c631eda0a4c38f8aae9d7b28845cd8ebd1f1a0b146614ebd965a0d344bc8ca31a363af27c6cb9b0e46405485b90b5194604e4755825329093db6596837100da25e4651858d0822135c42a925f0a62220c79a863b219e3f0a4b5cec90e1642944b5818f03224e1c661406d80da0ddc615406d9eda2884596836d0cda2e6c6658ca300da24446dc8cc3198e32dc19783569edb0dbc65141798cde15ec8c78f6d228205e42744f8b9e4e3d7c13f8d4c9edf31bc5b5814113ed3db69018651097a05e42724f5d8a22))) (q (q (ReplayFast.packedGroup 6 0x4f74784857304063abc2298b028417027c7838eff07da026c2ad803b0e923fec382915f09f239d403f81271b2507467838eff07da026c2ad845d01f2540c24741c79e0e103440c41c39e0a3c2c23887bc8247026c2ad85a2813f026c04f8d970246074429591ea82473bfc04f8d9703a23abc0e38e7503d2026c0d8855b0246342c02180fb04261b7c8568077036b101c7834123813e365c0e38e7503ae06c404d803d036a11c420a81731c721284091855b08923c0c2b88f0909fa119436441b5813e365c0eb809b0ae203060b984e8813f3bfc06080f301ea027c68540c19e0e06c40608e39160613da0d2cfd509c5030602481b11aea06c404d855b1ff61b848af86131cea070c757409b857a0fa41968eff034a082c0d882650892365c02487a71a16106420a81731e163c0471c83af0182026c34e8699212a1afc2348fa922be3c247868e750392197c78a40c1857a0cb41f4820b036209940d284491b2e3bfc02487a71a1610547808f0702e638e406080f522ee3abc3a481c31ff606d2132c32d04ca0692105c1a5065a00f4105844907f1082e1968eff057a0fa46cb820b1a161054780817d1d5e03d41d78d9700920f1c39f869d01390fd636d82f3042d089e235917684170af41f48548834b3c1c1fa8d97044e069429e820b034a05cc15e841f07ea365c6858eff03620744757853f09c23c2229ec12529310fd60d28173057a342c1f48818841706940b98d0b1e060cb415e83e908263c041fa8f03057a0cb42098f0108c63bfc01e81a502e6342c021805f011a0fa4047820b036207440e38eaf1cea03eca34853f03d21a34784874f08e6080c1bfc2cd01dd082e02b822721e206967818eff065a0af41f48e3906fe104c20c8f011a16010c0d293d71b2e1d243a68ffb0d2e457ca34820b1cea3abc27d81f500f10dfe7818eff057a0fa4783837f00ae014c02d8d971a1634047b0437f9c723c0c1bf82bd07d20cb420a8f0127ae1d247fd817d1d5e07ac8558003057a0fa49eb87450dca3bfc1d883c686ff38e477f82bd07d2089c68580430a7a01ec346908122be0dfa03dcd0b00f633346fe8d01213a365a29eceff00860af41f481b11606365c0e881c71d5e39d4256946887eb06946cb43d18e8642041e8801521550cb677f8f071e0a0af41f4832d1e120fd429e8eae8b4717f4a2b453d88be15742d181030e7a1d7424743f59e0a0cb4784845f1e0e15740b88e3907ea07cc73a83fd09f614f40be87831a1642b4a2b43f59e0a05c471c915f1ff61a4ca2b839582fa342a196c32d1d5e05f415e832d1d5e0e5471c8f051a16515c34690810e721a8c0da432d857a0cb471c839582e651c2196cf051e0e158c08182bd07d20e541968e75024e07fc91f875703510cb678282bd065a342c783856307d2089c8af82e90d8a3c043b9841707c213e44ad8f0a872b07ac7828f070362395c36e869b2486365c0e38d6b1ce90cb60ac8207060b01bc0c542e9865a0c1215ec227072a3c1c28f83950b863bfc7838d0b080e4acc40c8d9705d2023c15e8f351de20eb476c42e9872a0ba43c783be872b0e543218f071dfe00f432886711fc23c141ff85c31a16515c34686930e864204382830509f23c042b184e11d5e38e40fc915f046a070c73a43958c8600f432886570cb219c41ca83bd93aa342a1cacf091e0e3bfc01e8043080e0ef475783950aba3c141fa858903a245921cacf071e123bfc0218407077a3abc27c81710ed638e41a9908107290ef62af90c728d10dfe9298e7485d304a42c5927a844f089c68582e91e0a3c1c1bf8e39115a131477f8f4128ae1a3484086250ac60ef2312d40d28ad089e11385c3807a27521bfcf0705d23c141bf840d09ef05cc685437f9e0e0ba4782837f1e0213142708f090aba13d40b8876b0ff23aba1bfcf0705d23c1427b837f0ac605c475744f78966411a1deceaf072b457c1fe8e7486ff3c1c1748f0507e6131427a81730e0a460c6854227896640ac174837f044e3c0414d83e91e0a131401e83f91b2e3bfc18280491019089e14d83e91e0a131420b8d0b1dfe3d0402194571faa1a3c78186e5044d0dfe4198f0a85d30a6c24f82e91e060fa477f83b1098a1b9c7108d9700920f1439d87410e861a5c9eb8ccd1e02105468542e98536099601e846f09450936a3384f6844f0ec41e241b5a2be39d20d2c3b308c6344c666409f82fa3aba03ec2e91dd5011e1ca873a807b027c6cb81071a16017c0858ef1044e3c240d28eaf03da0ef47828561008e117c01e88bd01e2035c1268eeb036a0aec76d807d0d1a1a4c3708d31042e39d417a85e2849b017c0f6856108be347413286e1215a085c17c807c836b00f406c824d06ba0aaa04fc2271e12069475783bd1e0a158422f88bd01e2123c3ac869b013e0dfc6fa81a51d5e011c06b81b1036a1a921bfc3bd1e0a089c78481a51d5e158422f88bd01e201140dc90cd013506960d2869d01ae036406d88311b2e043c1bf8d0a834b035c06c80db1062365c0878d0b117a42b46664047844e00f431c84fb008e069473a85170cb6148c2e18d97036a06dc7578df5021e0454312805b1db60b2c5174625807a13ec02381a51cea170c6cb81b71bea04a411392091f49170e113803d09f606949048e75008e06c40848eaf036637d40949498834b011c0d885c30079) (ReplayFast.packedGroup 6 0x2ec247875b0e7e0f3205dc0d11e0a3c1c0228d97036210940798eff07fe010c6fa804d0d02157422f818f017602e408181051d5e3bc40bb82b7213a38e47758ed104762dc4257892281e7342c07f815681a301146cb8425007a11240688f0901e6142c07a81b11b4e485c685815701fa03ec7788eaf074a0afc2bb925081eb03cc289803d008a365c0688f0908923c1c07a937103ea369c7578d0b0a7e3bfa07ac0f30a16010c795803d008a365c0688f09089211bc78384251bea230407a8da70166485c9658d0b02ae007c77f807f01fa069c2648a0f1de20da41d4912681eb03cc01e80451b2e0344784844908de3c1c04a8425038a4cfc75780f5087e03e468580fb02ad03e6028939d00720bbc33e40f58abe010c6fa83ad076e3bfc78084c907da1712079c03d008a365c0688f09089211bc78380431bea4f2c7ea843d038a3bfc78083ad1d5e13241f685ae81a3112404a851103fe3d7414080350046166482480b51bba3b0a022cf07008637d401e8097008a3abc0dc80f5002a3c240688e7503fe230477f84c901e60bec71c40f38a224f4409181af06d636dc60d40d1808a3abc07a8f09008637d40dc80150136080c04f86b501a1027e36f809e808b01146858f0701e63c041fd8ccd0d1e1b940218df50fe63bfa079c425008a03cc784807d808601ee2708188808b3c1c0218df5007a01141db8eff099203e420a8fd302e205dc71c807b1cea01f48e7407ba00a164c04a81f503a601ec30482a7272503e60228477008637d401e8f05002a06c40db8e7502ee236c71c80f91e1214441c1876081f303e422f812a826701ec91f8353035101ee79880950066007c09a813309ca2b64a5e40459dfe3c04783804502ee38e40218df5031601ec0e1cfe31e11011678383e91dfe0114066c1771c71011678083af008637d40229177019a478c35e86e50791011626480451009062e9ef8ffd27b901ee7808f07008637d47828015036206dc73a81771c721604784855d08ba07cc03d40f5808637d40228f0701ea07b40dc855f0c0105c60218df51e0e00f477f84c908ee10940b88f0906a612942ad80f302ee472c75740f39a1603cc0ab417189f6010c6fa84e10a2238e473a81ef16a50576801946508263bda0abc1571e05038e3bf874308be1574781847708f63c04786861929a216c407184f90c06191c29d83b50bc64aea0abcf0702ae3c142ae8d0b081a117c0218df5007e057403b41579e0e342c01e846f02ae128c0218df5007e00f422484471b2e3bfc20387a7036206e40db8eaf1cea4f3c92841579a16156c78380431bea00fc77f8407099251aa00acf051dfe00541ff8f06802b3c1477f80431bea3c1c921869d0d6a03e4264906d002a19da095c087008637d401e811f03e641448f182cd0d7a236c34d91d71d5d048e94491fb035d04060218df523ca517435e40d1808637d40d981211e0e41b477f409f807a230404f82e11de1027e0f4803d11820bbc786810104263c1c77f80431bea048404d906d0abe1ac4784874309c2089c780409b840e010c0c3407d873a1ac203dc11f2375015e77f8053a7ba4b148364049a8ae43243dd40438136027c0218e39024a012478291a302e6342c0e3807c8093026c02491a3008638e40928eff1e0e05cc685840701a101260248f0108e2010c71c8eff1e0e026c2ad86930e0a014c02b81731a16101c27c807b1b163c2a03dc09f008638e404d80491e02468c1f381250b761c3a02bc0491e02027c04d83b91eae38da029c0491e0200f404f809b092e0fe46cb86930dc242b40218e390ab605c47578aff1cea13840218e3901362b14166812503f650ec04f803d00923c040b88eaf082a342c24b83f91b2e03cc043805f1e1215f40f6909708da1984786404380923c0477f809f00a600d4094812b024e39d402b81231a16010c0ab8f05031612b403d418b88e2104c3de41578246342c02981271cea3bfc25694568247048c04d817d2761048e0298129006a007c016803300923c047e9858b1251015e0958129006a01247808eff1e0e0fa41ff84050385014e77f8f07007a014c1f484070779014e0ac809f0136015c1828d0b00a6468c0ab405780ae39d4783809b0ab6457c3628ffb0ee61a4c27a84c5072a034604f8ccd00fb52646cb405780c23bfc0e88f0903e6062c0be8d0b00ae3c1422f812280af027c68c83fd1e8205f4685834d09f60124780803d08e2236c0ab82cd0136156c02b805b1b2e3b440438ccd01e61a3406890b108da3fe403e8f0c831707440ac80491e02026c01e857b0316014c9fc41d18122056403080491e023bfc04f803d08fa07fc91f842901de3c0c27d82cd011a0744757818b03d6014c04184151e0a116c081932683a33bfc04d855b0ae605f47828f1f1a1501e602194688093026c8d1809f0092365c03c853d1c7101e60ac803d013e01246cb92f3079e3bfc04d84e90a8e153404c80790ae239d41748f0480930f3c04f809b0ab6074478280491c7213a42a3854d0ae610a475782bd1ce90126024809b012e14a413284548093082c7818463007a027c1fc8d971dfe01241d78f0707da237c01d420b807a027c1fc8d9703a23c141e7809b0ab6099471c820b1dc615cc75782bd289e39d215ecd6b15fd09960e88f051e0e3bfc1f6809b02e6342c666868d0e86)) (q (ReplayFast.packedGroup 6 0x649eb83e90766118c00b80431bea047c03280131d5e023401e91e328e647848af81e706523c2473a911b1da2012c21387530cf608dc11d8eeb1f3621b41b08f91073e0e5c1d085550356013c165401980123c0c1d9846326a21d1200bce391e02002478180431bea342c01f865527ae1d243a68ffb0d2e23ec8f1401380263bfa00ac243063d004e00c8017002a365c0098f050ac2002478180491b69006600980171e0a158408180091e0611940218df507d23bfc02683b1091e1d6c39f93b91e0d005e00b80091e063bfc1d8801308ca07b404680431bea3c1c264803b1a16006473a805109f6014c04d81fb251206bc8ee805707da3c047e88f071dfe002478183b1008637d42648013003239d4029808d08ca07b400b803b1a16026c0fd805109f64a240d791dd00ae1014785836b040e482c6db405780263c1c2af8009007a16bc638938d1e0248ec1158c77188a00aa029c0091e06023477f801308ca07b400b803b1a16010c6fa84c907620fa420a85af1e01014678380091e06004c77f8465076215043c087510855006609081b309fa41b48e68b98802f005c10380430319005e0048f031dfe0ec400980431bea005c1f484151e021fd47834017802e38e400985350012010c6fa8019024239d40fd8057035e4d346a54019802e38e40288ef11fba3b4406480bf1dfe004c0f680091e06010c6fa803d00a63bac16b823b1e1a006433c87ab0dc20244047855b285a084a029c0171c72014477882cd1dfe004c0218df5012608043ce8f0100be014c783405f808637d40d881b928ee365a028c03d059e0b4c7758f0d012619e200bceff008637d400991e500a2342c0808d972266010c6fa811f00123c0c23283e9082a005c78040519ff61a4c35f86df017e0b340218df51dfe013400981ed007a01bc03b80750caa0fa423884a50ab6014410b4057812200f416680ef08ea3c3416b836280a30e341798d451de1004e78480091e06004c2318f0109c2026a023d3cd1dfd01167ee85a68077017c20380fb209e01e2009cf0700123c0c0218df51dfe013426483b10026342c203946f00f1004e0218df51e0e3bfc2648f09007a004c78684850e02365c04891c9024239d2009c0431bea3bfc0268f09040a00f4009847310b23bac10382d700761efc048808f1cea076c4678d970f8612c201dc0091e063bac77f8ef10076422c7688fab0e061d542e6403b9de2186c7854013802a365c7838f051e12010c6fa803b1e023bfc00993cc807700f404787011e1a081423e80ef05c21c7a00ac0431bea06e400a4017a3c21b143a6803a80133bfc02881b1002e0edc23b807b001239d40238f0903e2010c6fa8121008a365c783906d0d62420436393df032e38e427d843d08923c1426e80ac80a301146cb807b00a2011c78480091cea3c1c0218df5007a02cc2248f051dfe0ffc2ae84c909ea010c6fa81210eda1dac82c908120da4f7c0d980b0802f01146cb807b00a23c1c0218df5007a3c0402b80b308923c1400b8efe80af011c7848f071e02010c6fa80091cea04840d8805680f7011c78480451b2e3c1c2128d0b02ae03cc07e8f051de211240ae83091e020fec0218df500fe3bfc264824d27b9011e0218df5008a365c783804708923c1477f809f1a16515c34786e5279a01ec780409f808e01146cb8eff08923c1478380431bea027c00b8f00816338e4056c1771d5d027e02380451b2e027c0568449076e02c478285a7082e1e8c90188988163011c0228d97013e02bc2248f05007a427484782831de1027e0218df51e0e01146cb80471dfe132402684491e0a0ffc0048e75024200f404f80b1036241b435c87410799027e0218df51e0e132402683ff00a2342ca2b868f0dca0f32023c479008637d40048e75024201146cb8f07007a3bfc02380b7016a4e740d880231a1641b4253843d0d6202f427d8d94808f010c6fa8eff009a11e40048e75024202240228d971e0e00f4023802300a2016421e900d1a163b4427d805f080e34fc7578267059a0a7c775823b05321bf4856867b28ae0ebc782815d1e01011e77f80451b2e00f405981b1013e3abc0ea8046813f010c6fa8f07001239d4090906d0d6a07a426e8f05013e080c04d404786e2198c32e4017808e4f32004c0451b2e025401e80091e1211e40ff80ef002e06c491f801f006a02c4527870110b9005e0688f051e0e01146cb80091e1211e42888eff07fe010c6fa84c9009a07fc01e809501de02ec71c811f20da1ac435c90b10e861d049ed8f01297a0f1400b80e30ec2071475785631a69038e166834d054e0a5c77540bb80123c240228d9700864f440e2818d008a365c0048f0927a207147578511035e04b423c8eff03fe00f404a80ef01a23c1478380510176293c1538701121902ee1ff80431bea132402683ad076e0f1478080138e7e1d6c350400981a23c140228d971e0e010c6fa855d017603d40e28eaf03da040c10986df0d7e4f7c71c81fb1dfe040c2ae81ed04261b7c3b786b50db6025421280431bea00f41ff906d00120034071837f002503d605d80451b2e10940688f0501e60144783855d0a6a010c6fa8da708963bfc35b84c9141215ec75885790cde05dc4f48a0f131a38e417c85df03163bc478587a31e0102ee0688f051e0e157422f80431bea3bfc02684c907fe) (q (ReplayFast.packedGroup 6 0x1b5c0e0809711d1070e0c681b327ce152c2f2877101a106ce4c4882104a6290c0d281b3150a209c54041b38366295c186818d036a0d2453a41b5841a4dda0d9c347031906968a0818c832f25b432b864e831b2a040c68a8512220264516418d8ab606345428a8b1312290c9678a831b0628b20c6c0271459062e6418c75259e27f20c3cb09004e31b20b8c8bf00a501960b6861702e21c940328b930b260de41bb818a80cb05b41bc8187172e05b430b85a904e6292c59e826300c9061e0b887b50c7a48ba0b8ca4b032e02fc0b88b97031a2e4c0c389d71679065e0b88b97031a2e4c2ea8187167a18fc3c28617158208242ff8a4b04c62a7c2db87ad0c5e1e7a0c6c617172e061c59e8ac1149650943d78721028e16340c5c0bf13e620020c3c37902d905c60b6861715822de466989bb1d9e2e2c95b878506f22cf42c68f4706ee1f145c78a4b172609cc05f828716da175c3208263032239fc3b882531cee05c473d8707088e33c42fa83f10bfe16e20b8c5d70f0a1bdc1f584030b721874147416d82ca2de2080c60728a2051c08041658c2e2d7c0b28b931582292c17c80271376162c92f888f0c0e51443d481711206051c7a3867d0526109401c8b8b017e2e5c78b81910d1604ac59e8053203a05b20bec30b0c7505960be816516da16a430b81038b1a040a0b2c18716be19a452582f902ca4c9459e418796f22b0444780271c12185a0bed321172e2d7c40a8a4a82ef0be4341416582ca2d7a03bc37700ed05c630391fe82db223c2c58a6d0c86192c9ae816d00fe3cd443883e328822da20b6c87105b505963c680be82c71634011925f19b21dc486e8d5b01da10f2067cd1b019d055ea44815a823b027c3b8410387d20efa07fd39b1bcd02fe05f80ff264230a207fc0ff02062d3a07fc0bf11ce2b946138c0f28f616345b28e6724be00e205fc0ff00a6301405f8c29180217745a78e2902da277a081c11d14e102fe5728f47017e3ccc5fc40bf94e20be46128171020603fc0298177017e303c01389df169e05040ab8dec817f040c0b88a71184a0be40bb817d071a03fc02988e70b3a2d3c61381630012098c5d481651e6a061c24f8251004e277c6c980be830f30140c383f72236303c2198f1a830f3f7415a88cb1e620d3a0beca7105f230940b881030ca605de1a38b4f17523ecc9694171980a1784538416d95ca009c607415d8cd24632081c2530205055e613812d8b1a1ffa095c52d0861048e1398f26824312cc01a878f02ce18ec68a93e8823b190c08e8c251752162c2ef811f9b66169208ecc290bb22ea461381059b661dc2081c771184d040614f82dc81ff12cc14440fd9bba207a07dc47d08fd03e62948ec681eb4bfc89140f38b1a1dc492f8259054a104445440e385ca413416140d1a5ee3b9c0bc40cd89d24fb42de9224805f00bc00e915104b903266f587e0817f050470040bd9d363d6c75f40bb8176412c37f40bb8d9e1bfa05bc5290fb902d60c88390816308cc10f837b0a9e03ba056c7790e46373203bc66d0c0e0dec03b806a813f1634074825904b6520421d80388137251c78b837906ee0c7a03ec6f509c901ee1068ffe80f3098c0044077a8a2203c40540758a620dc405781e309ad01be04980950bf50176a2481a480a7014c78c805d1961017e7da922905850176029805d17b2017c9be827300cb0d24004405f80a60174338922c80bb2f6454d8c4b05f22e0c029884b061a094c1c793fb0e6232bc9be871b0e95015e12d8c1e80a732cc0248bd90c7e2c5c5c18053182e322c0138a091b1e51b48cf864704a61ebc3908d8518960db48008523194e064475082930592112c4514053970601245ec8cb3162e1164129946d15362a242ec8147195d01266588b83196629b41c08c170092181c657863d0c8e1ebc3868051865e42d2024c381182e2e0c6458937084a4f24149858d162e252c0138ead23fe497c5048ca71106064431d8ea109524082023c52900fd004e00985a6808700ac4be403f86f20ddc27f403d955a4a6a009c249108e004c02a824901261f6c04c915100ba167c1cc863720864e0c27f4013802601545b1403b805a00cc0b640138492004c0b28ef7007a00ac0408167006a00cc0168dd9097e211c8c7929f04321f1c70984e527d2002480285590cfe1054166803f1f0a3e047b48f7908b600ec0be8235269e383c2648c908077392401d8186807f0b34015806d002e16b4177811d1ef63dac7258f871f06023422d84c91c2205f40938ec10c6647b201ec08102ce00b425f9475113500ee0938ebf1d36040c9d94013897e00b4019805500260f7c01d8605040a02044a4403b80260f7c016918f0696020444d40178bae2a82009c1670ff5002601d8d0b1dfe06d40218df51dfe3c1c264803b0312059ca4e80091e06005c78484650762342c01f80131d5e0f1439d87410e721a5c215849b199a13ec73a91f91b2d005e01d807d002d00ee783803b1e0a002478180431bea3bfc02683b107fe13241e2873b0e72542201dc0131d5e03347838eff002e10540048f030762010c6fa84c9009a0f2c0218df500263abc39d908127be070a00bc0131d5e005c0048f031e020ecc0218df502ee342c01f8f0707f616ac3728046802f00247818f010766118c00b93510d7900661b09378802f00247818f011c72) (ReplayFast.packedGroup 6 0xa6c7668ed304d20c7a090c5930b3637640058542803f03040d280e70042007c18f8e408203163431d40df818202643368db9287a02543e780df034a03040738157013219b4a1e8db919b2030404c87cf0cda36e4a1e809512be10f401c8937096619949af812f27ed039e06091a3007a12cc080852d07aa3fcc0738872820340b425981010a421342080c0c109663c94050c2a51a1a350c1c286651bca0174791409b8182026433480a11b723434a1e809b054a19946a1409b813203043348db9287a02540d28f33020200f42f681630242026a060cecd034a010c33480991b7204e4916861717a63284320821304c62a52050d141096613940ba8ecc80870694021802b01820ddc05040c1834a010c060802a80870a9c02140c18a5e4002021c687008603044398ca481bf008c6ec40dd87c617aa060c4b325f1010e04c84b30086008414d8ed28087028406e80c1011e026425988731d9a010c15e40dd8966375a060c9431d9a010e25981a5029a3fcc0aa8043013502860d284b31bae02844a18ff31d9a05540a6831f0136220427f40a1813219b46dc80a119b63b32050c0990cda36e46d3808f034a12cc6768a3f058602847f9809b02ce05340c2409b80720c7c5a04091886e2d5201fd0e7059500f614d80991d9a3d04048809b007a454401f947b1bb100fe1ee8188807b03041f083df0122037417f88c7007e00f206ec4b312c20a6c816947d034a026413e80c107c202440159321069601b454b807917a90306060829b2346449c706847508e64a6a060c4b31d9a447420e409ba5ba3f5498080c1083902467a0829b0122025601b82ce81233b3404887cf0b0e026a048d1a3034a026416b81e30122025406f915101ba3c8c907939883c73d0414d84b303c60b3c17541e39d9a12cc1ee911d23460a6c1ee8ecd0b0e078c373814d096625840d2841d1c42449c310948907450b5e0d2932106950b3e2cd82ce85a708b414f42cf854608fa15ec2bd1a0906960d28947059e05ac4da42cf89663d5c08a42bd804234b20d2c1a505571b9c32b9324834b0aac31b859f24be0694a2080990bd60f8c44180d30bda0d1474042ab862e3b3476580df01a60264a8b915084f7008c00e8dd8834b468c1bc827b013206946dc831500de1e5448f8977285e355c4338cec84f7026413d837901b909ee04c830681bb44e406e406f9c820c5c18c806f04f6025401c83b7288109ee0378e41062e0c6431b85fb012600e41e0931907c6069499283be848b0254734406f82aa3904037863724bd08fe16f85f682df0c6418a824702de4122037ce410c6e01bc720831709a9069e19080648313163c1e0415b84f63ba20a9d37f27ca069a08ac10906f21fdc3e793a50cb617b4432410986f205ac94f810913b21dc49908381070e0e240778081022a10741ee815b09b6054c6eb81890605056e7f685a482a71dc41c0838709b6375ca0d815b02a6062604c947b1acd056e50f85a482a71dc45978b1b165228e4277890a822b04240b5929f07120e1c077877126421244706810d00fe23a45974109822a09142cf816b0ba60454a3d8021048a00dc444824107120e1c94f80ef021239940a5ccd9162104261bc8115264208fc1c38389253e03bc040838100660084122803711124dfc423947b060609047f982cf04a60fa43b28153030a4f241038109022e17fc20e82bd079e0b6a08ac2cf06f24c841c483870702094c1f4814b05ae16345b28ef710e2174c169937f05b24a7c0778081031206141998207022a0424448811702b6107479a83cf055617dc2ff82bd05b70b6c03282e50c7a3ad455b42e5970a26f403d8b6085b70b6c172937715ed0b96315830f1d6a2fea16dc63d0c8e1ebc3da870d0f0a33ec19042bd8652378c5638e9f05790b662c682d307120e1c1c0833f090e20dc26f80551d2a008c12d82ab19b10b5e0a5838126f2054a169c4bb0aa6121c272415386f20e241c3838102d6086494f80ef010206240c28333022a0424448811724fe34242288ced1621052e1678389070e0e041bc805b088a05ac449943f043219fc1ee80811106235431d814b0b3a108c24886631a12054a167cecd09663fcc76542cd8522019215fc6570cb2118215ec0051b86374466e914519990ad602a841c854f32940138b2e853f257c44d4299a6f20b1a14bc0d921d10a3e24a839a85134fcc7da85f68507394479a4225897a12fc79a8225007109a609285431e2d099e7cf8faf0b663c9a132c8ef13c2101c1fd8f0e849b12e425b8f3503d108ee7b28dc0846f29fc4ca820d155508d66a882dc84573554a57422784f2340a111d0b5017d087e6d888f4842f067c8a782230cc217da109c30d21fa452a105c62b03f729b432340678c7e40543d892d300ce191a0fad0150f6232d419041f38a563f320f8c253027207bea42807e83d3064c03f41e785b2452a08ec7cf023900ee00f803a833314c40cc41e3896e0f6a0e0c0eb038104aea49812a83ab07f469841d3a74a38c20e8c4bd18b9071e0c088b0838b28442e541c3826a4dfa0e0c0ed04d1006ea3d801a836706cc534818d1e6629d404b8a43150204ec51641b3831a025c14e8a80834b195c3734097831a3ccc0d980971506064c5404097834a0634521834714ae070c542898914ea08340d98d2924e6050438982f1145a))))) (q (q (q (ReplayFast.packedGroup 6 0x29b4042864b19ca069448284ef11f9013e43c8849114a00640158085009e019c39182db1c1223e2027c0190112022c85d802711a202bc03f4019803204bc05088488033028441d80a1100e0064050804f026a216a027c04f003202849de8119024e468c4294019814200643e640a1809e026c05080fd003204bc044808d010e042c44588790fa6019444284ab041a248a085c04f0cd24c9408580a101fa04bc09d81278112021c21681270daa22e480a8d288277014c47e8829026b394c10686d70e6a3be2093c089011a021c0b1410b8142013c33480fd0032022404687f10fd6390c3bc877d202a1ca491987df1d8e14cc78c87d925a6094c1ea87fc8143013c33480fd010a022404680a10a4e3b1c46c8535024e1df4282888b11c2042c0f141278142013c33485271d8e006404486d90e52049c9199407277a21ba093c089010e1f7c08581be8143013c33480fd00320214044808d024e1b543689015203e429409a8e43110a48cc46e88270142254209ac0fd00321fc4445894524660504470914b070222e2093c0fd0032022404381270fe2222c2168944824f013c00c8089011a4ef409387d30fd61f647218779202a4b4c12987710ff9049e027918f277a19a407e8019025e0214044808d010e06f410381270a0a141c29a84a925ee45642bd857d08ea33f429484e320ca017478e849d0b7a4a2479180d0824f013c9de8779202a049c44288b525a6094c3b88950824f1df43948089010e022c216886f1f6e21d41b4891110fd042e09c903281fb03f400c812f02321f4c43c813b00c903f607e804f025e0224043810b024e19a409a88d106d250f447e842d0282358209ac10b026a04ee729820d041d04d608c81270216022404381350e261b5c216805325e206fa09ac119229634a49788052824f013c33480fd024e4c944504127809e19a47638523070222ba085c0fd00321f7c08583810fb1042e186804f0cd200642a994790c9e0d4c2ff92150ba61f240ac83cf0b7a08a4320826306621e642dc40fd809e0064097834d0cd2057c992804e8197047446b40af84a649a2027c86912f6013c05786d1214a09f44788335127d02be027812f121e00644018e53023225ca027c019100604bc4878089010e259c0278e5312e606fc09c80af2066255a057c019100602240438269009f022404686d1203e390c434801f12ad006600c889d003221a400c897b0032013c85d88f0809f0064097890f027624fa00cc12f057a013c00c834d02a9013e00c80850112022c057930901fa013c97b915902163a3c0808f1d0196398c5ca808901162e74745856110b504061c48100821717c48294101810a03bc194808901162e547418831020e042c19c83370f35013e07e8019015e04045ca9309010a08140278553261649fc7f880a512925222027c0af003203f43328101172a4c2433481b1001a030c044808b0aa63a140278d431cc614c432e844903ae3a2c6e784dd1d1904069848089010e3f2482985f30be20814a088859116e02946bc8d8709b6174491e8d8081fb02bc00c80fd20a617c497b83d7282103f60578127261203f428881ff0a1e41740808e6081fb45640fe8271071502be3348019015e03f400c8089011a022c744905305ce2554046808901163a2400c9011048239c41278fc91cf219a482980af0cca3a9402783011cd63a4413c8ea30abe20b2093c66901fb07340e7865c815f021c046808b1b3e22ec80881fd0066054a00cc08d010e022c05780fd003205740938d9f11764bdc8ac937f03aa00cc09a935f0565049e984815d003203f405781f904060dc45ca8235048e21548758126848f0b645ca4127a09200d409390cf1eea10f211ac2e3058d080e0ae92f683f3057400c80fd252e4bda0aec0fd015e057407581ff03f2080c45d88cd1ba5057607e8019015e02240438eb902ba4c049f78035229a055c12383331af9057604680870116367c45d904920ba143c019863b02ba19a49bc85ef264a08d20aec087011a022c6cf80ed090211f43d0815d0451006614e80af010e023415d808b1b3e0a84152801911750aee07e90bb26020b5a138c08701160d1c6ce415d9b5e09c46cc40fd86e20572057c3710cd2463407e82cf014602bca3d82df05ca0aec3b842e5a8f60b7c2c68085069e08fc2fb914d2612183c6bb948885bf0224046808b26164de474440fd859e028c05480af010a24e44a7831d070a03f216dc8d1246621e2167c669059d0b660d78fd5237213ac76e80eb23b50b5e5c38442859f073c7e642bd810a3392097cf33025e21a20b1ce430eea10b2097c163025e19cc1b6894112ae25c44018089011a021c4b38e430efa1b64134c42d1139058e2bf812f9e6609a4046808902c63ccc4b3812f12ae390c3be872904fb48cc44e412f9e660224043889d1226200c09781bd0da24294919826986ee23c2097c12f02c63ccc4b389130112023404582690a0e1414254855f01be0ddc14394111d1909a6799866d113a1df4394923311e20d9c6dc893e83c7257491941638112021c799889d06ee23c491987270dae3974401842d12ae1484800886882ab213c14e8844825f3ccc4b941218a464002060ca05188e083464f401fa05a069407380c102ae007c30391610cfa376200fc1a5007a030407381570242251c00f80990966) (ReplayFast.packedGroup 6 0x19b485a87150f72030c5478aa31b720dbc54c92cf131d030e6e09425017b21c404640878cda0db4719877113b2169403f86350b220dbc6eb82c105860de41cc8009010e33041318be48173021433680af06da019c63c818d0172094c03f8db906de31bc7b792c68173177c042946d06f22f02057c377010a02bc4a0835906da15fc790877104a602e453789dd182a177c02740b9a16a1c5480c8a8e815f0cf480040a1811202140338c7f014233143b8837718460c3c2c6896904a642d438590a519321bec14f8fe50932029c94b84508143019c63f8089010a02843b8825904b602bc38e8c98815f3164553877105f232b464c896901e6009c1258c23142e3cdc65f40a180ce3312044c06701122c92046c63d06b204545f1408981122c045798d8f00c221c43598b20811302140338088811742d4a368ba681132c94045837901120dbc586408b9512177c2ea80771549022656989a328da05240a08253027207bc58a40879546263c52e92cf28da3cec54c408580ce2dac5bb80851722292404389b9004e2afa043cb5d05f2021c0b282ad0cd637043dc87370726081c4044087841a3be439887b1153e317a042ca4917220de459d94250f5a21c438b8b8d06ee44d45a64067a64219a499281b300ce19a45e08085245a31ea042c2f912361e346018c7d160203cc63340679e6630ca030d1f115e5013e0a092cf064e0ab485040498b0a10f2003c07f1ea2053c2d24003a266012406b80f1022604440878f811e92013c033817300023afc72481eb00c23e142b18dab000606c405e8429026613ec7bc845b000e1b7435382f52341001e3a8869b0856001c6ac400383d6492c30980031ca9019e024804f021e3afc08991331b56383c49d91d70d3a1afc03391e51c91019e6d58e0f23ae1a7c3708f811f0a395c0f684e11f11013e7b8804902263e0422e810f1d7e04447a480f122663e142b183f30366013c0b98e4904aa07ac1e883f4809f3afc2b18f491b56383c49d91d70d3e1b8417c82148093446c2d3403b86fa0bfc3e7889b1bba333c2fc401980ca4d2c0d34011959e51b455d400d94ca175453040018076000400c800d0f5e00440fd863d0452164c4208019001a1ebc00881fb0c7a08a40248a6d0c9600040d286ab122e13bc49040498002006400687af002207ec31e82290c0e44f400c8011001a1ebc536864b09e613c432181a5009100ee00c800d0f5e00440fd863d0452000430386ab1a56216c4268fbd100d004600687af00020064008863f0c8e174c2ea82290b26167a008c811003200343d78a9f045200440008147284a20fa008c00d0f5e006400888a10c7e370440b4011801a1ebc38c80010032004431f88e50c8e097c2e985cb0baa08a2008c0010112022c437832f24d10036008883b001a1c3401d8253064e04e4190863100223cac42b872d01120234283403b8ee20002008c01f0019003e3b88253064e0c8409c830b02560474220400d8e420004042800d001e24b408580f311b9003e04680890e5a390c0068721000202142c68011004e497c0074011800221fc49892330195003e07980cf015d0036429884f10760234044872d1c86215c39086d30002021c919842d108a276c3e6400180021ebc390806700021ebc369804f10c60da4093913b12de394c3fe80271271000600c804f071a00ac54481fb0c9618f411480a10dde000418a81151ade4a32000c019009e0e3401581fb0c7a08a405c8011018e030c062808901160034000859701fa003c080803b1d063a1c19d83d9235a38aa01dc019009e0e3401d802a82030064544808d011640147168f38801f0064027838d005607ec31e8329011a022c00781af0076401471f86c11dd9003e00c804f071a00ac194800f018a02240468087011635ec7448e73200a0a041358e851d0e3a2c4b286f280030064027838d005600041c382b300664dfa000d257001a0064027838d005607ec31e8229065203f415787a10002401494b85d08003003c00080c50112023445d8e711cf20adc1358e910dd609e412b40fd8032013c1c683870055003683980a10032013c1c6802b03f618f41148a890c960214046808b001a06bc01d83e3200a3ce442f8e2f00b2070c459403b835e00ec204400d8032013c1c6802b001a031c0618089011a021c0458d7b1d122e748028e851d163a1c0b583ff110e38aa050c019009e0e3401581fb0c7a08a404281190712208c2958381070e153c0d5804720e60402027c01901fa013c6e086470bba175411488710365013e00c804f0c7e02841bc886e8143006431f804f026a02841bb88a0826b028491987270ef6006431f8629026a02240468507117104d60278019014204d431f863d0452154c336806b119104d600c80fd025f363c323410ba4662212057c72d0e42022404680af025e48cc085412f8e5a1c8446e9233015d042e72188e0815f022404680ae81fb1ebc02780a101fa400409383770b1a1c84044808b021621bc1898874824f1cb409389630a4624e2093c089011a390c00f895082171c84919870d114244fc96940fd90c620fc2c685a50f5e1c3412992d3107502be4428e43111502861bc804e80cf185c91988ea809f212405088d100ce1f94027887903c605040d288fc81430e04027406780ce1ebc390804f07020b6a033c019009e)) (q (ReplayFast.packedGroup 6 0x20c17f87e905950206336805b009244cc1bc80a7003e02041bb900106da02342c687cf0ee20a7c0ab8253028a071c04280d71e6a0a4c0b18109097e022414393e909ca192c6ed8a150a6a19943d787b71b8a1cb43c384250aca122c00d8d0713e9029e2e98a891072004c60c4081804a1dc412987cf00920ddc02d90010c86007c14f82ff020e50e4040829316d234f4600402586ee016c058807f171e0db401285a50c6a16446eb80a7058502c6024837706f2016c800825904b609249bc8085108e004c20b84ff0b3a394418f92ef007102168998fdd287101261bb837900b601241cc839f010a096412d9399014f0bfc1be837b05fa19fc07d8d8c810b0de41bb804900b60df41b6802505fa070407d8643083a4aca024c37700b60db402480850585012602d836d22a219b4800808d0c86053c02480a7016214cc14f811b09323c547018ef68163037c02d40a78092016c1b6825922a20ddc800808d26f20b1c058889b014e037c29940b180b60db412c825b22a2052a024c64306f2016c1b6825b04b2038c8a8837d06f60ddc024937901624cdc07780fb02ba057c09886f52676108431d878f0269057e64e915104490126336805b06de0de41b6814f04b609648a8837d06ee02342c6815f1136028c48a849f1bbe01240b181890071058e0d6853682bf18343f78d531a7105763089298829f016c1b6915105a6016c12d825906da45441be837b06ee4de41638831029703ec2ab8d8c81ff17ac07f405b86f2052c1bb823102ba016c1b7829b029e2ca42778b1a829f2a240a7415d8cda3f1c2948b7d0a960e5c24941098dea4daa03bd2cf1749016e02d80770c86052c3e7858d1c6a04241df405b86ee016c3b841038c7e18f48d38b3f139e22fc5e2405b80ee016c31f863d15ad016e0a587cf011a016c71a858d00ee2aa41b782530c86040c00d815d1586191c3d68717144a2acc89a8ab482bb51b456a8ac915a20d5c4cd405b9a92052c3e7815d02be20ac02d86b682bf16340a5836f0ffe057403b82b10f9e190c14f84bf01b2035c01c859f00aa17ac24882b509be08b40c2415d8b1a387c31d414b811a01fc1bb8d7f2096052a058c37b038241c499b889a8017152c1f084e90016152c24a80b10af5056623a90a882ab0bfc44d415399ce4ec2063c0c715750236336837906ee51e410c85530a3a023403f8ed50dea428a046c36f0119053e705861682774b4c85a8ba2826b163c6f340fd84460192059c0fd1481006638680190166270c5d28e29166102ce85a902f135900fe51f9429004202cc01f413389e613b4656412f84a64fea065c58d0195043608e8b5b189e0e045fa830f021a314405787af0e1a0cbc190410d9e320472068c66925ee03448b3810d1c39049e2a581792279047661e8af1004e043c62888ff0216209c029410f80561dc41298bb314f2177ca368b5a821b0434310410b8ab6463c8a089e911fe0d1c53c8bb3264230c424585e5189a225c1318c4f15e2163408087ff0c1a30f492f80f3019e2fd46248287032239ec46184a5014e33e2080c58d1d86217416e40fd9aca2cca07bcbc513f62dbc6398c8124e630da078d39b1aba16442cf40cd95760dbc5128ab702ee02bc07880cd1b1e191c31f8ab281e302bc567863f025d0336057864300423d44298836f1b1e094c02d864b0c8e51b426c81dd11c6214417640cb86d20a9437480e901e64b5c76e40c7a16a2b7a057c0af234629b432580af022a0a6c0d287d0815f031c05780bd01320de4536864b02d60cac2c5887124be17b49ae803911063cd413680f72519031e057854b227a4a3c44985bd12e903162798052815f190c057811502d626d41df40af817a02640fd863d122201fc1298b7b03f618f41bc80af0e62310c85c8a92817b02f406286ab10ca209c58840c594da192c32180c4817b29b43258643017a031608a851e817b07ec31e855b02320e0415680bd16322b9c43081bb19ca269a05ec1fb0c7a2b0a05cc5e7002502be80a87b104160c82050c87b02122d5a046c3771b210006000867a8113019469e80be80bf489c02f40879dae1342042d47b0ee24de2033c6690455013e91d854b227a4f9c19c80cd02f1006e04280890142019c00d8c6700fe094c6c7946d022a2f3200dc01b06d2021c2f680f30185006e0338087010a013c013801b18f227dc967801f18dd013e042808700ce319c03f8253009e023405c87150f72370432480af154502e69698688811b07ec03ac7af0e1a42d4606404f8c7e02342f387e70171006e027865701721dc41298d8f003651b405e404f809e18fc05e404f80ea191c3d7870d0fba196c2f680b90b1a1dc41298259009e0c8476b817c81730454015401b8c8e1ebc38687710f9e094c02783270272006a03ac5d31512177c2ea892f1549019e0338087010a0d6433580b900ea07cc062825306b2031c3e78edf009e174c77b404f8c8e1ebc38690b513ba013c60a40c79512191c3d7870d216a3082062c66b0ee2169403f86370b1e113c9408cde80eb300c0c6830f0bbe370481e87af02721c34390832104a601fca4280751edd02e60618147017209d2061c381005502e610483850cca08bc70e40af89de007c54c4087815e0ddc0428087017e02e4967801f182902e64ee80271819021e04280af06ee0db405c808704a6) (q (ReplayFast.packedGroup 6 0x16342d282530ba60b34012c2ed0c8e1ebc386946d064e00b40a0899a80230004022800b0c86162c008860728a21ffc0208025009a521c2d2859f04a6174c503834b00960c2c6f084df13a50136026801128a2162c1c092652021013600880410002181c012858b126e4584104925f0cfa0134057893d106e1dc43d7843b07c612f40b7870d00ad013600886070cfa162c92f8041004a011441c840b0ba60c2c89f804b8c860c84a36871511c646fa020c6071a5500963218011008a019400580010b161ffca288b69004a0104983864b0f6e1e1c03d8b3316ae18fc245900f0ad614d410385450ee20d2c87188ce808301143218b69002251441498001135a406c4d781471331009603294510526002c05787af0f6e1ee45b287210f0e1cdc012848b0ad6159429a806b0702195c88992130082083485c898080832d1433a8354804b01944d980a11402025a008c617008a000401f811503160114044800b007e02bc3db8787022a2a240008011011202bc3db87871436122c2b5820713e205ac50692c70272122c2c5860b24be265417c85c6802305c496792b5021900060008045004a01041b5803f0f9e0e0c00889db229e012c0cf819b009a085c8708f4c809b14c40cc8f5101564c44654842f03a64a12025c03f13b60dac02582bf1ea1012e01f858d262500460008025008201fc129803f1dee174c0084041a17600fa012c025000200fc2c6804b008210d46ad877080830094000803f0b1a012c03f8d5b0872002c02094491fe50106709879104ba0c7c02c863b0a1a144c15f8040809700fc2c6802724be01fc12c85530a3100960228001007e0094025802700fe02541378253038a01340408d8f0c9502063d6871701022d2459b8b7b226a2912040c7af0e1a04ea026c95b05da191c3d7870d01fa13bc60590b516e9012e0228001007e1634025804d0ba6022c323913f0101022e01f80450c8618fc1768e5f11c502063d7870d01fa13bc01d404d80023bdc01f404b9b1e000401f864b009a012c77b404d8f5e1c34000803f0b1a011489f80fc8097192c3dc87370f5a1c5c0058001009a043c01d8ae115a22af431f81492036239485c804b0df1013632587af0e1a000401f858d009a1694129808b157d01363db87870f5e1cb43868001007e12ac3b88253018e1f2c29a8001007e00943b890dd28a24f24058858d1ab616143e7800b0c860d2c18185eb1cca3d642748d711e8a188c7be4025800200fc30782e7279100061c080810b1a16940468081004e0ac43e7858d015e1ebc38682531ab610d4000830b11060c840664001811a02bc3d780450c86094c040858d004e356c21a80b90e1a03f427784250f9e1edc3c3872d0ec618ec2548ef7000242d40668115106e17ac12094508003132c266804d004e06c455a884315c60c8409e80250a0e04541888539032a2b7436583c3000102e62c680af0f5e1c345708abd227e42d2058c60d1d250236022808100fe094c05787af0e1a031c3e7858d001602bc12986430f6a1bdc536825b04b202345228b5905f20a3412f80b102a21f8c28c865f0632249a058c1c51dee029e08a85ea811b02bc3d7870d06420c2c41b40258aca009468340818102009c03f8253015e1ebc38683810119022627880c4810301140148643015e1ebc30b870d15d242d402ec253022a4aca022d3350089011e05787af0e1a01fc12980c6808b002c023804500ba0e041b9891080bb00fc72c8045808a011c55d404580ba0e0401f87cf008e00fc022866b00ba0e0c2a58d0d070a03bc1178b0a808b01fc129804480bb19ac0238b111a1a152c03f82530016046406387150f7202f46b9820100ba3fb46ad404781023964023808107020464143809500fe002c05787b90e6e1ebc3868057148a42e45ac405784a60c8485a8327061604e40648eb700ad020602380af0f5e1c34040808900fe094c046c617216a3042044c0991221020600580c2808f00fc2c687ff1b1e02240408047135902266c7800b007e15441398643069600243b882530b1a1ffca3680471302098c4de4047801600fc2a8866b0c860d2c3b882590f9e04640238529049603cc72685eb050e36ac70781b71d350206005803f0aa21dc4129805b0e2a1ee40408a610bbe37045e8824b02050206321863d0c8e2a7c006405b8f9e42d419383211b420c2c0654049821e29f4a3689c5177229540a0863d0475011e13b834b00122dec59b82631489011666b8ace807f002c015403b957a00b6a368ad0804b12245ed4013845a1f3c14f400b8cda190c02d90010026002c012856f0076163403583be804b016c8008013008e0964897808d004a0de483c81c5004a016c80080130b16153c005804704b60964016854b1252034c356857a805b016c800866d0026011c1bb802506f641c4897854f06f209640f9831f005a05540a99438804b002c00986430bd63bdc5ee93b08017009401d801306ee152c1bc800b17ba15ea01dc05b0cda004c0f9912f06da08cc1bc8377227a436c01f402580261f3c0128233053d009600987cf051e016c8008013008e19b41b683ab05fe165401d401380b60de41bb8049008a02e400984ff082e00942c6877102ae0a0a022c04906ee016c1b686432266020404485eb272a011414c40898102016c024913306ee0db41bd858b24be) (ReplayFast.packedGroup 6 0x13462c866900ba042c764814109da1c4c3b3878718ae13342b2858d0ee212a429a863b264a01f202ec04515e6360c61f404d808a2d7400484f30bba33445798139025630fa020c04b008226e4106801b00de2e444dc820d264200442458069157e13b45bb8d8317010106007804b00822774187801b009a285c00484f30bba33440f89282809b003c0258041131e0be400789dd1e8e263c3348a130f1a4c944e54041841a006c245806f00820134543856b05f21e2c3868a6f146642dc7648139153204ac547404d891613b48c785d3009a083450082f90e661cd434287870fa9013654c809b146501066118b25193201041068f7705f22a9a025c065008a314c0258be1163e3c6401d8cbe8097006c02d8cbf15460be4006884b025e32ea007c00f12b22c7c6498e091979003e007804d0096011400d8669091601745ae8a7b0bc201dc0858d29028213b447687110e261e143b387870aca133429a864f095218b497b85e509c617fc96f8c5480ef011402e80e715e50176025800f00ba083482a870d25a6094c69480771956064c64b40778096003c02e820d20aa1c3419792d280bb223430b8b7701e62afa007c04b0702011459d8bb517c22974500872f0e1a2f940078bd702820982026c04b0702011403b805d009a2cec5da8be117ce4b3c5008bd70e5e1c34007c00f15a5013603b805d009601ec040804d00c90206a1287b90e6e01140268a0116b901ee03b805d008a012c62c8b91197e0be450092730e5e2c94656870d001d01de02283810056331202ec04b0702011402e8b5d18b22ed462992cf023a00b66c7802c80bb006c02e8be117ce0834037c48b09e61b0a02ec01b00ba2e44032863f0bba191c106848b19a9017600d8aa700b700242ee802c80af00b4004404b870201144dc89cb0096285c015898f009b177c082404b8702272c4c789b9008a27ac7a3800d142501161bc8044809319f412240459e66002c5928f3300163264799800b1722285c020912f197e0db45f3830d003619b42458db9195a04cc55383230bc21c4438987850ece1e1c26685650c5a14d494d85ff198a16dc035806c808304e40a0812b19590096606878d192900661ff80118096006401280410232004463980450091004600880250032046463d8925160a4ffc6348c8713f603cc0dd8c068097004400c80251e7e2dba00cc0111e320062024c0110cd200949168b0480330064020cf47002100660128019186e06cc17c804101ee2c146c18c68808300940088b051d7231a2012c0110cd24c94008802501360102022c5271b0631ac3fb8095010d01060128b070b1a12cc7668ce90b4900960128acd004a06cc55c8019001a2bb2012c025004e010485d8c6a8083009401381b3177a010417c878d17fd010600c8c2e804b06cc00c8041004a2d5c47b810d13ca30e4617858d01e6497c5f980cf0376006a012c00d05f21e345a380250c2d01060088669166a2efc4e380411786046400d81bb17423b1c2948bbc80832efc59a89c702822ebc17c88ab140208345de872f1eee1c345d080f30c2e27f45e38d2918e9006679980118022010400c402da8da07c40a4401980322c1c00c8011190601245e38c6b004e27f401680448093185c544946d029231ac1298139004e52144fe802d18e901160d28c74803300642c68045002202bc3d7870d00123ca42d24045802200ec55c4041a346002200cc019159a004401dc01f0011006600c81b3002205dca124019831a004400c858d0bbe00ec08f8b568077002c00840258f9e03cc5b3401980162eba008cb730022061c4ff40118022322400c8c85023231fc05a91a318ed0066644858d00220d340d8892b16120064636925f019d006600c8c3b161232240088c7f032202d42638c7700de2f22008cc0900222c2200ccb0918da0ddc604866d06da2dcc00c89ff024236e463f81bb18ed00661b78c6c802324ac64480f318d9003632090b92062409a004c011008a00240068019005a2aaa00cc011008a00240068019004a00b69678616804b002401f8a89008a002c0328171022a30d200cc643007e02bc3dc87370f5e1c3477c820d00ca050402e83268023002401f80af0f721cdc022800b021a04dc006c0010012185c5068009007e0e040008045001200fc08a92d90c8602bc3d7870d250e358c6b490b48013002402286430b1a0044053859e8013190c022800b00220004012834b0ee209cc0048253005a006400686430696002402480b2803302fc5a88cd700ee270a006c04500020044012802d0ee2094c3218019216a335c187870d25061cbc4c9800d14024d2200cc04500020044012802d0ee2094c0328a4d0c961ebc3dc8737003242e4930820d130100b63b8825305da256c32387af0e1a03f4277803b005a2e1468b8b3913ae2d2a016d46d00b50096020800100161f3c18d80cb008a0044321858d05120d2c3b88aa90012094c025946d004a00b4714899a808316342cf85d30082004413b8643008a002c2c680010b4a094c1a58009009a0c0c0258049004a00b4714883d1e8901362c685a527921f3c00080451c12027c1b485330cc21972020c00100160a9400882770c8601142c685a504a6167c2e9804106060d2c870864b001201543d7870d009651b4193802d028234bc4c1404b95862acc1318a248083)))) (q (q (ReplayFast.packedGroup 6 0x3cb204bc0ed016102566ea827281231f3c07940438c2e0254303806d0172017406380f3008e06c42c6925f019e024404d80430ee2173c12c809716ca002449e40958172017430b80c701e6026c2c6925f008e3ab40248091012a1df4394940701f5025605c805d0c2e031c07980471d5a24dc21280910002390c00f8094808f011c02e8027017103ee5b2809681ef1aa4000404b8bce127c06880cd009503d604f820d010d039e20d83ef0021039634a83e681c71a549b940df9fe60c7a03dc30f061a01ea06ec5530001035e09d80b881830684000400380060302048c0030121005e001801680db000c03640d380063a7a068c0031a4d03360018de28197000c0a140c980061a1a063c003113d03160018bfc8187000c64840bd80062f5205dc003162502e60018b7e816f000c62340af8006265a055c003140902860018a1c813f000c4d5409b80062d5204bc003168502560018b88811b000c5ef408b80062c72044c0031655021e0018afa8103000c435407f8006304a03ec00315d501ee0018bac80ef000c60e407580062b6a037c00313c501a60018a7280c3000c54b405d80062b1a02bc0031475011e00189c08087000c528403b80062a82018c003141d00b60018ca4801f000c0168c650076000c0168c65001e037c597400f8006185c0078a23197200c40018041005a31940908ca480770ddc616402d80760e04001803b005a33243358ca501f22cba016c0030c2e003c511802d17e232e4694870d0e5e2804558404180062cba01dc003008200ec6644041800630b430b800f144608340168295197100b6001802c8077000c61691a3000604640008617001e288c0dd8cb8805b010c597400f80060a9a005d33f0001000e007800280131f3c73380fe800700ec01680030bbe002c00487710536094c02e805703ea1cc45778acf133e011c50084b500822c3c3c8903280bb002414d8aba80b70be457b405985f22b2a027c63b0dd203a49b6836901d20a9496b4049809224da016c009003e002414d8b108007000c01d8a38800700b42c6805900124bac001402d809e00b4007805b00b200440048003015e1ebc3db870d0f0e01744c2800b256a299a02ed0b504a607a202dc02d09e6004402cc009053600f4517404f8012007c512402d80120a6c0048a4500fe094c01680af0f5e1c34193813915222094269824d145d00b6005804f292a00b476f8008805b05b40168a5e809f289c512802d805a0022026c2c301ea0b22022c515000100de1298cef053d00c60dd8000805f26fc0004025a63e42e200ed321024e463c017801d227a16f405d401d824e45043bb854b006e00449de801d0062463c017866f25ee15f42df8529004a28ba01bc1270ae615d497b8907274a056200ed1410306463c9d884190e0e044c00e88230ada3b94356403181ca049c018802f231e450407280111e660c0c337922d2096384c08c908b0dfe087c01b8307122215dc9aa940903521abc83e840f030a099419c8dbf007f3bbc4cd4037805e1fb432d8822806300bc072866f245a412c70987ed00b244cc01c824300ce00ac4138f2e805f44f42a580310cde15f4294802f22821ddc799922d01ca502402780d0806300bc23a866f03ee15cc08b9159245a00c2017c0e5024d00ae0b0841d00210096132890b191e343c14283ed044d008608c8000800700940108055007e00ac12e80110bba1f3c415802f0c86000c2f58e7d1e822bf426a402f8c86002c1a5402b807e00941208591006e0084015823f0a5a115a015c025048616444a640218536468c3218011093e00840158ef702c23d0471d85ea80430084321849f0022100406e81608043127c01080250c8600442598ecd029a1004268865b005e1fb412e85eb04862312017cf35005e0e647b384f312690086010827a804b1dc401f401b8a460002007d02d0011001e31d8ff310fa0c7c37a8a9c8003016c0128001008a314a000c05b004a003c2ad801b0002127c0138af28003006c008800100b60094026810d09da122c0038bb514f617847d685e518aa098c0918c5680b73ccc000401b87d2006a026d02d001d0096007902d009a0ca402280010cd20e3402d82f90c9e48b444b802506062c7c14893231641009619480010cd248b402d82f9001e3ae400780252176325a02dca330002003c75c8a8e809b001c034404580023d8c00740079e32000602e8b23008a01840008a5d1492016c00d4001808a01840268001176a50943d7870d009a01140078af3004e42ec03f825300dd000602285df00c2003c000800704a601a431f946d07a62afc12f8263004e07145c64069801e2b4c0138bcc80c3003c03090bb00d101be0268b5d216a2fda034c00f004e2ddc022807f04a601d40574061808a02bc3dc8737009a01841c78af280bb00ec022404d801601160228c9880970d2c17b4045801e009c5924041806e0aa466c400f801e010459187cf104e2c32020c00f0cd60104007804b01f2326400793bd009603e4022922d179a2a3c64a800d16ed01160228c3e8097003c022804b1202209c61f404b8096010400780b71931012e007804b016e2a3a025c00f245a4ef417c804b004b00945e6404b816e003a020c0090082360c020807f04b2003c4998d4680830a6c586400f8096003c022804116ba27ac5fb801b0916) (ReplayFast.packedGroup 6 0x497ca3d8013002f006c08385fb004200dc01c80cf2045004e00780010086009c048800b007a004c026806f008a1da43b187150f163b8406283790269004e01e80c9001e000402180270016011c02587230e4e1e243bd8787014a15ac29a801303220a2c106804f0a0e043449b862d0f520de42ff806d011a00ec00b85b68027405400780010086009c0488012809f0644145820d021a0a7c94d85f11fc9012e0008043004e012c16280308097003c2c6800124be002ca3d804b048a00f402384ab0e8e4c5a025c00f00860c3c2c683a70bf5011e00780010086009c048858d084a17ec14980470e4e1c4c75081910027032c1298012808f003c2c684250bf60a4c01e804300161e1c2b284fd1d421c8c80a800f0002010c0138091065e004a01ec00f0002010c01380910b1a120c2d2825300261c4c3b38045007a10946c485fa808b01dc0268da8807b032400780010122010c00580270b1a1694129803d00261c4437b86230c3e0a3438590a5203e1234244830f014a14e411e8350807b009c03480af005a00ea009d0b5009a0c9a000c043001e02ec000808b06de0112000c0cd0086004c000807c8027021c005801301ea034c7bb40138016022c043834d0176156c00780c90a62025c009806d10e251443d4851f007a0a4c21281071abe1a2c255813900ea4c5c0b5853500d6196497d8e16802702ec1a6800f012e002c045855b0b1a16a400982531ab642d44258425020e1c2c03a84ab203e140429a811526b1004e3b8800e8017004c00593350111004e00780130176022c0218045813e1634000807d016a02c409540138026010a020c0bf005b00b405a801a806f39bc501402d8b1a497c76480b50e16041c85285fb05260a8c750818f0043012c08480cf0071004e00780030122000c00780f70026014c05080b5017d004e00185290192208a005c0270007032401680bb0b1a004c001807f01d252040204003802602ec01680430192015c2628037008e000c09c804f0132002c110821b1c3a24dc42e81051121002e0ef94a703ca03040818e1d015224dc33e80ff0071000e01b812f016e011c0218013004200b42c680bb01923ddc00180b101ba002c022804181fe04da01bc057002602ec02190010082031c0554013805a010c00980ab006e01fc00f80d4806f02ec0168381028e0ddc05e834b012a01b403c80608027004c01b9015012500de05d8043027a01fc028802c802702ec09e802d01920de4009803701ad004e0648043005a02ec09e807f0026244c061808102720c3c80a80ad031e0172040c02d0ee2244c061802d002602ec021813d00fe0c3c06482530d224054056818f06f2055c14f8f35014614da02ec1db01460a7a02bc01f0185010601681bb0b1a0d34058863b01ba13941bc86f50b490006000804106ea0202020c041003e01740698261010e1c3439790b900ad020603a805d06ee020400f809f0116022404380cd24e5020605380811045029e2948046809f04cc061403d82360222019c11b00c9007e070801f0d6e013a00fc6e7003e14bc0ba81250a5a02e4293803d01c205cc24f81690056504c67984e101a1007e01e80e1136a16942cf801f006617ac05384b31ade3c5c06f4033807a26d4297865b017216943c880330636402c1208365282500f601e829b0176038679980e1245a17942c58659032e03c42d085ed0fd90386373865713ce19442598ecd02ea139427389b526e6169400f904a814f0aac0d2829b01750136037814100ed011e02380bb005a013414982a500fe013c05340d5816a030a053c043015604c47a1404f803e02ea026c02d0176196c026801f009d01362c6804c809f00b42c680472792183c3069451069e010c05b80c90176094c12d80a700fe013c77b830b10fa159c1c285eb01fe4ddc077810b040e12742bd40a78176096c129802d069e163402180b70192011c32d834d014e03f407f863b11063c7477e8a3e814f42d4386872f0e16429416290b9015d02966838505032200c2023c0c70a6214ac000802d008e4f241a794510c1a03542c280a72529011e298802d0362011c149800100fe1bb4391901500a1024e05b8731025e0e3a014c4db005500060148000809703cc07f8108805304f41b5933d005202ec8a786610cc64f2449b82a91f22012c09e836b267a00a41549087012637fc2f98667070a0d7432b914d014a035407084610ee1029621780ef014a22440f040e19fea3c5c1f2404b827a0dac99e802928a20aa484386070f520ddc1c0948701c2012ca4785ca81c30edc014859301c21b341b5853110e222a49888771250a3d52000c0fb018e0002047c08f1a8104be05b82f900c1034624f80d1025e3dca09ed0bb001d038607580db01c2234a09bcf350b4904d603d83228267050405541318282030a097cf7f09fa3a5a095c10700362464084804500665012093c0b10089000605880dd000100461f9801082470fc4008412187f60042038c071002101ce0398010823f101c008411d8bb6004208dc48b002104661f68010822f1014008411389da0042087c5e10021042e27d85328003145c00041098a360002083c4350001041621c80008207067400040ff8876000207ec509000103ee0d1800081e7130400040cf89860002063c525000102e62908000816312ec000409b8422)) (q (ReplayFast.packedGroup 6 0x94c3b88a38806f007c01b80271519004e01180a90026010403d80548083007c009808d00de021c02a808100da00b4048804680270024068801300ca010400bc991003e20bc0298a91002e2aaa020c009004e2a42009c01f01a2008c0098027006e02144c0820d207601040618ee0810b007c0688013004e00dc067832900460c3496987130f0e01049bb80850a6a1594061c03d0225021600f8207004e002401180a9019600f42c6809124be1ffc05880c304024e12020c03d0235004e02080cf148a004c4c5404181a6010406883710012033c19480230152291409d8a6b0e161c34852872f0cba4b2401e80691f6e127c0728293010a00aa069c0d121762a52068ca2f003e008c05480cf001228d45128291002625fc06892d30e261e1c38590a50652453c5148fb71472188c1498035056200f42b28df70a6a4da405840d190962892067c0cf0086289a03dc07b1f9e0202067c0cf008628f2067c01f0086296c4098a6314b2009c0488983005a294a017c11b0ac9006e02180a701ba006c01780b1024e0d6c78a40c78086029c1af81fd0161031608d80828083010c07680eb00ed0076020801c81773f6c00e40a98152007205ac00b134102be6718e0704fe37ea056c2e1015d027617080ac813703044634071803e021a001c5310005016e02d8a36800711c4798800280830104038803502f64fb40e885430b49010603880352236036c0bd80410b3a4fb427492ef07cd01ce0588621017501c605480712236036c8e280e70b3e163c1f34071815205ec4da85a080b301640388d2502463d4a038c119023e348202ccd1f1e9604847a7403b8016282a002c009002a019400e8039000a0604053804102ea00ec015801f00a601a4033830b27da345406e80d1140614d407184ab0362094c1a683250e161c4c80f87670a062fb480380d2802b00e400e80050302029c020802b00e2005408f817f19fe157c6a78073003e021c106817501a601a400e803b26e6038c71b834d06d6035200ac005007200740c080a7008200ac038817f1d8a157c7ca847d00e6007c04d8129010e08340ba8e4f016a00ec2ac80dd002a0d34067900728263a7200ac0c7002a0162038c005003a00e40538041016a05d401d807080e700e400e8005014e010405a81750076044c038c01d030200ac0388f8b0b82225a038c01d03023534015807100e6396c17080c51b7a027434e86bf00d2019c9f6924522be3aa205ac01f016a001471b801d0072060405380410056480c055803526e502d6002801d007600e40c080b5014e035c0158a911aaa00d48a780e481af001400e80a702ea060406b8d4d1cb6037c32e81d70392036206fc01d02ea396c0ec81cb01b336f475486bb0e11035e01c80a7003e044c5188fcf1519035632e9007039633da069cceb023e396a068c9b50ffd033e1a681b106d6401c32e81cb1d39016669b815b1e25001e003805880b7001c02d40cd800e3bd2000c00702020002059c0070165019e03380008197001c11b40c9800e230a063c001000e1722062c0072245030e0038f1c8183001c77940bd800e3bf205dcd6d000102e600390ea816f001c12840b58b060002058c00722cd02be003920e815b001c6a240aba5ee0002054c64d0001029e3348000814b001c4e240a3800e27b2050c00718b5027e00389ee812f001c6304095800e2eea049c00717610236003881c8117001c4534089800e2422043c0070219020e0038c408103001c53b407f800e310a03ec007136101ee003898680f3001c4ce4077800e0e2a03ac00716c101be0038a4080db001c53f406b800e27c2034c5e50001018e0038bb880c3001c565405d800e0c0a02bc007156d01560038a2a80a3001c57b404f800e2bd2026c00715f1012e0038bb68093001c5cf4047800e299a022c00717f5010e78c80008083193c000403d8bd2000201dc3470001001600093210009008e8c78000800b000400e803b1c4a388c70a81191c32047c67083411bf200f470282d12266001403180230306020c1a3817b1bd2036406d8dc703d6010434a83bb07720edc70d80431c4e16f430a80e91c8e1dc2021c4671b750106000803b1c4a388c70a811f19c2020c06d81191c3217941f34023800200f4702801d007638947118e15023e33848998005023238641a08df90c9a008c02a8df1047216a409f403d800e3854711811f19c20444691403b9c2a045c7114039a642000201ad22d000100a60148034806f002c4c6403580162722014cbcb004e2b4200ac59d1e2e0054014863a8063002c4db4021803e087200ed1410001005e048804080270c340da400f82362a1a005c00b00024c840038001021e043417c8669003a014c1068a0102361ccc39a86850f0e189c75385688017002c52d800126420d1c0b58f3d0de20d0c16a400b800e04340048053041a001c0868a47061a4ddc12988768013007400040079e660002001d2f5093d000600f80c9001e0004001947b0b1a497c00380490072181c0044007897e004c064800f0002000c021816709ca14d4048858d26ba01ec7288035004e1ffc005947b002e497c0038113142a00c403b87a928a20644212829325621412003c1670b1a39449ae84bf006a16942cf8417000e0614169834a801300d400440178b1a497c00b401380060004007858d0192) (q (ReplayFast.packedGroup 5 0x4600b8013001a000c009801f05f2009c1b880390086002424f8029179e2f4c089811b000242ec0028f5f0c1e183405d8139017202b404782b8801f005c00180130086003a005c01f014e06c400581410e1a1d8c6948327064642dc1298631099a1dc45e98113175603e45f5400f803e00e40d8800b02820024003800f0bfe000485c872f0e1a1d8c1918631099a044c5f5400f803e008c2e980390362002c0a0801106461c4400780190f0a12a4316862928c216d2008c01f0046174c0d8800b0c5618c431782f921721cbc39887330ec61e2434284cd0b6a00443134019803e06c40058141001e12ac06e400f8e261d9c38886850046174c26684cf00324d12003c01f0362002c0a0864104c6084a001c017002a010c00f8003016a005c00380790282008c0308263009a163450387ff1bf60a44004804e800f007c011805d000616a400380cd008600fc4d48a0700123bec14889a4800f010c00f80390046002417c800715aa0a440074007803e005c2d48003016a002417c814100ba098c93988971be604b459440038086007c00485a900460174009801b15aa001c148803902363d7c56780030a6200d200dc01f0026098c2d4889700120174011801b010e013c01c80a70b52225c004811302363c9c14b849f0b12453c03b401b803e029c131800905f21e3477d8291161e453c05f4017802600e40048037002e00c4011806905f2225400d806500662a1c7af8005137a030405c805d05c220d409c80ad011e061401581db09c2031c03340378062008c034801705f2006c241800900ca127c54389bd004e2b0a018c03100120192018c5a90036005c2ad8039004600c42ff82f90236185c9e4893722623cc4133849f016e111c01ad3fd00b100c60188039023a010c01180a90ab6006c00b82f90236189c3d28787005e14d405880bd0b123d7a018c039023a010c00b801b05f2046c31387a50f0e00bc2b582070b52006c44b803100ba4c8c55940318a6a0e140558023015200e42ad85a91d8e00c404e849f08ea113403940318a6a02ac2d48897002e006c5438f271d76098c04d90bb1359006e01c801f0046002403280a70522044c04c80311f962dd200bc057003e00240328043014e01bc0438039006a044c08d8075112e02cc793809d1df6026400f802301520bc42d48087007a002402188970cba0194059811302363c9c24f8027089a01f40648e451b363acc2ce908b03721ffc0574013802a004c1298e3c802b010c011803d0026094c322801304a600240208037004e011c00b80150ee2298a00ac0090236044c00a81e70b12006a023c25302821dc44ca40418026) (ReplayFast.packedGroup 4 0x390012008c003800b0226008401180690002000c01380048017010c00540078086001c005c001004601a400b8015014242e4593872f001628640138c9a800f010c003802300d2005c00a8001023600340078535005e1e4c39b8011217201c4694809f004e01fa008c00121720142007c017002a001c01180690ba6000405585ff001e004402d802500a10046055802300d2225c00b8015004e127c00e8f8b013642ec05e400f8002005c0018d29013e0be4012400d8236008c03485d3002e005400087110e261a143c3802f0a6a02ac2ff862700b60be4038808900fe025c0138091013e00b40224007804601a400b80150002018c5f4800702362a1c4e78ad7004e2f42003c2f900c5001600f8c8c8007007c01d40018086004c0008003000a009c049801f004e00e41b880870b520ca4131805f2682031424f8f270226020a002c01f0b52001419488970012004c001803904c600040438017000e028c08d81131e4e0a5c24f858900d6024403b4005803e00040438003002e00e400681410012010c025808b0236001424f8095005a0244024400d8002010c05240018026000c0078043004600e42e98011001a002417c89cd0236274400085ff0049003600b800d0025)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34045 : (runProg 6 (evenMask 217) (s34045,get4 s34045 0) p34045).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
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
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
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
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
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
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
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
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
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
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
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
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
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
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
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
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2560 := (m.sepC 49 (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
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
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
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
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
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
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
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
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4057 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4093 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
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
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 37] [2] 1 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4522 := (m.poolC true [37, 44] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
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
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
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
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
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
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h54 h56 h64 h76 h84 h90 h95 h98 h107 h108 h114 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u31 := (R u95 Z1553 95)
  have u43 := (R u107 Z2189 107)
  have u50 := (R u114 Z2560 114)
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
  have u38 := (R u62 (R u56 (R u54 Z2786 54) 56) 62)
  have u22 := (R u62 (R u56 (R u54 Z2787 54) 56) 62)
  have u122 := (R u126 (R u121 (R u114 Z2996 114) 121) 126)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s34045 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4114,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u95 (R u71 Z748 71) 95),(R Z5007 u38 38),(R u95 (R u71 Z748 71) 95),(R u95 (R u71 Z748 71) 95)⟩,⟨Z1830,Z5522,Z1830,Z1830⟩,⟨(R u56 Z2831 56),(R Z7118 u28 28),(R u56 Z2831 56),(R u56 Z2831 56)⟩⟩,⟨⟨(R u76 Z185 76),(R (R Z4272 u38 38) u90 90),(R u76 Z185 76),(R u76 Z185 76)⟩,⟨Z977,(R (R Z5127 u38 38) u84 84),Z977,Z977⟩,⟨(R u71 Z2023 71),Z5688,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3326,Z7332,Z3326,Z3326⟩⟩,⟨⟨(R u7 Z342 7),Z4440,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1229 u84 84),(R Z5250 u22 22),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z6796 u28 28),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3524,(R Z7590 u28 28),Z3524,Z3524⟩⟩,⟨⟨(R u76 Z586 76),(R (R Z4905 u84 84) u90 90),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R u127 (R u95 Z1592 95) 127),(R Z5374 u90 90),(R u127 (R u95 Z1592 95) 127),(R u127 (R u95 Z1592 95) 127)⟩,⟨(R Z2505 u108 108),Z6925,(R Z2505 u108 108),(R Z2505 u108 108)⟩,⟨Z3752,(R Z7761 u28 28),Z3752,Z3752⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R Z4144 u84 84),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u76 Z795 76),Z5049,(R u76 Z795 76),(R u76 Z795 76)⟩,⟨(R Z1869 u108 108),(R Z5562 u53 53),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u56 (R u54 Z2891 54) 56),Z7162,(R u56 (R u54 Z2891 54) 56),(R u56 (R u54 Z2891 54) 56)⟩⟩,⟨⟨Z285,Z4315,Z285,Z285⟩,⟨Z1054,(R Z5155 u84 84),Z1054,Z1054⟩,⟨(R Z2079 u120 120),(R (R Z5743 u38 38) u53 53),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨Z3378,Z7383,Z3378,Z3378⟩⟩,⟨⟨(R u1 Z392 1),Z4487,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z5287 u22 22),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u126 Z2380 126),Z6832,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3591,Z7620,Z3591,Z3591⟩⟩,⟨⟨Z632,(R Z4927 u22 22),Z632,Z632⟩,⟨(R u95 Z1642 95),Z5419,(R u95 Z1642 95),(R u95 Z1642 95)⟩,⟨(R (R (R u114 Z2608 114) u118 118) u122 122),Z6986,(R (R (R u114 Z2608 114) u118 118) u122 122),(R (R (R u114 Z2608 114) u118 118) u122 122)⟩,⟨Z3829,Z7825,Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4196 u22 22),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u65 Z843 65),(R (R Z5075 u84 84) u90 90),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1921,(R Z5601 u38 38),Z1921,Z1921⟩,⟨(R u57 Z3033 57),Z7236,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u7 Z306 7),Z4350,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1119,(R (R Z5201 u22 22) u90 90),Z1119,Z1119⟩,⟨(R u121 Z2126 121),(R Z5828 u53 53),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3427,(R Z7452 u28 28),Z3427,Z3427⟩⟩,⟨⟨Z459,(R Z4548 u38 38),Z459,Z459⟩,⟨(R u95 Z1384 95),(R (R Z5323 u53 53) u90 90),(R u95 Z1384 95),(R u95 Z1384 95)⟩,⟨(R Z2425 u63 63),(R Z6865 u108 108),(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨Z3641,(R Z7691 u28 28),Z3641,Z3641⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z4950 u90 90),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R Z1706 u98 98),Z5446,(R Z1706 u98 98),(R Z1706 u98 98)⟩,⟨Z2649,Z7038,Z2649,Z2649⟩,Z3881⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4236 u22 22),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z918,(R Z5097 u84 84),Z918,Z918⟩,⟨(R u7 Z1987 7),(R Z5643 u53 53),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u127 (R u95 Z3246 95) 127),Z7294,(R u127 (R u95 Z3246 95) 127),(R u127 (R u95 Z3246 95) 127)⟩⟩,⟨⟨(R u71 Z326 71),Z4391,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u95 (R u71 Z1163 71) 95),(R Z5225 u22 22),(R u95 (R u71 Z1163 71) 95),(R u95 (R u71 Z1163 71) 95)⟩,⟨(R u107 Z2233 107),Z6743,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3472,(R Z7518 u108 108),Z3472,Z3472⟩⟩,⟨⟨(R (R Z518 u12 12) u43 43),(R Z4634 u53 53),(R (R Z518 u12 12) u43 43),(R (R Z518 u12 12) u43 43)⟩,⟨(R u95 Z1487 95),(R Z5347 u90 90),(R u95 Z1487 95),(R u95 Z1487 95)⟩,⟨Z2463,Z6890,Z2463,Z2463⟩,⟨Z3707,(R (R Z7741 u28 28) u98 98),Z3707,Z3707⟩⟩,⟨⟨Z702,(R Z4975 u53 53),Z702,Z702⟩,⟨(R u107 Z1799 107),Z5481,(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨(R u56 Z2685 56),(R Z7072 u28 28),(R u56 Z2685 56),(R u56 Z2685 56)⟩,Z4068⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4124 u22 22) u84 84),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z761,Z5014,Z761,Z761⟩,⟨Z1834,Z5530,Z1834,Z1834⟩,⟨Z2863,Z7126,Z2863,Z2863⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4282 u90 90),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z986,(R (R Z5134 u53 53) u84 84),Z986,Z986⟩,⟨(R u56 Z2038 56),(R Z5703 u53 53),(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨Z3339,Z7337,Z3339,Z3339⟩⟩,⟨⟨(R u71 Z362 71),Z4452,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R (R Z1234 u84 84) u120 120),(R Z5256 u22 22),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨Z2326,(R Z6802 u108 108),Z2326,Z2326⟩,⟨Z3547,(R Z7594 u28 28),Z3547,Z3547⟩⟩,⟨⟨(R (R u76 Z596 76) u108 108),(R Z4909 u84 84),(R (R u76 Z596 76) u108 108),(R (R u76 Z596 76) u108 108)⟩,⟨(R u127 (R u95 Z1598 95) 127),(R Z5380 u90 90),(R u127 (R u95 Z1598 95) 127),(R u127 (R u95 Z1598 95) 127)⟩,⟨(R u57 Z2522 57),Z6933,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3757,(R Z7766 u28 28),Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4151 u84 84),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z799,(R (R Z5059 u22 22) u84 84),Z799,Z799⟩,⟨(R (R Z1895 u38 38) u53 53),Z5570,(R (R Z1895 u38 38) u53 53),(R (R Z1895 u38 38) u53 53)⟩,⟨(R u57 Z2940 57),Z7172,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z290,Z4322,Z290,Z290⟩,⟨Z1067,(R Z5173 u84 84),Z1067,Z1067⟩,⟨Z2083,Z5763,Z2083,Z2083⟩,⟨Z3385,(R Z7388 u108 108),Z3385,Z3385⟩⟩,⟨⟨(R u65 Z421 65),Z4506,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1341,(R (R Z5294 u22 22) u53 53),Z1341,Z1341⟩,⟨(R u126 Z2388 126),(R Z6841 u28 28),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3596,Z7630,Z3596,Z3596⟩⟩,⟨⟨Z647,(R (R Z4933 u22 22) u53 53),Z647,Z647⟩,⟨Z1652,Z5424,Z1652,Z1652⟩,⟨Z2613,(R (R Z6997 u28 28) u108 108),Z2613,Z2613⟩,⟨Z3835,(R Z7838 u108 108),Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4203 u22 22),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u65 Z851 65),(R (R Z5080 u84 84) u90 90),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1954,Z5609,Z1954,Z1954⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z7255 u28 28),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z312 7),(R Z4355 u53 53),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R Z1127 u118 118),(R Z5208 u22 22),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z2151,(R Z5848 u53 53),Z2151,Z2151⟩,⟨Z3443,Z7474,Z3443,Z3443⟩⟩,⟨⟨(R Z464 u12 12),Z4562,(R Z464 u12 12),(R Z464 u12 12)⟩,⟨(R u76 Z1439 76),(R (R Z5329 u38 38) u90 90),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u127 Z2430 127),Z6872,(R u127 Z2430 127),(R u127 Z2430 127)⟩,⟨Z3647,(R Z7695 u28 28),Z3647,Z3647⟩⟩,⟨⟨Z684,Z4956,Z684,Z684⟩,⟨(R Z1736 u50 50),Z5452,(R Z1736 u50 50),(R Z1736 u50 50)⟩,⟨(R Z2660 u123 123),Z7051,(R Z2660 u123 123),(R Z2660 u123 123)⟩,(R Z4051 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4247 u22 22),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z940,(R Z5103 u84 84),Z940,Z940⟩,⟨(R u7 Z1995 7),(R Z5658 u38 38),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u127 (R u126 Z3291 126) 127),Z7300,(R u127 (R u126 Z3291 126) 127),(R u127 (R u126 Z3291 126) 127)⟩⟩,⟨⟨(R u71 Z330 71),Z4403,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u71 Z1171 71),(R (R Z5231 u22 22) u53 53),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R (R u107 Z2240 107) u108 108) u123 123),Z6758,(R (R (R u107 Z2240 107) u108 108) u123 123),(R (R (R u107 Z2240 107) u108 108) u123 123)⟩,⟨Z3498,(R Z7541 u98 98),Z3498,Z3498⟩⟩,⟨⟨(R u107 (R u76 Z526 76) 107),Z4644,(R u107 (R u76 Z526 76) 107),(R u107 (R u76 Z526 76) 107)⟩,⟨(R u126 Z1535 126),(R Z5353 u90 90),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R (R Z2478 u46 46) u64 64),Z6895,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3715,(R (R Z7746 u28 28) u98 98),Z3715,Z3715⟩⟩,⟨⟨(R u7 Z707 7),Z4981,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1818,Z5489,Z1818,Z1818⟩,⟨(R u114 Z2706 114),Z7077,(R u114 Z2706 114),(R u114 Z2706 114)⟩,Z4082⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4131 u84 84),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z779 u12 12),Z5029,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1838,(R (R Z5538 u38 38) u53 53),Z1838,Z1838⟩,⟨(R u127 Z2868 127),(R Z7136 u28 28),(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4294 u90 90),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z995 u28 28),(R (R Z5141 u38 38) u84 84),(R Z995 u28 28),(R Z995 u28 28)⟩,⟨Z2057,(R Z5715 u38 38),Z2057,Z2057⟩,⟨Z3353,Z7347,Z3353,Z3353⟩⟩,⟨⟨(R u71 Z366 71),(R Z4469 u38 38),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u57 Z1244 57),(R (R (R Z5264 u22 22) u38 38) u53 53),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2336,Z6812,Z2336,Z2336⟩,⟨Z3568,(R Z7606 u98 98),Z3568,Z3568⟩⟩,⟨⟨Z609,(R Z4914 u84 84),Z609,Z609⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64),(R Z5395 u90 90),(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64),(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64)⟩,⟨(R u121 (R u114 Z2542 114) 121),Z6940,(R u121 (R u114 Z2542 114) 121),(R u121 (R u114 Z2542 114) 121)⟩,⟨Z3763,(R Z7806 u98 98),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4170 u84 84),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u76 Z803 76),(R (R Z5063 u22 22) u84 84),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨Z1902,Z5588,Z1902,Z1902⟩,⟨(R u57 Z2947 57),Z7187,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z294,(R Z4328 u38 38),Z294,Z294⟩,⟨Z1074,(R (R Z5188 u53 53) u84 84),Z1074,Z1074⟩,⟨(R u57 Z2102 57),(R Z5770 u53 53),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3412,Z7417,Z3412,Z3412⟩⟩,⟨⟨(R u65 Z428 65),(R Z4523 u38 38),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1364 u28 28) u31 31),(R Z5313 u90 90),(R (R Z1364 u28 28) u31 31),(R (R Z1364 u28 28) u31 31)⟩,⟨(R u126 Z2394 126),(R Z6846 u28 28),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3616,(R Z7661 u98 98),Z3616,Z3616⟩⟩,⟨⟨Z652,(R Z4939 u90 90),Z652,Z652⟩,⟨(R u1 Z1666 1),(R Z5432 u38 38),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2630,Z7016,Z2630,Z2630⟩,Z3860⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4212 u22 22) u38 38),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z859,(R (R Z5086 u84 84) u90 90),Z859,Z859⟩,⟨(R (R Z1973 u98 98) u118 118),Z5615,(R (R Z1973 u98 98) u118 118),(R (R Z1973 u98 98) u118 118)⟩,⟨(R (R (R Z3120 u108 108) u122 122) u123 123),(R Z7274 u108 108),(R (R (R Z3120 u108 108) u122 122) u123 123),(R (R (R Z3120 u108 108) u122 122) u123 123)⟩⟩,⟨⟨(R u7 Z317 7),Z4371,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u7 Z1135 7),(R Z5212 u22 22),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R (R Z2183 u98 98) u108 108) u122 122),Z6716,(R (R (R Z2183 u98 98) u108 108) u122 122),(R (R (R Z2183 u98 98) u108 108) u122 122)⟩,⟨Z3451,(R Z7491 u28 28),Z3451,Z3451⟩⟩,⟨⟨(R u76 Z477 76),(R Z4575 u53 53),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R (R (R Z1469 u30 30) u31 31) u61 61),(R Z5335 u90 90),(R (R (R Z1469 u30 30) u31 31) u61 61),(R (R (R Z1469 u30 30) u31 31) u61 61)⟩,⟨(R u127 Z2437 127),Z6876,(R u127 Z2437 127),(R u127 Z2437 127)⟩,⟨Z3663,Z7712,Z3663,Z3663⟩⟩,⟨⟨Z689,(R Z4962 u53 53),Z689,Z689⟩,⟨(R Z1787 u43 43),(R Z5459 u38 38),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R Z2665 u123 123),Z7057,(R Z2665 u123 123),(R Z2665 u123 123)⟩,(R Z4057 u90 90)⟩⟩,⟨⟨⟨Z157,(R Z4256 u90 90),Z157,Z157⟩,⟨(R Z966 u84 84),(R Z5108 u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u71 Z2010 71),Z5665,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u126 Z3303 126),Z7314,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z334,Z4415,Z334,Z334⟩,⟨Z1182,(R Z5237 u22 22),Z1182,Z1182⟩,⟨Z2256,Z6766,Z2256,Z2256⟩,⟨Z3505,(R Z7578 u28 28),Z3505,Z3505⟩⟩,⟨⟨(R u76 Z573 76),Z4666,(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R u126 Z1546 126),(R (R Z5359 u53 53) u90 90),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2488,Z6899,Z2488,Z2488⟩,⟨Z3729,(R Z7752 u28 28),Z3729,Z3729⟩⟩,⟨⟨(R u7 Z720 7),(R Z4987 u53 53),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1822,(R Z5504 u53 53),Z1822,Z1822⟩,⟨Z2761,Z7090,Z2761,Z2761⟩,Z4091⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4136 u84 84),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z784 u12 12),Z5037,(R Z784 u12 12),(R Z784 u12 12)⟩,⟨Z1863,Z5546,Z1863,Z1863⟩,⟨(R u56 Z2884 56),Z7153,(R u56 Z2884 56),(R u56 Z2884 56)⟩⟩,⟨⟨(R Z268 u22 22),(R (R Z4300 u53 53) u90 90),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨(R (R Z1046 u22 22) u53 53),(R Z5149 u84 84),(R (R Z1046 u22 22) u53 53),(R (R Z1046 u22 22) u53 53)⟩,⟨Z2069,(R Z5730 u38 38),Z2069,Z2069⟩,⟨Z3372,(R (R Z7358 u28 28) u108 108),Z3372,Z3372⟩⟩,⟨⟨(R u71 Z370 71),Z4482,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u121 Z1277 121),(R Z5272 u22 22),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2345 u125 125),Z6823,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3574,Z7613,Z3574,Z3574⟩⟩,⟨⟨Z625,(R (R Z4921 u22 22) u90 90),Z625,Z625⟩,⟨(R u95 Z1637 95),(R (R Z5408 u53 53) u90 90),(R u95 Z1637 95),(R u95 Z1637 95)⟩,⟨(R u121 Z2550 121),Z6965,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3792,(R (R Z7813 u98 98) u108 108),Z3792,Z3792⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4182 u84 84),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u1 Z814 1),(R (R (R Z5069 u22 22) u53 53) u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1911,(R Z5594 u53 53),Z1911,Z1911⟩,⟨(R u121 Z2963 121),(R Z7217 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z302 7),Z4339,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1107,(R (R Z5196 u22 22) u90 90),Z1107,Z1107⟩,⟨(R u121 Z2119 121),(R Z5784 u53 53),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3420,Z7438,Z3420,Z3420⟩⟩,⟨⟨Z440,(R (R Z4539 u38 38) u53 53),Z440,Z440⟩,⟨(R u95 Z1373 95),(R Z5317 u90 90),(R u95 Z1373 95),(R u95 Z1373 95)⟩,⟨Z2405,(R (R Z6859 u98 98) u108 108),Z2405,Z2405⟩,⟨Z3620,Z7676,Z3620,Z3620⟩⟩,⟨⟨Z663,(R Z4944 u90 90),Z663,Z663⟩,⟨(R u65 Z1700 65),Z5438,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2638,Z7025,Z2638,Z2638⟩,Z3864⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4224 u22 22),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u114 Z897 114),(R (R Z5091 u38 38) u84 84),(R u114 Z897 114),(R u114 Z897 114)⟩,⟨Z1977,Z5630,Z1977,Z1977⟩,⟨(R u126 Z3203 126),Z7282,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4380 u38 38),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u7 Z1148 7),(R (R Z5218 u22 22) u53 53),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R (R Z2188 u98 98) u108 108) u122 122),Z6733,(R (R (R Z2188 u98 98) u108 108) u122 122),(R (R (R Z2188 u98 98) u108 108) u122 122)⟩,⟨Z3458,Z7506,Z3458,Z3458⟩⟩,⟨⟨Z493,Z4624,Z493,Z493⟩,⟨(R u95 Z1475 95),(R (R Z5341 u38 38) u90 90),(R u95 Z1475 95),(R u95 Z1475 95)⟩,⟨(R u127 (R u107 Z2446 107) 127),Z6886,(R u127 (R u107 Z2446 107) 127),(R u127 (R u107 Z2446 107) 127)⟩,⟨Z3690,Z7720,Z3690,Z3690⟩⟩,⟨⟨Z696,(R Z4968 u38 38),Z696,Z696⟩,⟨(R Z1791 u43 43),Z5466,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2675,Z7062,Z2675,Z2675⟩,Z4063⟩⟩,⟨⟨⟨Z164,(R Z4263 u90 90),Z164,Z164⟩,⟨Z971,(R Z5117 u84 84),Z971,Z971⟩,⟨(R u71 Z2018 71),Z5680,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3319,Z7326,Z3319,Z3319⟩⟩,⟨⟨(R u7 Z338 7),(R Z4427 u38 38),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u56 Z1200 56),(R (R Z5243 u22 22) u53 53),(R u56 Z1200 56),(R u56 Z1200 56)⟩,⟨(R (R Z2267 u12 12) u43 43),(R Z6775 u108 108),(R (R Z2267 u12 12) u43 43),(R (R Z2267 u12 12) u43 43)⟩,⟨Z3517,Z7583,Z3517,Z3517⟩⟩,⟨⟨(R u76 Z578 76),Z4704,(R u76 Z578 76),(R u76 Z578 76)⟩,⟨(R u127 (R u95 Z1586 95) 127),(R (R Z5366 u38 38) u90 90),(R u127 (R u95 Z1586 95) 127),(R u127 (R u95 Z1586 95) 127)⟩,⟨(R Z2501 u108 108),Z6919,(R Z2501 u108 108),(R Z2501 u108 108)⟩,⟨Z3737,(R Z7757 u28 28),Z3737,Z3737⟩⟩,⟨⟨(R u71 Z740 71),Z4995,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1826,Z5514,Z1826,Z1826⟩,⟨(R (R Z2769 u118 118) u125 125),Z7102,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩,Z4103⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4115,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u71 Z749 71),(R (R Z5008 u38 38) u53 53),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1831,Z5524,Z1831,Z1831⟩,⟨(R u56 Z2832 56),Z7122,(R u56 Z2832 56),(R u56 Z2832 56)⟩⟩,⟨⟨(R Z190 u84 84),(R Z4274 u90 90),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z980,(R Z5128 u84 84),Z980,Z980⟩,⟨Z2030,(R Z5689 u53 53),Z2030,Z2030⟩,⟨Z3333,(R Z7333 u28 28),Z3333,Z3333⟩⟩,⟨⟨(R u7 Z343 7),Z4442,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R Z1230 u84 84) u120 120),(R Z5251 u22 22),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z6798 u98 98),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3525,(R Z7591 u28 28),Z3525,Z3525⟩⟩,⟨⟨(R u76 Z589 76),(R Z4906 u84 84),(R u76 Z589 76),(R u76 Z589 76)⟩,⟨(R u127 (R u95 Z1594 95) 127),(R Z5375 u90 90),(R u127 (R u95 Z1594 95) 127),(R u127 (R u95 Z1594 95) 127)⟩,⟨(R Z2506 u108 108),Z6926,(R Z2506 u108 108),(R Z2506 u108 108)⟩,⟨Z3753,(R Z7762 u28 28),Z3753,Z3753⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R (R Z4146 u38 38) u84 84),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u76 Z796 76),(R Z5052 u53 53),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨(R (R Z1870 u98 98) u108 108),Z5564,(R (R Z1870 u98 98) u108 108),(R (R Z1870 u98 98) u108 108)⟩,⟨(R u56 (R u54 Z2894 54) 56),(R Z7163 u108 108),(R u56 (R u54 Z2894 54) 56),(R u56 (R u54 Z2894 54) 56)⟩⟩,⟨⟨Z287,Z4316,Z287,Z287⟩,⟨Z1056,(R Z5165 u84 84),Z1056,Z1056⟩,⟨(R Z2080 u120 120),(R Z5745 u38 38),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨Z3380,(R Z7384 u108 108),Z3380,Z3380⟩⟩,⟨⟨(R u1 Z398 1),Z4494,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R Z5288 u22 22) u53 53),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u126 Z2382 126),Z6833,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3593,Z7621,Z3593,Z3593⟩⟩,⟨⟨Z635,(R Z4929 u22 22),Z635,Z635⟩,⟨Z1644,(R Z5420 u38 38),Z1644,Z1644⟩,⟨(R (R u114 (R Z2610 u98 98) 114) u122 122),(R (R Z6993 u28 28) u98 98),(R (R u114 (R Z2610 u98 98) 114) u122 122),(R (R u114 (R Z2610 u98 98) 114) u122 122)⟩,⟨Z3830,(R Z7828 u108 108),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4197 u22 22),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u65 Z845 65),(R (R Z5076 u84 84) u90 90),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1922,(R Z5603 u38 38),Z1922,Z1922⟩,⟨Z3071,Z7242,Z3071,Z3071⟩⟩,⟨⟨(R u7 Z308 7),Z4351,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R Z1124 u118 118),(R (R Z5203 u22 22) u90 90),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R u121 Z2128 121),Z5830,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3428,(R Z7462 u98 98),Z3428,Z3428⟩⟩,⟨⟨Z460,Z4558,Z460,Z460⟩,⟨(R Z1391 u123 123),(R Z5325 u90 90),(R Z1391 u123 123),(R Z1391 u123 123)⟩,⟨(R (R Z2426 u43 43) u63 63),Z6867,(R (R Z2426 u43 43) u63 63),(R (R Z2426 u43 43) u63 63)⟩,⟨Z3642,(R Z7692 u28 28),Z3642,Z3642⟩⟩,⟨⟨Z679,Z4952,Z679,Z679⟩,⟨Z1714,Z5447,Z1714,Z1714⟩,⟨Z2651,Z7042,Z2651,Z2651⟩,Z3898⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4239 u22 22) u53 53),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z926,(R (R Z5098 u53 53) u84 84),Z926,Z926⟩,⟨(R u7 Z1990 7),Z5645,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u127 (R u95 Z3247 95) 127),Z7295,(R u127 (R u95 Z3247 95) 127),(R u127 (R u95 Z3247 95) 127)⟩⟩,⟨⟨(R u71 Z327 71),Z4392,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u71 Z1165 71),(R Z5227 u22 22),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R (R u107 Z2236 107) u108 108) u123 123),(R Z6744 u108 108),(R (R (R u107 Z2236 107) u108 108) u123 123),(R (R (R u107 Z2236 107) u108 108) u123 123)⟩,⟨Z3475,(R Z7525 u28 28),Z3475,Z3475⟩⟩,⟨⟨(R Z519 u43 43),(R Z4635 u53 53),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1490,(R (R Z5348 u53 53) u90 90),Z1490,Z1490⟩,⟨Z2472,(R Z6891 u28 28),Z2472,Z2472⟩,⟨Z3708,(R (R Z7742 u28 28) u98 98),Z3708,Z3708⟩⟩,⟨⟨Z703,Z4977,Z703,Z703⟩,⟨(R u107 Z1805 107),Z5483,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨Z2686,(R Z7074 u98 98),Z2686,Z2686⟩,Z4069⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R (R Z4126 u84 84) u90 90),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z768,Z5016,Z768,Z768⟩,⟨Z1835,(R Z5532 u38 38),Z1835,Z1835⟩,⟨Z2864,(R Z7131 u28 28),Z2864,Z2864⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4283 u90 90),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z989,(R Z5136 u84 84),Z989,Z989⟩,⟨(R u56 Z2047 56),(R Z5710 u38 38),(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨Z3341,Z7338,Z3341,Z3341⟩⟩,⟨⟨(R u71 Z363 71),(R Z4456 u53 53),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1235,(R (R Z5258 u22 22) u38 38),Z1235,Z1235⟩,⟨Z2330,(R Z6808 u28 28),Z2330,Z2330⟩,⟨Z3563,(R Z7595 u28 28),Z3563,Z3563⟩⟩,⟨⟨(R (R u76 Z597 76) u108 108),(R (R Z4910 u38 38) u84 84),(R (R u76 Z597 76) u108 108),(R (R u76 Z597 76) u108 108)⟩,⟨(R u95 Z1600 95),(R Z5390 u90 90),(R u95 Z1600 95),(R u95 Z1600 95)⟩,⟨(R u121 (R u114 Z2535 114) 121),(R Z6936 u28 28),(R u121 (R u114 Z2535 114) 121),(R u121 (R u114 Z2535 114) 121)⟩,⟨Z3759,(R Z7798 u98 98),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4162 u84 84),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z800,(R (R Z5060 u22 22) u84 84),Z800,Z800⟩,⟨(R Z1897 u53 53),Z5579,(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R u57 Z2941 57),Z7176,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z291,Z4324,Z291,Z291⟩,⟨Z1070,(R (R Z5174 u53 53) u84 84),Z1070,Z1070⟩,⟨(R u57 Z2089 57),(R Z5764 u53 53),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3386,Z7405,Z3386,Z3386⟩⟩,⟨⟨(R u65 Z422 65),Z4508,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1355,(R Z5296 u22 22),Z1355,Z1355⟩,⟨(R u126 Z2390 126),(R Z6842 u28 28),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3613,Z7637,Z3613,Z3613⟩⟩,⟨⟨Z649,(R Z4935 u22 22),Z649,Z649⟩,⟨Z1658,(R Z5427 u53 53),Z1658,Z1658⟩,⟨Z2619,(R Z6999 u28 28),Z2619,Z2619⟩,⟨Z3854,(R Z7839 u108 108),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4206 u22 22),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u65 Z853 65),(R (R Z5081 u84 84) u90 90),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1959,Z5610,Z1959,Z1959⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),(R Z7256 u28 28),(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4356 u53 53),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R Z1128 u118 118),(R Z5209 u22 22),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z5864 u53 53),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z3445,Z7476,Z3445,Z3445⟩⟩,⟨⟨(R u76 Z467 76),Z4564,(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5330 u90 90),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u127 (R u107 Z2433 107) 127),Z6873,(R u127 (R u107 Z2433 107) 127),(R u127 (R u107 Z2433 107) 127)⟩,⟨Z3649,(R Z7705 u98 98),Z3649,Z3649⟩⟩,⟨⟨Z685,Z4958,Z685,Z685⟩,⟨(R (R Z1737 u38 38) u50 50),(R Z5454 u38 38),(R (R Z1737 u38 38) u50 50),(R (R Z1737 u38 38) u50 50)⟩,⟨(R Z2661 u123 123),Z7054,(R Z2661 u123 123),(R Z2661 u123 123)⟩,(R Z4052 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4248 u22 22),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z943,(R (R Z5104 u38 38) u84 84),Z943,Z943⟩,⟨(R u7 Z1996 7),(R (R Z5659 u38 38) u53 53),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u127 (R u126 Z3293 126) 127),Z7301,(R u127 (R u126 Z3293 126) 127),(R u127 (R u126 Z3293 126) 127)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4407 u53 53),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u95 (R u71 Z1172 71) 95),(R Z5233 u22 22),(R u95 (R u71 Z1172 71) 95),(R u95 (R u71 Z1172 71) 95)⟩,⟨(R (R u107 Z2241 107) u123 123),Z6759,(R (R u107 Z2241 107) u123 123),(R (R u107 Z2241 107) u123 123)⟩,⟨Z3500,(R Z7568 u28 28),Z3500,Z3500⟩⟩,⟨⟨(R u107 (R u76 Z529 76) 107),Z4654,(R u107 (R u76 Z529 76) 107),(R u107 (R u76 Z529 76) 107)⟩,⟨(R u126 Z1536 126),(R Z5355 u90 90),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R (R Z2480 u46 46) u64 64),Z6896,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3725,(R (R Z7747 u28 28) u98 98),Z3725,Z3725⟩⟩,⟨⟨(R u7 Z710 7),Z4983,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1819,(R Z5490 u53 53),Z1819,Z1819⟩,⟨(R (R Z2717 u84 84) u120 120),(R Z7078 u108 108),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,Z4083⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4132 u84 84),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z780 u12 12),Z5031,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1850,(R Z5540 u38 38),Z1850,Z1850⟩,⟨(R u127 Z2869 127),(R Z7146 u98 98),(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4295 u90 90),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1023,(R (R Z5143 u38 38) u84 84),Z1023,Z1023⟩,⟨Z2058,(R Z5725 u38 38),Z2058,Z2058⟩,⟨Z3355,Z7351,Z3355,Z3355⟩⟩,⟨⟨(R u71 Z367 71),(R Z4470 u38 38),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u57 Z1248 57),(R (R Z5266 u22 22) u38 38),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2339,Z6813,Z2339,Z2339⟩,⟨Z3569,(R Z7607 u98 98),Z3569,Z3569⟩⟩,⟨⟨Z615,(R Z4916 u84 84),Z615,Z615⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5398 u90 90),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2544 121),(R Z6942 u108 108),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3764,(R (R Z7808 u98 98) u108 108),Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4172 u84 84),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z804,(R (R Z5065 u22 22) u84 84),Z804,Z804⟩,⟨Z1903,Z5590,Z1903,Z1903⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7196,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z295,Z4330,Z295,Z295⟩,⟨Z1075,(R (R Z5193 u22 22) u90 90),Z1075,Z1075⟩,⟨(R u121 (R u107 Z2112 107) 121),Z5772,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨Z3413,(R Z7419 u108 108),Z3413,Z3413⟩⟩,⟨⟨(R u65 Z430 65),(R Z4524 u38 38),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u95 Z1368 95),(R Z5314 u90 90),(R u95 Z1368 95),(R u95 Z1368 95)⟩,⟨Z2396,(R Z6847 u28 28),Z2396,Z2396⟩,⟨Z3617,Z7673,Z3617,Z3617⟩⟩,⟨⟨Z653,(R Z4940 u90 90),Z653,Z653⟩,⟨(R u1 Z1672 1),Z5433,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2632,Z7022,Z2632,Z2632⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4215 u22 22),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z864,(R Z5088 u84 84),Z864,Z864⟩,⟨(R Z1974 u118 118),Z5625,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R (R (R Z3121 u108 108) u122 122) u123 123),Z7278,(R (R (R Z3121 u108 108) u122 122) u123 123),(R (R (R Z3121 u108 108) u122 122) u123 123)⟩⟩,⟨⟨(R u71 Z318 71),Z4374,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u7 Z1139 7),(R Z5214 u22 22),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R Z2185 u108 108) u122 122),Z6725,(R (R Z2185 u108 108) u122 122),(R (R Z2185 u108 108) u122 122)⟩,⟨Z3452,Z7494,Z3452,Z3452⟩⟩,⟨⟨(R u76 Z479 76),(R Z4576 u53 53),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R (R (R Z1470 u30 30) u31 31) u61 61),(R (R Z5336 u53 53) u90 90),(R (R (R Z1470 u30 30) u31 31) u61 61),(R (R (R Z1470 u30 30) u31 31) u61 61)⟩,⟨(R u127 (R u107 Z2439 107) 127),(R Z6879 u108 108),(R u127 (R u107 Z2439 107) 127),(R u127 (R u107 Z2439 107) 127)⟩,⟨Z3665,(R Z7714 u108 108),Z3665,Z3665⟩⟩,⟨⟨Z692,Z4964,Z692,Z692⟩,⟨Z1788,(R (R Z5460 u38 38) u53 53),Z1788,Z1788⟩,⟨Z2666,(R Z7058 u28 28),Z2666,Z2666⟩,(R Z4059 u90 90)⟩⟩,⟨⟨⟨Z160,(R Z4258 u90 90),Z160,Z160⟩,⟨(R Z967 u84 84),(R Z5113 u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u71 Z2012 71),Z5667,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u126 Z3306 126),Z7320,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u7 Z335 7),Z4416,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1187,(R Z5239 u22 22),Z1187,Z1187⟩,⟨Z2259,Z6767,Z2259,Z2259⟩,⟨Z3506,(R Z7580 u98 98),Z3506,Z3506⟩⟩,⟨⟨(R u76 Z574 76),Z4667,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R Z1547 u90 90),(R Z5361 u90 90),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨Z2489,Z6900,Z2489,Z2489⟩,⟨Z3732,(R Z7754 u28 28),Z3732,Z3732⟩⟩,⟨⟨(R u7 Z723 7),Z4989,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1823,Z5509,Z1823,Z1823⟩,⟨Z2764,Z7096,Z2764,Z2764⟩,Z4093⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4138 u84 84),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u76 Z785 76),(R Z5038 u53 53),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨(R (R Z1865 u98 98) u108 108),(R Z5547 u53 53),(R (R Z1865 u98 98) u108 108),(R (R Z1865 u98 98) u108 108)⟩,⟨(R u56 Z2885 56),Z7158,(R u56 Z2885 56),(R u56 Z2885 56)⟩⟩,⟨⟨(R Z269 u38 38),(R Z4306 u90 90),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R (R Z1047 u22 22) u53 53),(R Z5150 u84 84),(R (R Z1047 u22 22) u53 53),(R (R Z1047 u22 22) u53 53)⟩,⟨Z2071,(R Z5733 u38 38),Z2071,Z2071⟩,⟨Z3373,(R Z7360 u28 28),Z3373,Z3373⟩⟩,⟨⟨Z386,Z4484,Z386,Z386⟩,⟨(R u121 Z1279 121),(R (R Z5273 u22 22) u53 53),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2346 u125 125),Z6827,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3575,(R Z7614 u108 108),Z3575,Z3575⟩⟩,⟨⟨Z628,(R Z4922 u22 22),Z628,Z628⟩,⟨(R u95 Z1638 95),(R Z5410 u90 90),(R u95 Z1638 95),(R u95 Z1638 95)⟩,⟨(R u121 Z2551 121),(R Z6967 u108 108),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3823,(R Z7819 u108 108),Z3823,Z3823⟩⟩⟩,⟨⟨⟨Z35,(R (R Z4191 u22 22) u90 90),Z35,Z35⟩,⟨(R u1 Z817 1),(R (R Z5071 u22 22) u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1914,Z5596,Z1914,Z1914⟩,⟨(R (R (R (R u121 Z2964 121) u122 122) u123 123) u125 125),Z7221,(R (R (R (R u121 Z2964 121) u122 122) u123 123) u125 125),(R (R (R (R u121 Z2964 121) u122 122) u123 123) u125 125)⟩⟩,⟨⟨(R u7 Z303 7),Z4340,(R u7 Z303 7),(R u7 Z303 7)⟩,⟨Z1108,(R (R (R Z5197 u22 22) u38 38) u90 90),Z1108,Z1108⟩,⟨(R u121 (R u107 Z2121 107) 121),Z5818,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨Z3422,(R Z7440 u108 108),Z3422,Z3422⟩⟩,⟨⟨Z447,(R (R Z4540 u38 38) u53 53),Z447,Z447⟩,⟨Z1375,(R Z5319 u90 90),Z1375,Z1375⟩,⟨(R (R Z2422 u43 43) u63 63),(R Z6861 u98 98),(R (R Z2422 u43 43) u63 63),(R (R Z2422 u43 43) u63 63)⟩,⟨Z3632,Z7677,Z3632,Z3632⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z4945 u90 90),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u65 Z1701 65),(R Z5439 u53 53),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2642,Z7026,Z2642,Z2642⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4227 u22 22),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u114 Z909 114),(R Z5092 u84 84),(R u114 Z909 114),(R u114 Z909 114)⟩,⟨(R u7 Z1981 7),Z5633,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u126 Z3209 126),(R Z7283 u108 108),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u71 Z322 71),Z4382,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1151 u31 31),(R Z5220 u22 22),(R Z1151 u31 31),(R Z1151 u31 31)⟩,⟨(R u107 Z2226 107),Z6735,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3469,(R Z7512 u28 28),Z3469,Z3469⟩⟩,⟨⟨(R Z514 u12 12),Z4630,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u95 Z1476 95),(R Z5342 u90 90),(R u95 Z1476 95),(R u95 Z1476 95)⟩,⟨Z2454,Z6887,Z2454,Z2454⟩,⟨Z3691,Z7721,Z3691,Z3691⟩⟩,⟨⟨Z699,Z4969,Z699,Z699⟩,⟨Z1792,Z5468,Z1792,Z1792⟩,⟨Z2676,(R Z7064 u108 108),Z2676,Z2676⟩,Z4064⟩⟩,⟨⟨⟨(R Z165 u12 12),(R Z4264 u90 90),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z973,(R Z5119 u84 84),Z973,Z973⟩,⟨(R u71 Z2019 71),Z5682,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3321,Z7327,Z3321,Z3321⟩⟩,⟨⟨(R u7 Z339 7),Z4430,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1203 u22 22),(R Z5245 u22 22),(R Z1203 u22 22),(R Z1203 u22 22)⟩,⟨Z2295,Z6777,Z2295,Z2295⟩,⟨Z3519,(R Z7584 u108 108),Z3519,Z3519⟩⟩,⟨⟨(R u76 Z580 76),(R Z4715 u53 53),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R u127 (R u95 Z1588 95) 127),(R (R Z5368 u38 38) u90 90),(R u127 (R u95 Z1588 95) 127),(R u127 (R u95 Z1588 95) 127)⟩,⟨(R Z2502 u108 108),Z6920,(R Z2502 u108 108),(R Z2502 u108 108)⟩,⟨Z3739,(R Z7758 u28 28),Z3739,Z3739⟩⟩,⟨⟨(R u71 Z742 71),Z4997,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1827,Z5516,Z1827,Z1827⟩,⟨(R (R Z2770 u118 118) u125 125),(R Z7103 u108 108),(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩,Z4104⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4116,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u95 (R u71 Z751 71) 95),(R Z5010 u38 38),(R u95 (R u71 Z751 71) 95),(R u95 (R u71 Z751 71) 95)⟩,⟨Z1832,Z5525,Z1832,Z1832⟩,⟨(R (R Z2851 u53 53) u63 63),Z7123,(R (R Z2851 u53 53) u63 63),(R (R Z2851 u53 53) u63 63)⟩⟩,⟨⟨Z194,(R Z4275 u90 90),Z194,Z194⟩,⟨Z982,(R Z5131 u84 84),Z982,Z982⟩,⟨Z2035,Z5691,Z2035,Z2035⟩,⟨Z3335,(R Z7335 u98 98),Z3335,Z3335⟩⟩,⟨⟨(R u7 Z344 7),Z4443,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z5253 u22 22),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R (R Z2319 u46 46) u61 61),Z6799,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3543,(R Z7592 u28 28),Z3543,Z3543⟩⟩,⟨⟨(R (R u76 Z594 76) u108 108),(R Z4907 u84 84),(R (R u76 Z594 76) u108 108),(R (R u76 Z594 76) u108 108)⟩,⟨(R u127 (R u95 Z1595 95) 127),(R Z5377 u90 90),(R u127 (R u95 Z1595 95) 127),(R u127 (R u95 Z1595 95) 127)⟩,⟨Z2507,(R Z6928 u108 108),Z2507,Z2507⟩,⟨Z3754,(R (R Z7764 u28 28) u108 108),Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R (R Z4148 u38 38) u84 84),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u76 Z797 76),(R (R (R Z5057 u22 22) u84 84) u90 90),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1871,Z5567,Z1871,Z1871⟩,⟨(R u56 Z2897 56),Z7165,(R u56 Z2897 56),(R u56 Z2897 56)⟩⟩,⟨⟨Z288,Z4319,Z288,Z288⟩,⟨Z1058,(R Z5167 u84 84),Z1058,Z1058⟩,⟨(R Z2081 u120 120),(R (R Z5748 u38 38) u53 53),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨Z3382,Z7385,Z3382,Z3382⟩⟩,⟨⟨(R u65 Z415 65),Z4496,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5290 u22 22),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u126 Z2384 126),(R Z6835 u108 108),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3594,Z7622,Z3594,Z3594⟩⟩,⟨⟨Z644,(R Z4930 u22 22),Z644,Z644⟩,⟨Z1646,Z5421,Z1646,Z1646⟩,⟨(R (R (R u114 (R Z2611 u98 98) 114) u118 118) u122 122),(R Z6994 u28 28),(R (R (R u114 (R Z2611 u98 98) 114) u118 118) u122 122),(R (R (R u114 (R Z2611 u98 98) 114) u118 118) u122 122)⟩,⟨Z3831,Z7834,Z3831,Z3831⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4199 u22 22),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u65 Z847 65),(R (R (R Z5077 u38 38) u84 84) u90 90),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1923,(R (R Z5604 u38 38) u53 53),Z1923,Z1923⟩,⟨(R (R Z3092 u58 58) u64 64),Z7246,(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z309 7),Z4352,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R Z1125 u118 118),(R (R (R Z5204 u22 22) u53 53) u90 90),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z2136,(R Z5833 u53 53),Z2136,Z2136⟩,⟨Z3430,(R Z7463 u98 98),Z3430,Z3430⟩⟩,⟨⟨(R Z461 u12 12),Z4559,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R u76 Z1426 76),(R Z5327 u90 90),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R (R Z2427 u43 43) u63 63),Z6869,(R (R Z2427 u43 43) u63 63),(R (R Z2427 u43 43) u63 63)⟩,⟨Z3644,(R (R Z7693 u28 28) u108 108),Z3644,Z3644⟩⟩,⟨⟨Z680,Z4953,Z680,Z680⟩,⟨(R Z1734 u38 38),Z5449,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2655,Z7047,Z2655,Z2655⟩,(R Z3903 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4240 u22 22) u53 53),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z935,(R Z5100 u84 84),Z935,Z935⟩,⟨(R u7 Z1992 7),(R Z5648 u53 53),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u127 (R u95 Z3257 95) 127),(R Z7297 u28 28),(R u127 (R u95 Z3257 95) 127),(R u127 (R u95 Z3257 95) 127)⟩⟩,⟨⟨(R u71 Z328 71),Z4394,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u71 Z1167 71),(R Z5228 u22 22),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R (R u107 Z2238 107) u108 108) u123 123),Z6746,(R (R (R u107 Z2238 107) u108 108) u123 123),(R (R (R u107 Z2238 107) u108 108) u123 123)⟩,⟨Z3489,(R Z7529 u28 28),Z3489,Z3489⟩⟩,⟨⟨(R u76 Z522 76),(R Z4636 u53 53),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R Z1498 u125 125),(R Z5350 u90 90),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z6893 u98 98),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3710,(R (R Z7743 u28 28) u98 98),Z3710,Z3710⟩⟩,⟨⟨Z704,Z4979,Z704,Z704⟩,⟨(R u107 Z1808 107),(R Z5484 u53 53),(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨(R u114 Z2694 114),Z7075,(R u114 Z2694 114),(R u114 Z2694 114)⟩,Z4071⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4128 u84 84) u90 90),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z774,(R Z5017 u53 53),Z774,Z774⟩,⟨Z1836,(R Z5534 u38 38),Z1836,Z1836⟩,⟨(R u127 Z2865 127),(R (R Z7133 u28 28) u108 108),(R u127 Z2865 127),(R u127 Z2865 127)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4284 u90 90),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z992 u28 28),(R (R Z5138 u38 38) u84 84),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨(R u56 Z2050 56),(R Z5712 u38 38),(R u56 Z2050 56),(R u56 Z2050 56)⟩,⟨Z3351,(R Z7339 u108 108),Z3351,Z3351⟩⟩,⟨⟨(R u71 Z364 71),Z4462,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u57 Z1239 57),(R (R Z5260 u22 22) u38 38),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2332,(R Z6810 u98 98),Z2332,Z2332⟩,⟨Z3564,(R Z7596 u28 28),Z3564,Z3564⟩⟩,⟨⟨(R (R u76 Z598 76) u108 108),(R Z4911 u84 84),(R (R u76 Z598 76) u108 108),(R (R u76 Z598 76) u108 108)⟩,⟨Z1606,(R Z5392 u90 90),Z1606,Z1606⟩,⟨(R u121 (R u114 Z2538 114) 121),(R Z6938 u98 98),(R u121 (R u114 Z2538 114) 121),(R u121 (R u114 Z2538 114) 121)⟩,⟨Z3760,(R (R Z7799 u98 98) u108 108),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4163 u84 84),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u76 Z801 76),(R (R Z5061 u22 22) u84 84),(R u76 Z801 76),(R u76 Z801 76)⟩,⟨Z1899,(R Z5582 u53 53),Z1899,Z1899⟩,⟨(R u57 Z2945 57),Z7182,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z292,(R Z4326 u38 38),Z292,Z292⟩,⟨Z1072,(R (R Z5183 u53 53) u84 84),Z1072,Z1072⟩,⟨(R u57 Z2091 57),Z5766,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z3388,Z7412,Z3388,Z3388⟩⟩,⟨⟨(R u65 Z424 65),(R Z4515 u38 38),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1361,(R Z5305 u22 22),Z1361,Z1361⟩,⟨(R u126 Z2391 126),(R Z6843 u28 28),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3614,Z7641,Z3614,Z3614⟩⟩,⟨⟨Z650,(R Z4937 u90 90),Z650,Z650⟩,⟨Z1659,Z5429,Z1659,Z1659⟩,⟨Z2620,(R Z7000 u28 28),Z2620,Z2620⟩,⟨Z3858,(R Z7844 u108 108),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4207 u22 22),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u65 Z854 65),(R (R Z5083 u84 84) u90 90),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1965,Z5612,Z1965,Z1965⟩,⟨Z3115,(R Z7266 u98 98),Z3115,Z3115⟩⟩,⟨⟨(R u7 Z315 7),Z4362,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1129,(R Z5210 u22 22),Z1129,Z1129⟩,⟨(R (R Z2159 u46 46) u58 58),Z6713,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z3446,Z7477,Z3446,Z3446⟩⟩,⟨⟨(R u76 Z470 76),Z4570,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1447,(R Z5332 u90 90),Z1447,Z1447⟩,⟨(R u107 Z2434 107),(R Z6874 u108 108),(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3651,(R Z7706 u98 98),Z3651,Z3651⟩⟩,⟨⟨Z686,Z4959,Z686,Z686⟩,⟨(R (R Z1738 u38 38) u50 50),(R Z5456 u38 38),(R (R Z1738 u38 38) u50 50),(R (R Z1738 u38 38) u50 50)⟩,⟨(R Z2663 u123 123),Z7055,(R Z2663 u123 123),(R Z2663 u123 123)⟩,(R Z4055 u22 22)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4254 u90 90),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z958,(R Z5105 u84 84),Z958,Z958⟩,⟨(R u7 Z1997 7),(R Z5661 u38 38),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u127 (R u126 Z3294 126) 127),(R Z7303 u108 108),(R u127 (R u126 Z3294 126) 127),(R u127 (R u126 Z3294 126) 127)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4408 u53 53),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u71 Z1174 71),(R Z5235 u22 22),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2253,Z6762,Z2253,Z2253⟩,⟨Z3501,Z7572,Z3501,Z3501⟩⟩,⟨⟨(R u107 Z535 107),Z4655,(R u107 Z535 107),(R u107 Z535 107)⟩,⟨(R u126 Z1541 126),(R Z5356 u90 90),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2482,(R Z6897 u108 108),Z2482,Z2482⟩,⟨Z3726,(R Z7748 u28 28),Z3726,Z3726⟩⟩,⟨⟨(R u7 Z714 7),Z4984,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1820,Z5492,Z1820,Z1820⟩,⟨Z2757,(R Z7085 u28 28),Z2757,Z2757⟩,Z4084⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4134 u84 84),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z781 u12 12),(R Z5032 u53 53),(R Z781 u12 12),(R Z781 u12 12)⟩,⟨Z1851,Z5543,Z1851,Z1851⟩,⟨(R Z2874 u120 120),(R Z7147 u98 98),(R Z2874 u120 120),(R Z2874 u120 120)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4296 u90 90),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1034,(R (R (R Z5144 u38 38) u53 53) u84 84),Z1034,Z1034⟩,⟨Z2061,(R Z5727 u38 38),Z2061,Z2061⟩,⟨Z3357,(R Z7356 u28 28),Z3357,Z3357⟩⟩,⟨⟨(R u71 Z368 71),Z4474,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u121 Z1274 121),(R Z5269 u22 22),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R Z2342 u125 125),(R Z6814 u108 108),(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3570,(R (R Z7608 u98 98) u108 108),Z3570,Z3570⟩⟩,⟨⟨Z620,(R (R Z4917 u53 53) u84 84),Z620,Z620⟩,⟨(R u95 Z1633 95),(R (R Z5399 u53 53) u90 90),(R u95 Z1633 95),(R u95 Z1633 95)⟩,⟨(R u121 Z2547 121),Z6953,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3787,(R Z7809 u98 98),Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4174 u53 53) u84 84),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z808,(R (R Z5066 u22 22) u84 84),Z808,Z808⟩,⟨Z1905,Z5591,Z1905,Z1905⟩,⟨(R u121 Z2961 121),Z7201,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z296,Z4331,Z296,Z296⟩,⟨Z1103,(R (R Z5194 u22 22) u90 90),Z1103,Z1103⟩,⟨(R u121 Z2115 121),(R Z5779 u53 53),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3415,Z7428,Z3415,Z3415⟩⟩,⟨⟨(R u65 Z431 65),(R Z4528 u38 38),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1369,(R Z5315 u90 90),Z1369,Z1369⟩,⟨Z2401,(R Z6856 u98 98),Z2401,Z2401⟩,⟨Z3618,(R Z7674 u108 108),Z3618,Z3618⟩⟩,⟨⟨Z654,(R (R Z4941 u38 38) u90 90),Z654,Z654⟩,⟨(R u1 Z1674 1),Z5435,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2634,(R Z7023 u108 108),Z2634,Z2634⟩,Z3862⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4216 u22 22),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z885 u22 22),(R Z5089 u84 84),(R Z885 u22 22),(R Z885 u22 22)⟩,⟨(R (R Z1975 u98 98) u118 118),Z5627,(R (R Z1975 u98 98) u118 118),(R (R Z1975 u98 98) u118 118)⟩,⟨(R (R Z3123 u108 108) u122 122),Z7280,(R (R Z3123 u108 108) u122 122),(R (R Z3123 u108 108) u122 122)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4378 u38 38),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u7 Z1141 7),(R Z5215 u22 22),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R (R Z2186 u98 98) u108 108) u122 122),Z6731,(R (R (R Z2186 u98 98) u108 108) u122 122),(R (R (R Z2186 u98 98) u108 108) u122 122)⟩,⟨Z3454,Z7495,Z3454,Z3454⟩⟩,⟨⟨(R u76 Z481 76),Z4582,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R (R (R Z1471 u30 30) u31 31) u61 61),(R Z5338 u90 90),(R (R (R Z1471 u30 30) u31 31) u61 61),(R (R (R Z1471 u30 30) u31 31) u61 61)⟩,⟨(R u127 Z2441 127),Z6884,(R u127 Z2441 127),(R u127 Z2441 127)⟩,⟨Z3670,Z7718,Z3670,Z3670⟩⟩,⟨⟨Z693,Z4966,Z693,Z693⟩,⟨(R Z1789 u43 43),(R Z5462 u38 38),(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨(R u56 Z2671 56),(R Z7060 u98 98),(R u56 Z2671 56),(R u56 Z2671 56)⟩,(R Z4060 u90 90)⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z4259 u90 90),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R Z968 u84 84),(R Z5115 u84 84),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u71 Z2013 71),(R Z5668 u53 53),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z3317,(R Z7322 u28 28),Z3317,Z3317⟩⟩,⟨⟨(R u7 Z336 7),Z4422,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u56 Z1191 56),(R Z5240 u22 22),(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨(R (R Z2264 u12 12) u43 43),Z6773,(R (R Z2264 u12 12) u43 43),(R (R Z2264 u12 12) u43 43)⟩,⟨Z3510,Z7581,Z3510,Z3510⟩⟩,⟨⟨(R u76 Z575 76),(R Z4695 u53 53),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R u95 Z1580 95),(R (R Z5363 u38 38) u90 90),(R u95 Z1580 95),(R u95 Z1580 95)⟩,⟨Z2495,Z6911,Z2495,Z2495⟩,⟨Z3733,(R (R Z7755 u28 28) u108 108),Z3733,Z3733⟩⟩,⟨⟨(R u71 Z733 71),Z4992,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1824,Z5511,Z1824,Z1824⟩,⟨(R (R Z2766 u118 118) u125 125),(R Z7097 u28 28),(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩,Z4095⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4140 u84 84),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u76 Z791 76),Z5040,(R u76 Z791 76),(R u76 Z791 76)⟩,⟨(R (R Z1866 u98 98) u108 108),Z5549,(R (R Z1866 u98 98) u108 108),(R (R Z1866 u98 98) u108 108)⟩,⟨(R u56 Z2888 56),Z7160,(R u56 Z2888 56),(R u56 Z2888 56)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),(R Z4307 u90 90),(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨Z1051,(R Z5152 u84 84),Z1051,Z1051⟩,⟨Z2074,(R (R Z5734 u38 38) u53 53),Z2074,Z2074⟩,⟨Z3375,(R Z7372 u98 98),Z3375,Z3375⟩⟩,⟨⟨Z387,Z4485,Z387,Z387⟩,⟨(R u121 Z1280 121),(R Z5275 u22 22),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2347 u125 125),(R Z6829 u28 28),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3579,Z7618,Z3579,Z3579⟩⟩,⟨⟨Z629,(R Z4924 u22 22),Z629,Z629⟩,⟨(R u95 Z1639 95),(R (R Z5413 u53 53) u90 90),(R u95 Z1639 95),(R u95 Z1639 95)⟩,⟨(R u114 Z2590 114),(R Z6972 u28 28),(R u114 Z2590 114),(R u114 Z2590 114)⟩,⟨Z3824,Z7821,Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4192 u22 22) u90 90),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u1 Z823 1),(R (R Z5073 u84 84) u90 90),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1919,(R Z5598 u38 38),Z1919,Z1919⟩,⟨(R u57 Z3020 57),Z7225,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z304 7),Z4342,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1114,(R (R Z5198 u22 22) u90 90),Z1114,Z1114⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z5819 u53 53),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨Z3424,(R Z7447 u28 28),Z3424,Z3424⟩⟩,⟨⟨Z450,(R Z4546 u38 38),Z450,Z450⟩,⟨(R u95 Z1378 95),(R Z5320 u90 90),(R u95 Z1378 95),(R u95 Z1378 95)⟩,⟨(R Z2423 u43 43),Z6863,(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3633,Z7681,Z3633,Z3633⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z4947 u90 90),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u65 Z1703 65),(R Z5443 u38 38),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2645,(R Z7027 u108 108),Z2645,Z2645⟩,Z3868⟩⟩,⟨⟨⟨(R Z87 u98 98),(R Z4228 u22 22),(R Z87 u98 98),(R Z87 u98 98)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z5094 u84 84),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u7 Z1984 7),(R Z5634 u53 53),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u126 (R (R (R Z3210 u118 118) u122 122) u125 125) 126),(R Z7288 u108 108),(R u126 (R (R (R Z3210 u118 118) u122 122) u125 125) 126),(R u126 (R (R (R Z3210 u118 118) u122 122) u125 125) 126)⟩⟩,⟨⟨(R u71 Z324 71),Z4383,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u71 Z1158 71),(R Z5223 u22 22),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u107 Z2228 107),Z6737,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3470,Z7515,Z3470,Z3470⟩⟩,⟨⟨(R (R Z515 u12 12) u43 43),Z4631,(R (R Z515 u12 12) u43 43),(R (R Z515 u12 12) u43 43)⟩,⟨(R u95 Z1484 95),(R Z5344 u90 90),(R u95 Z1484 95),(R u95 Z1484 95)⟩,⟨Z2459,Z6888,Z2459,Z2459⟩,⟨Z3692,Z7722,Z3692,Z3692⟩⟩,⟨⟨Z700,Z4971,Z700,Z700⟩,⟨(R u107 Z1793 107),(R Z5469 u53 53),(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨(R u56 Z2683 56),Z7066,(R u56 Z2683 56),(R u56 Z2683 56)⟩,Z4066⟩⟩,⟨⟨⟨(R Z166 u12 12),(R Z4266 u90 90),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨Z974,(R Z5122 u84 84),Z974,Z974⟩,⟨(R u71 Z2021 71),(R Z5683 u53 53),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3322,(R Z7328 u108 108),Z3322,Z3322⟩⟩,⟨⟨(R u7 Z340 7),Z4431,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1210,(R (R Z5247 u22 22) u38 38),Z1210,Z1210⟩,⟨Z2310,Z6787,Z2310,Z2310⟩,⟨Z3521,Z7586,Z3521,Z3521⟩⟩,⟨⟨(R u76 Z583 76),(R Z4716 u53 53),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R u127 (R u95 Z1589 95) 127),(R (R (R Z5369 u38 38) u53 53) u90 90),(R u127 (R u95 Z1589 95) 127),(R u127 (R u95 Z1589 95) 127)⟩,⟨(R Z2503 u108 108),(R Z6922 u28 28),(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3741,(R (R Z7759 u28 28) u108 108),Z3741,Z3741⟩⟩,⟨⟨(R u95 (R u71 Z745 71) 95),(R Z4998 u53 53),(R u95 (R u71 Z745 71) 95),(R u95 (R u71 Z745 71) 95)⟩,⟨Z1828,Z5519,Z1828,Z1828⟩,⟨(R Z2771 u125 125),Z7105,(R Z2771 u125 125),(R Z2771 u125 125)⟩,(R Z4107 u53 53)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4123 u22 22) u84 84),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z758,Z5013,Z758,Z758⟩,⟨Z1833,Z5527,Z1833,Z1833⟩,⟨(R u127 Z2862 127),(R Z7124 u108 108),(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4276 u90 90),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z983,(R Z5133 u84 84),Z983,Z983⟩,⟨(R u56 Z2036 56),(R Z5698 u53 53),(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨Z3337,Z7336,Z3337,Z3337⟩⟩,⟨⟨(R u71 Z361 71),Z4451,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R Z1233 u84 84) u120 120),(R (R Z5254 u22 22) u53 53),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6800,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3545,(R (R Z7593 u28 28) u108 108),Z3545,Z3545⟩⟩,⟨⟨(R (R u76 Z595 76) u108 108),(R Z4908 u84 84),(R (R u76 Z595 76) u108 108),(R (R u76 Z595 76) u108 108)⟩,⟨(R u127 (R u95 Z1597 95) 127),(R (R Z5378 u53 53) u90 90),(R u127 (R u95 Z1597 95) 127),(R u127 (R u95 Z1597 95) 127)⟩,⟨(R u57 Z2521 57),Z6931,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3756,(R (R Z7765 u28 28) u108 108),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4150 u84 84),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z798,(R (R Z5058 u22 22) u84 84),Z798,Z798⟩,⟨(R (R Z1894 u38 38) u53 53),(R Z5568 u53 53),(R (R Z1894 u38 38) u53 53),(R (R Z1894 u38 38) u53 53)⟩,⟨(R (R u56 Z2903 56) u64 64),Z7166,(R (R u56 Z2903 56) u64 64),(R (R u56 Z2903 56) u64 64)⟩⟩,⟨⟨Z289,Z4320,Z289,Z289⟩,⟨Z1064,(R Z5170 u84 84),Z1064,Z1064⟩,⟨(R Z2082 u120 120),Z5761,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨Z3384,Z7386,Z3384,Z3384⟩⟩,⟨⟨(R u65 Z418 65),(R Z4498 u53 53),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z5293 u22 22),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u126 Z2386 126),(R (R Z6840 u28 28) u98 98),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3595,(R Z7623 u108 108),Z3595,Z3595⟩⟩,⟨⟨Z646,(R Z4932 u22 22),Z646,Z646⟩,⟨Z1649,Z5423,Z1649,Z1649⟩,⟨(R (R (R u114 (R Z2612 u98 98) 114) u118 118) u122 122),(R Z6995 u28 28),(R (R (R u114 (R Z2612 u98 98) 114) u118 118) u122 122),(R (R (R u114 (R Z2612 u98 98) 114) u118 118) u122 122)⟩,⟨Z3833,(R Z7837 u108 108),Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4200 u22 22),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u65 Z849 65),(R (R Z5078 u84 84) u90 90),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1952,(R Z5606 u38 38),Z1952,Z1952⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z7251 u28 28),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z310 7),(R Z4354 u53 53),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R Z1126 u118 118),(R (R Z5206 u22 22) u90 90),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨Z2140,Z5845,Z2140,Z2140⟩,⟨Z3441,Z7468,Z3441,Z3441⟩⟩,⟨⟨(R Z462 u12 12),Z4560,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u76 Z1430 76),(R Z5328 u90 90),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u107 Z2428 107),Z6871,(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3645,(R Z7694 u28 28),Z3645,Z3645⟩⟩,⟨⟨Z683,Z4954,Z683,Z683⟩,⟨(R (R Z1735 u38 38) u50 50),(R Z5450 u53 53),(R (R Z1735 u38 38) u50 50),(R (R Z1735 u38 38) u50 50)⟩,⟨Z2658,Z7048,Z2658,Z2658⟩,Z3955⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4246 u22 22),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z938,(R Z5102 u84 84),Z938,Z938⟩,⟨(R u7 Z1993 7),(R Z5655 u38 38),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u127 (R (R Z3258 u123 123) u125 125) 127),(R Z7299 u98 98),(R u127 (R (R Z3258 u123 123) u125 125) 127),(R u127 (R (R Z3258 u123 123) u125 125) 127)⟩⟩,⟨⟨(R u71 Z329 71),Z4396,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u95 (R u71 Z1169 71) 95),(R Z5230 u22 22),(R u95 (R u71 Z1169 71) 95),(R u95 (R u71 Z1169 71) 95)⟩,⟨(R (R (R u107 Z2239 107) u108 108) u123 123),Z6749,(R (R (R u107 Z2239 107) u108 108) u123 123),(R (R (R u107 Z2239 107) u108 108) u123 123)⟩,⟨Z3491,(R Z7539 u98 98),Z3491,Z3491⟩⟩,⟨⟨(R u107 (R u76 Z523 76) 107),Z4643,(R u107 (R u76 Z523 76) 107),(R u107 (R u76 Z523 76) 107)⟩,⟨(R u126 Z1530 126),(R (R Z5352 u38 38) u90 90),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R (R Z2477 u46 46) u64 64),Z6894,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3713,(R (R (R Z7744 u28 28) u98 98) u108 108),Z3713,Z3713⟩⟩,⟨⟨Z705,(R Z4980 u38 38),Z705,Z705⟩,⟨Z1814,Z5486,Z1814,Z1814⟩,⟨(R u114 Z2695 114),Z7076,(R u114 Z2695 114),(R u114 Z2695 114)⟩,Z4074⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4130 u84 84),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z778,Z5019,Z778,Z778⟩,⟨Z1837,(R Z5535 u38 38),Z1837,Z1837⟩,⟨(R u127 Z2866 127),(R Z7135 u28 28),(R u127 Z2866 127),(R u127 Z2866 127)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4288 u90 90),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z993,(R (R Z5140 u38 38) u84 84),Z993,Z993⟩,⟨(R Z2052 u38 38),(R (R Z5713 u38 38) u53 53),(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨Z3352,Z7340,Z3352,Z3352⟩⟩,⟨⟨(R u71 Z365 71),Z4463,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u57 Z1242 57),(R (R Z5261 u22 22) u38 38),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2334,Z6811,Z2334,Z2334⟩,⟨Z3566,(R Z7605 u98 98),Z3566,Z3566⟩⟩,⟨⟨Z599,(R Z4913 u84 84),Z599,Z599⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64),(R (R Z5393 u53 53) u90 90),(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64),(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64)⟩,⟨(R u121 (R u114 Z2541 114) 121),Z6939,(R u121 (R u114 Z2541 114) 121),(R u121 (R u114 Z2541 114) 121)⟩,⟨Z3762,(R Z7801 u98 98),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4164 u84 84),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u76 Z802 76),(R (R (R Z5062 u22 22) u38 38) u84 84),(R u76 Z802 76),(R u76 Z802 76)⟩,⟨Z1900,(R Z5587 u38 38),Z1900,Z1900⟩,⟨(R u57 Z2946 57),(R Z7184 u108 108),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z293,(R Z4327 u38 38),Z293,Z293⟩,⟨Z1073,(R Z5185 u84 84),Z1073,Z1073⟩,⟨(R u57 Z2100 57),Z5769,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3390,(R Z7413 u28 28),Z3390,Z3390⟩⟩,⟨⟨(R u65 Z427 65),(R Z4522 u38 38),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z1363 u28 28) u31 31),(R (R Z5308 u22 22) u53 53),(R (R Z1363 u28 28) u31 31),(R (R Z1363 u28 28) u31 31)⟩,⟨(R u126 Z2393 126),(R (R Z6844 u28 28) u108 108),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3615,(R Z7646 u28 28),Z3615,Z3615⟩⟩,⟨⟨Z651,(R Z4938 u90 90),Z651,Z651⟩,⟨(R u1 Z1663 1),Z5431,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2623,(R Z7010 u98 98),Z2623,Z2623⟩,⟨Z3859,(R Z7845 u108 108),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4211 u22 22) u38 38),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u65 Z856 65),(R (R (R Z5084 u53 53) u84 84) u90 90),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R Z1971 u98 98) u118 118),(R Z5613 u53 53),(R (R Z1971 u98 98) u118 118),(R (R Z1971 u98 98) u118 118)⟩,⟨(R (R (R Z3118 u108 108) u122 122) u123 123),(R Z7267 u98 98),(R (R (R Z3118 u108 108) u122 122) u123 123),(R (R (R Z3118 u108 108) u122 122) u123 123)⟩⟩,⟨⟨(R u7 Z316 7),Z4364,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u7 Z1132 7),(R (R Z5211 u22 22) u38 38),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R Z2161 u46 46) u58 58),Z6715,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3449,Z7478,Z3449,Z3449⟩⟩,⟨⟨Z473,Z4571,Z473,Z473⟩,⟨Z1464,(R Z5333 u90 90),Z1464,Z1464⟩,⟨(R u127 Z2435 127),Z6875,(R u127 Z2435 127),(R u127 Z2435 127)⟩,⟨Z3661,(R (R Z7708 u98 98) u108 108),Z3661,Z3661⟩⟩,⟨⟨Z687,Z4961,Z687,Z687⟩,⟨Z1765,(R Z5457 u38 38),Z1765,Z1765⟩,⟨(R Z2664 u123 123),Z7056,(R Z2664 u123 123),(R Z2664 u123 123)⟩,(R Z4056 u22 22)⟩⟩,⟨⟨⟨Z141,(R Z4255 u90 90),Z141,Z141⟩,⟨(R Z964 u84 84),(R Z5107 u84 84),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u71 Z2007 71),Z5664,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u126 Z3302 126),Z7306,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u71 Z333 71),Z4414,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u95 (R u71 Z1175 71) 95),(R (R Z5236 u22 22) u38 38),(R u95 (R u71 Z1175 71) 95),(R u95 (R u71 Z1175 71) 95)⟩,⟨Z2254,Z6764,Z2254,Z2254⟩,⟨Z3503,(R Z7574 u108 108),Z3503,Z3503⟩⟩,⟨⟨(R u107 Z538 107),(R Z4659 u53 53),(R u107 Z538 107),(R u107 Z538 107)⟩,⟨(R u126 Z1542 126),(R Z5358 u90 90),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2484,Z6898,Z2484,Z2484⟩,⟨Z3727,(R Z7749 u28 28),Z3727,Z3727⟩⟩,⟨⟨(R u7 Z716 7),Z4986,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1821,Z5501,Z1821,Z1821⟩,⟨Z2758,Z7089,Z2758,Z2758⟩,Z4090⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4135 u84 84),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z783 u12 12),Z5034,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1854,Z5544,Z1854,Z1854⟩,⟨(R u56 (R u54 Z2882 54) 56),Z7152,(R u56 (R u54 Z2882 54) 56),(R u56 (R u54 Z2882 54) 56)⟩⟩,⟨⟨Z247,(R (R Z4298 u53 53) u90 90),Z247,Z247⟩,⟨(R Z1044 u22 22),(R (R Z5146 u38 38) u84 84),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨Z2067,(R (R Z5728 u38 38) u53 53),Z2067,Z2067⟩,⟨Z3359,(R Z7357 u28 28),Z3359,Z3359⟩⟩,⟨⟨(R u71 Z369 71),Z4475,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u121 Z1276 121),(R Z5270 u22 22),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2344 u125 125),Z6816,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3572,Z7612,Z3572,Z3572⟩⟩,⟨⟨Z621,(R Z4919 u84 84),Z621,Z621⟩,⟨(R u95 Z1635 95),(R Z5401 u90 90),(R u95 Z1635 95),(R u95 Z1635 95)⟩,⟨(R u121 Z2548 121),(R Z6961 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3789,(R Z7810 u98 98),Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4176 u53 53) u84 84),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z811,(R (R Z5068 u22 22) u84 84),Z811,Z811⟩,⟨Z1909,Z5593,Z1909,Z1909⟩,⟨(R u121 Z2962 121),Z7209,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z297,Z4332,Z297,Z297⟩,⟨Z1105,(R (R Z5195 u22 22) u90 90),Z1105,Z1105⟩,⟨(R u121 Z2117 121),Z5781,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3417,(R Z7434 u28 28),Z3417,Z3417⟩⟩,⟨⟨Z436,(R Z4535 u38 38),Z436,Z436⟩,⟨(R u95 Z1372 95),(R (R Z5316 u38 38) u90 90),(R u95 Z1372 95),(R u95 Z1372 95)⟩,⟨Z2403,(R Z6858 u98 98),Z2403,Z2403⟩,⟨Z3619,Z7675,Z3619,Z3619⟩⟩,⟨⟨Z657,(R Z4942 u90 90),Z657,Z657⟩,⟨(R u65 Z1698 65),Z5436,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2635,Z7024,Z2635,Z2635⟩,Z3863⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4223 u22 22),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z887 u22 22) u50 50),(R Z5090 u84 84),(R (R Z887 u22 22) u50 50),(R (R Z887 u22 22) u50 50)⟩,⟨(R (R Z1976 u98 98) u118 118),(R Z5628 u53 53),(R (R Z1976 u98 98) u118 118),(R (R Z1976 u98 98) u118 118)⟩,⟨(R u126 Z3202 126),Z7281,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4379 u38 38),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u7 Z1145 7),(R Z5217 u22 22),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R Z2187 u98 98) u122 122),Z6732,(R (R Z2187 u98 98) u122 122),(R (R Z2187 u98 98) u122 122)⟩,⟨Z3456,(R Z7497 u108 108),Z3456,Z3456⟩⟩,⟨⟨(R Z491 u90 90),Z4583,(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5340 u90 90),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u127 (R u107 Z2444 107) 127),Z6885,(R u127 (R u107 Z2444 107) 127),(R u127 (R u107 Z2444 107) 127)⟩,⟨Z3689,(R Z7719 u108 108),Z3689,Z3689⟩⟩,⟨⟨Z695,Z4967,Z695,Z695⟩,⟨(R Z1790 u43 43),Z5465,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R u56 Z2673 56),Z7061,(R u56 Z2673 56),(R u56 Z2673 56)⟩,Z4062⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z4260 u90 90),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z969,(R (R Z5116 u38 38) u84 84),Z969,Z969⟩,⟨(R u71 Z2016 71),Z5670,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3318,(R Z7324 u98 98),Z3318,Z3318⟩⟩,⟨⟨(R u7 Z337 7),Z4424,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1199,(R Z5242 u22 22),Z1199,Z1199⟩,⟨(R (R Z2266 u12 12) u43 43),Z6774,(R (R Z2266 u12 12) u43 43),(R (R Z2266 u12 12) u43 43)⟩,⟨Z3512,Z7582,Z3512,Z3512⟩⟩,⟨⟨(R u76 Z577 76),Z4703,(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R u127 (R u95 Z1583 95) 127),(R (R Z5365 u38 38) u90 90),(R u127 (R u95 Z1583 95) 127),(R u127 (R u95 Z1583 95) 127)⟩,⟨Z2500,Z6915,Z2500,Z2500⟩,⟨Z3735,(R Z7756 u28 28),Z3735,Z3735⟩⟩,⟨⟨(R u95 (R u71 Z739 71) 95),Z4994,(R u95 (R u71 Z739 71) 95),(R u95 (R u71 Z739 71) 95)⟩,⟨Z1825,Z5513,Z1825,Z1825⟩,⟨(R (R Z2767 u118 118) u125 125),Z7101,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩,Z4096⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4142 u84 84),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z794,(R Z5047 u53 53),Z794,Z794⟩,⟨(R (R Z1868 u98 98) u108 108),Z5559,(R (R Z1868 u98 98) u108 108),(R (R Z1868 u98 98) u108 108)⟩,⟨(R u56 (R u54 Z2890 54) 56),Z7161,(R u56 (R u54 Z2890 54) 56),(R u56 (R u54 Z2890 54) 56)⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),(R Z4308 u90 90),(R (R Z271 u22 22) u38 38),(R (R Z271 u22 22) u38 38)⟩,⟨Z1053,(R (R Z5153 u53 53) u84 84),Z1053,Z1053⟩,⟨(R Z2077 u120 120),(R Z5736 u38 38),(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨Z3376,Z7377,Z3376,Z3376⟩⟩,⟨⟨(R u1 Z389 1),Z4486,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1282 u90 90),(R Z5285 u22 22),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u126 Z2377 126),(R Z6831 u98 98),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3589,(R Z7619 u108 108),Z3589,Z3589⟩⟩,⟨⟨Z631,(R (R Z4926 u22 22) u38 38),Z631,Z631⟩,⟨(R u95 Z1640 95),Z5418,(R u95 Z1640 95),(R u95 Z1640 95)⟩,⟨(R (R (R u114 (R Z2607 u98 98) 114) u118 118) u122 122),Z6976,(R (R (R u114 (R Z2607 u98 98) 114) u118 118) u122 122),(R (R (R u114 (R Z2607 u98 98) 114) u118 118) u122 122)⟩,⟨Z3828,(R Z7823 u108 108),Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4195 u22 22),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u65 Z840 65),(R (R Z5074 u84 84) u90 90),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1920,(R Z5600 u38 38),Z1920,Z1920⟩,⟨(R u57 Z3022 57),Z7232,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u7 Z305 7),Z4344,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1116,(R (R Z5200 u22 22) u90 90),Z1116,Z1116⟩,⟨(R u121 (R u107 Z2125 107) 121),Z5821,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨Z3425,(R Z7451 u28 28),Z3425,Z3425⟩⟩,⟨⟨Z458,(R Z4547 u38 38),Z458,Z458⟩,⟨(R u95 Z1379 95),(R Z5322 u90 90),(R u95 Z1379 95),(R u95 Z1379 95)⟩,⟨(R (R Z2424 u43 43) u63 63),Z6864,(R (R Z2424 u43 43) u63 63),(R (R Z2424 u43 43) u63 63)⟩,⟨Z3635,(R (R Z7689 u28 28) u98 98),Z3635,Z3635⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z4948 u53 53) u90 90),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u65 Z1704 65),Z5444,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2646,Z7037,Z2646,Z2646⟩,Z3875⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4235 u22 22),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z917,(R Z5095 u84 84),Z917,Z917⟩,⟨(R u7 Z1986 7),Z5636,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u127 Z3245 127),Z7290,(R u127 Z3245 127),(R u127 Z3245 127)⟩⟩,⟨⟨(R u71 Z325 71),Z4384,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u71 Z1161 71),(R (R Z5224 u22 22) u38 38),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u107 Z2230 107),Z6742,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3471,Z7516,Z3471,Z3471⟩⟩,⟨⟨(R (R Z517 u12 12) u43 43),Z4632,(R (R Z517 u12 12) u43 43),(R (R Z517 u12 12) u43 43)⟩,⟨(R u95 Z1485 95),(R Z5345 u90 90),(R u95 Z1485 95),(R u95 Z1485 95)⟩,⟨Z2461,Z6889,Z2461,Z2461⟩,⟨Z3696,(R Z7723 u108 108),Z3696,Z3696⟩⟩,⟨⟨Z701,Z4972,Z701,Z701⟩,⟨(R u107 Z1796 107),Z5471,(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨(R u56 Z2684 56),Z7069,(R u56 Z2684 56),(R u56 Z2684 56)⟩,Z4067⟩⟩,⟨⟨⟨(R u76 Z182 76),(R (R Z4271 u38 38) u90 90),(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z976,(R (R Z5123 u53 53) u84 84),Z976,Z976⟩,⟨(R u71 Z2022 71),Z5685,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3323,Z7330,Z3323,Z3323⟩⟩,⟨⟨(R u7 Z341 7),Z4432,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1222,(R Z5248 u22 22),Z1222,Z1222⟩,⟨Z2313,Z6788,Z2313,Z2313⟩,⟨Z3522,(R (R Z7589 u28 28) u98 98),Z3522,Z3522⟩⟩,⟨⟨(R u76 Z584 76),(R (R Z4904 u22 22) u84 84),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨(R u95 Z1590 95),(R (R Z5371 u38 38) u90 90),(R u95 Z1590 95),(R u95 Z1590 95)⟩,⟨Z2504,(R Z6924 u98 98),Z2504,Z2504⟩,⟨Z3750,(R Z7760 u28 28),Z3750,Z3750⟩⟩,⟨⟨(R u71 Z746 71),Z5000,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1829,(R Z5521 u38 38),Z1829,Z1829⟩,⟨Z2825,Z7112,Z2825,Z2825⟩,(R Z4108 u53 53)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34045 ok34045)
