import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
private def s34013 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3391803) (lf 1071978769453793374) (lf 90117)) (node (lf 1351717) (lf 8486457122796149047324) (lf 1351717) (lf 1351717)) (node (lf 57729259986953) (lf 5903633718300100444168) (lf 57729259986953) (lf 57729259986953)) (node (lf 12986944727638820388896) (lf 1044946171204288532) (lf 12986944727638820388896) (lf 12986944727638820388896))) (node (node (lf 106507) (lf 3244399) (lf 106507) (lf 106507)) (node (lf 130304007577741) (lf 126455380754476) (lf 130304007577741) (lf 130304007577741)) (node (lf 121509793849485) (lf 7453277314084833198088) (lf 121509793849485) (lf 121509793849485)) (node (lf 128108608643271) (lf 8560172038198548529174) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 11879587985) (lf 1008900883859898412) (lf 11879587985) (lf 11879587985)) (node (lf 105015642841239) (lf 8486529196882861523002) (lf 105015642841239) (lf 105015642841239)) (node (lf 14295916739) (lf 7231799293808627335180) (lf 14295916739) (lf 14295916739)) (node (lf 7449927759) (lf 7674755349754201849888) (lf 7449927759) (lf 7449927759))) (node (node (lf 33537319477269) (lf 704523) (lf 33537319477269) (lf 33537319477269)) (node (lf 13624713411) (lf 1117012562409111638) (lf 13624713411) (lf 13624713411)) (node (lf 50033349713947) (lf 765696601867108372) (lf 50033349713947) (lf 50033349713947)) (node (lf 2105569) (lf 7010555475006696325162) (lf 2105569) (lf 2105569)))) (node (node (node (lf 1204359) (lf 3342663) (lf 7969930297422576746566) (lf 1204359)) (node (lf 127005875298467) (lf 9150593952646429409308) (lf 127005875298467) (lf 127005875298467)) (node (lf 114912455614601) (lf 6125012661583527231496) (lf 114912455614601) (lf 114912455614601)) (node (lf 9445746397716005191888) (lf 6493974572352735019030) (lf 9445746397716005191888) (lf 9445746397716005191888))) (node (node (lf 95118293082253) (lf 3506553) (lf 95118293082253) (lf 95118293082253)) (node (lf 7449600047) (lf 8265096208204882935862) (lf 7449600047) (lf 7449600047)) (node (lf 5436465227) (lf 7969849198544423469064) (lf 5436465227) (lf 5436465227)) (node (lf 9076870068535266394278) (lf 7305631313796454940698) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 5704491029) (lf 1116992772206690358) (lf 5704491029) (lf 5704491029)) (node (lf 1531963) (lf 119860189937736) (lf 1531963) (lf 1531963)) (node (lf 121510599237829) (lf 6272613637970259607564) (lf 121510599237829) (lf 121510599237829)) (node (lf 1859763) (lf 828759099465662500) (lf 1859763) (lf 1859763))) (node (node (lf 1302559) (lf 15301927012) (lf 1302559) (lf 1302559)) (node (lf 117111478853827) (lf 9150621008329054142554) (lf 117111478853827) (lf 117111478853827)) (node (lf 1810525) (lf 882793492458504212) (lf 1810525) (lf 1810525)) (node (lf 3293453) (lf 891813893100847152) (lf 3293453) (lf 3293453)))) (node (node (node (lf 4630618117) (lf 3424597) (lf 4630618117) (lf 4630618117)) (node (lf 7046832137) (lf 837764094462738476) (lf 7046832137) (lf 7046832137)) (node (lf 8560226109437932765320) (lf 7674566185375712411656) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1859747) (lf 7305658333195195957270) (lf 1859747) (lf 1859747))) (node (node (lf 1187975) (lf 3539327) (lf 1187975) (lf 1187975)) (node (lf 11879686289) (lf 9150593966940080570422) (lf 11879686289) (lf 11879686289)) (node (lf 16040714443) (lf 8191264170624869285896) (lf 16040714443) (lf 16040714443)) (node (lf 136904835916005) (lf 909828290133966874) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 2214780937) (lf 1035937874518523976) (lf 2214780937) (lf 2214780937)) (node (lf 4094124061) (lf 1117004865827684428) (lf 4094124061) (lf 4094124061)) (node (lf 53332287348821) (lf 7010555458514021908492) (lf 53332287348821) (lf 53332287348821)) (node (lf 7986667575) (lf 828755801064947750) (lf 7986667575) (lf 7986667575))) (node (node (lf 12819095707) (lf 8412490002516081475612) (lf 12819095707) (lf 12819095707)) (node (lf 7822338331541218279556) (lf 630578715964833800) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15101305037) (lf 909818389160312852) (lf 15101305037) (lf 15101305037)) (node (lf 3195163) (lf 8191327243009885143088) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1122439) (lf 3342687) (lf 1122439) (lf 1122439)) (node (lf 6862972516324592599178) (lf 116559775957036) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 14698504387) (lf 7305658325498614562824) (lf 14698504387) (lf 14698504387)) (node (lf 130307497435301) (lf 855785094336987158) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 2214731789) (lf 1026906486276390940) (lf 2214731789) (lf 2214731789)) (node (lf 1458340) (lf 8043735281518988918842) (lf 1458340) (lf 1458340)) (node (lf 123709085556937) (lf 792710503452540940) (lf 123709085556937) (lf 123709085556937)) (node (lf 130857723248842) (lf 7453250305681208459296) (lf 130857723248842) (lf 130857723248842))) (node (node (lf 102814874558611) (lf 981901276059746388) (lf 102814874558611) (lf 102814874558611)) (node (lf 12416589985) (lf 14227783764) (lf 12416589985) (lf 12416589985)) (node (lf 66526963769417) (lf 693636807732150292) (lf 66526963769417) (lf 66526963769417)) (node (lf 1153058410315055288) (lf 1044936279760633894) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 1008894837821505680) (lf 9150422815860589019164) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 127007486189767) (lf 720650709317615624) (lf 127007486189767) (lf 127007486189767)) (node (lf 105784551419033653416149022) (lf 118759604551700) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3457321) (lf 909835988728627270) (lf 3457321) (lf 3457321))))) (node (node (node (node (lf 155659) (lf 3277119) (lf 7674755366246876266558) (lf 155659)) (node (lf 11611185285) (lf 1008892084881113116) (lf 11611185285) (lf 11611185285)) (node (lf 48933166948361) (lf 6493929528659879837704) (lf 48933166948361) (lf 48933166948361)) (node (lf 123710025179345) (lf 999917870841004052) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 1155211) (lf 3482023) (lf 1155211) (lf 1155211)) (node (lf 1062944631225090188) (lf 102266795671606) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 114912724033677) (lf 8560081958509419560968) (lf 114912724033677) (lf 114912724033677)) (node (lf 131407277777063) (lf 8560181045397803286550) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 1204243) (lf 900819990092513334) (lf 1204243) (lf 1204243)) (node (lf 135802505322647) (lf 136351925076026) (lf 135802505322647) (lf 135802505322647)) (node (lf 981901281160872082) (lf 6051225687487578062860) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 131407076245678) (lf 8560262115688654241824) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 85837127663781805736280084) (lf 1008926172627337306) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 14161600707) (lf 1035953265466703958) (lf 14161600707) (lf 14161600707)) (node (lf 12765561280206010400794) (lf 891797393312530452) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 3227907) (lf 972878685991010346) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1335435) (lf 3244363) (lf 8191327255104513048646) (lf 1335435)) (node (lf 1035927981061849222) (lf 126454307012636) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 119311039013061) (lf 7231817306008113594376) (lf 119311039013061) (lf 119311039013061)) (node (lf 9445746397715736690848) (lf 7453205264187376533526) (lf 9445746397715736690848) (lf 9445746397715736690848))) (node (node (lf 112710479093893) (lf 3375485) (lf 112710479093893) (lf 112710479093893)) (node (lf 16040468655) (lf 981884780365398070) (lf 16040468655) (lf 16040468655)) (node (lf 5302214727) (lf 7674728314962298044424) (lf 5302214727) (lf 5302214727)) (node (lf 9076870067985174806694) (lf 6272631660065350516762) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 5838725143) (lf 918836587893719098) (lf 5838725143) (lf 5838725143)) (node (lf 11584834534455804051482) (lf 125357748158536) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 120960574963908) (lf 7305631306099873546252) (lf 120960574963908) (lf 120960574963908)) (node (lf 958565) (lf 7969786163542802956324) (lf 958565) (lf 958565))) (node (node (lf 6375612447) (lf 15436144742) (lf 6375612447) (lf 6375612447)) (node (lf 125908377182403) (lf 9150612004428334268512) (lf 125908377182403) (lf 125908377182403)) (node (lf 6241869853) (lf 972865486348091412) (lf 6241869853) (lf 6241869853)) (node (lf 3244303) (lf 1044936280431722544) (lf 3244303) (lf 3244303)))) (node (node (node (lf 9463472261) (lf 3408215) (lf 9463472261) (lf 9463472261)) (node (lf 1400875) (lf 102266124582956) (lf 1400875) (lf 1400875)) (node (lf 1663051) (lf 6125057697579801018376) (lf 1663051) (lf 1663051)) (node (lf 107598678076773038304280644) (lf 8191102048734865047574) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 1302667) (lf 819740903148535836) (lf 1302667) (lf 1302667)) (node (lf 1499315) (lf 126456051843126) (lf 1499315) (lf 1499315)) (node (lf 1712209) (lf 8560226073697495678984) (lf 1712209) (lf 1712209)) (node (lf 1117020816129425608) (lf 7453340374375221149722) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 5972959253) (lf 954875280517398604) (lf 5972959253) (lf 5972959253)) (node (lf 4228341807) (lf 9150566957436944203852) (lf 4228341807) (lf 4228341807)) (node (lf 53332287348809) (lf 882806691430170636) (lf 53332287348809) (lf 53332287348809)) (node (lf 136356019617974) (lf 7305703377987562766374) (lf 136356019617974) (lf 136356019617974))) (node (node (lf 14966841503) (lf 7527091322972686172188) (lf 14966841503) (lf 14966841503)) (node (lf 8412670172896167501956) (lf 6124949611188743929864) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 14832738461) (lf 1071947978161569812) (lf 14832738461) (lf 14832738461)) (node (lf 3440925) (lf 909831590682116158) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1122313) (lf 3490145) (lf 1122313) (lf 1122313)) (node (lf 24741897609229) (lf 1026915279752052780) (lf 24741897609229) (lf 24741897609229)) (node (lf 44535388921869) (lf 8191102041038283653128) (lf 44535388921869) (lf 44535388921869)) (node (lf 1062975421309026468) (lf 936849887629803542) (lf 1062975421309026468) (lf 1062975421309026468))) (node (node (lf 3288473609) (lf 10470121500) (lf 3288473609) (lf 3288473609)) (node (lf 34638307581975) (lf 9150539925943575281722) (lf 34638307581975) (lf 34638307581975)) (node (lf 1008921229322191048) (lf 891789696731086860) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 130857051963562) (lf 882806692772347936) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 120409073901723) (lf 1026937272601968724) (lf 120409073901723) (lf 120409073901723)) (node (lf 104465954111648) (lf 8412724220483030745172) (lf 104465954111648) (lf 104465954111648)) (node (lf 123709622493385) (lf 765694402843820052) (lf 123709622493385) (lf 123709622493385)) (node (lf 761917) (lf 7969876236634862157862) (lf 761917) (lf 761917))) (node (node (lf 2886000675) (lf 9150485866255372320796) (lf 2886000675) (lf 2886000675)) (node (lf 1035941177416278150) (lf 792708304429285384) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 1008928926708908190) (lf 1044939574134423572) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3309867) (lf 1044943977549987910) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 548883) (lf 3178821) (lf 7969885260326791331908) (lf 548883)) (node (lf 1026915284114751620) (lf 8265123215508996046876) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 57729796874249) (lf 7305586267904576503816) (lf 57729796874249) (lf 57729796874249)) (node (lf 123710025113761) (lf 6272586621870053474326) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 1155085) (lf 3473779) (lf 1155085) (lf 1155085)) (node (lf 3288719399) (lf 7822338321638029361206) (lf 3288719399) (lf 3288719399)) (node (lf 130305886822541) (lf 909828288926007304) (lf 130305886822541) (lf 130305886822541)) (node (lf 131407143526599) (lf 8191327228716233981974) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 3422740499) (lf 100064618528822) (lf 3422740499) (lf 3422740499)) (node (lf 9076653869361651925142) (lf 8265096218100487585864) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 51132995510293) (lf 828747003226963980) (lf 51132995510293) (lf 51132995510293)) (node (lf 811091) (lf 7305658340891777351716) (lf 811091) (lf 811091))) (node (node (lf 88521223397517) (lf 14630871130) (lf 88521223397517) (lf 88521223397517)) (node (lf 8338874188302428700867) (lf 16643981398) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 122610245066907) (lf 999883785980035092) (lf 122610245066907) (lf 122610245066907)) (node (lf 3449251) (lf 7453367404769078444074) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1597603) (lf 3490125) (lf 8191291228506517274698) (lf 1597603)) (node (lf 2617548809) (lf 7822239236948668891180) (lf 2617548809) (lf 2617548809)) (node (lf 119310502109321) (lf 8191047997842755108872) (lf 119310502109321) (lf 119310502109321)) (node (lf 15504023779) (lf 8560009908611962896406) (lf 15504023779) (lf 15504023779))) (node (node (lf 7526974222789667537028) (lf 3473789) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 12819226791) (lf 12214517814) (lf 12819226791) (lf 12819226791)) (node (lf 7449731143) (lf 7453376393276635529224) (lf 7449731143) (lf 7449731143)) (node (lf 7047274597) (lf 828753601236353050) (lf 7047274597) (lf 7047274597))) (node (node (lf 819742003734659206) (lf 12482723851) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 105015911276699) (lf 8043735291414593568844) (lf 105015911276699) (lf 105015911276699)) (node (lf 48934106488855) (lf 7010501415318493364236) (lf 48934106488855) (lf 48934106488855)) (node (lf 8121147495) (lf 936849888569327652) (lf 8121147495) (lf 8121147495))) (node (node (lf 4228112407) (lf 16643981323) (lf 4228112407) (lf 4228112407)) (node (lf 125908377215173) (lf 126459138850916) (lf 125908377215173) (lf 125908377215173)) (node (lf 6241820749) (lf 792723697592205332) (lf 6241820749) (lf 6241820749)) (node (lf 3227925) (lf 7969849220534656024624) (lf 3227925) (lf 3227925)))) (node (node (node (lf 13221601413) (lf 3440987) (lf 13221601413) (lf 13221601413)) (node (lf 10994520702001000833034) (lf 8043699245025388494892) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 12175256455500821782538) (lf 7674584199774221926408) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 107598678076773038304034852) (lf 828759098526138390) (lf 107598678076773038304034852) (lf 107598678076773038304034852))) (node (node (lf 1433735) (lf 900805696441352220) (lf 1433735) (lf 1433735)) (node (lf 12550856883) (lf 918836584336949306) (lf 12550856883) (lf 12550856883)) (node (lf 101553310987325458780586000) (lf 8560289124092278980616) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 136355080077512) (lf 8560199061995336056858) (lf 136355080077512) (lf 136355080077512))) (node (node (lf 1269787) (lf 1008918476045942860) (lf 1269787) (lf 1269787)) (node (lf 12819325087) (lf 8486529206778466173004) (lf 12819325087) (lf 12819325087)) (node (lf 5973401673) (lf 1044936278015803404) (lf 5973401673) (lf 5973401673)) (node (lf 1693419988264583256) (lf 8560081975002093977638) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 6509830173) (lf 9150404801462079504412) (lf 6509830173) (lf 6509830173)) (node (lf 56630687883331) (lf 7231754255613330292744) (lf 56630687883331) (lf 56630687883331)) (node (lf 6510338139) (lf 936845484885409812) (lf 6510338139) (lf 6510338139)) (node (lf 3244321) (lf 1044939579503476798) (lf 3244321) (lf 3244321)))) (node (node (node (lf 110510650499205) (lf 3391845) (lf 110510650499205) (lf 110510650499205)) (node (lf 90673421238057828838834188) (lf 119858310889516) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 100344827939107644646129676) (lf 7010528434717234380808) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 61029942616103) (lf 1071957876451164182) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 5436219409) (lf 819749699509993516) (lf 5436219409) (lf 5436219409)) (node (lf 105015777091763) (lf 1116994970223034426) (lf 105015777091763) (lf 105015777091763)) (node (lf 1008921229322158224) (lf 999876089398591500) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 7315497005) (lf 972878685319921696) (lf 7315497005) (lf 7315497005))) (node (node (lf 8043618172539944263818) (lf 14228217940) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 140749837828256) (lf 8486529211176512684116) (lf 140749837828256) (lf 140749837828256)) (node (lf 1117015867454554312) (lf 891795194289242132) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 1941725) (lf 8560181054193896308774) (lf 1941725) (lf 1941725))) (node (node (lf 11476967587) (lf 8265060165114212745244) (lf 11476967587) (lf 11476967587)) (node (lf 48933166964805) (lf 891787497707831304) (lf 48933166964805) (lf 48933166964805)) (node (lf 122610177917086) (lf 1044942872669356052) (lf 122610177917086) (lf 122610177917086)) (node (lf 3506477) (lf 999910180299456586) (lf 3506477) (lf 3506477))))) (node (node (node (node (lf 1138821) (lf 3211591) (lf 8560262135479863541828) (lf 1138821)) (node (lf 6912598055) (lf 9150566931048665137180) (lf 6912598055) (lf 6912598055)) (node (lf 128106595147973) (lf 8191029983444245594120) (lf 128106595147973) (lf 128106595147973)) (node (lf 141302345441489) (lf 7453178242589612261398) (lf 141302345441489) (lf 141302345441489))) (node (node (lf 81000834017446539126980612) (lf 3408249) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 4228243499) (lf 8486421108292781178934) (lf 4228243499) (lf 4228243499)) (node (lf 8707854109071898132620) (lf 1044936277747367944) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 135805726941351) (lf 6272613645666841002010) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 14161207443) (lf 1035927978913873974) (lf 14161207443) (lf 14161207443)) (node (lf 1515703) (lf 1008916274136924232) (lf 1515703) (lf 1515703)) (node (lf 102762974726246480931749908) (lf 7453178237092054122508) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 2023651) (lf 8191102056431446442020) (lf 2023651) (lf 2023651))) (node (node (lf 120957017759898) (lf 1035951068658057312) (lf 120957017759898) (lf 120957017759898)) (node (lf 97926681079912863791333380) (lf 9150593986731289870426) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 999920078253867162) (lf 765699900402040852) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3178765) (lf 8191264189316566958122) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1409359877) (lf 3293521) (lf 1409359877) (lf 1409359877)) (node (lf 7046750217) (lf 100067101294636) (lf 7046750217) (lf 7046750217)) (node (lf 128107132035209) (lf 828750301493461000) (lf 128107132035209) (lf 128107132035209)) (node (lf 1892579) (lf 7453223278585886048278) (lf 1892579) (lf 1892579))) (node (node (lf 253969) (lf 3383707) (lf 253969) (lf 253969)) (node (lf 1450033) (lf 9150566945342316298294) (lf 1450033) (lf 1450033)) (node (lf 14966989007) (lf 8560181037701221892104) (lf 14966989007) (lf 14966989007)) (node (lf 66527500738633) (lf 7453250302382673575962) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 819742003734659206) (lf 954873081225707592) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 104466155454618) (lf 9150539935839179931724) (lf 104466155454618) (lf 104466155454618)) (node (lf 103367511432038939215151174) (lf 7453232280287582666764) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 974935) (lf 8560226089090658467876) (lf 974935) (lf 974935))) (node (node (lf 10805829783) (lf 7822194192156302082076) (lf 10805829783) (lf 10805829783)) (node (lf 117111747289221) (lf 1044909888193232904) (lf 117111747289221) (lf 117111747289221)) (node (lf 14832853205) (lf 765703198936973332) (lf 14832853205) (lf 14832853205)) (node (lf 3326231) (lf 7969885249331675054128) (lf 3326231) (lf 3326231)))) (node (node (node (lf 73735) (lf 3211615) (lf 73735) (lf 73735)) (node (lf 102816082649251) (lf 954857684774584364) (lf 102816082649251) (lf 102816082649251)) (node (lf 120410282221763) (lf 6272640657369000624136) (lf 120410282221763) (lf 120410282221763)) (node (lf 125909316706469) (lf 7674638250666331865110) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 1695919) (lf 85770967367708) (lf 1695919) (lf 1695919)) (node (lf 12550824083) (lf 8486421110491804434490) (lf 12550824083) (lf 12550824083)) (node (lf 12396644407632368042000) (lf 720652908340871180) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 15906463915) (lf 6494001599448057430048) (lf 15906463915) (lf 15906463915))) (node (node (lf 85232590957989897477251082) (lf 13691347020) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 12819308705) (lf 136353133035596) (lf 12819308705) (lf 12819308705)) (node (lf 6510288981) (lf 7674755338759085572108) (lf 6510288981) (lf 6510288981)) (node (lf 141303956054201) (lf 909828290939273254) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 15100813471) (lf 8043618171436002656284) (lf 15100813471) (lf 15100813471)) (node (lf 98531217821735768226848774) (lf 7969624018563054534664) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 6510338079) (lf 104465953177620) (lf 6510338079) (lf 6510338079)) (node (lf 3260711) (lf 936856486981271620) (lf 3260711) (lf 3260711)))) (node (node (node (lf 109960357789828) (lf 3539301) (lf 109960357789828) (lf 109960357789828)) (node (lf 130304007577771) (lf 9150593961442522431532) (lf 130304007577771) (lf 130304007577771)) (node (lf 114912724082829) (lf 8191120055436793167880) (lf 114912724082829) (lf 114912724082829)) (node (lf 65427854647335) (lf 7305793441184017317910) (lf 65427854647335) (lf 65427854647335))) (node (node (lf 14026940557) (lf 954857688331354156) (lf 14026940557) (lf 14026940557)) (node (lf 135802505339063) (lf 9150566947541339553850) (lf 135802505339063) (lf 135802505339063)) (node (lf 6107603027) (lf 6051207673089068548108) (lf 6107603027) (lf 6107603027)) (node (lf 15906676941) (lf 7453340377673756033056) (lf 15906676941) (lf 15906676941))) (node (node (lf 18143888236565) (lf 123154362794070) (lf 18143888236565) (lf 18143888236565)) (node (lf 5033746499) (lf 136353669906516) (lf 5033746499) (lf 5033746499)) (node (lf 136354476007624) (lf 999881586956746772) (lf 136354476007624) (lf 136354476007624)) (node (lf 210014640652350) (lf 8191327237512327004198) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 12013854883) (lf 954848888681562140) (lf 12013854883) (lf 12013854883)) (node (lf 57729796874311) (lf 999873890375335944) (lf 57729796874311) (lf 57729796874311)) (node (lf 53332689952801) (lf 999907975236206612) (lf 53332689952801) (lf 53332689952801)) (node (lf 3408183) (lf 1071971072872398928) (lf 3408183) (lf 3408183)))))) (node (node (node (node (node (lf 155653) (lf 3506491) (lf 1071984267011932264) (lf 155653)) (node (lf 6778363941) (lf 116558702215196) (lf 6778363941) (lf 6778363941)) (node (lf 48933703852101) (lf 6051207670890045292552) (lf 48933703852101) (lf 48933703852101)) (node (lf 123710025212121) (lf 1071967769371164692) (lf 123710025212121) (lf 123710025212121))) (node (node (lf 221195) (lf 3285391) (lf 221195) (lf 221195)) (node (lf 130303739076749) (lf 136350985551916) (lf 130303739076749) (lf 130303739076749)) (node (lf 130305886871693) (lf 7674638242969750470664) (lf 130305886871693) (lf 130305886871693)) (node (lf 128108608643239) (lf 7674737329858134196246) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 14027071633) (lf 1026915282369413164) (lf 14027071633) (lf 14027071633)) (node (lf 100617327796375) (lf 125356808634426) (lf 100617327796375) (lf 100617327796375)) (node (lf 14295916691) (lf 7453160222693544607756) (lf 14295916691) (lf 14295916691)) (node (lf 1648378493358686254) (lf 8191264183819008819232) (lf 1648378493358686254) (lf 1648378493358686254))) (node (node (lf 33537319477261) (lf 1138774) (lf 33537319477261) (lf 33537319477261)) (node (lf 14161584323) (lf 1026943867054456918) (lf 14161584323) (lf 14161584323)) (node (lf 12765570287955625001034) (lf 792718200033984532) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 3162371) (lf 7453277332776530870314) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1335431) (lf 3457353) (lf 8191291226307494019142) (lf 1335431)) (node (lf 127005875364007) (lf 8486529180390187106332) (lf 127005875364007) (lf 127005875364007)) (node (lf 128107668906183) (lf 6272586614173472079880) (lf 128107668906183) (lf 128107668906183)) (node (lf 8302034753247350751392) (lf 828750302432985110) (lf 8302034753247350751392) (lf 8302034753247350751392))) (node (node (lf 112710479126669) (lf 3539321) (lf 112710479126669) (lf 112710479126669)) (node (lf 11879702699) (lf 8412670160794827784246) (lf 11879702699) (lf 11879702699)) (node (lf 5436465223) (lf 8560145008904202862600) (lf 5436465223) (lf 5436465223)) (node (lf 8781695141208057757862) (lf 7453205266386399789082) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 10182981046450943836164) (lf 1116992772475125814) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 34638710399003) (lf 123158724870216) (lf 34638710399003) (lf 34638710399003)) (node (lf 990910679573217476) (lf 828750301761896460) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 1728691) (lf 7010555471708161441828) (lf 1728691) (lf 1728691))) (node (node (lf 2214846491) (lf 15301640203) (lf 2214846491) (lf 2214846491)) (node (lf 125907571876035) (lf 136354072559706) (lf 125907571876035) (lf 125907571876035)) (node (lf 6510321755) (lf 891800691847462932) (lf 6510321755) (lf 6510321755)) (node (lf 3326221) (lf 909828291610361904) (lf 3326221) (lf 3326221)))) (node (node (node (lf 2483200005) (lf 3490133) (lf 2483200005) (lf 2483200005)) (node (lf 1333122667527847972) (lf 8043618180232095678508) (lf 1333122667527847972) (lf 1333122667527847972)) (node (lf 8560262138234951729288) (lf 7969714090555602108424) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 1876069) (lf 7453232285785140805654) (lf 1876069) (lf 1876069))) (node (node (lf 1302673) (lf 9060401163) (lf 1302673) (lf 1302673)) (node (lf 97318457409680) (lf 8486529194683838267446) (lf 97318457409680) (lf 97318457409680)) (node (lf 14966972615) (lf 8560199052099731406856) (lf 14966972615) (lf 14966972615)) (node (lf 128108608659657) (lf 936849887898239002) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 5972959255) (lf 13422878792) (lf 5972959255) (lf 5972959255)) (node (lf 4094009373) (lf 8265123241897275113548) (lf 4094009373) (lf 4094009373)) (node (lf 48934106603593) (lf 7453277316283856453644) (lf 48934106603593) (lf 48934106603593)) (node (lf 16712130791) (lf 7010528451209908797478) (lf 16712130791) (lf 16712130791))) (node (node (lf 14966579355) (lf 94568469331996) (lf 14966579355) (lf 14966579355)) (node (lf 8412634141899923931268) (lf 5682227753418909384712) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15101304989) (lf 936839987327189012) (lf 15101304989) (lf 15101304989)) (node (lf 3277083) (lf 8560262124484747264048) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1237127) (lf 3375457) (lf 1237127) (lf 1237127)) (node (lf 1417261) (lf 9150539918246993887276) (lf 1417261) (lf 1417261)) (node (lf 8043708269824413548682) (lf 7453232278088559411208) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1062977070778040516) (lf 882806692101259286) (lf 1062977070778040516) (lf 1062977070778040516))) (node (node (lf 3288473613) (lf 1035913685262712860) (lf 3288473613) (lf 3288473613)) (node (lf 1507492) (lf 8412670162993851039802) (lf 1507492) (lf 1507492)) (node (lf 114912724066449) (lf 101164465160204) (lf 114912724066449) (lf 114912724066449)) (node (lf 130857723248810) (lf 7453277327278972731424) (lf 130857723248810) (lf 130857723248810))) (node (node (lf 120407060603027) (lf 981901276328181844) (lf 120407060603027) (lf 120407060603027)) (node (lf 17248493745) (lf 1117009263874195540) (lf 17248493745) (lf 17248493745)) (node (lf 6510288969) (lf 720658405899026452) (lf 6510288969) (lf 6510288969)) (node (lf 1153058409375531192) (lf 1071957877524906022) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 1335331) (lf 900805693153017884) (lf 1335331) (lf 1335331)) (node (lf 927851487757353094) (lf 738665108095533064) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 123710025195727) (lf 122058139484180) (lf 123710025195727) (lf 123710025195727)) (node (lf 3522857) (lf 936857586492899398) (lf 3522857) (lf 3522857))))) (node (node (node (node (lf 286731) (lf 3309887) (lf 8560199081786545356862) (lf 286731)) (node (lf 15369347237) (lf 1026906483659030556) (lf 15369347237) (lf 15369347237)) (node (lf 57729259970569) (lf 828744803935240200) (lf 57729259970569) (lf 57729259970569)) (node (lf 141302345490649) (lf 1044953867785797652) (lf 141302345490649) (lf 141302345490649))) (node (node (lf 1269899) (lf 3359091) (lf 1269899) (lf 1269899)) (node (lf 1062946280693858444) (lf 9150422830154240180278) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 121510062301325) (lf 855785093397463048) (lf 121510062301325) (lf 121510062301325)) (node (lf 135805324288199) (lf 7674755344256643710998) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 1543675923) (lf 918834388870463542) (lf 1543675923) (lf 1543675923)) (node (lf 135801968320663) (lf 8412634141893413404744) (lf 135801968320663) (lf 135801968320663)) (node (lf 1744981) (lf 6125012663782550487052) (lf 1744981) (lf 1744981)) (node (lf 958547) (lf 6272640672762163413028) (lf 958547) (lf 958547))) (node (node (lf 85837127663781805736280076) (lf 1026940571136852058) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 15235342531) (lf 15301640278) (lf 15235342531) (lf 15235342531)) (node (lf 122610379350171) (lf 909811792090447892) (lf 122610379350171) (lf 122610379350171)) (node (lf 3285391) (lf 999900283755282474) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1597579) (lf 3260747) (lf 8560262136579375169606) (lf 1597579)) (node (lf 1035927981531652230) (lf 136349911810076) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 128107132035269) (lf 7305604282303086018568) (lf 128107132035269) (lf 128107132035269)) (node (lf 9445746396616225063072) (lf 7674566193072293806102) (lf 9445746396616225063072) (lf 9445746396616225063072))) (node (node (lf 112711552835717) (lf 3391869) (lf 112711552835717) (lf 112711552835717)) (node (lf 11745452199) (lf 1008906378532274230) (lf 11745452199) (lf 11745452199)) (node (lf 6375989323) (lf 7969876220142187741192) (lf 6375989323) (lf 6375989323)) (node (lf 1908841) (lf 6493992588950267789338) (lf 1908841) (lf 1908841))) (node (node (lf 5838921751) (lf 954865384644313146) (lf 5838921751) (lf 5838921751)) (node (lf 11584825526706189451290) (lf 9150611991234194735176) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 120960776315076) (lf 7453205258689818394636) (lf 120960776315076) (lf 120960776315076)) (node (lf 958549) (lf 8560081973902582349860) (lf 958549) (lf 958549))) (node (node (lf 2080595991) (lf 15435874315) (lf 2080595991) (lf 2080595991)) (node (lf 117111747322053) (lf 126458870415456) (lf 117111747322053) (lf 117111747322053)) (node (lf 6510321749) (lf 999887084514967572) (lf 6510321749) (lf 6510321749)) (node (lf 3260687) (lf 1071957878195994672) (lf 3260687) (lf 3260687)))) (node (node (node (lf 11074084997) (lf 3424599) (lf 11074084997) (lf 11074084997)) (node (lf 32438747504683) (lf 9150422824656682041388) (lf 32438747504683) (lf 32438747504683)) (node (lf 50033081294923) (lf 6272631650169745866760) (lf 50033081294923) (lf 50033081294923)) (node (lf 107598678076773038304280612) (lf 8560036930209727168534) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 1433739) (lf 819740903416971292) (lf 1433739) (lf 1433739)) (node (lf 1532083) (lf 136351656640566) (lf 1532083) (lf 1532083)) (node (lf 53331750412361) (lf 8191327221019652587528) (lf 53331750412361) (lf 53331750412361)) (node (lf 136355080093924) (lf 8191210137324945391642) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 5972860937) (lf 112159246434380) (lf 5972860937) (lf 5972860937)) (node (lf 11732412989545260630046) (lf 8412724216084984234060) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 66526963769431) (lf 909828289194442764) (lf 66526963769431) (lf 66526963769431)) (node (lf 2039929) (lf 7453277330577507614758) (lf 2039929) (lf 2039929))) (node (node (lf 8191210140627843104918) (lf 8043600157037493141532) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1630279) (lf 6272523563778688778248) (lf 1630279) (lf 1630279)) (node (lf 8265136760400524181660) (lf 909820588183601172) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 3490077) (lf 936853188446388286) (lf 3490077) (lf 3490077)))) (node (node (node (lf 73733) (lf 3514795) (lf 73733) (lf 73733)) (node (lf 59926403964941) (lf 11543429164) (lf 59926403964941) (lf 59926403964941)) (node (lf 42336231399437) (lf 8560036922513145774088) (lf 42336231399437) (lf 42336231399437)) (node (lf 1062977070777794724) (lf 972878684648833046) (lf 1062977070777794724) (lf 1062977070777794724))) (node (node (lf 5435957257) (lf 1116978478555529244) (lf 5435957257) (lf 5435957257)) (node (lf 65424633159703) (lf 981886979388653626) (lf 65424633159703) (lf 65424633159703)) (node (lf 8265082710607389065360) (lf 909804095509004300) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 1941613) (lf 891813892027105312) (lf 1941613) (lf 1941613))) (node (node (lf 120409073868947) (lf 1035944471588290644) (lf 120409073868947) (lf 120409073868947)) (node (lf 140750240546992) (lf 8486511196778003169364) (lf 140750240546992) (lf 140750240546992)) (node (lf 136904298930389) (lf 792716001010696212) (lf 136904298930389) (lf 136904298930389)) (node (lf 1711431637323710524) (lf 7674737338654227218470) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 3422871587) (lf 7822338307344378200092) (lf 3422871587) (lf 3422871587)) (node (lf 1035941177349128326) (lf 101164196724744) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 123160269373598) (lf 891820483057057812) (lf 123160269373598) (lf 123160269373598)) (node (lf 3326251) (lf 1071965575314260038) (lf 3326251) (lf 3326251))))) (node (node (node (node (lf 548899) (lf 3195205) (lf 8560181070686570725444) (lf 548899)) (node (lf 1368103) (lf 8412697168098940895260) (lf 1368103) (lf 1368103)) (node (lf 57730333745161) (lf 7453160220494521352200) (lf 57730333745161) (lf 57730333745161)) (node (lf 123709890961617) (lf 828747003898052630) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 42334217805837) (lf 3506547) (lf 42334217805837) (lf 42334217805837)) (node (lf 4228259887) (lf 8043699250522946633782) (lf 4228259887) (lf 4228259887)) (node (lf 8707854109071898132676) (lf 936849886690279432) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 131407143526567) (lf 8560262110191096102934) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 5570224147) (lf 981884783653765174) (lf 5570224147) (lf 5570224147)) (node (lf 9076626847213796245654) (lf 116561655005256) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 102762974726248130400632900) (lf 7010456379322219577356) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 811059) (lf 7453232293481722200100) (lf 811059) (lf 811059))) (node (node (lf 121506840682651) (lf 1117012563415990362) (lf 121506840682651) (lf 121506840682651)) (node (lf 1613893) (lf 8412724223781565628506) (lf 1613893) (lf 1613893)) (node (lf 122610245001371) (lf 1044919782924828692) (lf 122610245001371) (lf 122610245001371)) (node (lf 3514795) (lf 7453376411968333201450) (lf 3514795) (lf 3514795)))) (node (node (node (lf 7158066364012550996100) (lf 3178833) (lf 8560262142076933308496) (lf 7158066364012550996100)) (node (lf 7046750245) (lf 819749695953223724) (lf 7046750245) (lf 7046750245)) (node (lf 128106595131529) (lf 6051252706886319079432) (lf 128106595131529) (lf 128106595131529)) (node (lf 1876195) (lf 6272631657866327261206) (lf 1876195) (lf 1876195))) (node (node (lf 7527046280383705464964) (lf 3506557) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 16040452263) (lf 1116992771199778870) (lf 16040452263) (lf 16040452263)) (node (lf 7449862223) (lf 7674737322161552801800) (lf 7449862223) (lf 7449862223)) (node (lf 66527500755017) (lf 7453232287984164061210) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 86871553228934) (lf 12483387450) (lf 86871553228934) (lf 86871553228934)) (node (lf 105015911211163) (lf 8265096220299510841420) (lf 105015911211163) (lf 105015911211163)) (node (lf 47834326425623) (lf 7453223273088327909388) (lf 47834326425623) (lf 47834326425623)) (node (lf 8121147479) (lf 999900283352629284) (lf 8121147479) (lf 8121147479))) (node (node (lf 6375596055) (lf 16644137080) (lf 6375596055) (lf 6375596055)) (node (lf 117111478853765) (lf 136354743648356) (lf 117111478853765) (lf 117111478853765)) (node (lf 6241820701) (lf 891802890870751252) (lf 6241820701) (lf 6241820701)) (node (lf 3227927) (lf 7453367408067613327408) (lf 3227927) (lf 3227927)))) (node (node (node (lf 13221798021) (lf 3490139) (lf 13221798021) (lf 13221798021)) (node (lf 10994520702000933650442) (lf 8265060173910305767468) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 12175256455500754599946) (lf 7969732104954111623176) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 128108474425541) (lf 7231916392896497319958) (lf 128108474425541) (lf 128108474425541))) (node (node (lf 1695879) (lf 918820094950866972) (lf 1695879) (lf 1695879)) (node (lf 12282388643) (lf 8043699252721969889338) (lf 12282388643) (lf 12282388643)) (node (lf 12396576851988690042896) (lf 8781695088973470040072) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 16040960203) (lf 6125057710773940551712) (lf 16040960203) (lf 16040960203))) (node (node (lf 50031738724379) (lf 1026932874555457612) (lf 50031738724379) (lf 50031738724379)) (node (lf 12819292335) (lf 125358016593996) (lf 12819292335) (lf 12819292335)) (node (lf 8120901719) (lf 1071957875780075532) (lf 8120901719) (lf 8120901719)) (node (lf 1693419988130267224) (lf 855785095410728998) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 6509830161) (lf 7527109337371195686940) (lf 6509830161) (lf 6509830161)) (node (lf 56630687948871) (lf 7305541231908302716936) (lf 56630687948871) (lf 56630687948871)) (node (lf 6510338135) (lf 972874282441244692) (lf 6510338135) (lf 6510338135)) (node (lf 3326241) (lf 1071961177267748926) (lf 3326241) (lf 3326241)))) (node (node (node (lf 79174032212100) (lf 3424613) (lf 79174032212100) (lf 79174032212100)) (node (lf 90673421238059478307602444) (lf 8412724198492798189612) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 114912724082885) (lf 7305676339897124077576) (lf 114912724082885) (lf 114912724082885)) (node (lf 57731273252903) (lf 7305766419586253045782) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 9731940489) (lf 918828891043889196) (lf 9731940489) (lf 9731940489)) (node (lf 101717107957927) (lf 8412697184591615311930) (lf 101717107957927) (lf 101717107957927)) (node (lf 1008921229187940496) (lf 1044912086343385100) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 1941733) (lf 999900283084193824) (lf 1941733) (lf 1941733))) (node (node (lf 8043618171440365453450) (lf 1117009264881107028) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1597507) (lf 125358553464916) (lf 1597507) (lf 1597507)) (node (lf 123159866671304) (lf 909809593067159572) (lf 123159866671304) (lf 123159866671304)) (node (lf 17181802716) (lf 7969903258232626429990) (lf 17181802716) (lf 17181802716))) (node (node (lf 12013838499) (lf 8412634117704157593628) (lf 12013838499) (lf 12013838499)) (node (lf 57729259987013) (lf 909801896485748744) (lf 57729259987013) (lf 57729259987013)) (node (lf 1843297) (lf 909835981346619412) (lf 1843297) (lf 1843297)) (node (lf 3211569) (lf 1071967774337515594) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 1204357) (lf 3227975) (lf 7674755370644922777670) (lf 1204357)) (node (lf 6912663591) (lf 8412724189696705167388) (lf 6912663591) (lf 6912663591)) (node (lf 110514274869385) (lf 8559964864919107715080) (lf 110514274869385) (lf 110514274869385)) (node (lf 123709622460577) (lf 7674539171474529533974) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 81000834017453136398098442) (lf 3424633) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 7449468971) (lf 112162400469046) (lf 7449468971) (lf 7449468971)) (node (lf 8707854107422429315212) (lf 1071957875511640072) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 131407143297191) (lf 828750302701420570) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 12013756563) (lf 12214919222) (lf 12013756563) (lf 12013756563)) (node (lf 16711622839) (lf 13422477384) (lf 16711622839) (lf 16711622839)) (node (lf 102762974726248130400518164) (lf 7674539165976971395084) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 2023635) (lf 8560036937906308562980) (lf 2023635) (lf 2023635))) (node (node (lf 990879889489084556) (lf 15033491552) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 97926681115941660810297348) (lf 125358956118106) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 999920078253801626) (lf 792721498568917012) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3195149) (lf 8560199070791429079082) (lf 3195149) (lf 3195149)))) (node (node (node (lf 4630585349) (lf 3342673) (lf 4630585349) (lf 4630585349)) (node (lf 3288637449) (lf 9150404810258172526636) (lf 3288637449) (lf 3288637449)) (node (lf 128107668906121) (lf 7231844327605877866504) (lf 128107668906121) (lf 128107668906121)) (node (lf 15504007363) (lf 7674584207470803320854) (lf 15504007363) (lf 15504007363))) (node (node (lf 647215) (lf 3408255) (lf 647215) (lf 647215)) (node (lf 3288719405) (lf 8412724203990356328502) (lf 3288719405) (lf 3288719405)) (node (lf 16040730831) (lf 8781541966586139164680) (lf 16040730831) (lf 16040730831)) (node (lf 8121032805) (lf 828759098794573850) (lf 8121032805) (lf 8121032805))) (node (node (lf 2214780949) (lf 109960223178824) (lf 2214780949) (lf 2214780949)) (node (lf 104466155389082) (lf 981896874993303628) (lf 104466155389082) (lf 104466155389082)) (node (lf 103367511432038939215151126) (lf 7674593209172499939340) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 974903) (lf 8560262117887677497380) (lf 974903) (lf 974903))) (node (node (lf 12819112095) (lf 774704903586414620) (lf 12819112095) (lf 12819112095)) (node (lf 125907840311429) (lf 765696606900404250) (lf 125907840311429) (lf 125907840311429)) (node (lf 14832853197) (lf 792724797103849492) (lf 14832853197) (lf 14832853197)) (node (lf 3490073) (lf 8560181059691454447664) (lf 3490073) (lf 3490073)))) (node (node (node (lf 188423) (lf 3244383) (lf 188423) (lf 188423)) (node (lf 11745452195) (lf 8043735273822407524396) (lf 11745452195) (lf 11745452195)) (node (lf 13758980291) (lf 6494001586253917896712) (lf 13758980291) (lf 13758980291)) (node (lf 130307766132933) (lf 7969786155846221561878) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 7600842271574581133446) (lf 981870490002604060) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 12416606373) (lf 112162668904506) (lf 12416606373) (lf 12416606373)) (node (lf 114912858317001) (lf 738667307118788620) (lf 114912858317001) (lf 114912858317001)) (node (lf 16040878251) (lf 828753601639006240) (lf 16040878251) (lf 16040878251))) (node (node (lf 85232590957989897410068490) (lf 1117004866834595916) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 17248542905) (lf 981901273039814740) (lf 17248542905) (lf 17248542905)) (node (lf 66526426865737) (lf 7969903243938975268876) (lf 66526426865737) (lf 66526426865737)) (node (lf 136904835801273) (lf 936849888703545382) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 10805813393) (lf 8264979100320919928860) (lf 10805813393) (lf 10805813393)) (node (lf 98531217821735768159698950) (lf 8559919828922833928200) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 6376087639) (lf 108863999754260) (lf 6376087639) (lf 6376087639)) (node (lf 3309863) (lf 972885284000301124) (lf 3309863) (lf 3309863)))) (node (node (node (lf 109960827576454) (lf 3359079) (lf 109960827576454) (lf 109960827576454)) (node (lf 95119232770189) (lf 8486529189186280128556) (lf 95119232770189) (lf 95119232770189)) (node (lf 121509793849541) (lf 8560054936911655288840) (lf 121509793849541) (lf 121509793849541)) (node (lf 108203214782563847118798886) (lf 7453367393773962166294) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 10805715081) (lf 94567328825388) (lf 10805715081) (lf 10805715081)) (node (lf 101717107859607) (lf 8412724206189379584058) (lf 101717107859607) (lf 101717107859607)) (node (lf 5704933443) (lf 6272568601973985820684) (lf 5704933443) (lf 5704933443)) (node (lf 15906676909) (lf 8560172043696106668064) (lf 15906676909) (lf 15906676909))) (node (node (lf 18143888236557) (lf 125353386082390) (lf 18143888236557) (lf 18143888236557)) (node (lf 5570617411) (lf 1026940568519524438) (lf 5570617411) (lf 5570617411)) (node (lf 1117015867454554312) (lf 1044917583901540372) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 210014640521278) (lf 8560262118987189125158) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 15235080355) (lf 8043735265026314502172) (lf 15235080355) (lf 15235080355)) (node (lf 44535120453641) (lf 1044909887320129544) (lf 44535120453641) (lf 44535120453641)) (node (lf 53332287299617) (lf 1044943972181000212) (lf 53332287299617) (lf 53332287299617)) (node (lf 3424567) (lf 999917876880851032) (lf 3424567) (lf 3424567)))))) (node (node (node (node (node (lf 286725) (lf 3522875) (lf 7453367415764194721854) (lf 286725)) (node (lf 11611185315) (lf 9150539909450900865052) (lf 11611185315) (lf 11611185315)) (node (lf 57729796874309) (lf 6124994647185017716744) (lf 57729796874309) (lf 57729796874309)) (node (lf 123710025212113) (lf 972891874627551252) (lf 123710025212113) (lf 123710025212113))) (node (node (lf 352267) (lf 3309935) (lf 352267) (lf 352267)) (node (lf 1062946280693907620) (lf 8043618185729653817398) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 121510062301381) (lf 7969786148149640167432) (lf 121510062301381) (lf 121510062301381)) (node (lf 135805726957799) (lf 7969885235038023893014) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 14027202705) (lf 11543085067) (lf 14027202705) (lf 14027202705)) (node (lf 105015642742935) (lf 9150611983537613340730) (lf 105015642742935) (lf 105015642742935)) (node (lf 14698569923) (lf 7674521151578461880332) (lf 14698569923) (lf 14698569923)) (node (lf 16040911055) (lf 7969930276531855818784) (lf 16040911055) (lf 16040911055))) (node (node (lf 51129505521677) (lf 136348502523990) (lf 51129505521677) (lf 51129505521677)) (node (lf 15235326147) (lf 15033172054) (lf 15235326147) (lf 15235326147)) (node (lf 12765570287955625000986) (lf 855768595756695572) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 3195139) (lf 909828291207708714) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1597575) (lf 3162443) (lf 8560226107782356140102) (lf 1597575)) (node (lf 819750800901554310) (lf 125354795368476) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 119310502125705) (lf 828747002958528520) (lf 119310502125705) (lf 119310502125705)) (node (lf 9445746397716005191840) (lf 7231844335302459260950) (lf 9445746397716005191840) (lf 9445746397716005191840))) (node (node (lf 112711552868493) (lf 3187075) (lf 112711552868493) (lf 112711552868493)) (node (lf 11879702695) (lf 116560447045686) (lf 11879702695) (lf 11879702695)) (node (lf 6376005711) (lf 7305793433487435923464) (lf 6376005711) (lf 6376005711)) (node (lf 9076843046387410583718) (lf 7674566195271317061658) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 1237015) (lf 900822189115768890) (lf 1237015) (lf 1237015)) (node (lf 34638576050203) (lf 9150593976835685220424) (lf 34638576050203) (lf 34638576050203)) (node (lf 120960776315090) (lf 7010483400919983849484) (lf 120960776315090) (lf 120960776315090)) (node (lf 135255098540210) (lf 7305703376888051138596) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 2214846487) (lf 15301959780) (lf 2214846487) (lf 2214846487)) (node (lf 117111747289283) (lf 8486529217773582450784) (lf 117111747289283) (lf 117111747289283)) (node (lf 6241869909) (lf 909815090625380372) (lf 6241869909) (lf 6241869909)) (node (lf 3162383) (lf 936849889374634032) (lf 3162383) (lf 3162383)))) (node (node (node (lf 4630683653) (lf 3539285) (lf 4630683653) (lf 4630683653)) (node (lf 1333122666856742920) (lf 8264979109117012951084) (lf 1333122666856742920) (lf 1333122666856742920)) (node (lf 8560262142083443769480) (lf 8191075019440519381000) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 59930162520133) (lf 7674593214670058078230) (lf 59930162520133) (lf 59930162520133))) (node (node (lf 1433745) (lf 1105931) (lf 1433745) (lf 1433745)) (node (lf 1466419) (lf 125356540198966) (lf 1466419) (lf 1466419)) (node (lf 16040714439) (lf 7969930263337716285448) (lf 16040714439) (lf 16040714439)) (node (lf 136904835915977) (lf 972878684917268506) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 5972877321) (lf 13422911560) (lf 5972877321) (lf 5972877321)) (node (lf 1564735) (lf 8412697194487219961932) (lf 1564735) (lf 1564735)) (node (lf 66526426882133) (lf 7674638245168773726220) (lf 66526426882133) (lf 66526426882133)) (node (lf 16712130743) (lf 7453250308979743342630) (lf 16712130743) (lf 16712130743))) (node (node (lf 12819095703) (lf 9150359765465805717532) (lf 12819095703) (lf 12819095703)) (node (lf 8412670170696942895236) (lf 5903588682303826657288) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 14832804045) (lf 972868784883023892) (lf 14832804045) (lf 14832804045)) (node (lf 3293467) (lf 882809992917844030) (lf 3293467) (lf 3293467)))) (node (node (node (lf 1368199) (lf 3408225) (lf 1368199) (lf 1368199)) (node (lf 26941055131685) (lf 981879282807259180) (lf 26941055131685) (lf 26941055131685)) (node (lf 1679437) (lf 7674593206973476683784) (lf 1679437) (lf 1679437)) (node (lf 1062977070778040484) (lf 891813891356016662) (lf 1062977070778040484) (lf 1062977070778040484))) (node (node (lf 5435957261) (lf 10470088732) (lf 5435957261) (lf 5435957261)) (node (lf 1499191) (lf 8486457139288823463994) (lf 1499191) (lf 1499191)) (node (lf 123709085556881) (lf 855760899175251980) (lf 123709085556881) (lf 123709085556881)) (node (lf 130857723052202) (lf 8560081971703559094304) (lf 130857723052202) (lf 130857723052202))) (node (node (lf 120409073885339) (lf 1008922874092453972) (lf 120409073885339) (lf 120409073885339)) (node (lf 17248493729) (lf 8265123246295321624660) (lf 17248493729) (lf 17248493729)) (node (lf 8120967257) (lf 738672804676943892) (lf 8120967257) (lf 8120967257)) (node (lf 893021) (lf 7453340380972290916390) (lf 893021) (lf 893021))) (node (node (lf 2617548835) (lf 8043681221830785957916) (lf 2617548835) (lf 2617548835)) (node (lf 8486430125394151096454) (lf 747672307484491784) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 123710025195679) (lf 891817184522125332) (lf 123710025195679) (lf 123710025195679)) (node (lf 3195179) (lf 972886383511928902) (lf 3195179) (lf 3195179))))) (node (node (node (node (lf 548875) (lf 3350935) (lf 8560262132181328658494) (lf 548875)) (node (lf 125905692565637) (lf 10469687324) (lf 125905692565637) (lf 125905692565637)) (node (lf 57730333810761) (lf 7010438362724686807048) (lf 57730333810761) (lf 57730333810761)) (node (lf 123710025179297) (lf 1044957166320730132) (lf 123710025179297) (lf 123710025179297))) (node (node (lf 1400971) (lf 3391859) (lf 1400971) (lf 1400971)) (node (lf 1433647) (lf 109963377180726) (lf 1433647) (lf 1433647)) (node (lf 130306155323533) (lf 882806691161735176) (lf 130306155323533) (lf 130306155323533)) (node (lf 135805324288167) (lf 7969930271034297679894) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 1812111379) (lf 954863185621057590) (lf 1812111379) (lf 1812111379)) (node (lf 7010591510958326464662) (lf 112163608428616) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 46734814781461) (lf 6272586616372495335436) (lf 46734814781461) (lf 46734814781461)) (node (lf 974947) (lf 6494001601647080685604) (lf 974947) (lf 974947))) (node (node (lf 85837127663780156267462668) (lf 14630469639) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 14161633475) (lf 1117018059967332438) (lf 14161633475) (lf 14161633475)) (node (lf 121510733373595) (lf 936833390257324052) (lf 121510733373595) (lf 121510733373595)) (node (lf 3318163) (lf 1044936280029069354) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1335443) (lf 3293515) (lf 8560289158177139441734) (lf 1335443)) (node (lf 8486322024707295297670) (lf 6863008545114027376684) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 114912455598217) (lf 7453178234893030866952) (lf 114912455598217) (lf 114912455598217)) (node (lf 1859683) (lf 7969714098252183502870) (lf 1859683) (lf 1859683))) (node (node (lf 112711552966797) (lf 3416479) (lf 112711552966797) (lf 112711552966797)) (node (lf 12819226795) (lf 1026920777310191670) (lf 12819226795) (lf 12819226795)) (node (lf 7449731147) (lf 8191237149027105013768) (lf 7449731147) (lf 7449731147)) (node (lf 66527500755045) (lf 7453223280784909303834) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 84023517546408279781031942) (lf 102263641784378) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 11584834533905444192282) (lf 126457259802696) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 52232775721031) (lf 7674566187574735667212) (lf 52232775721031) (lf 52232775721031)) (node (lf 2023543) (lf 855785095276511268) (lf 2023543) (lf 2023543))) (node (node (lf 4228112411) (lf 15436177510) (lf 4228112411) (lf 4228112411)) (node (lf 125907840344261) (lf 9150621011627589025888) (lf 125907840344261) (lf 125907840344261)) (node (lf 6510321741) (lf 1044923081459761172) (lf 6510321741) (lf 6510321741)) (node (lf 3293455) (lf 7305766433879904206896) (lf 3293455) (lf 3293455)))) (node (node (node (lf 13221568645) (lf 3359067) (lf 13221568645) (lf 13221568645)) (node (lf 90067113590792198824411146) (lf 109962706092076) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 99739700883462732043010058) (lf 6493992579054663139336) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 107598678058756990325784612) (lf 6494019608349008805910) (lf 107598678058756990325784612) (lf 107598678058756990325784612))) (node (node (lf 1695883) (lf 837755301658050588) (lf 1695883) (lf 1695883)) (node (lf 1466531) (lf 109963645616186) (lf 1466531) (lf 1466531)) (node (lf 53331750395977) (lf 8560262102494514708488) (lf 53331750395977) (lf 53331750395977)) (node (lf 128108541542600) (lf 7453376403172240179226) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 5972959241) (lf 981896878281670732) (lf 5972959241) (lf 5972959241)) (node (lf 12819325111) (lf 123158993305676) (lf 12819325111) (lf 12819325111)) (node (lf 6510288983) (lf 936849886958714892) (lf 6510288983) (lf 6510288983)) (node (lf 13872496543863466164312) (lf 7969786164642314584102) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 1318945) (lf 8412535038512355262492) (lf 1318945) (lf 1318945)) (node (lf 47834058006599) (lf 6493884492663606050824) (lf 47834058006599) (lf 47834058006599)) (node (lf 1826911) (lf 891809487940616212) (lf 1826911) (lf 1826911)) (node (lf 3178785) (lf 972881985465417790) (lf 3178785) (lf 3178785)))) (node (node (node (lf 139273) (lf 3539297) (lf 139273) (lf 139273)) (node (lf 26941055082509) (lf 1116987273641639980) (lf 26941055082509) (lf 26941055082509)) (node (lf 51132458688525) (lf 6494019600652427411464) (lf 51132458688525) (lf 51132458688525)) (node (lf 1892455) (lf 999900282413105174) (lf 1892455) (lf 1892455))) (node (node (lf 3288604689) (lf 1116978478823964700) (lf 3288604689) (lf 3288604689)) (node (lf 11437512784544503578662) (lf 1026922976333447226) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 941365585509941392) (lf 936825693675880460) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 7315693645) (lf 909828290536620064) (lf 7315693645) (lf 7315693645))) (node (node (lf 6862900449933387776138) (lf 14228185172) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 140750240546976) (lf 123159530176596) (lf 140750240546976) (lf 140750240546976)) (node (lf 136903762026697) (lf 101165136265236) (lf 136903762026697) (lf 136903762026697)) (node (lf 2105581) (lf 7969885243834116915238) (lf 2105581) (lf 2105581))) (node (node (lf 6644097059) (lf 918820091662532636) (lf 6644097059) (lf 6644097059)) (node (lf 1646665) (lf 855758700151996424) (lf 1646665) (lf 1646665)) (node (lf 1008928926708908190) (lf 909834881834975252) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3391789) (lf 936859785516154954) (lf 3391789) (lf 3391789))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3227973) (lf 7969930296323065118788) (lf 77978150488493595035746308)) (node (lf 6912532515) (lf 8486484144393913319452) (lf 6912532515) (lf 6912532515)) (node (lf 99135754527527676485861384) (lf 7674521149379438624776) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 123709890961569) (lf 7010456384819777716246) (lf 123709890961569) (lf 123709890961569))) (node (node (lf 80999653353768227677749252) (lf 3252619) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 7449485359) (lf 8265060179407863906358) (lf 7449485359) (lf 7449485359)) (node (lf 8117504253868195217548) (lf 972878683709308936) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 127008828350631) (lf 8560289131788860375062) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 10403111059) (lf 1008906381418037302) (lf 10403111059) (lf 10403111059)) (node (lf 9076653869361651826838) (lf 9150539933640156676168) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 102762974726248130400632852) (lf 7231817308207136849932) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 679987) (lf 7674593222366639472676) (lf 679987) (lf 679987))) (node (node (lf 121506840682637) (lf 1117012563684425818) (lf 121506840682637) (lf 121506840682637)) (node (lf 55531042086981) (lf 8486511200076538052698) (lf 55531042086981) (lf 55531042086981)) (node (lf 120410684874907) (lf 738678302235164692) (lf 120410684874907) (lf 120410684874907)) (node (lf 3547567) (lf 7674755355251759988778) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1089541) (lf 3211601) (lf 8560289168072744091736) (lf 1089541)) (node (lf 3288653833) (lf 8264961094718503436332) (lf 3288653833) (lf 3288653833)) (node (lf 128107668971721) (lf 6125039683181291503624) (lf 128107668971721) (lf 128107668971721)) (node (lf 15369789635) (lf 6493992586751244533782) (lf 15369789635) (lf 15369789635))) (node (node (lf 7527046286980976582794) (lf 3539325) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 16040583343) (lf 8412697182392592056374) (lf 16040583343) (lf 16040583343)) (node (lf 14027448523) (lf 7969885227341442498568) (lf 14027448523) (lf 14027448523)) (node (lf 8121032807) (lf 6494019610548032061466) (lf 8121032807) (lf 8121032807))) (node (node (lf 100065692762246) (lf 1116994971229945914) (lf 100065692762246) (lf 100065692762246)) (node (lf 102816351084699) (lf 8412670172889455689804) (lf 102816351084699) (lf 102816351084699)) (node (lf 52232641372183) (lf 6494001588452941152268) (lf 52232641372183) (lf 52232641372183)) (node (lf 8121147447) (lf 1044936279626416164) (lf 8121147447) (lf 8121147447))) (node (node (lf 6375858207) (lf 6715389547731715719196) (lf 6375858207) (lf 6375858207)) (node (lf 125907571875973) (lf 136354877866086) (lf 125907571875973) (lf 125907571875973)) (node (lf 6241755165) (lf 909817289648668692) (lf 6241755165) (lf 6241755165)) (node (lf 3277079) (lf 7453376415266868084784) (lf 3277079) (lf 3277079)))) (node (node (node (lf 882795696314450053) (lf 3539291) (lf 882795696314450053) (lf 882795696314450053)) (node (lf 11611234467) (lf 112161729380396) (lf 11611234467) (lf 11611234467)) (node (lf 120410416455883) (lf 8191093033839028895752) (lf 120410416455883) (lf 120410416455883)) (node (lf 128108474425509) (lf 7305703369191469744150) (lf 128108474425509) (lf 128108474425509))) (node (node (lf 1433759) (lf 918820095219302428) (lf 1433759) (lf 1433759)) (node (lf 12282388627) (lf 8265060181606887161914) (lf 12282388627) (lf 12282388627)) (node (lf 12396644407632502292496) (lf 675616911396077580) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 16040960171) (lf 828752502127362080) (lf 16040960171) (lf 16040960171))) (node (node (lf 85231410240267290920763402) (lf 13691314252) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 860289795624386718) (lf 9150611993433217990732) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 53332287332425) (lf 7453340366678639755276) (lf 53332287332425) (lf 53332287332425)) (node (lf 136905775456473) (lf 882806693175001126) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 10625756950164884652048) (lf 7822257242551085383708) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 98530627489893313900199942) (lf 7453115184498247565320) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 53332690001951) (lf 999895880608120852) (lf 53332690001951) (lf 53332690001951)) (node (lf 3211559) (lf 891820490707484740) (lf 3211559) (lf 3211559)))) (node (node (node (lf 900799099506311300) (lf 3457381) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 97318390292645) (lf 8486511174787770613804) (lf 97318390292645) (lf 97318390292645)) (node (lf 121510062301387) (lf 7453250292487068925960) (lf 121510062301387) (lf 121510062301387)) (node (lf 56631493189671) (lf 7453340372176197894166) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 10805715085) (lf 918828891312324652) (lf 10805715085) (lf 10805715085)) (node (lf 105015777091751) (lf 8486484160886587736122) (lf 105015777091751) (lf 105015777091751)) (node (lf 1728595) (lf 1071933684510261260) (lf 1728595) (lf 1728595)) (node (lf 1941709) (lf 1044936279357980704) (lf 1941709) (lf 1941709))) (node (node (lf 8043618172539877081226) (lf 119855827861590) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 4765294659) (lf 9150611997831264501844) (lf 4765294659) (lf 4765294659)) (node (lf 136354476007636) (lf 936831191234035732) (lf 136354476007636) (lf 136354476007636)) (node (lf 7449862207) (lf 7969930279830390702118) (lf 7449862207) (lf 7449862207))) (node (node (lf 15235063971) (lf 112160655638556) (lf 15235063971) (lf 15235063971)) (node (lf 40136939708425) (lf 936823494652624904) (lf 40136939708425) (lf 40136939708425)) (node (lf 53332690018385) (lf 936857579513495572) (lf 53332690018385) (lf 53332690018385)) (node (lf 3309873) (lf 972891881070067792) (lf 3309873) (lf 3309873))))) (node (node (node (node (lf 1335429) (lf 3260743) (lf 8191264204709729747014) (lf 1335429)) (node (lf 88859811120685952352403462) (lf 8486511165991677591580) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 119311039013063) (lf 8781325793804024987656) (lf 119311039013063) (lf 119311039013063)) (node (lf 141302345441441) (lf 8191048005539336503318) (lf 141302345441441) (lf 141302345441441))) (node (node (lf 86321394720901) (lf 3449251) (lf 86321394720901) (lf 86321394720901)) (node (lf 4228243495) (lf 9150503894947532996662) (lf 4228243495) (lf 4228243495)) (node (lf 8707854109071898083468) (lf 7305766411889671651336) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 135805189808295) (lf 7010483408616565243930) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 14161240211) (lf 12214255627) (lf 14161240211) (lf 14161240211)) (node (lf 16711622839) (lf 1117002666804428872) (lf 16711622839) (lf 16711622839)) (node (lf 121510599237843) (lf 8191048000041778364428) (lf 121510599237843) (lf 121510599237843)) (node (lf 2023603) (lf 6494019616045590200356) (lf 2023603) (lf 2023603))) (node (node (lf 120956816408716) (lf 15033171979) (lf 120956816408716) (lf 120956816408716)) (node (lf 97926681115943860034904068) (lf 9150612001129799385178) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 990912328639266970) (lf 101165807435796) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3244301) (lf 8781559999676346351658) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1409392645) (lf 3375445) (lf 1409392645) (lf 1409392645)) (node (lf 7046832165) (lf 7527109346167288709164) (lf 7046832165) (lf 7046832165)) (node (lf 8560262142083443769540) (lf 7305631303900850290696) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 15504007331) (lf 828753600967917590) (lf 15504007331) (lf 15504007331))) (node (node (lf 81605370723245044590002182) (lf 3441023) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1369121227842879504) (lf 8486511180285328752694) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 13893198023) (lf 7674755336560062316552) (lf 13893198023) (lf 13893198023)) (node (lf 7047258185) (lf 7453277323980437848090) (lf 7047258185) (lf 7047258185))) (node (node (lf 1543675913) (lf 981894679258415176) (lf 1543675913) (lf 1543675913)) (node (lf 102816283967642) (lf 1026932871938097228) (lf 102816283967642) (lf 102816283967642)) (node (lf 103367511432038939215052822) (lf 8560036924712169029644) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 7986798679) (lf 8560289139485441769508) (lf 7986798679) (lf 7986798679))) (node (node (lf 14966595743) (lf 8043555121041219354652) (lf 14966595743) (lf 14966595743)) (node (lf 125908377182341) (lf 999883787524096026) (lf 125908377182341) (lf 125908377182341)) (node (lf 14832853149) (lf 101166210138132) (lf 14832853149) (lf 14832853149)) (node (lf 3522841) (lf 7674755358550294872112) (lf 3522841) (lf 3522841)))) (node (node (node (lf 319495) (lf 3277151) (lf 319495) (lf 319495)) (node (lf 12550791339) (lf 8265096202707324796972) (lf 12550791339) (lf 12550791339)) (node (lf 14698520779) (lf 828753600028393480) (lf 14698520779) (lf 14698520779)) (node (lf 130307766132901) (lf 8191147084731138834454) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 1187857) (lf 1008892087766876188) (lf 1187857) (lf 1187857)) (node (lf 12349489316) (lf 9150503897146556252218) (lf 12349489316) (lf 12349489316)) (node (lf 123709085573325) (lf 747674506507747340) (lf 123709085573325) (lf 123709085573325)) (node (lf 16040681643) (lf 7453232291282698944544) (lf 16040681643) (lf 16040681643))) (node (node (lf 87421711769747) (lf 116557292945492) (lf 87421711769747) (lf 87421711769747)) (node (lf 12819243169) (lf 1008922871206690900) (lf 12819243169) (lf 12819243169)) (node (lf 5973385289) (lf 8560199054298754662412) (lf 5973385289) (lf 5973385289)) (node (lf 1153058410315186392) (lf 972878685722574886) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 15100813469) (lf 8412553052910864777244) (lf 15100813469) (lf 15100813469)) (node (lf 113812943986883) (lf 675614712372822024) (lf 113812943986883) (lf 113812943986883)) (node (lf 6376087631) (lf 111063023042580) (lf 6376087631) (lf 6376087631)) (node (lf 3375401) (lf 999906881764573252) (lf 3375401) (lf 3375401)))) (node (node (node (lf 109960827576452) (lf 3457383) (lf 109960827576452) (lf 109960827576452)) (node (lf 97318390243469) (lf 125355869110316) (lf 97318390243469) (lf 97318390243469)) (node (lf 130305886871749) (lf 828759097586614280) (lf 130305886871749) (lf 130305886871749)) (node (lf 108203214755541699262988326) (lf 7674728322658879438870) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 11879456905) (lf 981879286095626284) (lf 11879456905) (lf 11879456905)) (node (lf 135802102669479) (lf 123157785346106) (lf 135802102669479) (lf 135802102669479)) (node (lf 6107619411) (lf 6493929530858903093260) (lf 6107619411) (lf 6107619411)) (node (lf 15906480301) (lf 7969885240535582031904) (lf 15906480301) (lf 15906480301))) (node (node (lf 15944730714125) (lf 126452897726550) (lf 15944730714125) (lf 15944730714125)) (node (lf 6644359235) (lf 1035947767908483158) (lf 6644359235) (lf 6644359235)) (node (lf 1794139) (lf 1071939182068416532) (lf 1794139) (lf 1794139)) (node (lf 17249018081) (lf 8560289140584953397286) (lf 17249018081) (lf 17249018081))) (node (node (lf 12013887651) (lf 8265096193911231774748) (lf 12013887651) (lf 12013887651)) (node (lf 57730333745223) (lf 1071931485487005704) (lf 57730333745223) (lf 57730333745223)) (node (lf 12986944728738600517712) (lf 936859778536783892) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3522871) (lf 1044953873154637912) (lf 3522871) (lf 3522871)))))) (node (node (node (node (node (lf 548871) (lf 3211583) (lf 7453376422963449479230) (lf 548871)) (node (lf 15369281699) (lf 981870486714236956) (lf 15369281699) (lf 15369281699)) (node (lf 44535120437257) (lf 6272568599774962565128) (lf 44535120437257) (lf 44535120437257)) (node (lf 123710025212065) (lf 1044949469739221012) (lf 123710025212065) (lf 123710025212065))) (node (node (lf 614411) (lf 3342703) (lf 614411) (lf 614411)) (node (lf 1062946280693907596) (lf 8412553067204515938358) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 130306155323589) (lf 8191147077034557440008) (lf 130306155323589) (lf 130306155323589)) (node (lf 131407277777095) (lf 8191246163922941165590) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 7674638256168252833928) (lf 11543863340) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 135802505322663) (lf 126456320278586) (lf 135802505322663) (lf 135802505322663)) (node (lf 14698569875) (lf 8191029985643268849676) (lf 14698569875) (lf 14698569875)) (node (lf 16040911023) (lf 8191327234213792120864) (lf 16040911023) (lf 16040911023))) (node (node (lf 33537050976269) (lf 136348770959446) (lf 33537050976269) (lf 33537050976269)) (node (lf 13624729795) (lf 1117015860944044118) (lf 13624729795) (lf 13624729795)) (node (lf 12765570287955624935450) (lf 882790193923571732) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 3219847) (lf 936849888971980842) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1204363) (lf 3195211) (lf 8781587036667273412678) (lf 1204363)) (node (lf 1035923583015338118) (lf 9150611967044938924060) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 128106595147913) (lf 7010456377123196321800) (lf 128106595147913) (lf 128106595147913)) (node (lf 9445746397716005126304) (lf 7305631311597431685142) (lf 9445746397716005126304) (lf 9445746397716005126304))) (node (node (lf 95118293049477) (lf 3219847) (lf 95118293049477) (lf 95118293049477)) (node (lf 12819243183) (lf 9150539923744552026166) (lf 12819243183) (lf 12819243183)) (node (lf 7449747535) (lf 7453367386077380771848) (lf 7449747535) (lf 7449747535)) (node (lf 9076870068535266164902) (lf 8191075029336124031002) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 3691241495) (lf 918836587625283642) (lf 3691241495) (lf 3691241495)) (node (lf 11584834534455804051498) (lf 8486529204579442917448) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 118761551708356) (lf 7231844329804901122060) (lf 118761551708356) (lf 118761551708356)) (node (lf 991349) (lf 7453277329477995986980) (lf 991349) (lf 991349))) (node (node (lf 4228128799) (lf 1117018060974129252) (lf 4228128799) (lf 4228128799)) (node (lf 125907840311491) (lf 125359358771296) (lf 125907840311491) (lf 125907840311491)) (node (lf 6241869901) (lf 936836688792256532) (lf 6241869901) (lf 6241869901)) (node (lf 3211535) (lf 972878686393663536) (lf 3211535) (lf 3211535)))) (node (node (node (lf 4630814725) (lf 3359063) (lf 4630814725) (lf 4630814725)) (node (lf 1333122667527831560) (lf 8412553061706957799468) (lf 1333122667527831560) (lf 1333122667527831560)) (node (lf 8560262142083443753096) (lf 8560009900915381501960) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 57731139018789) (lf 7969741119849947774998) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 1695889) (lf 774704907143184412) (lf 1695889) (lf 1695889)) (node (lf 3959873587) (lf 9150611981338590085174) (lf 3959873587) (lf 3959873587)) (node (lf 16040845519) (lf 8191291192222633558024) (lf 16040845519) (lf 16040845519)) (node (lf 136904835899593) (lf 999900282681540634) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 2214764553) (lf 954875280248963148) (lf 2214764553) (lf 2214764553)) (node (lf 4228341815) (lf 119860458373196) (lf 4228341815) (lf 4228341815)) (node (lf 5973401685) (lf 8560081960708442816524) (lf 5973401685) (lf 5973401685)) (node (lf 16577781943) (lf 828759099599880230) (lf 16577781943) (lf 16577781943))) (node (node (lf 14966579351) (lf 6863008536317934354460) (lf 14966579351) (lf 14966579351)) (node (lf 8412670172895966150788) (lf 6051162634893771505672) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 14832803997) (lf 1044926379994693652) (lf 14832803997) (lf 14832803997)) (node (lf 3326235) (lf 891817192172601406) (lf 3326235) (lf 3326235)))) (node (node (node (lf 1630343) (lf 3440993) (lf 1630343) (lf 1630343)) (node (lf 26941055131661) (lf 1008900880974135340) (lf 26941055131661) (lf 26941055131661)) (node (lf 44535388921925) (lf 7969741112153366380552) (lf 44535388921925) (lf 44535388921925)) (node (lf 1044961022799544484) (lf 909828289865531414) (lf 1044961022799544484) (lf 1044961022799544484))) (node (node (lf 2214731785) (lf 10469212171) (lf 2214731785) (lf 2214731785)) (node (lf 30239992635415) (lf 116560715481146) (lf 30239992635415) (lf 30239992635415)) (node (lf 123709085524113) (lf 882782497342128140) (lf 123709085524113) (lf 123709085524113)) (node (lf 129757540335786) (lf 855785095008075808) (lf 129757540335786) (lf 129757540335786))) (node (node (lf 102815008776339) (lf 1026937272333533268) (lf 102815008776339) (lf 102815008776339)) (node (lf 17248428193) (lf 119860995244116) (lf 17248428193) (lf 17248428193)) (node (lf 8120901705) (lf 747680004065902612) (lf 8120901705) (lf 8120901705)) (node (lf 892989) (lf 7969849215037097885734) (lf 892989) (lf 892989))) (node (node (lf 2885984291) (lf 109961632350236) (lf 2885984291) (lf 2885984291)) (node (lf 1035937878814244998) (lf 765686706262409224) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 123160269373646) (lf 909831583300042772) (lf 123160269373646) (lf 123160269373646)) (node (lf 3260715) (lf 999907981276201030) (lf 3260715) (lf 3260715))))) (node (node (node (node (lf 286739) (lf 3547567) (lf 7674737355146901635140) (lf 286739)) (node (lf 15369281669) (lf 1116978477548617756) (lf 15369281669) (lf 15369281669)) (node (lf 48933703852041) (lf 7231799291609604079624) (lf 48933703852041) (lf 48933703852041)) (node (lf 141302345490641) (lf 5903651740395191353366) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 1663115) (lf 3424627) (lf 1663115) (lf 1663115)) (node (lf 3288719403) (lf 9150485880549023481910) (lf 3288719403) (lf 3288719403)) (node (lf 121509793800333) (lf 891813890416492552) (lf 121509793800333) (lf 121509793800333)) (node (lf 128108608413863) (lf 8560226081394077073430) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 1812127763) (lf 954863185889493046) (lf 1812127763) (lf 1812127763)) (node (lf 9076653869361651925158) (lf 954873077937373256) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 48933972254741) (lf 6493947545257412608012) (lf 48933972254741) (lf 48933972254741)) (node (lf 974931) (lf 828753601907441700) (lf 974931) (lf 974931))) (node (node (lf 85837127663781805736230924) (lf 14630469643) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 15235375299) (lf 15435874390) (lf 15235375299) (lf 15235375299)) (node (lf 122610245066955) (lf 972862187813158932) (lf 122610245066955) (lf 122610245066955)) (node (lf 3350935) (lf 7453340383171314171946) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1597587) (lf 3342667) (lf 8781650087062056714310) (lf 1597587)) (node (lf 3288653861) (lf 7527091331768779194412) (lf 3288653861) (lf 3288653861)) (node (lf 128107668906181) (lf 7674539163777948139528) (lf 128107668906181) (lf 128107668906181)) (node (lf 6913040483) (lf 8191075027137100775446) (lf 6913040483) (lf 6913040483))) (node (node (lf 6346382602072256233604) (lf 3441021) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 16040452267) (lf 1035927976699150390) (lf 16040452267) (lf 16040452267)) (node (lf 6375989319) (lf 8560172030501967134728) (lf 6375989319) (lf 6375989319)) (node (lf 57731273498697) (lf 6272640667264605274138) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 100615985488019) (lf 1026922978682372154) (lf 100615985488019) (lf 100615985488019)) (node (lf 105015911276715) (lf 136352864600136) (lf 105015911276715) (lf 105015911276715)) (node (lf 52232775720983) (lf 8191075021639542636556) (lf 52232775720983) (lf 52232775720983)) (node (lf 991351) (lf 909828290805055524) (lf 991351) (lf 991351))) (node (node (lf 6375596059) (lf 16644104312) (lf 6375596059) (lf 6375596059)) (node (lf 112713432342661) (lf 136354475212896) (lf 112713432342661) (lf 112713432342661)) (node (lf 6510321693) (lf 747687700647411732) (lf 6510321693) (lf 6510321693)) (node (lf 3326223) (lf 7453340386469849055280) (lf 3326223) (lf 3326223)))) (node (node (node (lf 11074117765) (lf 3391835) (lf 11074117765) (lf 11074117765)) (node (lf 10994466657705893576714) (lf 918828887755554860) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 12175202411205714526218) (lf 828752500516749320) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 107598678076771388835266596) (lf 7453250300183650320406) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 1302663) (lf 900805692213133319) (lf 1302663) (lf 1302663)) (node (lf 1466515) (lf 7822338323837052616762) (lf 1466515) (lf 1466515)) (node (lf 53331750363153) (lf 8781623031379431981064) (lf 53331750363153) (lf 53331750363153)) (node (lf 136355080093896) (lf 7674755346455666966554) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 1261056276323024916) (lf 1008918475777507404) (lf 1261056276323024916) (lf 1261056276323024916)) (node (lf 12819325103) (lf 9150593979034708475980) (lf 12819325103) (lf 12819325103)) (node (lf 66526426882121) (lf 999900281742016524) (lf 66526426882121) (lf 66526426882121)) (node (lf 1693419988264583272) (lf 8191147093527231856678) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 53328528793629) (lf 100066027552796) (lf 53328528793629) (lf 53328528793629)) (node (lf 56630687899719) (lf 828739306377019400) (lf 56630687899719) (lf 56630687899719)) (node (lf 53332690034775) (lf 909823886718533652) (lf 53332690034775) (lf 53332690034775)) (node (lf 3211553) (lf 999903583229689918) (lf 3211553) (lf 3211553)))) (node (node (node (lf 598025) (lf 3375461) (lf 598025) (lf 598025)) (node (lf 33538393350157) (lf 8265123224305089069100) (lf 33538393350157) (lf 33538393350157)) (node (lf 44535388872717) (lf 828755799051681800) (lf 44535388872717) (lf 44535388872717)) (node (lf 61029942616135) (lf 1044936278686892054) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 5436088337) (lf 819749693805658123) (lf 5436088337) (lf 5436088337)) (node (lf 11437512784544503578646) (lf 12482953274) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1008921229322190992) (lf 972854491231715340) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 7315693613) (lf 936849888300892192) (lf 7315693613) (lf 7315693613))) (node (node (lf 8043492070650799079562) (lf 14227767307) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 140750240481440) (lf 9150593983432754987092) (lf 140750240481440) (lf 140750240481440)) (node (lf 136904298930377) (lf 855766396733407252) (lf 136904298930377) (lf 136904298930377)) (node (lf 2105565) (lf 8191246172719034187814) (lf 2105565) (lf 2105565))) (node (node (lf 11208532131) (lf 8043699236229295472668) (lf 11208532131) (lf 11208532131)) (node (lf 44535120453701) (lf 882780298318872584) (lf 44535120453701) (lf 44535120453701)) (node (lf 123160269275294) (lf 972885277557686292) (lf 123160269275294) (lf 123160269275294)) (node (lf 3457325) (lf 972888582535184458) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 1106053) (lf 3162439) (lf 8560226106682844512324) (lf 1106053)) (node (lf 3691372583) (lf 119857237147676) (lf 3691372583) (lf 3691372583)) (node (lf 119310502125765) (lf 7969669054559328321544) (lf 119310502125765) (lf 119310502125765)) (node (lf 123709890896033) (lf 7231817313704694988822) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 81000833945388945089052676) (lf 3375481) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 3154468903) (lf 8412634131997808754742) (lf 3154468903) (lf 3154468903)) (node (lf 8707800064226900869260) (lf 999900281473581064) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 135805726941383) (lf 6125039693076896153626) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 12013723795) (lf 1026920779927552054) (lf 12013723795) (lf 12013723795)) (node (lf 9076653868811560468630) (lf 981894675970048072) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 102762974708232082422267924) (lf 7305604284502109274124) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 13651122103079349665842) (lf 7969741127546529169444) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 87971467575436) (lf 1026943869671735392) (lf 87971467575436) (lf 87971467575436)) (node (lf 97926090784102505085681668) (lf 123159932829786) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 999920078253867210) (lf 747685501624123412) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3383707) (lf 7969903260431649685546) (lf 3383707) (lf 3383707)))) (node (node (node (lf 872488965) (lf 3244369) (lf 8781695136252470034526) (lf 872488965)) (node (lf 7046832167) (lf 8412535047308448284716) (lf 7046832167) (lf 7046832167)) (node (lf 119311039013001) (lf 6493974564656153624584) (lf 119311039013001) (lf 119311039013001)) (node (lf 15369789603) (lf 828752501456273430) (lf 15369789603) (lf 15369789603))) (node (node (lf 7527046286980775231620) (lf 3359103) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 8781505959783715651750) (lf 119858981978166) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14027448519) (lf 8191246156226359771144) (lf 14027448519) (lf 14027448519)) (node (lf 7047274569) (lf 828755800259641370) (lf 7047274569) (lf 7047274569))) (node (node (lf 100066162565254) (lf 1116994971498381370) (lf 100066162565254) (lf 100066162565254)) (node (lf 104466155454634) (lf 116561923440716) (lf 104466155454634) (lf 104466155454634)) (node (lf 65426780905495) (lf 828753600296828940) (lf 65426780905495) (lf 65426780905495)) (node (lf 974951) (lf 7453340379872779288612) (lf 974951) (lf 974951))) (node (node (lf 10805829787) (lf 7527046286976412385308) (lf 10805829787) (lf 10805829787)) (node (lf 125908377247941) (lf 74774642589704) (lf 125908377247941) (lf 125908377247941)) (node (lf 15101305051) (lf 999889283538255892) (lf 15101305051) (lf 15101305051)) (node (lf 3293463) (lf 7674737344151785357360) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1105927) (lf 3162463) (lf 1105927) (lf 1105927)) (node (lf 12550774955) (lf 9150503889449974857772) (lf 12550774955) (lf 12550774955)) (node (lf 13893214411) (lf 8560027915313891016712) (lf 13893214411) (lf 13893214411)) (node (lf 130307497681061) (lf 7453277321781414592534) (lf 130307497681061) (lf 130307497681061))) (node (node (lf 1695903) (lf 954848892238331932) (lf 1695903) (lf 1695903)) (node (lf 12550824099) (lf 8412634134196832010298) (lf 12550824099) (lf 12550824099)) (node (lf 12396644407632502259728) (lf 693631310173995020) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 15906660523) (lf 8560027928508030550048) (lf 15906660523) (lf 15906660523))) (node (node (lf 85232590831888008332066826) (lf 13690830859) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12819308721) (lf 126457528238156) (lf 12819308721) (lf 12819308721)) (node (lf 66526963769429) (lf 7674737324360576057356) (lf 66526963769429) (lf 66526963769429)) (node (lf 136905775325369) (lf 891813892429758502) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 10805829789) (lf 837755298369716252) (lf 10805829789) (lf 10805829789)) (node (lf 98531217785703672605851654) (lf 7674476113383164837896) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 6510338127) (lf 1044931877552914452) (lf 6510338127) (lf 6510338127)) (node (lf 3227943) (lf 909834889216999492) (lf 3227943) (lf 3227943)))) (node (node (node (lf 900799099506311300) (lf 3506533) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 97318390292621) (lf 123156845821996) (lf 97318390292621) (lf 97318390292621)) (node (lf 130306155323595) (lf 7969759126551875895304) (lf 130306155323595) (lf 130306155323595)) (node (lf 61029808136231) (lf 8191210135125922136086) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 11879456909) (lf 954857688062918700) (lf 11879456909) (lf 11879456909)) (node (lf 105015777091735) (lf 119859250413626) (lf 105015777091735) (lf 105015777091735)) (node (lf 5839167571) (lf 5682272791614206427148) (lf 5839167571) (lf 5839167571)) (node (lf 1941677) (lf 1071957877122252832) (lf 1941677) (lf 1941677))) (node (node (lf 1286173) (lf 119856096297046) (lf 1286173) (lf 1286173)) (node (lf 5033730115) (lf 126458065109076) (lf 5033730115) (lf 5033730115)) (node (lf 136354006204616) (lf 972859988789870612) (lf 136354006204616) (lf 136354006204616)) (node (lf 210014640652382) (lf 8560226090190170095654) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 11476983971) (lf 9150503880653881835548) (lf 11476983971) (lf 11476983971)) (node (lf 48933703852103) (lf 972852292208459784) (lf 48933703852103) (lf 48933703852103)) (node (lf 53332690018337) (lf 972886377069330452) (lf 53332690018337) (lf 53332690018337)) (node (lf 3359031) (lf 999913478834339920) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 1597573) (lf 3293511) (lf 8781560015069509140550) (lf 1597573)) (node (lf 127005338427555) (lf 123155772080156) (lf 127005338427555) (lf 127005338427555)) (node (lf 128107132035271) (lf 5903651732698609958920) (lf 128107132035271) (lf 128107132035271)) (node (lf 141302345375905) (lf 6051252714582900473878) (lf 141302345375905) (lf 141302345375905))) (node (node (lf 112709673787525) (lf 3473785) (lf 112709673787525) (lf 112709673787525)) (node (lf 7449468967) (lf 8043735279319965663286) (lf 7449468967) (lf 7449468967)) (node (lf 1695823) (lf 7453340364479616499720) (lf 1695823) (lf 1695823)) (node (lf 9076870068535266394310) (lf 7231844337501482516506) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 945853788618670227) (lf 12214951990) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 2039993) (lf 8265123239698251857992) (lf 2039993) (lf 2039993)) (node (lf 119311307530437) (lf 6125039685380314759180) (lf 119311307530437) (lf 119311307530437)) (node (lf 1859795) (lf 7453250307880231714852) (lf 1859795) (lf 1859795))) (node (node (lf 120957017759884) (lf 15033524320) (lf 120957017759884) (lf 120957017759884)) (node (lf 112713432342723) (lf 126458467762266) (lf 112713432342723) (lf 112713432342723)) (node (lf 999919527894007962) (lf 855771894291628052) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3260685) (lf 855785096081817648) (lf 3260685) (lf 3260685)))) (node (node (node (lf 2483134469) (lf 3391829) (lf 2483134469) (lf 2483134469)) (node (lf 7046733833) (lf 7822257251347178405932) (lf 7046733833) (lf 7046733833)) (node (lf 7969930299079227113608) (lf 7453205256490795139080) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1859779) (lf 7231871356900223533078) (lf 1859779) (lf 1859779))) (node (node (lf 1187979) (lf 3506559) (lf 1187979) (lf 1187979)) (node (lf 11879702701) (lf 123157516910646) (lf 11879702701) (lf 11879702701)) (node (lf 14966972619) (lf 7969903241739952013320) (lf 14966972619) (lf 14966972619)) (node (lf 8121032777) (lf 882806692369694746) (lf 8121032777) (lf 8121032777))) (node (node (lf 5972877333) (lf 1008916276754251848) (lf 5972877333) (lf 5972877333)) (node (lf 4094124077) (lf 13690912844) (lf 4094124077) (lf 4094124077)) (node (lf 1777753) (lf 7453250294686092181516) (lf 1777753) (lf 1777753)) (node (lf 7986798647) (lf 6494019617145101828134) (lf 7986798647) (lf 7986798647))) (node (node (lf 10671579287) (lf 8264916049926136627228) (lf 10671579287) (lf 10671579287)) (node (lf 8412670172896167502018) (lf 122058139672670) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15101305045) (lf 891803990382395412) (lf 15101305045) (lf 15101305045)) (node (lf 3162395) (lf 7969903263730184568880) (lf 3162395) (lf 3162395)))) (node (node (node (lf 581639) (lf 3318163) (lf 581639) (lf 581639)) (node (lf 12550758563) (lf 8412670155297269645356) (lf 12550758563) (lf 12550758563)) (node (lf 14698537163) (lf 7231871349203642138632) (lf 14698537163) (lf 14698537163)) (node (lf 128108474179749) (lf 8560081966206000955414) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 1140957193) (lf 1026906486007955484) (lf 1140957193) (lf 1140957193)) (node (lf 1507506) (lf 954865381355978810) (lf 1507506) (lf 1507506)) (node (lf 123709085573321) (lf 765688905285664780) (lf 123709085573321) (lf 123709085573321)) (node (lf 15235375275) (lf 8560036935707285307424) (lf 15235375275) (lf 15235375275))) (node (node (lf 102815008792731) (lf 116557561380948) (lf 102815008792731) (lf 102815008792731)) (node (lf 17248542881) (lf 1026937269984608340) (lf 17248542881) (lf 17248542881)) (node (lf 8120901717) (lf 7969930265536739541004) (lf 8120901717) (lf 8120901717)) (node (lf 1153058410315186360) (lf 999900283486847014) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 15100813457) (lf 102265050841116) (lf 15100813457) (lf 15100813457)) (node (lf 127007083520195) (lf 693629111150739464) (lf 127007083520195) (lf 127007083520195)) (node (lf 6376087583) (lf 114361557975060) (lf 6376087583) (lf 6376087583)) (node (lf 3408169) (lf 1071964475802632260) (lf 3408169) (lf 3408169)))) (node (node (node (lf 1138699) (lf 3162479) (lf 1138699) (lf 1138699)) (node (lf 130304007577765) (lf 9150611975841031946284) (lf 130304007577765) (lf 130304007577765)) (node (lf 112713566560397) (lf 7305703361494888349704) (lf 112713566560397) (lf 112713566560397)) (node (lf 131407277777123) (lf 7969876227838769135638) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 14026940553) (lf 1008900883591462956) (lf 14026940553) (lf 14026940553)) (node (lf 135802102669463) (lf 9150593969139103825978) (lf 135802102669463) (lf 135802102669463)) (node (lf 14698586323) (lf 828744804203675660) (lf 14698586323) (lf 14698586323)) (node (lf 1957999) (lf 8560181050895361425440) (lf 1957999) (lf 1957999))) (node (node (lf 18143888187405) (lf 1106006) (lf 18143888187405) (lf 18143888187405)) (node (lf 13356277955) (lf 14630469718) (lf 13356277955) (lf 13356277955)) (node (lf 52232909840411) (lf 747682203089190932) (lf 52232909840411) (lf 52232909840411)) (node (lf 2105593) (lf 8781650069469870669862) (lf 2105593) (lf 2105593))) (node (node (lf 15235113123) (lf 8412670146501176623132) (lf 15235113123) (lf 15235113123)) (node (lf 48933166964745) (lf 5682272789415183171592) (lf 48933166964745) (lf 48933166964745)) (node (lf 12986944728738600517664) (lf 999910174259494932) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3359035) (lf 1044957171689521246) (lf 3359035) (lf 3359035)))))))
set_option maxRecDepth 524288 in
private def p34013 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x202e42f880aa3633e8c8d7c2351921399e1748e66a35b174c532482f901a20ba3dfc8a50f7d46ae04080e304da00fc04a51a98116070c8c651a782020a9416151a58372036a8d1c1ef0421468606180c70be143ce07e90f2a237446c129519f80c2012c03b47ab8f5602f28cec04920fd466e024806122254666025907ea32f131c2f85195809642a28c9c049215146462138076a31f041425b80daa31b04148c5c4b901b54626011801d00e546168c28130a30f018c09991858036436203ec04d00f9457e04287b28f4b02f43d288a522bd460e02c808721fe45828c0c065083e1a3c1f4517f86f2114a8bec727209d45ee0829176a2f32064413c8a7104d45de04682a301b545d62e984d6a2e704040f0517180ca0a9406d516f880e13428b3c1ad0106459a8b6c0c722d70364161516991761dda8b3c10f05d21eca8b2c03701314586250805906f245828b1c05922c30fec1eb515f9066134a3d7c7af0179457606180d5058541b62fc906ca2b70e9c33451598f4a02f2446c8ad111a1c5a8abc325069545562fc84d69013220c4045153854e448a3c5c015017a1e2c3c2515190be1fa28a7c063038e04ca8a6c1ad0106453240ac895102920864068820a29b0d2c0aa880b10be1f12881d1030179452e3d380bc90570c9405e882b02a941b605e84d720da1e9287cc1ef21f10936192824ca293168c27e85cf0b09438603290e0a28f02141265145a256090c3f0889ea2571c9c8954801915a20028a1c8830fcd450618c8310a27f20ec40687a2a27b093c89dc09522731fa442f87a0a26f022407b827d22191e3e3c7883aa26b08041705133854a0892898c74f225f1dac44c88ad11551f8644487e08fb31f640ea47518e4e13e42af85a50ea1438615290e0a25b13cc2ff512b8e5e1d3a894c8bb109f22b4427489b913a226a3d6c7ad017920fe456883ea24f07741b751258e72174c3bd512383820d52890c6ad20b9447e16383470651447625d80daa20303cc88050f180c60714878511b817a1e2c3f250a78096429a88cc1e90cee08723ebc8950fad445e0e2911585ee04de0318136a22703cc03947b380b602f43d9812c8fff22e43ff511181ae0d523cdc8a70f35418638b876b20c2222a887c77b116f1dac83088b6a21b013c057510b8faa442645387e4a20f07741b85105834605ec05e809722071e944528798a203022402480aea1ff20843c7c0bd0f1e1eba3d4c7a9017943f605e83d70f52206e44a881a8fb71f6c42f881ea1f70de429a83daa0ef012c83b47f5811e12d406d47b38f6622543d4478d817a1eb415e878d0fe943e6158806505ea089287bc8830f851f0645387c0a1d312fc2f84817914a205a415c7c10f17229c3d3478782ae1f043e187870f161e9c41580bd000e11323ecc0bd21d21f320b8c08b02e11ed63da88830fb143d63c687daa1e7012403950f185ee04c2877c0f7058543b63ed80bd0f1a1eb2875c43121bd05d6045811502e943a645287a4a1cf030c872c0c506a9438e03282b121c307bc11250df80c201e286ec72f0ef241343a650db809a10b286cc0fb00e5435e0458174a09f1cbc82747fd8756171429147958f2a1ff23c9c1f903f61c923a8c51510861d443c988a0a1ab16bc0e885fea1a7028c24e50d182a606223cbc8970f2e22dc867c72f0ef5433616482dea1971d143bf831d0ec143260f8804f0421431e39d877a8fef22e43fb50c581b217ba861c83f115a2192860c7270ea142fe09582ee911f223c38b4841913a21023ddc7930f75200e429886b1005213645c884c8ff7077431547918f221fec17750bd907a211e45c8846a1771d042a690b9825614ea85bc2ad04c142d62e286f9076e124a859c6f50b76117424950b18bfa13ce44d889d10cd13a627480c709e542be33187710a4542b6395854309ee144a855c01b005e0f020f9c1f303e20cf2854c06101fa01ca853c061087601e230fc3870c3d42968528cc507f232d2852c40d19920ff465950a38efa1b42850c0c3018e17b284fc0c701ae0782206c40d07ee32e21f1c06707c501d603080fb00e9427640e909b91061ed284cc3e5212f1a043458724a12b0b2c16e5093819a034c01950918ed621cc44e88aea11f07cc0fa8724a11b019c25e83e2a1171d6c2bd508980c2040c21b8074a10f131c06d50858b821262841c1bd0bd11d8e3bf8762a10303ec0dc81e0a0ff03ec83ec06100e541ee07d8061086201d242bc8a510ad41e62e0849ca0ef018421c8076a0eb15bc3b150738da21b343a18724a0e3018407e8076a0df01842198076a0db2294419506985521c2230fc08f097a118a30bc61f0c2e1dca307c60f0c0a1dca303c1bd03c21e0430387728bd7023c1c090688bcf17ac06b85e6a0d7018425b842107c910b603080ff085a01d2834c473096a118a833c20f040e00ca832c7350aca1d42831c5c90ee5418645c88a8a0bf07dc130505d8e4e1d3c325905b913221c645688708fdf1dac3f788891161416637e90578b821dca82ac5a30b09414e08e8198a0a3137c27380daa09f1d3c3bc904d912e412e45c88b6a0931c9c39985530ea1411e08e816ea08b1c7c38d86a50d3e0acc1125043a0862db42a28b84a087152c2ab8b60a0831c9c39a8750a07f14042818032a07b07dc155822ca077168c2e7903989fa160a3a6c7270e99) (ReplayFast.packedGroup 6 0x20c0aa409981020262127c085049d055e041815682b7020c0ad43d780be0f5a04ac0810129113e043844e87ab017c1ea43db80be0f6a1ecc05f07b105660418158843b017410e412d80b604b2226c087089911460438450812f020404b409b8102026a28bc72b0a2d146e395851a8a331cac28c45158e561452129c08504a5114e04384528e9f1c9c3a747538e4e1d4a289c72b0a25194639486508c931ca4324464b8e52192a441c89d111d212e44e884a90e72274439487f915a22aa3f6c8ad0fd9005644a80148f6322543d8486b914a45623c1c8a50f052096452887e901f22944124805901e20123f1c80f0fc51ef640787bc90d321ac434485390d6214a421c86b108520c643588308f9721ac3e5487d911221f2411c889104521d644488748f1322e43c4487b917221ea406c80d110d218640688609077203441d485f90be221242ec88310b91e1645387849027229c409476b916a1daa457c8b30ed522ae455876a915322a43b5489391621daa448c8af0ed51c5e44987169117224438b478991161c5a00ac78900291e163c280148f071e0c00a5007864a06b414c834a9f27068c8ea4ecd896e4602764c0652265395e04690b688c7023c23140b7811202da059c089016508960328224845b0194116422980ca08a2113c065044d08ae032822a84c302341304e19811a417a1f2c06707c904e6031813880f7018403d40b1811202c2057c089015d02d604480b48267018c099407780c201da3f4c08b208d05be045816e82db022c0b64173811605ca1f3c06707cd0fa603383e88fcb0e1c84647a7809641c2216c0ff20ed04c6026907a817b019481e40799c3201e47b28faf1d923e3c02e8291010607a40988ef9034603b472b8d5504ce05ec12787e50fd2229c42f87a70f4202f404a8035006e01042168c9e9caf3ebc82c91bc82633e3c0f48ec901063ebc1488de7026235540718267007a05f489e4131826246fa3e1c6f90ee504c60318e5680f3386403c87c302623af47a58f831a86020c0d6829d064a07a412987e910be1f147668f9323ad04c60989143200e470c0f48235236f0a4c61f91bb17a9401e04182931e8a318c76e8d39064a03a40bd803704ce401a098d1d10262450e8db8eb2826306e41498063035a0c941288131052607a4084913b046a2fcc0be8bd484a3021469c8dc104ce04340be8251228605523e1ce190f863af47a58f83010606b4192829d03d2094c3f4885f0f8a474c8ebcee323aa373a09ac06302694756041810d02f205528e9c063037204c400d810922251f0e03c87c323a3470c7a251cf8c7e00ca3e1c0790f86473c8db91d1052607a4086913b02f208d461f51d1846a2fca8e7cc63239b3b748e5c1471b811f0e03c8e190f8607a40dc829300c604c400d8109222646de11a8c2ca22703d4044913b02ee444a3e1c0791c32318c75981b900c604c47ac8109003600b419281ad01ea0214149808904763c4c8db8177032a05543e188830fce094413180b32383084437c83650ee546de07a8089222702c40578e7503c1415e3c0905680f3386403c8ebd1e963e0c04181ad064a0a740f482530fd2217c3e290591a863b347c98ee302f644ec0868dce9f27018c0dc81309d9b020c084815502fa373a03cce190526444c766900920b201e4768c04b045e3c7a03cc06300e734fc77080ed1d72020c02e8dcb007a08dc03980791f3603fc21384331f2a3e4c7c884a308de4412767c4a5095e3e542108f929d9b01741498063010a07a48049059236e346475180e304ce069c12787e5114e1e9c05e822f046e3ab4768804b00e601e407f84271d9e128c76651bb81c6099c0bd9156a36f0a4c0f491b300c608bc09880c300e64614025913b021a36d28d9c109227646168e6817b02f233aa8abc085064a094c3f4885f0f4244ec0018094a27702140d68325236e0552889c2931e8a3acc04281ad064a402476e80ed20b234e4133817b04a21fa442f87a10f8a472a82cc04900c6444a804c06303724612803d13b04a139d63c090589c3346cc70c8f651f5e3b247c78e7500ba0a4404181ab03d2436477c80ed23363554133817b049e1f943f488a710be1e9c3d080bd012a00d4020842da00a018403c842d083640242519006a1b308bc8cc8f369caf012486c4e199c323af47a58f831cae020c0d68325053a07a417491569c330a4c8cd91bb00ba386475c8e4f1a7e038c1178f1f0096466477081431c733e5c041806100e601e407f8431084a3e547c88f9308de010425191049c330a4c04281e92382386468181ad064a038c13382530fd2217c3d087c51c7238a40bd91cb812a000c0aa4e39a33208bc71c51c1a3964704751813b1b154736695817d1b49472e8e0822f20fe012c75651c185d206c40f4808505260c948ab51bb85263d147598e431a7202140d68325021e099c12887e910be1f140aa817d1b8146ce8d991c0a373020c8dc51b3a366318c8dd8e42a21b0214044825304a2079c131910d1e2546ee09e8dc0a36746cc8dd829d010606b48e5832503d2455e12987e5114e201c8ab51cba3863e0a8e4c61d0ee5471e0de860d03c10fae03383eaa38b06f42f851c3846a31d28e0cf65237f3ebc8dec235193d46ee61682351d7946e60ad91b7a286094a8dac6f7050d450e8a187c2a3670ba472b82351825)) (q (ReplayFast.packedGroup 6 0x5dc05a91849bbb37740a38eec9bcf36947da88b3064a34e440481c71bce38a60868147237217747814de79c8637f2459cde7028e3be2404c063064a34e4129849f0fce202480382e50272009c00d8109236622cc07b817701b60afc0574da59b4a38a40a38d729b4b04f40a08da49b6b01cc71c80731b6a01e2701cde71c0637fc0d684b31a7136d61ae836103d23f246da83611f9207a414b832504a61f9c40481ad06960b947338ddd037204e4086801b2225390e2528dfe98c701e40f480731aaa318c64f8c2c9b83171c3b94c9f9f66458c64f4c6380f20a5c0398ead232a0a5c0f48c631b8134ce6ee8eed02923fba631d19500c243cc8c28c6306ae34ca6e0d19b230a370271cc3611d8137066a58e391e5d35560398361192201cc1b08ec100e601e41b0919b06ba463a699cd551c723cda631c8b31a66043471c8cea80f301e46318dc123990e2e1c583890e49370603983611eb120ae0428299105534e60428299064a446a03cc073232a3c4c0f380fd1d66370408680791dba04ec0bc8f591c8622cc8ab8f6480f301cc8ca8f131b823acc0f3919d1a7201e41ae8f649f37466478f807b046610e47cd50b786ce1dca780c4b707c9356614090b69a5734ac07080ef1ab134ae69580e51e0146be6a580e11dd946961b18772a323464408688b31aaa038477c51919b4a0384675518f9f9207a46da518382fa372a8c0c4c307d545fe20c83e4a2df12944355165868e094a6dad1651a9534ce69980791b69459e37a86e6a2cb01e46ee516386ae32428abd0f12233006c83e50878c66198a756cea323263464756817f1b153ab671c91951d5941ee15482c2a0b3129c3d24c9f993e41644594fbd80c646927dac1ad03463be27d9cc3f02f22fca7d7c5c50ee53e8e1a880da9f070a9c0e4918c9e9707246a14f278e123b8e31c86e69d7b17ec2684ded86ea0f5215ec6f7051101ce03982bd1f45373e099802f07c50af603982bd1f09356e26390989a870ad48434c8189860fa23d0c6330dcd0af60398ec1057a07a41488c8104ce093c8a880e3010a017403987a1034605ec8b287ad1bda00d40208c911fae436c7f684a31fc2106c86f4c8180e6352c15e8073233646ba039c0732232356c7c183591dc6350c8ab8c809a87350c7a582971d7a3b8c0bd80e11c723c9c025808300ba373c01e814920fa437c7df80ff086210947de8fb31f6a11bc251903c9c7309a47d74ded806e037c7684d5ba23201cc15e829120f6356c75c8d1903d2362c076817f007a458a6adc23501da0a4402e8d5b1a7e31d46f68e4f21e2372c00d81491c7137b609d8dca9abb11bc04b4d5ba2de00d48b38d5b007a010411b90df1c0210cc6f64d5b9ab605246754d5b9aba356a8b7c1e9052245948b791171a0545be14881e922ca04ec6754d5d846e437c21d8d5ca2cf2f5401e8bf2a2cb03b40bd916384ce3b4283dc07320f60d64751507b857a1e8483d8ee0857b3acc15e8f44a23301cc8cd911919020d648ab8ee2a2b312dc1f15157828e373a8aac65f229b1d6c3685119a33647448cd8073223208d4616914d0f410a0e1418772a29b2fcc09d91171825450e3ff88a8a27b00c41e1513b8eb615e2899d08f0421446615e8eb2a14b14d40965099856a1c223d0c2bd03d20a3c0399099223234ac13380e3049e45443d090a4a23307a414783591a96377413380e302fa00f47685099846a42641ac919d23614456165833ca21b19b41f55105809641f287dc67321b30dd41eb50b7891a02ca852cd2b230a369401e8094a133466c61f505f8dea1dca15ec073057a3b7482f91cb18c5423632f83c4a0ef071409b505f9eb203b4147919b1a72099c0bd8faf1e26012c83e80c31b8204ec88a8e42a08f0dfc1e1500b81f212240595005a2a2093a7d7c03f03ce3b4604a9139049d201e08181e0870b0e141c187248fe7013c141849101650c560d7886a857b01cc1ac8f5884a3129c269407384a2201c0398ebd1f06350c7d781e91b9e01e60be831480e7201c128907700f2470c14880611da201ca03cd07704a20a4440381e920be44243f980791d4634640708267057901e6128807905ca07a4148880720be08dc11a822f22a21e843f3880920ee40148db8c9ea00b42340718267208e3be479b900b02f6012c04a90df008210cc802504781c6099c8c29046a11b401c6aa505f849e417c1338d18a0ef094483b907b845e08d478f919918e941de128880700f20b9483b822f046a3ab48cc8c2ca0ef07a4148905f0fce202411a900721b2327a82fc253049e0c941338d54900f094403c905f05ca3ebc75e8f83064a0a640f48806a0bf466c128905f238541c63ad86cea0bf09448cd8079237a07a414882e5046a30b41928807a00e094c8848806a0b304345f94315821a22ca186c30d0e3a0c523edc7db07ad09467598f651e8a3d2c1928299035a09447b28f4500f20b948cd8c63239a37047598325035a41640bb8299021a453282cc0f5053244343f3880906951e1e0438786a08f0a648ab503d81c2441245cc067213122d6254918291670a6489d424d810a0932458c0eb22dd22b625291549157021c8bf48a7853a459a452c05f2231227625590fa912b1aac852488f80ce4642444c067231d221e2519162910b02048b2440d881e1032326c7290c99193e394864e82ab) (ReplayFast.packedGroup 6 0x226c7c74e9d811e006404680291d394986044808b03393d163938557115e22444218f44a4bf1c9c4878965225f44bc8324953811e02343778952a4b7156485fc4f90a29383e047808b0b72383a6b7d0bf24b60d646b7525b9ac233540bd8d62a17f35a41928d608e831d0485f4eab89ee151c28a4ea98b661d040958547024214ec85e85149a130224046808b1a123aa41338eaa9c1f13fc2ce4cf7a4b60ba46b08e0f02fe33da92ec67f0e49496e044808b1d2e35fc0bf8d0a97770234045832b1776450a92cc20323ad495e044808d0116343474c817f1b0149561058288a4a70bbc451874ea4a33c9c3725245916e1de24a9c0b512a53a7605a86e70422349639082e09a2702240458d251a25367e39a92509a4b49146cf817d1a491e463c888bc9a27344c74e525185de4304451c79511453f36047808d0dde3f32927c4f1093149362e885849f9b02d448b4f89921e155c48a4ec5811a022c7628f89064a3f32925c6ff0dc9492601380c90271346e0bf81791a35220e44188bca48f032c05f82c29f233e44448519da33a144a776c7271dd9344e6c2817f1a2549160bc817b19c9490e15581f7044d4906152923a83ff014405941fd83fa07fc392523f909e21942ff523d810a0a3c3d6523b83de089a91cc5ef018613ba91bc60d0bdd1e0e02e81e50f0545fe1bf917ea46b19dc1ec523384823d82918c29d036a1ea2917c5f70bf6331a916c301027148ae0e0833302d948a608092278376036a912c5c108fa1dca911c5eb0b321484309857aa443040490fc1bd01b5487626283e8a43712dc2765219854609d490bc1f104c13eb61b083591f59485635c8b2ca4271acc3568b28a403480406d808b06794846234846719cd483e677814519a944a68948584a41b1ba437a8462a41708d466e5209846a3712903c2351c8d481608180f519d9451e2bf844ca273099c04a9139228d480e43488aea403023415680daa3ff1bd437151fd856208928fdc10b021e335a8fcc48d09dd47de0298032a3eb18ec3a38724814b0b0437e80a5050d47ce14781e704ca093a8f8c4b10cde0f5a8f7c0d9018e089c00e8076a3db06fc08a8138a37312f48dc51eb8666395a8f4c28123cf03dc05951e5869a0b4419b51e3868e4104826877aa3c31724056819ea3bf0a9c1aa51d9a3b20dc28eec4c720d1476e8258776a3b33e0c31551d78c5e192a8eac4f70a8214528e9c87b10dd47462e99125117f17fc43488bea39f210445e51cd8efe1dca8e5c5bf1d59470e1d5852aa37f148c38f86628ffb13fc3fe51bd89fe148a8ddc0f909dd46e61c383e48793467428d43bf877e007c1e451b781f202ca8d9c05108fe46c61c083c0a35f1c84334519d908622ba3bec77d0ee5464e2e891918b4617fa8c7c5b909fe14928c2c83f10e219243888512a30713fc294516384160b8288dc2cb05c1444e0b2819ca0df16ec397863308ba165c83786e0a1e70ec429550af8f021882837c6ff0b9a1dda818c3b70cd1406e1658fef84ae0cf27dac6330dc13ece3c081dd06d93e761a283389f3716ec22e85969f330ec48574f978c6e00ca2c3c5d10b0d3e564288f91908214527c7c72f21813e161d6849c9ecb204c41a4f459136145438790c09e6f18dc31a80329e5f13242fe4f1f89fe165a73bc5a51ced3c4e0e686269e071bac3b94ef984ae1b8a776d12f0e993b8612b83369dbb095c768c2cb066d3b3e0e6836e9d83452475cc8511d67226c8604ead8f021dca751c2c7068e0cb273bc4f90b11399e15683332245393e04480f501b5390e2dd859c91170dfc20b83e290fb19ec43e888a9c3b01440584e159c2a06ac7214e159c3a38540d98eca9c3b06c40d681b51c39390e0d781ad1ced38e63cd88189c5306f4081918a9c07016c29a889d213a04b26f3c17f0129377631c86e086971eb4405834a9b97170c0cf4db5809202c26d2c1bf022a05b26c5c6fd09351fa62c887e88c5319bc38146238c521dbc3114d55854e0b0a69fc11b059605b2699c0fd1a3301348374c9f8cbe0f0c1e3842f0b72149261fc211059a0b7a3d0c29703d23b422eec0e5008211bc04c40b58de61e8203cc16d02e204742cb407380e601e47a280b518ea177477081471b9530b616180d909d917761b08f84816b3ae405a8ee11f0a465478f80fd00c2020c02e90f31b9641f403d8d3f029204ec021801b009a3e5c72790f1229e3e4421b84251f1e1a5c7ca829d08de40f205ac0610bba3e5405a80e521e634fa2eec0fd1f3502d675c8f9501fa0184041805d233a41fc69f835d003200d4026918300f63e3c7c8829d035a11bc04b879910d6127c76784a71f323e740de85dc80f302d403680b500e6355403c8c2d1d46018407090f31a3101e66aa80b500f201cc64f8c3e9a5718643b94c9f83d2327c6958d8b086e34ca6c5c0dd00ee01248d74d2b80c243cc8c28357232130fe6aa80b500e634ac61f919301de32f2631c43700f530fe61f91931a5502d66318db5016a3a8c0a38d8a816b36d46318079016a01ca69cc1c90bdd22ce08282c2901319048e746978d2e1294257901a8d2f40c4251901c8d231a4434b87248fcf15f42f840b5852e07a402e80b48bbb0aa406d40b59bba36941ab8fb51166379c1928d391012094c06a81c70fce43dc714849f020a3ed46ff8e030bba056479386f70dea))) (q (q (ReplayFast.packedGroup 6 0x245648a8743011e02344d986bb016a269248ac6ab00e6241c43d89b30d76343c4d249138e8621ee3bf875e8cf721bc39f821b10f619ea039c0731265243e423853a92070334065808f011a1c643a1890091f316cc0908eaa91d317043c0905e91c31b0c33148cb8cca1c8416e407380e6232c4d948dd8406194246dc08f011a1b9406680cb011e023479348cb8efe241c06580c9017e0d54161836a918f231c68284671a01231e234846b1cf91c5e1a38fce8b0304ac736426ba40617fa039c91f2492241c46388cb0e2e01cc70788e90b0209ac8e5898884d71c9c0658089011a00a404585a902a60b1c19f8eb71a22384c135876b100a0ca417482251d61160646388cb2492241c38b88e9058e0cfc393808901161bac3b685810b52054c3b58bbb1a22384c402826706523aec1a282e906da469c7584581a492241c46580731c1e033401580191312160446d85690c3625dc49e83e300ea04ac7328c0b07f639a246dce0f11b63b142a9897691b7032c06483548b031db46cc43c785860dc2039c8c71196241c38b88e9019a032c047808d00e60f1c9288950878f2594047808d016a265c044802b0032119404983c680e7231c465871700e623a42c08959011e241c044808b012634440a989910b3a235e39182de8b03023c04680b5011200ac00c86f51a6101ce46388cb120e1c5c46e85c10b6e16843b882c70e6a0cfc3938073011e023447088d711b613e4373862d20c101ce163833f0e6a1c9c065808f01120234014808b0dce18b431c822d00e623e4378809320c234442c0899091f3254c4a4906109f2253246ec5a10ee20b1c39a833f0e4e023c046896511ba16ec4c484f9016a1b9c4cb862d0dde418246ec90711ba25440498965011e02240158019011a02d44cb83c7878e0e546a447179a1233dc4b28915058e1cd4393855f24c21dc42d085c90b7a25444c484f9011e023405a86e7132e18b41ca871711e3210c28948cb918e241c47c88cb120623c2470c08f011a2382481ce0f067e1c9c047808d1a12236c2d19065113221fc470c6ef016a2382478c90711961c9c047808b11d223c42d085ab0b46258c832859b0b3a225c4af85cd09ea211c85d48f18be60cfc68989030aae23c2481c08f011a497c37780b512d123c60e6833f0e4e023c04488f110d218042649041113221fc37586f112a623f62e48498919717cc19f87271f9a232c6848f89121e16ac457884310d2022404588fd039a065a47ec5ab011e022430092610b9216f4485891309f2308c28948f9920e23e447e890f1c1e244c0a981770be6032405f808b179523f648388c711f21c9c2d7833f11fa1bbc89749018e121ba247ec08f011a02d42f980cd0192022c4b48e0f131617b40a985d11d8d23e62d788c7067e1c9c047808d0aae31b447c87352182226444b887f20961bac37786e5122e23ee37f877891f33f340908f4491eb21fc44c875291e30cfc39388a1115e41047e648c7920e23c447d88f91a82231c2d98341058e1cd447e89010f0235bc47c83410b661c9c47a890310fe226439a8d4a9adf24042d983410e6a1c9c2e08f0310fe22646a5c55f218123f6393808f011a155c860889910fe1bac48188f511fa223431686e691fb023c04584f509f2390c47e4d418e6a33dc4808d4b09f235042de88fc9a97155c2d5808f0112022c8608899114220fc4348d130a260734300819d0b9223d4611c46f08ce352a47dc8f1120e492470788fd11f6171c2df88c702a6308a47dce0f11fa022c93088c702a6384c09588fa9847231c06480bf011624045e5c1e103a23a6a483d249179624cc61189069a83023c04584f509f2167447e4d318936126427083c49a431dac402911e9207023c04689029a270224045819692071bb405a89029847308c6864d0f8112023437d92549847032c014822506c20d5c48f80890116065c4748d211a260c946114d0d811202348da45238ad2148a5e5cbcb12653426044808b0b8e067267bc089011649a2638c545189531b6047808d016931663938347209d245e1a38916984702240458cf71a252f2e6118bca98973acc4484c238ee2098c74e4bcba492098c00c8d0d06c241fc5e58c231a1e3a646844c23819600a4112808d01163abc75a823518452f2e00c907f06c2499c0658029044a02346988bcb189631b462c823b1e7d31b6118822f18d9312e0658029044a02347858f1d046a312a5e5cd31003241fc1ac8361019600a41128263011202348e08c7111d2350466f8bcb027a33ea6a0c089011a022c0be80931ade36e4174890a98e302347c08f43046a31c2698c35906c2098c04483251a823a646984d4184d209946a04d0da492499c92b8e1104c6032c05f8e990586491c047808d019a032c686926b24a31bd4928526b91aa054c4a65247819a0324047808b0bde166a791c72305c13a660478019011a00a474c4e1184c6023c00c808d005238449238d0f1a123a6605a82109c2302340458e11011a022c74c813b1b01343e044808b04d209946874d319a62099c79152578f02098c6ccc0cb019202fc161835506dd348604692571a4205ec0be8d989a43495c044808d19be05e46904d0d932223a4044808d0116054c0498d091a1e0994686524784c6491a934c5c303ba066a7a2c5ab1e89499e13192610ee23a72932c89124c7) (ReplayFast.packedGroup 6 0xa7417487a90f66206c008811102260f6c33c867524f50bae0308bb7209d0b9e33b829f0f52206c1ed801106fa0dec3d982eb05ce49ee3a68789112d49e6306861124ef2fdc1fb8bf4a4eb0fb46cc527387e632a2938c6310cc949be36886cf0c6219a2936c0d101821b4437d82c2a11b209c3ea46a789e2381a351c6a70e321a8a814ce6302823ba27ecce6b02823bc2750c3f51fb134a601280172119345e68b8ea102fa34a268bc17f02f2345a267c4cf081e0fb439680d3019e15e42f7902892ab1dcc37c8954a4d7196c3b94e2780ce018c713813d1b45469e3978776a15b117437044cf8ac6133a462c5930bd9133e03384cf00c232d41f6926c8a371bf4056849c899f132c267872d07ee0fe41fd83ef135e1d4c44c8897114220fc8258869234e25b42d590ad0a36144c2ff870f09f604ec462806500c6018402b8c050ef61ddc0d3829d0cee43fc1ed51a7a34e1cb41fb84cd12aa0fbc1fd83ed00c249b49358caaa4db1cb42bc526b876e1b428d3c3f907ee13344aa83ef07f6018464c8ccd1efe32bc5fd91a70a4204ec7a4836520bd469e03083f907ee0fec66683ed234d15c628f8570a4cf171c2945203819e0084831816ea34f1cb42bd4c1f8b721dca5e1cbc317c22f040bd8bde97872f0c5e2817d183d2f0e0bf8179178544be32d83c2a0c324646475037825640b610d8e3c9fff019c0308c8f07f232627f3c06700c22fec1fc8bf09eff019c031806118360fe46084f4980ce018462383f918791ade03380610d6e0f3c65c48dd8dde237273cc4071cf11cb692f872c9e1701846464e9580ce3a541fd84071bd53a56033806117e20fbc5f7499980c601848d349098b46443a396c999240624242b6872d0eb61dfc74a4ee383a2388a74ac0631dc636724ccc72d12fe246c09592030eb6018c0308c0a92131cb448492030ae61b147a4491987f6101c7ea4909a4061cb43ad806500c23174901872d00ca1d6c0318e3d00ca1d7e09e8dbc8e5b1dfc9018f7f0992019c0308941121215b42208393063e480c29f875f0e5a1d0c8979061205a24643398ffe923324644b5899912fa16ac27b812b1e1525063a2831d10f524264a089089d0f0fec1fc8cd092833dfc033831f225e40dc1fd8fe692131dfc033806500c62424933831f0ebe1d0c89789411c923a1c3398e94a4d31bec3b95267825624ea814c06700c2332c1fd90289d0b019c03183fb1d0a050477e526189ee144a901c31f2405497e3a2831b1d693d2648d821b13513c46033806500c23184788823b1e91495e033806500c20fdc2078c60a4ab08bc1188c849acf0194031806124aa30140a58d66a4ab01940308145027e2f9249fc93f12f2158c49d493f8a9a154449f4f7f863e3dfc901525192fa086c488520381a6033c031920324a205142f78e6ca4a3034c06785ef1ff5480e06980cf00c217bc64b51b1992a050c6054f7fa25e3dfa8d3cd9d234e2fac0318061235f04ec60551a780c636740308c389b3b36740a081471ad936766ce813d1c4544e610e87b50259238e83188e2a25f034c06785eea1d704f4734507582823bca7bfcf7f063e43aa81bc061192d3f3603180611832311409d8bf89eff033c06985ef225e018c7bf831f1f9a41d448c858112f940b6032831f1ebd3dfe06980d100ce019433687091edf40b47be8f6f0cde3dfa816d037205a19c481750378ce619dc81b512f8eb610d47fb50eb9b323fda85ecfe70cee400283ac06700ca1d0c31c86a4a0c3019c7f34fcd8e8a21ea7c4c165033136e66dc90ba9f0305040a38d749e8b1dcc2e385c907813d0e0338065080208e47b54f3f981204ec5f44f27986a08dc61b4ed98472090476c4f1d8b7a1dca78acdd717d208e46dd4f0b8a7642f42894ee59e2a08e46284ee3819e0304012801703c2171c3b982e305be19743918c3f0a521bf41e14ec580ce018c0308e65191e05047754ebb846a08c47904eb78df6082c8d782dc9d6b019403182c906253abe03180611cd2324c0a08eee9d3b08c46644e9b80ce019431886a49d33019c0308c8f1c2308d47d04db9908e218a6ccc0d3018213c26b7c43b00f5352e36e86df0d3d35260df81329a8316f40cf4d3186ea0fc41ea496580922592689c04d21d5344640a8828984713141f24bcb8d1e48ea5ddcee5046a3b7a4d6c2ab04f20b0a4c8c47f0f3f0e042314591821a05f40ab424d8b22435a002c7930449000e1928267000a0554001800f132100163e290f722a21e7c12680050129265e2bf815a93230a3c89c498b8356043c096498980b606cc3d6498386b20cda4bbc0f5032202ba4b8c38f0e4925a614b821c92cf06c4096496581e601da3f5c24f0fd6258e406870291bf259c09088de92bf018c099802701b5256603282270052036a4a9c5c30c4d1436388850d0c9d254622e849a91c318c447049498cca198c02991b0927b0b3c17049338b4617442c1491f8dfa02b4143491787460ed4019491580a202da481c08f011a3b8a43ec90700e624cc38b89150efe023c046891f135a0b1c10d873f1a1e2694394862f0dee240c372887b0ec21bfc366856d10fa260c27b8970922b01cc48a8d0f0d95245638b80cb00520894483891f135a086c7b04717922a1aac0658933120e0334064891f135a1ad435b89b3128a1dfc83a898306aa267c2f785d30e2d)) (q (ReplayFast.packedGroup 6 0x30ac1998c9c9cab019c0308085010e31cc36c8cb09c0f019c03080f106c231fa35bc1e9052e0fb410e866d0d9e1ada33ac61d0c2a0fb43ad856b0cea2f5a6bac1ed00c2019c0318c11022235d46fac13b187935d6030806700c63044308861b196e14bc65a4d2b8cc624fe38f852883db01840338c8f00c2019c1f6893f196a0c7c2bc411187da034c060811109e207b262fc1d30f5107b603781ed1ae92fbe0338061187631041f78c3c97af019c0308bcf194a32cc2028cb8979f36bc65783ef199125e65eb83ef17a1044603781ed12f204440338061179e317c5f8806117de01846ba861b07e6311c3ad86191bea0fb4637c7730b9a34aa62fcbcf00de07b44bc806700c2323c6468c3907de186c6494bcf98be01bc0f6897902220fb40338061035239546478c8d095e0fbc1ba8c930c263a546378e07179d31be3d180d30182018402b80210102038402087af053a0a5c2768c8b18de119404b817702f648ac6124e9580c2019c6478063181614d425780d301a220841ed866d0cee1c2464d4e5580de019c0308e5517e1381e30c8e070ee539564bc81ed00de044481589549c0f034c060848d09d937d63098d749bd7018c0308c0f07de30526d7c3f924e535d60308e9517e934ae3b687710f86189a4aac3ed00c6018460783ef07e630544aa8c1a98bf01bc0f6897907da019c032806118c2317462f83ef07e6319463589558c2618643ad87730f87034c06087c28d4f09b404c42eb852240f20f6c3ed03da044417580d30182018c35383fb09da40ac6ba46a780c20bac08880631fb507b608882eb07da25e40f686a70b8225546d78deb080234ac7034deb88ca12bc032806100ae2fd45f28bfb08e619cc5f9889d06f220646e8c827089d36be08882eb12f237ac0f686a712aa14d41c9853f0d561d6c6d784151046227c3a989849b5f25e46f58daf0d4d370e66e8db1846a33826d7c3ed0b821d6c6df83ed0da2197c6d88065046a08ec6d74db180ca36ec1188db09b7f49b48d249558b820fb40318d2b1ae91a9e0f682eb1bd60fb44bc895508021a9c1f68d990eb636fc6e8926d234a14848454dbf80ca08d46e146a781a60304353495580c2034c06084f117e907b608882eb095e37ac4bc83ed00c20fec1fc8bfb1b7e0edc0f685f3211507b60308df5076e07b40318bdd036611941f680570f1e03940778bc117c2123c845861d12a91e3e3c784d49beb02040438bc108fe2fca6dfc2eb07f637ac1fc806117f625e43ad83ce85d737ac4bc80671caa37d4033806117e210446fd875b00ca36fc1f682eb0da139564bc83ed24ea184c6954def8ee61d642bd4deb9bde0fb46f5897901a603042788d2b9fce34aa702c61b1b3137be033806117d6376c1fd8dde9bd7019c6f78deb1bb537be0308bea9bd71dc41f68025002e25e429083c10ede16ec901847b090a044403183fb1cd23fb476185350afe25d24bcc97907da009400b8e050b8216fc1e08deb1bdd390639990c09bd7019c0308e4117e210246f54e4187fe0fc45f74e059c0a25e41f680d3018213ac242893f1bdf019c0308bf71bee0fd46f7497992f204440318fe51c820ffc72a8ff5046a396a7fac1112056390272ac06500c640ac7234e418222019c03280631caa3db47fa8e409cab25e47f2806700c642fc11a8e54a17f04444bc8067217e3fd47dc50bf846a3f927d3c2351f4d3f96088806700c601847f28cb52056305a827cc85046e33327f2c11100ce018c0308fe518223fd6297897e9fcb14b44bf4fdba0562f727ecc3ed127d38160338fd91c0a37dc2078df49c0b0ffc1fd8e049fb3019c030927717e125e61f680d30182019c031806112f23fd47ec8c8f181632541f88c8d09e23f9c30b904e9fb33fd41f680d30182019c03184f11fb23f940a28e649fb33fd41f6806307ea0ffc7ed8fe70c2e3f627fac067217e48bc1ff83fb1fe948be7f2840f1fc525e6088836312f140ae29a897e882740ac8088413202540ae204840b20553c161fa840107fe40624bcc5cd06c218944bc4e8587fe49f24bcc3ed1b323a14782893f00c601846218cc5182e17e429a89789e0b018c1fd83ff1e0a05047464e8587da3664033922f127e3a14810522f8b9a019c0318061187a32d49178c110a5e25e293ec3fb080240ca7f3c0d301823f9a93cc2b9046a3c42641c22f1905495e3cb912aa3b717041e050bf80ce01846478c9507ee324a827c14318713f9e24384ec9ed71bec3684bb7997a11ac5eb49a78b4a42fa4c8c025002e0f1437c83c08f8713b433cc6f90da119d60128017078a1f0c1e0453787da15e2299c74d23b6225a1e7c3ed0da10df603380651eda495c7b5437b86f6103c208902a86f74084209902482230444033806100de2fc2175c65f046236ca088c06f022107ae8c785f08227197c5f1411180c22fe41f681110e5a24fc2bc8bf6822301840328be500c62f745f580d300ae49e45f081a502862fdc3048bf51d2a3f9c25183f907de03bc3ad8111079e14cc29b811303da07ac040808701062f045f98bdf0b2626420f6c06100ca2f9414e829117da0d5c5f441eb834a1eb487a81ea822701845fb8beb0eb601945f28bb703ca07b40898be310de225c32f864d0e9a269a0f5c12b0439044e0f681eb0f110446030806517ca018c5ee8bb700ae230c4c282e705d6) (q (ReplayFast.packedGroup 6 0x30ea173c47f062e0444173857b022204f41f68c73099e0c5c8aa8e0505ce019403086b718c91d5e2d284f90a2515ee1f680d30182018409e8c411fce0df427844cf85ce0c5c63981ed022211fc09e83ed0af6133c03087590eae3f9c62085790c1a40ac663475981a6030403088ff06ca13c46204757827a0fb42bd85210ee515ee0308025002e0f141e089910af6238c74d87570aed15ee3ac857b11ff186430e8c4091c7019403088f311c619cc6328e051869238e4b5812111c5133e3ab83ed0ad61cb429a84cf12f61af4479c0611992381462344cf81a603040328061076e3a6c275897d199219cc632447f827604421e7c777209a4302173c111027607b41fc83fb07da0c5c63982e7079e11fc89d8f4888ff033c0608061004a005c0f0836508fe0f041e185210ee6196c37d80b317b511fe1b0806500c2005c01185c90ee6124437e8bc9179a47041178bc6879f0b9c0f683f907f60fb418b8c7300c219d41e7861d099e11fc5ed44cf8eb61dcc266c65b0da111fe0ee8e26879f0fb433a83fb00ca01840128017186a3d243ad8dbf186e0f3c1e1865f045e30ca1e7c06107f62f1423f83ed1e921d6c26486d1216a15da173c1ed07f613241f6831718e637bc29082e7079e15ac2668f49099e42d436844cf80c2019461a83ed004a005c1e1865b0cbe30cc11791a5186d133629083ed004a005c30e860d099a0f0c93583f907f601846618e8708d214d44a544cd8122132437a9084879f14841f68025002e008c1e7836506c21dcc26683c30dfa47048a683f907f60194030847c899b0fe41fd806500c2196c330847d98d632241178c56879f14841fd83ed004a005c7a4875b079e0f0c32d84cc879f132485a83ce85cf0c5c0f68c731bde14841f6847d05ce0edc3b9875906ca0f3e1fd83cf1e910b9e17384ce899b005c1f68025078602440308f490cbe36fc619828b186e09b447f84cd11e511f6012801708fa182e37983c285cf07b463983171bde039404083f909460fec29f80d300ca018402b80250be615ac3058f4918d62ee43068e87036614d44c282e719a6381c231857d0dba178463d885d052e1eaa305c31703da31cc6f7852107da182c30e8e07004a3272305c31703da31cc6f780250a420fec1f68061002e37d41e1865b0ee6182c8158c449beb37bc1f683b7214648926f7c09107f60fb40328061004a005c1e089911bea11ec6f78e550eb634a47038c35186636fc1178c369cab0fb41fd8991004a02446fa8017078211ec6f78f491c0f18749124def87da37ba6fac3ed1322009400b83c10992033c0608df5210a17242bd81e10eb63d223c1c79906f21e0a6fac025002e0f044c88498997718244a7c57d0bd1133e0f68cbb129e252c29a84ce997713344cd4c838b2605ba628c0d301821d6c93684f10c26469218bc111027a0c5a35bcc5106c2320a18bc111027e018463981ed02220fb409d8c43062e32ac1f783f3198a1adc66647c38df2418a35bcd990f86185a18bc061022204ec621806518ce31cc1f680cf0182009400b86b703c20d941ac8ca105d23d141f6806500c61dc44c8852512361c6c39183168d6f0fb40888c7300c204ec6218cbb01a6033c33a83650d6e1882639c11100c231cc6fa813d027e32526facc7303da018c0308c0b07fe39aa639c111133201840f683ed00c631cc60583fb1c0a43aa639c111027a31cc030899903da0fb478583ef1c0a324a64ec01724d60f0a639c061022204f41f689991c0a324c171801707da0094088813d1ffe197c1e18d290a42008c63986fd042131ce0328061022204f462e899900c61dcc1af830d19160ba448d448f804a005c2478c9c899711cc276437d8c32184c3b941ed83da0444031806706fa04f4732437d899607b41f6806706c237d4639837d1f72103c65d8fb686fb31cc6fa84cb03da0fb465d823506f932ee7f38cba98e70fb46fa81ed09960d847028e0722aa31ca713c0cf0182005c0f080b10c2a12447564e0786c2019c0328e071ee208d47dd4e0788223d0a6fac4cb03da04446fa813d00ce018c73c8e829beb0fb406980c11bea1bd427647c3863e1f0a6fac3ed197535d66ba8407081640926bad00f0822404a65dc0d30182185c27844cb83da132c7134c618be6318264ec521078131fe2dd849898e749e40338f1104623c92265c1ed028e04420f6c06700c204440318c8f182207b42658df498c317e426748c382fe230a61ec27b015d2f4e04281e90f09230e07080968997019c0308c3d196a018c608810b07da31cc2658d991965132e030806700c630441ac8c9d03620194630836118fe0a4417488c301e2132c3d988a7010230ac0c88bd28997132c4cd4c7380c2019c0318c11021630f465a81dd11870194033806118c2018c60880cf0182471c0f08cb706c20d6430d81b318fe3274659829101e20ba425288c30f6530f6030806700c604fc60841ed822201840338063182207b409f8cb48d6f1dcc0f589908ceb009400b85bf23b507b603080671aea32cc0f6811100c630440858c8f07da009400b812b027604a461e86150c3a183465b86750ee61adc37e86fb07861b445eb46b7894a0194033806118c2381c35b8291053a3eb235bce5500ca019c0308c6101a2015c01187ab0f5243dc3eb86b718e6098419086d90daa32c465d89970eea) (ReplayFast.packedGroup 6 0x22bc41884709f773eec7ec89eb0b5a27f27ecc5af0b6a2cca7ddc5b10b5616cc4f84fb9809e02c27dbca050b6a2ce27dac4b50c413eb682d87529eff2ea42a08b8c9ee3174c135443d887a01342224f65866e07040b74f49a122192a7a2c7430d5116062e985809e87176c2c14f258e72176c8874b7b8ba62dea788c5c5077214a2785c99b0ba625fa782c4e301b53b661a2877a9d73146442188769d531cbc2ab8eb91129391672288bc8ab7156c5914e9b875a238274ac3111d1f06fc08a816e9d1b040c2784e8782a20ce25adc5d10ba62d6a2b0c54b0ac22c3a44ac4f91265103644a840c9d0b174492b4e8381e21e923a8c1210ea139fe0db836e9cfb0b0414544f389e61d4a73cc7972181396635486a10d8a0f8a72ac4e31ca70ebc24e420d877608343344e45913644aa71fc1b701b538ee43f8899225538b644c874c9c5710d420e86a28aab15542ab85411639000e14980029c4f1cec8f14c9f80a6327a70dc6f520dd20ae0d6882a891f12bc2474e1981f601ea5ddced91775385e02e92309c0f12e491c4e038366380a314c4b10c5122d607588b4965713245954bb981122ee247fc34111fd186637b86188d4f00fc3534bd380ba2f4a6d7c4011b5d104e78284129c0b169492d4997835e265a4a8c5bb12a137d607c91f89bdf12c491a46ad8d5a48526aec0e51ab937ae082921a9bcf0a9c9144dbf89ee3aa26dac1bd246d366601e8de68b0f168c2c348ad81de22b26acc4ad08a522ae25488aa914b0a6c452489d80be2272291c5bf0a4532b62de8cac98a307e4628497b80a625ea471c4a111c51d660e187589907070c64148c3807a230a28dc5c90a3535260dc81329a8704546a44d298b564752682c0f91ab1340607e915699a703f4447488581be2212663c72720c9330e3798fb4849b070c12646138d06184a3f4c1c30fd132f61558e18995b05942cd4c9d8986222a63dc5690c4131ce0ee895298df07bc1124c618d62080c37791d698af0a9411547df848a475c43887de98a30bcc1144c4583de08a2620c7210d4930a631986f30cc9308e90686e297df0b2c19c4bd7898e07242f6496983d225a25e7c5a50b6616c44f74bc78b7e14925e2c1050202188a595c3fb1ae922561bd8894881b0dec664840d19990dee742837a964f2cac9098b26849b04741264bb980c203cc6a1499181e636d24bdc2750cbe25e60f8821092d716dc4aac4ff0b3123fe2d490d08a671cbc29948f386fe4562471c37708ce11323c9c33d06a91e0e3438c228efb03ec6b74759897e23121c7c11521e10c2e37a863f08b61b82181c08f00c60c2c18187930e4a0e3c01946758d461a7c18581388c33095c14246138e321c7c3c9860f854a089a29bc051015d13ae201846f00820394251837509d634c440c881b102620dc1cb855909a113ae201846f008203942a3854d072e3d9426844cf8a8e15342a98b6e891f020c02f852d035e43fc698448b9d5a078223fc0fd1add0bae03d90df018e0b9e00f83e283db1bb432441118dda417201cc0d30182018c1f681ed05ce00e417583ff07f63a34278803905ce07b4088806305d60ffc23f8485828e38b223fc3ed05d60ffc03183fb1d1a0fd473f8fe70c2d0bae031806107da305c1fb83f1182a303c7f38fd90cea183c60c852d05d61df44c242eb80c601842b38c168073018c03082e718e607b41f680650a6e00e41758c051802381423f8c1506c23dfc60491550c310bae03183ed01a60304012801707f6100417584eb08fe38ac74783c107860d94290926a85d70fb41fa83fb05d6033c06080630b9212140f08e2a890b018c70284851c490bae1f680d3018213c41f6840107f6018c032847f1c8a3a3c8aa875b1b7e38ec1178e58807314dc03182e718e607b408883ed00ca184c01c83f507f61004267848b05d636647228e8f0eb636fc3ac42eb88ca0fb4031806500ae1dc43b785bb2406123c24284751c7e3a046808e171cf6314404084a905d6394a247c5c508ca0fb4032806308fe39147478d051c3611ec69480811186043474587831c75122e26783ed11c6123c245847e91c70fb406980c109e20fec031806508fe391424891a50eb308d472c44cf87da10041fd806301a603040328025002e13ac23f8e451d1e0f0c32f84ce8cf317240cf4619845e300a309c06105ce018c29b9275182a31844cd453785ce07b408883ed0a6e19e41fa86130c32186c03187731fce051c71246798a6e0b9c63981ed0cf20df235bc57f182519e61f68fe712a914de031806105ce31cc0f683ed08fe14dc60a8f7f0eb613340f682e708fe0fb433a8eac8af70b24170453787da07b4173847f0cea018c63983fb08023a3c3ad82e703da100403183fb1d1e0fb463985371b7e396229bc2e700c607b41fd8065046a3912267c2311c7511fe0318deb07ea0fec73e43178b8a14a2173c111027a07b41738317022231cc09d84cf08fe0fb403085770b7e14a427f853717de183433c83ef195a14d42bd897507de034c0608061004a005c4a58463194e11a42bf89791852064405846798c1a034c0678061004a00846638ca90a6a25d42bd894b08c632f42bf846b185e25e40c8816e8af72f5c1f68679239114de23f83ed00c2132430d86190c12311461d83f318de23ca267c53708ff0fb4030875b179e132470288f307e6))))) (q (q (q (ReplayFast.packedGroup 6 0x25426f5c41f1bd536660708d98a37b16f495944978b7246f224ac42924450e6e24b87710929010e02183fd06ea191c287839aa07b1ca481e531385820afc06d53118ad21892987c2cf05bd488610086509bc30aa49104c959bc2325409e8e6a8f2f1e5c3a9530d8ba2431a73ec0a11cf94c2e3718cbd0d514c2697882c2a5b30224047849a8827104c65592d919994c1e38d871d023d4c1607980b28007038c00153038d321c92980c1dd1b954b361de92cc9d6706dc86b4b99a1a23acc5cc52ff9ea608c464552fd8066058490152d79e7633341188f7aa3f3083c96b4841908222528fac2c923e946be8fc8a789b3b367461c91af17d54bee1d485010a514be6045808d06794bde7e28fdd0eea3f7a6d4c08f1b514bd60e48338a5e705840ce52b382c64aca978c2a305521b8a977c94919854bb61518260a5d7013486f52e9868a45f26aec0411ab94b9e97192e585960b7a971c35917dd3efe0e090d69ee73de411a8fc0997f3dcc65f82351f7d36a61c08032890b12146d48bf725c305046bb44859886121460b4c43827604f462152df871a118a96ec2b1044d15562aa859c82bb05740cc81b9023d23d639388f4a5b70cfc88f52d987e632d296bd2cf05bd4b163a392c50e4909ce37882729d770dfc9674c7d98fa313c75d8f0ea3b715948ed52d586264b4e08c8724a58f4b1c7fb52d19a4a1992967c2cd059e00ca966c3a925914b1616992cca01701448054c7da58a31f2966c2d500653d3e60d85351971321e6438f4f048231a2643c2370472321a965c2b3044d0f3e39783ce96cb1c3c2894b5b96b62d92964c93d05c20b3401952c79ff21dd47e552c5847608bc62e52c399323ea411a8f60a583171c81f8524a57f173472252bd84160a2a47ec0ad11f92d965ae85db16c92c3e2ac8b0e98fb3d1c75d8c7ca5771d2439252b9832a1dca95bcadf0bb62b823a2c745256d4a6639792989f0b17247c252b785aa0c3a958d2b11e8e08e463e52b58b92362a5d6c21b17593c962d38f24a567141c2cc52b1846e090462e4e459c8a469a7d1c34f1f454abe37b92ad8b863ab2955c0a105820a1a954c25704160b2c76882dd254f0d5c30c45678ace157c58952a58abe154c52c455da54a15742a38b1aa54b2d8c2a88b14a547298c2a38a6c887b111421e907ca54305942ce4621897e188294fc37f07cd1abe3578bb4a53b3dec7e18235199942e62ed84fd2171135689f84d4a5373f047bc82351995496e92d88a8a5331ce439d8ab2a253209c41a47778e72176c27e91290eed139627c84fd16c5137627284dd01b54a5e2e38524a52b154c5c15293958e43ac5c64e87868a3a1c2c2463d8c7a00ca948c16506714a3e2af8a5ca51b176c533528b8bb63e72944c3a50a514a1e02983c30062084293ec7150b093e7644c8897109e412c7ce8584a4c749f48a44e798e5e39e27d6cfad0c9522f689292631179243e48788969d83152c76052858402446a941d13f09a14a063d5885d0bc149fe5cb85a516d919e60548678a4fb05440cc48bf917e1dea93cc62f111948fe2d1854d247e40ea93bc13d1cb52dfe2e885d316fd46b62e891ac90db16ac2d18b668f7b1ef443651c38ada470a782c4db1e0943ae27e85cf21d6452293ac38b07d549ce1598004961f158c2a68b0ea4db15742a38b189d831ccc7604db99b7217f2935c0d709dd434e869903a9d572d9c2d58b670aae1cbc8608899112e228441f884710d22dfc27b85d31d5614ec09d85fe9d67174c5c048518ba216ac39785571d66214445e855b219e05441a28beea4cb226c826431b8636433292dc84d0b09210642888410ead493e5b78051033942ee27e85cf217549361c98756a473245c33152378b622d3291ac76d06e145a643f9168a46313242e685fca2430544890522f856608927ffc6310ccd31c63998c708ac33ffc2b0522b85460dba914c151032d42c685890c096df06640ce80f501652cce00e8031078115862b085ad0b462cc22b0cb330b4e2d922adc4f92499115625c84550925155625f85ee8a93022404780bf019a493a2a1c5430aaa15842a4454fa3aa0cda2a1c54f0ab6150a2a7cb5d16de153c5884543964a150c5c34fa79eba3e9c64a454996c6152458a521b82660c32625c72718954856165831f05bd484e03080670182034c2778440a41b0a8c877520386720cec04691d4a3f3153453651e38116023419d51db8aa6159c58c51d585ae0b6401951c9893603e427851c183b60dba8cec6a50d42455e26283e29d371be474d45338ba6152c299513b82a216227a1c4fd1e8544860e68198a1ff174c86a50f783a209aa875c851109642ea869c84b10a12dee2e88b7a8c7b1d1c31e8724a1a3176c2e88b86a17f42fc5cc85a9144142fe2d185af143142d62ed8b82a1471c8419b5091a25a4302845c3930a5142163939264a0df41bc4fb85ad144141be2da85af169d419683285ad0b5e27ca832cb4b0b6a286a82dc5b909fe014c294504d8ba2214445e85871f3b433c0a88f9ca07b1bbc43f48f191e221da815c5c921a5404e1ca91849fff16942d885ab16853fd607a80ae90e721cc8eb4fe7845e33727f2c5d30eed3e5e3178731224119ae335866507763e5a7edc72b2339211609588450f7a053a7ecc04f016d25c61c6897090630b441a683388fdf1fbc13844718126) (ReplayFast.packedGroup 6 0x18244598a06869325ac5fc85eb095e2fcc0f5c3790afe114a0acc15901c2060c2f985bf26f6073430581a303aa1f3c3cd87c107da02449808781006e0ffc04b809503d618944b5856b0bd605041a48353038a2f9c099810902ad0d2637881a31af211b46b941eb8c1212e40e481ea82b303840c185f30b7e4dec30581a303aa1f3c3e083ed02b20d243298609140e0ffc9704a0797ee0ff60a18bdc86930d2408781570afa17ac5f38609140e2fdc1fe8bfa940f0ffc2008e0a86932f742008d7a82b3017c07081830be616fc9bd860b034607543e787c10f9a0fb4479809126020204459896b0ca617ac6f28be7140e05641e6834910d52f9e5f3840117f22fb62bf8bf297cf38342bf8e00916716fc30481c70a4a140c099465380be03840c185f3034607543e7879b0f9a4dec0e680810f0216fc312896b0ad617ac4598bf91bfe00dc25480950ca621aa459c05f01c2068c0ea87cd010212bc435828d11662fb414e82a105322f945fe8be7135b07dc3448226916703840d181d50f9e1e6c01b80950ca7098c266446d8afe11b450c8159067e4212266c28d039a194c266836e8ca7073445983688c170fb447980e1010207343c085f317be362402c83ff0802363c6c986091b2206a425781d50f9a21ac9c283531b0a26b41b64183839a1e040bb817b02fe3c0c0c183ed11e63dac30587e91b1e0ffc6c4460b9ed63c0c0c183ed11e6182c0bd817f0f0216fc2f9851f0c1235ac6c484011b260d4c0a08d6086a7018c0e2907702660bdc182830106120d4c013801b005e4b5426e8653078535ae0bf8d431ad636ce0d481a51af135ae6a183ed11e605dc0bf8d69028235e42578d709ad3350c1f688f310ba35a46b58d7d080209046ed83571b9935ae0e0912f0b2e11cc25a83811f02327c6b54d7d9c1a14d46fd4d6b9ad614d46e6823b1b6535ae6ea823b1b6d35a60e083ed1ae210046bd912f0b2e11cc25a83811f02327c6b5823b1ac921760e08d4300b20fb447980e1010205046bc8d71080235ec897857d0b2e178425a885d1f021eac6b5828f052a35a436e8d7ca25f05bc3b9801b005e121c8974f6b9e06060c1f688f3039a4dec0bb817b02fe1e045f88bdf1a862f743f4856b0c122fe429a8f6aa72315f40b74f6b86fa121c1f68b3f1722024c35f8a6b1ed62fea3f4c5bf0fd13b3e1bf83e29bd307f472b4d8186aa0314276460b839a1e04305836c8fd318943f485248c174dec0bb818307da3c0c0e687810b7e4e44312851f1b0237a48d28f8101ae12d42cb860b02dd37a63c08ece9bcb2fb46f284011bd1360e34187249b0305ec0bf806f17bd133626691a4935b0a4c14e82991b0635fc6c08105135a46929c8c781039a16fc781818307da12e41b78f818ee6121c0c2c10509d9060e3c085bf0ee64e445e385690a7e3e043758183030a42129c9c0c301ae13b29c8c1cd26f605fc0bd81770f0216fc28f86250fd22f7c0a68d8e9f0305fc0bd817726f607343c085bf165e15ac86586250a4a4cf43f493849e0707343c085bf0c5615a42b58f03165e4dec0e687810b7e18ac3138c9d0ad215ac756817b02fe4e3c6a18f8117e22fd41fc84cd17f53e060a08f8107f635c2305c02f00361bd4305538f9b1236341fd8bdea71b0b1c1944f03839a1e042df862b0a7e060c0c28f0321094e2e8bb8ed0a71309845f35387838605b299ec1c7026d3cfe99e8f3ea70b35840a08bdea70707346ce537b839a1e042df804d26f603fc315856921bd355e25384b11aad4e0609d8ce2a6f707343c085bf26f54dfe86d862aa6fb3d5c1748fc6a6f7013486d8077086218aa631c0ff18c54de60fb82ab04494dde06a8138a6eb06e40cc5373826e04d4061801b00ed4dc625e838707d53af61fb8ebca6df12cc25385fca6771bcc99d536d88ba390a9b5c2b304553ed62f18fb50b2d46462e79190a6d3128426948bd8a9622f2441c8830ef54d9e25f8462a6cb298c2ac8a78a51f159494752a3a54a4a8a42cc5e102ae1f0442c53638dea47329b0cafb068e2aea9afc5c509394d762308596a6b70c648665359868221fa9abc727068216d471d535580a636a28ddc4792375200e40185849fd319dc3388fe88f231cec3c890c6a6a706dc0b6535181e2134a9a7c68f22fd49d662883eb24ea00c417e8228a69b12bc698534b894614c4698518b81fe01840e4918aa693023415580daa68f12a41bc83d4a68b04340d1815699070454641534386be1dca852c1b321494d061ba83f10a1e0e5a99fc0f9096a11e4058801f08c54cf60a381411ad54cee31986e292ab16e44aa492f8df624ba7e6c6391df136ae0318fcd267636ac0a08d78a67704f40a38e2ea6731ce43c89124a66f1c7419c53359cc214d47e350759cda41d464b53339fa619dc7e3533188921b82997c15322914cb616382eca65713dc29c532980ce018422084772425405e1fa9016a64f266c2e985d112e94c9601c85d312754c8e2e98910a643200419350918b56155c848531f827a474e09d8c46991f317433b8c8e8cfb474c33e531d885e14a298dc06300c235ec11c8bdca63320fc9304eb58e8e3ad298bc31906194c5677c825721453be637b8ef8a56b0ec447052b38d364b2a950c0ad2569488e2de92a098e71e04639420d8dfa0832818c6f920612ee60e48bb88d4f038c35349518dea)) (q (ReplayFast.packedGroup 6 0x2f966b0823717c911f623e8c5b1a2a312423e8c5b1a2a313262dc47d047a08fc1198c5a989308dc6244d75a39e1d5a6b9c3fb07de32ba6b8c0fd00f535ae4a483be8a2b13dc2a285149ad31be42e283b725b126962df856921e521f62b48bc68e2f1c5c2bd802910fa006463682108e2f30ac38b487d9a1e269435d887c9ac308e41208dba9a4f1bdc4814d1f8dfa418a68bc71d0e421a7a4a0c13d1bb1100635584011ae921f64d986ab128230ac483891310f9345611c8241047e3c32685c4fd0b09330637c8549075a4b6265bc17d1a3d07f668b81fc996330ac43e4c418e3a3102656ccdb0c8e339a63cc5ef18eb16dc2ce4901819a032c047808d120130c640d83d6985f208429e4c2b811a022c88a466b8df219aa4f2c6f90cc518c631889e4927f17141db893f2061309e2da887e984300bc2828e43270e165a60ec03302d6480a609c28901ee02c2606c3430b5e21fa604d19506e1301e260909897ff164c8414bfd82ca20c25fcc1dd0c492fd640b881097e707243124b6b8aca2daa5f8c04526812fb637b8be98c721b8a5f3c25704be08425efc5c526c52f760db9172940f0ac487181f9844a07e416e49e5a6f21aa2189c30f0626071496a813293c74614716496b803a44f2479c2cd05b9233e37d820b24e122ce37d8664914703ec0f0485d898e378242bc45d1959208e1a387350d6a1f44451912a8fd3131c25f8ddc8fb3070c97a47d184364cb20ffd2b909221bec0ff447d88fa1f4411a82311e551f4678d823b1ea11f3e02c805b00be30420eac5f903a91af62e891a68d6f16dc2e1816e8ca70ddc2278d110731012602493048c17013c8db4327868e0b1c19345eb82fe05e468545919f8e19cc7a9453d834e03bc3d744cd899a3cd47d4822f1ec11336266823d04663d1a266cf21046e3c3a24ac5c50a5511b639585b310fd112e225817d02f2349a225cd1502fe3a7a0fec1fd19d106160c28cdc882b007c03b43499b0e05ec6d041fd9b4605ec6c441859afe05ec6cb415982b2060e35a86bb176105665d986b11769055635e8bb2822708d469e40e1a36205340a08e6a813700ac1e1409783fa098201fd37b039a1e042df803f0292025c31586251166121204bc03f01c24dec0c1803d0a1617cc09d809b0102044c3048c9d012e350c99e914f021205540d181d50fa21ec4091415598563094617805f09460bdc17d8c271842069c14e87d8812f03843c085f3182a3044251809703462ffc0aa8c1308d213544614155a44a12fc2c9879e812f00f407081d50f9e1f043cd809708ca11a460984bf0f3e15f42c9859117fd044e28f8569007e03849bd818301224c0401e85f30276026c08981cd01021e042df862711e6056460c8c111b3a06a402f84af03aa1f3c3e687c10f3621ac04b809508ca06145ff81550692301c1e68c0d05420a4c60e8f3f09763e021e6c1c1066601e21a4c29904ce30341ab8f3e84970be46f44185983205449a284950d6d05662b48781039a16fc31388f30a3e00fc070937b030600f42f9813b0136044c0408d43092a05640d181d50f9e1f343e0879b268a3e4c04b809504960d2402f886b030a32442bf8c96869332dc2bf8cb08497112c66084af196106161318321051a092c0c28c790afe31d20c2c261005a07f417f813482b303849bd8d43007e026c01e81830be6142c6188c25035207543e887b10246042418c813482ab12d43b981850db230241338c06822707343c085bf0ad6432c312933d0292305a04dc147007f07349bd81830f0216fc0ac862b0ad215ac1a4806f0b7e4dec0c181cd02b21e0431585690ad60d2431385f3007e0f345ee403f97ea32745f883f917f6128c02f80e10102350c99e914f271e20c4016801b005e04240d181d50f9e1f343e0879b10d6055420a809b012a119401f811307851056146826304964e221e6c5bf26f6060c0e681590f0218ac2b4856b0692189c2f980e1034a07543e7879b024a2fd464e8bf107f22fec9c1914d0cb6197c8d28be323562fa21a4c781039a189c3158c9d0a7e1734048930101c217cc4f189e906922fd45f884a3079a2f740d281d50fa620ec26b43cd993a2fc425180e11a86453c5ef8109034607543e787d30f8220ec0ab84d10afa11942348bf306a712fc3cf4349919e038404085f302820d240ea87cd0e6639e41e78f8f0542225c4358847096214f21a4c1a71cf105663c0937b0306024498081cd02b20d242df83530c4a15a44f3435382821824459814d1aed0d260e683530b7e18945fc85690ad6147c47989e317e214d45ee8d4317be25ac24a8bed13c9056626481cd01c24dec048930103061e041c985bf0be605646a187e90a7e15ac28f8609069236cc0ea83cd0fa21f345ee8bf91036215c2578535141e1784397857d218217ac44f8bf3104622743598414879b0d24200803700be350c1f680e1010207543e787cd0f36025413183cd028235e4257885d08da21aa1e6c40100be350c1f688f301c202041e68d6910d611b42668d7c88db13346bd43499a860fb44798bf1028235c20acc3ed11e60734070937b01224c040c187810b7e17cc30581a303aa1f3c3e0879b02b22fc401b8097012a1bc41a4862512d637e429f856b0bd611b46f943498c1205346fb415981c2060c2f985bf26f6182c0d181d50f9e209c0ac834906a7) (ReplayFast.packedGroup 6 0x203401a4d4b851e0a6c6708cf5020a12ec8b842f5897e33c201ac0fd054a089c83e874719aa04c466c906d19e600d4025804d195a338c17a8ce5229a339c6798ced080a04c466c80ef00b603f403d9115084a33a425183751e06206440d88131e420e6466f8d4b1b2145360988cd918c6258a182c3fb01d6128c02f82a51a86335c0418f150cda1a241eb8cf5103645341828ce5054206b43d4514d844a00b409a4f15854a49041158f1519b53ef60808fbc9a6312841bb844e808f011c1ba80ef0946017c41b883b10364d2c69883d719aa14b43368cf12486071c66f808503ce0a6c00a87af021241b409c4131826233cc671919919b608f48a6506b8eea33d220ac421082a41aa8c3c77519c930be6178ce0a2f708cc66d4e19846e3382098ce1919d204c489ed13d19b938662138e18a27b44f41178ddaa29b0d84670513da332336a89cc66d001e33b41598cf5225f036406a877519e217bc3088609222b33644b1c14319dd003e1558cdf010a0a9467082b319ea016c14680f1094e258c3d7400b8362016c17480090f521ecc3eb800f04390026004800b227143ce14682a5054e337467281e905d2262e10e87b5131541b60d281a719aa0c146725031847e33ca814c11725a540260808cd901fa3f9e0a08bc09f5333ac9b88ce89bff05046ff4f95894a41b27c9cbc11f0309046794c7983921b7463c85f09ed703f4670842719e608dc11e8cdd19c643e466d4f519ae2338279ac019011e02fc38b8ceb19e601dc21c8ced084e253c6744f2b8cda1c226e5c06101fa036a641cdcb19053c9e1fd83ff19da18246774f21810a0a643d44de58946128425284a719d233ac6788cf5011e4dc442e8de519c13c6e148829719c245ec66f4f1584623c3667182fb19b90e161c291f69e070f5c8f8866d0ce633d466e918925953bc607883ef106e35e24a7ce351de2253c6704ef19de233c4699921119ce03f407784a108fe41f4677801b1d7a20dc40d934b229e3352778cd33242203bc25085f909a220dc40d93470a5a11fc677494f894203bc02f8087135a253c67881a920d93b4e3848cf4929f253c0d281a319aa3a7e6a18cd6929f26b402f8087094203bc8a5882710d620cc4a780ef1b1e33ba721c0c5018e1c224a7c43b214e336c7358ce91c8617cc689807b19ce030c063894f11c539ae640868f1fcd390e25088331a26339c90883ef09a126b6146828f05220a5466f8cdd135a33d271ac3ef19ce01341f690de9c1b07dc0f782bc9c030d5c6714dff827233526feccdb1bd308f46704825818e03f46708de9084e20926f4c03107ca1a3c412c23d19e51df62578de919e104c60988cf505661a24113801d20fd04c64408ce101f641f407d8d1919ce04c425880610096336c1178cdd0efa01ec67783ed087234c46768819103603c4884883709a6135c6c885f519e206f425f934923e6337a098cdfd0a6214d40988cef19e211fc25c8ce1104a33b26feccd50372461a098c0fb0a6214d46778cf1026210ec30691c7210615cc2e391829bb73384440c36119c520e607884d6904b18a43be8cf28bab20e466e81ef01e2209441988811036217c258805f07f6135c2ea866d248648ec66f82b1247a33940d88cd50452203617d8ce28bab0fec258888722c20f644068ceb0baa376c67847eb85361faa6fcc2f519c537de1bc837719d2339c20d807c9be708dc117823519e6336c5e08839085a33b241cc29f0cee12c4078862919e608d45e090a7233233bc66c8d8f1072217c3814de98952128c6758ced011e462a1c7c38f19c5379634d868719ba378611b8cf29bb7128c6f08881104a206c41983d726a20dcc1ba84651bb6339a6f0c29509461c0a6edc62919e60d4c2c9858f19ae327c0d681ab19b6339466a8fe7060a3402406c37919d60dd4673800d06e618a4679829501e2128c02f87af0f5a1e9441d880d22a21194381866d0cee33746ed8cf106a6163c64f8cdb23e6490c66f4ddb81e2135c2fa88ad0eea33bc66c8ce502620ac46eacbc12476355e11d8cda8c530a5407884a300be0fe41208237047a2f046718cdd19b6466487c8cd919ca069c6ab91f1001a1ebc40686289aaf0a5440f885f0c5134060d081368fb71f6c6798c2f8466465466d47db9ae20fb46998ce7084e10e46748d570cee0dd43ed8d3319ce03f4042829f00ba19dc45284b106ea0b948048cd919c63404672807b07da10e41eb8c2f19d937463ba8cf09b9b1a1492e4dbb88321e0a6dbc0a1033d36ce6d98cab07f640526d9c3ef07ea33126b1c55f0aca2da267ec24104763cea67ccef1187205147114269828a052c0a68d6284cb33e4134826519f933e667c82671c69368e94793649b2f17242494d93a05232326c8cd911bfa11ac6764d9188de119c6754d8f894617ec1fb84d69b13007c1f24d879afe134a6c2c4671af235fe6e888349afb0b944524d7988ce4da26a3d13f09a534d692192410511004600883d4989f313c79a8f6104623262627cd35047208cc6274d359e1e08fc62e4bcd9db638f40a08c5c97930cf40e083368227044c69a8bcd046e2f2269ac239048234d2089cd4702262f6a6b0d2b125852eee5dd8f27188d3456631847c98b73b4c11c8c32986b08fc1198c34989b13e47ca8582989317b492380da97cb3c545f28bfb046a371a0b6c11b02d9))) (q (q (ReplayFast.packedGroup 6 0xddc6bf88b09d3f1b2c0ac8cf293170a7c29a8677131522b625384b1095a33b46748ceb011e222233fc4a705421ea229ecce5036233540d68e9e860b0684099404799d20fb4182866d0cde19dc6798cdd087649046778cdb008e22b2182cce906ea128c1f683d7103620dc456430399ce33a41ba84a300be023c1f68c2f034212fc33f8cf511023364181806101fa372c8b89177054e337466f8ce50cee069c6188f208607023c25f867f19ea220466c8ce919ce0fb426481a117821104182866d0cee337492082a522e2184c02a924318ae089c0168031201246dc1818cd4860b0dd4251805f07ae05044108ce319aa0c1499e8d4319ba0bdc66b829f19ca020c29e467f897e33a467384c903420aa46e584410cfe2f4e4408cd88cff068425f82a91b962f045e9814119aa018c8a7933d003600bc08c867f25892f4e01d83750946017c61786dd1ab6337c6728085034e0a648a5814119aa3c548a78cdd02122f4a89ecc2f099233ac6c884a109a1334e26281a10552372c00c871719a633ca88ec66d0ce633cc21d90709e5710e4082807a9e1b0aa488e442d845e08dc66d842d19e539ae0a68cd91cd633744408ed39be63382735c37509620fc433683d71036017c29f8def19c203a411d8cdb241e43e417d8ce526f234047908cde9bdf05346edc36119b1004600881b51afb3804672401187f630bc258805f053602143d587af213620846ed8d7d0cee337462b82e51e2a335429a8011214935f6042829b0962376c02f8c2f0f5a43d43d7882107f6068492e8cd51e2a33746be81369bb7017c61787ad21ea1ebc41083fb034219b4443925d0026335409b82e5043a3c326b7c29b049d0c763368d6f19ba0a9462b82c31a6a1bec365831d19c535be336867723ba33d2247c0ff00f50df673590a719b50b9e0d0828d052a372c67042bd846608dc66d87a719c1088687a8968838b050c66c41a19ade33641108bc1034233940e282e719a906861108bc11ade33640d08ce901ae030c1738cd5057a071c2478cf085cf068467482e712c508861108cdd06fa0684674927119ea1a1c671928f084641c26b7c22119ba44f45e082351bb530be07580ef25610df611c8cf283430df4676822119ba01740d080d701aa128c6178cd5038a06fc0e381b919ca335c6788cd9053a020c07787a910363b4c5e083fb1bde35bc2968cef22aa33d479583d704720dd4679842f19cd45567699271178135be1108cdd185e33540e28ce5053a06840df8cd701060df467681b919b203bc02e8ed317820fec25187a9103635bc8aa8677257233d28aac3d7046208e41ba8cdb19c633cc8aa8ce6a573035c06a8f2a9bdf088466e8c2f19aa0714672829d034206fc66b808306fa33b40dc8cd901de01747698bc107f6128c3d4881b01ae03546f74ed39da64ae2961c3ef1bd93b4e1be8ced094630bc66a81bf19ae020c0d0822119ba01740dc8cd901de0714672829d0f52206c0e38cf101ae03541f690fb19de14b46f7c3d91bde19b47694d6f985e33540e38cf1038a123c6724c2f86fa33b4251822119ba01740d08c2f19de4b0c66c80ef1ade14d467881c90386339466b829d01061ea440d814117824ae487dc3ed087610c467990fb19cd35be1be8ced2586336407784a30442337402e81a1018605045e092e119ca070466b80831ade4bd43d4881b07b20fb403d52f59ade0df467692c319b24b8467281c919e217e425180ef02822f046178cef0442337414f8297052233d466f8ce125ea0fb421883d919ce206c41b84d10dba364297ad2c319b205046b88bc09adf4b0c66c8141178230bc677822119ba030c6b752e186fa33b49618cd9094603bc0a08bc1185e33bc1108cdd01860a740058d6f8ce635bc67952c386fa33b4251822119ba44f40db81bd03762f0466b8cf119ca03ac29a88a6985f0df467684a304423374298814319b244f40db81bb1782335c67280eb114d0df61108cdd06fa2f049618cf3185e4b0c679822125a708dc66e52c386fa2f0421c92b9818601ea1bec22119ba4ae46799271251e33d46d884352726035c06184f120f61bf41be52b9844208e466e52b382823352076c0ed01d24ac666c8131178147ee6fc8ce4a3131a3c11342e781ae030c15ec42505ce01da110c22119aa030c06a82bd178241f400e880d04490af61108cd501aa49c467a8ce3057a0bec637422181aa46241728221178249c40a0806f19ea336415e81b7037a07bc91d91fb19e24acc3368ce9214a14d425787b910420f628c4c0c301aa089400e81ef20fa2f0493882bd19e908868c4813119b2030c110814300f610ec677422184420494679803519c208f48828cdaa313030c06a9189044d34662588cf4857b336c11f823b19e60af4670448f99de030c06a928f178204c466c907d0286007466a8ce3091e337417d8224891f33bc9478bc1026233640a18cd5037e335c061907d0096336c14e848f046633ca247c14d17823464673807b084e10e46748ced01de123a947ccef241e05340dc8cd8a4e349c40a08cd5038a33940e38dd0a4e333640dd8ce5037a374292ec53507b10af6061868920f6490c15e523d978248961208ce0a40709d416151f785ca08928f8cced020a471e11d8ce0a36f163c61151b1a0fa2f028d5c69b231713141f5514d838a04e2781c1f726f2) (ReplayFast.packedGroup 6 0x56c2be8c22854305444068ce900da008401381a10d5637dc1598693093e128c15080da8d2701b440681510d5637dc159869d0d2633540d5808319d2016c05d8109005e006c0108027005a06843d5909b111e429467884c70be2141c96282249bef4c1c68b869f0e3e047a4bdc4b719d920360368cd5101a25ec66e8ce305d233949408df71a9525ee6fb8bc112f62034172802d0d1e3b249128cf29bef25ec336880d05ca01b466a802d026233640d28f6b19ca0ba466e8df7044a10840078cec9ed737dc4bd8021004e06841f084271ed633cc06d82a705624b4c6704df78036437a6f2c06d19aa008401381a11bc925ee017897b07d537967c1810519ca45c41748cdc92f72034172806d005e00b406c822d19ba0f9c66a8df71bca2f02406c06d19aa016c05d8109005e203424f84c3097a12dc6788ceb19da06cc0438c2f0f5e1ecc41d852f19de25ec1f383ed082e35e4673497b901a130c678806d19aa127c0d984b719da30bc08480bb097a33ac04387b30a5e33bc02d87af10761eb487a80c7003619b41f08077178205046718cd9221a33cc347875b19ba15e42bb8969046218542818cdf046a336c294897b19c144362089174901b00bc40683e2838b04c40e24de5847233cc211920e901b01b466a80211bee2f049078141083a108c66c8ced19e6379440692249bef04c42129114901b01b466a805b017600bc6fb82a5054e0a8c66e8ce519be06c4042880d0f5230bc67683e3083a10849078bc08f6b1ed44b44df780da335401080270342370e06d8dcb0202360e5e08d598282336245cc2a5111f00b48fb480d8fae44344b447c585ca08a217fc7c510160ba4803406d85fe01b467a82b319ba006c06282a919c21a5611a91b080db1a5417f811519ae020c08c81170176223c67082a3054a337c66e88b900da1f6c5e0823919e6203484b8ce8901b337402e84b12296039c5e9406d91720bfc4478ce1054a337402e811519ae0a8c66f8695010602ec406914b0fb601b45e048b9822a335c17f888f19c20a9c67282a319be0c941528cdd03d202ec8848252911f223c66e88b9178200b408b8119048233cc67182fb04521a346c148b985fe031488c488f85fe031400d82351be608dc5e08ce9111e33ca34ac2ff01b2045466b8021004e068c0d68cd919ca04c46f382b11b862f0217fc0271ab20bfc672869519ba046408b802f235633cc6fb8ce91172109c9474df785fe339434a8cdd1bee477467a4df7804e1a5466e8d59235633cc08c81171b9a1c226acc2ff19ca1a5466e805d022a335c04180bb093e48f46ac8ce923ba33d426384c119e233ac0d7857f06f244f43d74d598d2a337491e849f018e0bfc672805d022a335c04180bb098612f42628cf119d633d40d7857f0f5e20bc6ac8df7251f2f0411a8fa8a5030d5c670523d85fe339434a8cdd185e1a746768cf5096e33a48eecdf31f53380467041eb893e131426384c119d233c40f58cea85ff1a5466e805d022a335c04180bb035a0bfc34e8fa9093e131426384c10f5e33a46788ceb105e07aa7d4c2ff0d2a337408c8117004e3ea46e68cf32357068411b823919c2372c5e04fa98e120bfa6e8cce11a9708d45e0469d8042009c0d080dd185e036c25d8cec85ff008401381a119ea0bfc06e8c2f01b633b425c8dd085ff33d434e8dd1101a00bc8c08ce919c64cf434a8cdd0cee017408a8cd7010602ec0d687ad21ea046408b801b05ca0bfc4b4821d0e4a337c0f28df319b633843198be72431203625884ad1f511a760d0869d0e8e04da34ec119022e18e43924695901a4772184c6950d3a1c9205dc28d005a0c2405d8224854333b408280ff247902ee1508cf5235633a418480bb0212009c0d082e505aa4a0433686890e0a1b6c67981190a0e33542f88cf1214a380c3dc8ceb10421b7492e8cdf07f2352c676528186120a34938c02d044d0a86184828d005a0894150928119c946ae184927123f60c2401782a1235633d2940cdf9061149c6184828d23bb00b41124997932e33aa84ec12d213a4d1a8dbc3fb1c6a2f028aac2270db71a4c98144518be233c2184ccdd052e337c14e8ce50db60ccc184829f19ea06842288cf118f331e428385f088a3337414b8cdf053e33d436e8ceb053a339436d833319ae0c841488ce10342009c14683091b962f040108de719b23c6c67680bb021215fc4cb87c7105e114c2288379242233a4445814d19dd1b6e66e829119c20684013828d06120a74672802101b60a5c66f802d0582395a184ccdd052e337c1488ce1053a339414f8cf5051a06848aa835506ba0b5466c83570db64b54184938119a9455614f8cf5098233ac2628ce906f2131c678829719be0a7467280bb02120c841998cd70afe265c3e3913d905e114a78dc29f19ea068425d8f1a9a97352c14b8cdca01306d468082f719c90e3e0d981af036a335466b838f19c91a0602c80670bea14fc2528c2f034221ac41988b1227a483c232808f070e12f430f857d07d6402409b86810036141c962500980b217d461781a1250214bc78ac13319a935fe25384c919d6364489e83771afd07ee01883eb26e2462c1f38ceb19ea3c5466e81f703f61ba278ac087098633c41f6849f185e017414f8f1519e608e45e0813119b23e560d48f949e2b108c213841919de2f0467392110bea)) (q (ReplayFast.packedGroup 6 0xaac66f808501760a9467080ed00da335402d82b119ca06c43d7882f02b603640d085f082b7003c66b880d19d215f42c988ab19d500d60048cf1001e335c08e811b00da335405d81090042009c01681a1001a0a8401a8cf50db606ac263822d01b60b943d981a519b2077c2f740358542056c4068ce900da3354084802d006a2f041fd92710cda0f6440e909b044a0b944b391fa8543056c0048cf1001e335c4068ce900da335405d802d0a6233bc094830719ea00d45e0814119b218341508ceb08a622d2183c00f19ae047408d802d22a900d60078cd7023a2034674806d005e006c0108027005a089411392c50d0633cc01a862919c10a8625f8bfe82b70024678806d19aa008401381a119da38a425c8cd901b603fc7f3400d8042009c0d080dd185e036c25c8cec801300b40048cdd02b60ac48fb800919ba056c158806d19aa06cc4068ce90a6a003c66b811d023602ec084802d214a1ee441082a10f660214043800d19be33ac1ed866d045a1b7c1838724854300b4150415b801233740168ce502b60c940768ce1054a0a8615084538cda089a192cce5101a33a4084806d19aa056c0d9853501761ecc0d5906a82b7002466e82e500da33540d9802d045244e4112400980da335400482e90d3a3392004c15b19c22034674832519ea19dc229806d19aa06cc29a80bb02120a8400487b28d3b056c7d44453901a33a40368cd502120a8c1538cdf19ca0ba43da90a4864b056c670806d19aa06cc4068ce90a6a02ec08482a90d3a06ac3d9832505d2114666c834b86ba3392192c15b19c20aa434e806d19aa06cc4068ce90a6a02ec08487b30d264e020adc06d19aa06cc4068ce900b602ec00d80ed046a2f040988cd902b633d40d587af0286208417fccef03d743ec86f41ab810a021c66f86dd19d5056e4068df319d1003e4068ce900da335402d80bb010606ac0078cdd0696338419280ed0cda056c6788535095e1ebc410925d07b60fb41ba8ce7046a4bac5e0415b83d633941a58ce105fe003c66e880d19d2114c0f58ce5004e0d2c67082ff00420684076877d01b601b466a81ab0106016c05d810922961f043c982e506aa0c84228815a8f27020c0078cdd00da33540d5834b19c203b41178cdb101a33a405d81090f6614c411a823719de1e365e090a719e507ae1a58ce1001e33740368cd505d207aa1a5c34b19ea01b466a8021004e0684154869d1b861df61a58cf500da33540d58083101a33a402d80bb093e130426384bb0f5e33ac6788ced10421df2192c34b19ea01b466a81ab01062034674805b01763384076878d0f5e208419284c1098e12ec6758cf119da1df61bc8535236e0f52192cce100da33540078cdd064a0ba467282e505fe0544017801b0042009c0d0877d00da33540d08151069633d467082ff064a0b940078cdd05d233943c98cf101da06ac05d808300b61e348a587c1021206841aa86dd0642265a3c9c027004200bc00d835523aa31e419e478d80da33540078cdd064a0ba467282e519c20bfc1a58cf502a22034674802f0036008401381a1095233ac36e877d86aa47543c9432599c20bfc0078cdd101a33a40f58ce5064a114e3be8d4a864b33840f58ce501da0d2c67a806d19aa06ac041880d19d202ec08487b30a6a356c67841eb85fe03b41a58cf5001e33740368cd50356020c4068ce900b602ec010802703420c948a588a70f56209c29a8cdf19e207ac06d86dd19d60de422984518afa4682192c80d19d2008401381a1093e128c06d8ced01fe352a17fc0ed069633d40078cdd00da33540d5880d19d204240d080d9056a0abc6728cdf05d20c9417f87ab02b612bc2be84508697003c66e880d19d23b4c3c680d9101a33a40078cdd0cee01b466a81ab0212068415182a719be33940f490f3064a0ba44c58531114a0d2c6788cef0faa30bc3e08ced1976056a3c6c80d19d2003c66e867700da33543e280ed05421e3467047c5901a33a40078cdd1da601b466a800f19ba0d2c3c6cce30d270ba41ab8ce48c1f4584675434b901a33a4258806d19aa06ac05d808300b61ebc41087ad21ea003c66e8677043a37cc00981e519c20f5c66d83ed00de1e9c5e042a1901a33a40368cd50212008401381a101ba30bc06d8ced097212d46788e0319d5003e016800f054203b43078ce08543054400782a1005a0d2c15582b119be33943e287aa8697003c93842a1901a33a40368021004e00b40d0849f096212bc67a8cf1056608b406d82d5023e141c8d0400f805a003c1588df90449003e0368151260e00b41508cf3001e30bc0768ced19c23b2479582d506222f041b080e719b1003e3368ce5054233cc34186890d2620346748cf5096201b40a8930719aa06ac041805b01760424017801b0042009c01681a10f5e1ecc41085350a6233c4677800f069633848c68ec908fe33b416a92c506222f0481f875b22c215dc675842f06050d2e0368cd50cda33941508cf30d1233d43418693101a33a4258800f005a1eac66f834b06420984131880d19d212c40368cd50356020c02d80bb0f190d2e0368cd5010606ac05d805b06951eae0368cd5010606ac05d805b0f5a202c803400f8356003c8978cec8d2720346748cf5096201b466a81ab0106016c05d8109005e00b417288b919c203b411293792296036466f87c1064a) (q (ReplayFast.packedGroup 6 0x339c1f9837507ae208402f813119b2490c66f829b057a41b43d780ed19c249040f342bd825a33cc62b8c451bf9087603e8ce9096204b4679804719da436c67383f306ea0f5c40d805f0dfe1c5c0988cd900c200240d086a3043a012c0f780330c761a7c33a874719aa43849bc90e3034a338466f8ce501da3c8210ec6ff025a01f43518cf319b6079c7818de883cf04b4679804719da436c66d807d19d212c467383f306ea0f5c40c910901fe337c6fe81e7054a071616182631add011e03e8ce9025a33cc3148ce11ae20714677807d19d204b4679862919c20fe4617813119b210c46738609008e206c6788837060608720e2c1c5135601f4674812d19e60fe461784b100be1c5c0988cd91b1e20dc41d881b07ae0f641bc852d0a6233ac6788cd50d2a12fc17387ae838b01f4674812d19e618a467080fd07f230bc25886ff0e2e04c466c81a10d4645c40e282bd19ce10c46778d8f106e206c1eb83d906f214b417ac2f519d50af603e8ce90dfe04b435181c519e61c5c0d0862919c203f48b883f9185e04c466c8609008e206c6788837097e08766bc8cea838b04b467986291ea101f60968cf3038a031c25b84bd19da33ac10e8ce1057a0f843d3807d19ce0e6c9088fff195a101458542bd838a04b467984b719da04c466c84c319e217e45d58623084a0af48f78cdc843b071415c80c701b204b46798237047a337466d834b07c2467a0e2c12d19e61c5c0308009038a338411b823d19ba336c671804b03de00cc1c482db061249d20e2c12d19e61c5c173813119b201840d080fd22ee372c8b88cdf054e337404281e90fb6339402e82bd19aa069c21082e919da087461787d70cfd04b60968cf5038a33a42138783003e437a0e2c12d19ea1b7c67089ad091e33b4617813119b20c1466a81a500b6128c0a18cef08764e0497590a719ce336c0e287a9103610b4304911d19b907160428cdf045e33743449242825b1b7c670813119b20c1466a81c512c633a42478ced09ba04b20e2c427038a021c3be41c5884e1b7c670830519aa1d6467881c506fa33ba3acc48f19da30bc253830519aa016c36f8ce1135a04c466c81a5084e17e43c787590efb1f946754759891e33b497592108dbf04c466c8f350eb21b7c67a4759891e33b40988cd90342334c34e8ce9129e33aa36fcd711a66339c2478ced026233642138ce9008e253c678830319d5123e21c848e8d3b13041548dca860b0024182469599b206840d481a319e2335c25f8c831189182625183ef21b1137621d84a308fe01ec86f842d19c2031400e881f052a089c42f84538cda1c0a216c4a300f6344c86f80c519ce00741f78375044e19b41eb43db8262336425184c719e238d42fc88388697338411381ef064b08f466d4307a482336c81882ff83f64622116c4c3045a0faa150cc2f05620aac1598ce519be33d40d880850cfd08b61168cef081e30bc1b9837f070e339c67584a11b0908b62618c8107d6108c0158cf3244a06848b88c5702023364110cce305f64aca0f5c12d03cb311417d920e835718cc33440b9835603fc5e080b919c233cc25d920b018a1a2438441ab8172338467984bb0342056c66e8235085a2f020adc2b30d12256205dc37f1b7502e667984bb020a0aa403684ed0026338c08291a50dfa0b0a036cf2b178210d401accef1bde338a010c23119b5004e27685c109e1003e37b828a801b041478640098342009c010802f101a33a40078cd70012127c25884af0952128c67a8cf119d633b42c984630eb2137427082b305523374670848f1a95002e676920501fe360a004c00b19ea00d466e800919e20084013800d19b204c442e8dd0801b02e40058cf503560024678800d006a33744068ce900da335402d80bb003606940a087a91782050c40d82fe801701b466a801b02b633840058cd9028242a45e0400b81720024678815b19c2004c0368cd5006a337400680bb101a33a433b800b0695056e4068ce9006a04b66f98cdc8173004c01a8cdd101a33a40368cd5017602e40ad8cf50cee002c67282a71da502e606c8013006a33740048cf1101a33a40368cd5021202e461780ed19da33846f282a9054604b467a8cdf0f6e19dc110415b802600d466e806d19aa02ec08482b5055e339466f81b105d2457a009c03519ba0024678880d19d201b466a81a10a6233bc0098c2f01da00346768ce101b218246f282a9054617a467a8cdf0cee25a4846815a802701b466a803519ba004c0d281b119b233940988bc1046a0d74670401380da335401a8cdd19c6004c672880d19d214c46779281045e08d411b878d19b5004e4068ce900da33542988cef006a33740048cf100b602ec174822d054233d40d584c70f52452c40d801307a200d466e880d19d201b466a805b0212006c10a878500d607ac5e0401380da335405d805b0f521f5c40d803519ba20346748027043a46ac00981e519e60f5c66d806f214e2f02150c22d006a33740048cf1001e335c4068ce900da335402d80bb004219dc15087a910361f5c6f9821d19c2004c0f291a907ae336c67683fb232a2f02150c00919e2003c66b8021004e06840438ceb097e164c8d080da845b08b467080c5006a337400d8694845b00d466e880d19d201b466a805b01760aa41518cf519be19dc04290ed12d100d60048cf1006a) (ReplayFast.packedGroup 6 0x11c5e0802119d2128c036866d0d1233d414a823b19b61754381406d8022011c6ea40218d1e0bfa008c0471782338403b8cf3002201b4676802119ba0a943478306804301b46768ce10022019c0d0815b0042129c2508cf519d60aa404780da804307140ad807d19be0a5c04280471782338c0368ced185e33840088067004201640d087a90fae25a417280e719ea0aa406d890706ae478a073cce1004201f466f829700da33b46178047178201640e280850f521f5c4b487ad22a207a407382a704a60d1c67241c599c633841ab853c82b701f466f81e9052e011c5e08ce300da33b46178ce10022016406c849f098613146788cf501ce40240d98cd481cf02143d69151038901f60238bc104620af2036cce1034201dc6798011096e01f40368cdc80fb0a94347895880db01dc6798011096e107c0ad80b919ea0684033917719be0a6c0098deb08ca00840f482c3054e01f46728477090e33ac67384ad06ee113c414882d0fae45448b289688023008403b8cf319d2004407380b919ea01b4276801303ce11942588047178201f423b848719d6339c1fa844f22f20f5a0f3c37906ea33ac0968ce682b713b400984f10dfa3ab2096c42b0995039e0088ce90042068467680e719d604b466f808d22ee45c466e806319aa011c5e0815b116a0a746be415b834a06c4228412d99d200840238bc119da039c6759161103e43d40ad8cdd052e25a409688b505ca340466a415b8492039c008807719e60684309815b0dd1039e67680110342023c8b88cdd19d200840738cf50552036c0318cd5025a1b7466f412d8946011c5e08c2f00b2338c1ab8ce50a7a0ba479087d712d1039e2518047178230bc02c8009034208c466d8ce306c20d5c66c8ce5034e087466f8f210fae22941728dfe802333a4096916b093e008403b80471782079c66e888119b2039c1818ced002233d426384c1047a33c4675881b010e385c6be4011808e2f0414f823119b6338c13a835719be14f400888b505e90c0e0238bc111023364073849f01b2034c0668059001206848c684b51e3633c467581a9010e1ea440d889d1e2908f60238bc1017213043078cec83cf45ac3b881e7026304c45e941e7a6f243841444131808e08845e0412d81b20b0c0238bc100fa09fc66d823119ba338c1b08cd904423834764407da34a338a01ac4c9095a00ec2038d910ca6190c366402180fa3374336807719e6008483d82c319ea036433b8ce922fe339c01a86cd07ca46e41b98ceb025a33b46f580130df2126a096c4ad008e2f0461784071b0900d603b8cf3008e2f042118034804301f466e866d00ee33cc0d082bf026233b4096802119d2019c0f38cdf010a0a5c0fd8cf10986036c01583ea83f71064673842319de0fb40238bc1071e1a020f3c07719e6106403380470012068413a917700aa0f740fd9092804301dc03e8cdd057e04c4676826319e6011c5e084a3063a079c66f82750041079e6788c2f008e2f0402c8085052e07a47008ce5036a40143d6412d80ee01f466e82bf0cda33cc0238bc10d9a04b4674867719ea08c466d827520d2130405a412d8cda068409684c303ce131467a41e799e238048c3412d80ce04b406d41318cda33cc0d080b919ea19dc67484b71112107c096c02b07c901f6336807719e60a94920924318ae01f467682c305121bec3668e9f086a432a03ec66d00ee33cc9218cdf034204b467a82a512b201f467480471782004418e8cf0825b41ec37b8d3480fb0a940238bc1060e25ea03bc047178208e411f8cdd19b6338c87082211bb5011e0f3866d047a011c0988ce0808f08f40238cf5025a33cc38b8061034201f467684bb00ed01f611e81e70cda01f4674804719ea04b4679871700c2068425183f906120acc06d84c107b633ac41b8379186108f60f3866d00fa33a40238cf5025a33cc38b80610012031407e80ff19c233b425183f90606337434c823d19b6338c0258c6f03de0bcc01986db070a0dcc1c68ce707ae33ac40d8ef0860704b467980c7018a1c5c8d541e7825a33cc38b81e719ba0c0c06280c723550c2666e812d1bc10c0e03e8ce9025a33cc0f38cdd0ce63864098c07d19d2011c67a812d19e61c5c0988cd900c2068400682a90d3a33b406d8ceb185e128c1fc84c706f233c41eb85f9103620dc268921105cf013483e41e7808e33d415992cb2476007466d907d025a33cc07e8de880fb04b4679804719ea334c670832503ce04b4679804719ea334c670807d018a48ec96941e7825a33cc0238cf519a6338434d92d280fb011c67a8cd319c213140968cf30e2e01840d0807781b60acc9694047825a33cc38b80610012011c33686710cde3374674807d19da30bc25381e719b6012c0f7923b006603141b9837f070e01dc6738ceb07da36120f3c12d19e6011c3378ce90ce2337433681e7018a209411341e7825a33cc023866d0cde33a403e8ced0ce2337438b813119b2068403b83ed083610946738cef0bf635fc25e91711bd101de03b91ef1b1101f607f8414808f04b467981e719ba45ec0238ced00fa33a4258812d19e6436c67383f306ea0f5c40f90f503ce337417380ff1be6338410e8cdf0fb6338c3498cd485cf03fc0968cf312d208dc1198cdf057b338466d821d8546480a0f3c21d135601f467484b1025a33cc0238ced21b6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1ace157870884db2c3c9368b110aa22d72132c26d04ca33ea357d3790d5b08ac15883368d3f0a9c16180c323bd1a7637a90628d371bcc0d54699858e223234ac62d0e1a23ec37146938aca3e3a347c54b1c811a362a081ea8d031a040cf46838be205941aa46818b7a170c5eb467f8d124daa33ad0cf11762004427927d0651199e1a18341149518f60338eba87931cac1e4463b9ba648245fb4629995211a46534613918e39ea136c09104ca38cc1368e4c8c1f0e2c1f145d5805a00c4599866b0789165625591468ae3013c0ce453d8dee4732298c2c923ea18f2289cf3704160882270c2df1cd21376167813489970b1489a44bd8416123e3b892cd035511c6283850520cd011e02384710d721acc5d844718d5e2eca229c6f5215911460188261055e0c2a216c5571dd91056199824c87e700b400d821087d7012c86f43e58682312a1edc6f704ae0a221ecc20f223508fe1ec823f18b60f6c2fc8ee487b73c6411c8c54847f30d411f823318d217e463243d987b23b5c79e85f91e710f661ec83db04623b7c2fc8f7c87b7311c2fc8cd087b33a747bb43d79a4a199a1c7c39503d90e163a9814f0f7622821bec20922350d2e2d981211f210c9626783030abe15945ae431d8abe2daa184c08f097e487a183c5cf247d0c0e2678303170d0c1627090788607133c2ac8b6285ff39a46ef813d19250bf65be85d317290bee5bf8b9685eb17445d542f3836e228a15ecc95057a35b40a58c0a857b051409f8bea8557427c2f742a5a5961b8a150cdb3080e32d214dc6390c661b22148cd43062109d62618d3881c3038467c42538e8e47b483b9336847b0d0c3788470845b0d0c37880930b6a1fba113c3ab0929088637d8668843f13f4945421d868e0b1c09585531b3d07ee2a281ea83ef1c7438d926705c20e4c91041eb89ee0e542d8851283cf006c5b741e58dee095c37341c5a0b6446a0d8c45d22cd068610482e082b703e405741318dfa23f2096c4a5036a21aa076c2b5244d039e0308431258102e6709817b19fd01f63b7819e80ef03bc8b74047964e1ab4597403580a236a2010c70909821b9a008c45700171bd46ee40098012002c66e8291053a35f4670400b801200d4672829300163382004c021001201dc6748011018e031405f81a1020a22b46768cf500fa33748d58cf30d0e41a2010c009004233740238dd0804300440238bc10042336c8f8807d80ee33a40238bc1094a129c6788cf50d3608b203bc30519aa004402384a300f900860f78011018a011c5e08227004233841208cf317961a2468c8ce88043004406281a1020a22b46768cf509461a6c67440098012008466e80359bf20c1466a8011008e2f048718cdb047602e2004c30519aa00440238bc1001202e2005c04717820044182807719a900260048047178208ec11a800b19b607bc66e400b802203140238bc1046a089466e400999ca008466e800b006a339c004808519be07dc0438ceb002203049aa8cdb008e2f0409891c6806b0c1466a8011008e2f0401a80b999c201de0808d58806b002c0418cd7010e33ac0428cdf060a33540088047178201dc01a8817002203140238bc1048208ec679924319b62f2c05c4035808e2f042038011018e20cc1208cf32486338c341874705e61c949a8859508ca4b7a005c30519aa06c400880dd018a011c5e080590f52206c0058131006a33846738241047633cc66d8bcb247602e6674866d0c11002e1828cd50016004203ecbc100ef48146ac4035808e2f0400880c1017e00240988ce119c60bcc17e8d5703de0e12010c30519aa00440238bc1028233640808db0802300440108cdd008e352a010c011008e2f04010828d056633d403b8ced094e00d4674823b19b6175422980471782004401082b319ea01dc676803519d208ec66d862919e601f4671907103c900d603e807719da00841598cf501b2011c5e080b9269e1a3c67391b9006a33aa05cc011008e3e4a03ec04717820044010828d0556337c11d8cdb03de01dc676808501960194004824119e6338c0738ce9017201f4346806c81cf011c5e0868f03f608b467840b999ce011c5e0801119c600841598cf507da08ec66d807719da129c06c805907960dd421f80b9188a088417d8cd919aa0a8440d83d50a6a36d467840b9808e2f0402c8009034219b4443813310360a8466a407780420acc67a8011008e2f0403b823b19b609046798ce3083e10d42158ce919de339c73581ea80ef00440238bc11f0201dc7668ce880fb01940238bc1001208ec66d8ce303de311417e806c80ef011c5e08077002201f46228d5680fb011c5e0807700420acc67a80110442336411d8cdb19c607ac3ad861b0af101de01082b319ea0aac66f80850562339414680d901960194008868d043e01f4675812d19ce0dd403b407d99ea337c042837900ef19b425880ed008e2f0402c8009034208ec66d8ce300da339c1fa83d7103604cc3d481b119a901b616d83848043019400880ed008e2f0402c81a1004233b43fa8ceb010e01b467484a906f2090411d8cf30172336c6718cf5247643e463782fb05e60bf414a866d0d06339466a872503621ea440d83d7113a0fb41ff83f519e233bc6738f270eb615c2036c02119da01940d084b701b600ac38b8cf30d1e107c78040218022011c5e08f810022) (ReplayFast.packedGroup 6 0x11bc46944fb91421eec44c883f0be6019c031895d19de236467884fb1cca0ba464a4cf1824e39b40d4814e91b3018c03081211b3a077446c44fb8be613ec6f14c959d8a32541ae8e9899df019c032806300c238f47ab8c5d1ebe049c09e84fb895e13ea676c06300c20af2656c27f0421237e2e187730182019400b93011a0a02cc1418d1483d732b446f81eb11a533ae2a3926098f71c8c5e3494b91d624844b98547128f018c09581211aed1df638188eb00c631ec4b981210ef9234e4a3894b0cca234a674c5b92305339e27f8ce58bd2338e9938daa99c349dc6e94cdf80c601842424cdd80ca018c9038e5a99b7018c030813b028e306a66ccbbb02fe044a66bc06300c2322409e8e5e90b7043c66b41238aea142c09145178afa118a27dc9a70bc2216c40d8ded07aa13ec28b4cd78afa055a66ac7230a51334e059819699a3018c0308269180204fc5f04cc98dee1dca65dc54b0f691f1637687c499730b2c9484cad8abe154c4ae4c7198e2430445088691222232429a90d49953235c9334ca780c601846c94c9580ce01940318c9499331d0c3b04c95a6fa39ca63dc5bf18f5320e0328061253531e6229871f1f3508ee11d8c669783059463c8fef1782488a63cc723118e0cd612f833c812f1c9419a809698e31ccc39a891098d30cfc1a089c487f30fe4664901720491a96390871d0e461a949398d169657014c61f4a2d81b20d521fccb2b07f232e24e3ca2d0686271a632c6f9076e17146954c5b875a27923aec6c7076215b43ae876d0ede46fa62ac5c70a55313638c871b0ada3e62332c5b30242145231bc63703de1992621ce6f0282326261acc3502fa05ec6d34c35801205e46964c31811638fa617c5b70b7e1422611c5431ff905560aa86bb0d7e2ca20aac155165d2fd6237804107de0dd43048bf5073130862c784bf25bd2ffe8d0862285f7176c17d4bf98a6a42725fbc7290e562dd204cc4a108d2134489f809897d715a42df852a97af40fc29444b186ea017c25890fc93d71c94463c5070a0a00ca309c8c70c26340c2378e8a860b1bf418247ef93d627dc4f68bcf0fdd135e25384d697a718cc47e86b8979707942608ef8978311848ea4b9583a227825becba70ba62e2a14bc1e9052e093a155c0c705552dae7a78cd096bb1bdc32082550dc525064a08c8a918b23144fa85af16992d563939130966705ac593c507023d0cc64128e390bb90c56041831482db0704198816c962f030c06b84f0961f42cc9188f9a808f011c3648ffc86e7400c7f48f6085ff3edc2d985b113ed049631f84610dd100561a18a3e800b129c74140039bbe049497282ff1b4a3b0c0868083219a0b8c16f9249059e000c7d29137243243846a68f871eb607a402e800522ba04e2002c03d059e018c1318209259e0dcc00a879d1b322c3a001c2df059e0bfc8668003229a3f2a001c2df059e0b8c8668ddf024a4b9417f8da51d862c5c0028d4d02fa000c7c39377242d2c5e16f82cf05c6433417f8ddf041204e406181b920fa2c9c77742ff85fe0b8a588c78106d50bfe588919905fd0016092804f000a02ba588cddf1cd204ec77741259bbe2c5c7778125027639a2092c125162e4b948cd8b11032d2c9e0a38c92963f065c0cf85bd1f7d2c5e2708124800b031407b80f31f4a324c86682df0e461c7400282351eb5049609282fe89c346641714125a19a04942704b119a8205d2587c13903723bba53fd1db0a9a2c924f1c257267526b68ed8b1d0ac62e1a29bc4990a6e124a4d5c9ab16aa1bc453f49ab8dde1bb452b49978dde1bb452a498b8c1e1aa24bdcc29075a1b3a4b3c7370ba21dea194c801109e0ca438a905492c7272437689cc92b3155c4d3409b8032026a4a7c7310d6a1d3a489c4c108c5243e56d86ed160523f63838ddc9007200c9c6467582a616a433a48c58b5a16d450f48b99b5a4c7c71848ad8e420b5491c429d9bb23b9c09d8e6085330a7414c8f4091572a944118b76914f045c8a6411b823605ca452c3472249228e1a390c68f071bb43c1489d81de363a447c7391fc922262d28c4c87f30fe46b9488788b23082440c5b71f69217e2539350835b1be47c24003835a000a416c235246520a62338d308e071e04381482589464b0a410c2772419207e13d90c8903b1714944480d8b8a470a25ac4b52375202e296934c8ff716e478f41bf8de6421a0bac1bf02e91fbe3958c708fb71d0c72c47d78e7242e22b3c13f188515762b3855c88ab16ec22a455b8b4a156a3eac09f1ca9103e1bf83890a51102658b85d3163d0ffe07a8e1c87e309f487742a1854236cc1ff83f707e232a2150c2a1081e10242018cb2881f403c2078ca485430a8480847d1a0c23f8a219c4390866146a158c2b104551f162d683950aae278a279c56509e643523e0c5fd0b0613242248d96870b04ac1c247b98e7e1f423dbc5d3068e443a3d5c12b0f551ed68968e408f6713dc39985570b5643048488899112e20fc4238515027614ea050c0a1020d1eb636289128557030c2f741bd837a0aaa3d5c347058e4ce23d4c2c70e811e9e3958f908f271e042e191d91f651e3e487874c8f1b16a40a9925a8f0b170c3fd47838b62404a1a5c72b06951df609585471aed1d663938e3a8e07170c5fc42a18542408236fc4ff20b644ca36dc5bd02ca2dba35cc6e70dc2)) (q (ReplayFast.packedGroup 6 0x215c38f83cc8a1700040e284ff02ca2f049b686da879b16ec22e81b1079a166a1cbc6cf12910e1600088c726ba00ca182c72504630004404421794fe26b20f5ceb3033d049e199817080cb14d41984063a05204ca030c62917a100e618f82e28003000418f803900c2018c49d40618002497c031800112221eb44be806500c2494410b80d38ebe3172031c06300c20af406980010ad615b409340d381a607ac4cd80010ba61cb210bc06500c640b20f5c0010ade33b2069c0d303d600e449c84f719da266449c80010efe077430a88d10ee64b94375892506820d2a0f5c001024f1cb4992899a81a7000418f853f19d9033e3bf876101831c7416f406b89ee1e9a033c20b0df6232a02bc6f920ad00963c09106800300e4000894280471b4423e40178b9a1c0a000c01700464d6c00080251336034c067806500c60184490812b00ae264c2f485cf183239b472482351cba0d846d54057933615342dc85bd12e615d44a388ea8047261400bd35b00021684012899b002e15943498e7911420d1443485ff21aa073401185bd0a5a36ac2c58bee8047073406980cf0bda36aa00bc017004a000406780c103c216f49934017804a266c2b28001264e337c2dc8574800300944cd830500ce199406080cf1952078430983850a7e17dc0f580631d8a000449088c918e23b8a000c0c1004a033c18280670cca32a40f08ca70bee184c762837513360e1421a8eaf0946018c0328061179a142c1f680570436085c304881910361e6c409801708ca0e5c000806b181630e40938c5e802f266c06980cf0182005c05880230bde018411885c08047266c06980cf002e008c10882630bba17bc69185f91a9d1996033861300c6018421782bc8c27019c2fb806500c2005c0118d61189e084413f90b7133117de0128067060a0ec406980cf0182018c0308ca903c217bc7859074870b018c03080e081a333541704067860a019c0688025019e03041c2842f0bee0784301c2e10e46499a2fbd183019e034c6724385860a034411fc2e10e461492089c34316a9034618280d1019e034c012852909fe17a403381130cba1dcc1b28ce28227005c01182110226048e1b28cc88227033c0698ce681a3019c18280251336034c067806300c2005c01183b1085e08448c785e901a2073424285f71b55034606780d30bd233241b2932719a23c1a033c067060a009406780c100ca018c030801700460e14068847d17ca08fc108826319ae336c5dd81e106ca05dc1418113007a038c04a879d0f62048c0858c1b088708d4725423f98ca0ec49094067860a0094355838501a6033c032806101a2019c214852909fe17a49938c8680cf1aac0308025060a0344032847d17ca266c06980cf00ce018c00b802308820ec41088cc906ca17bc5dd8c870bf2051c09d8c1481a30e140338061002e008c1b091a501a211041d88cad1336034c067806500c217bc11f438581a603040338061088611141d584ee860b009406780c1060a07841c2423180ca018c030860304622f32301ced51e6617e479845c19872325c2fc8c9281a3034c06880c1086a10a46fa93290586362c277453ba096228a296c8eb1192389c4664305860a14ec1c280251336034c06783250aea17bc296932717fa4c8a296cc8306c23fea182c385004a266c18289730ab2266c06980cf0aea17bc4c2852d0ba60d846414305804a266c1c281cd0a761cec6638565112e22844238869232615d42e09327060a25d22e0c06500c2059465c92e306ba3e9a29dc53b004a266c03280630aca170449586031cf2389c1a293171219180e2e080251336174c4ae45c1804a266c29d8385039a1704397909126b64c8a2e0c025133614ec1c281cd0e6a42440128f0a8a770e140e68025133625cc49a85590b5614ec18c89210e760d1c45f85d3130914ee012852d92e6266c2ac80d3019e15d42f789850ba63fea1c2c0250aea0e1227dc6f70dc510ae1ad8772870b00940318061064a121213ccc7b05c100969ad802483d73ad4365402592361e0401285cd03d614fc2b4860d0c061dcc13c89ae860b04ac29d84fd09ee258213cd041113220fc06880c11cf2389c1a2836f058609e437e8ed1124e24ac49681fb125d07ae0f5897e84cb305c1748ca083d70c140318061025607ac2a989ae804b0b94182878100ce018c03080250e0609944c2812b12961df42df862506c20e142158c190a5a3042215c14b17d6359c215931a870b018c0308cdd182d0996031806112fe154c09581eb982e33741b08484804b0c144d7897f0a7e410444c883f0ad21e0409584fb0cca10d42178c73004a189c3b981cd06c20e1437a80c100c6005c01188d30162184c36c86f30dee07ac108826511ed009606980c100c6009400b85b70b82118c46980b10c251996033806500c601847258b6b046a397c1b08e3119b64c6a27dc5690f021aac35a86bb12da26a44d086651d3623940ee88df12a50c1606880c100ca018c0308ced11b213ec4c2812b1c7a302c11a82310472394471b8e6f058609f421a842f060a33fc7348e6308de256a27dc5690a7e0fb4032806300c2410427d87bb025638f411c8c0a91b318344cc47bb8a7e410444c883f0ad20fb406880c100ca018c03084fb025638f46058e6f046a08c421a842f1ca238dc6398e691cc60b0c13e830519fe) (ReplayFast.packedGroup 6 0x33962b2929499c7081c6504c718c06499c1078c7099bf15a42e3823f17d61e040ee9301182a1dcc6db87f299bb2fe4404c27d23cd0e2608e88cb00620e244044cdb8d6a2d5a66bc6bb1715335609b907703720db23c6c4fd0bb61e32668c55f154930762b48226968b30742da8b44998f154c2af8b60982349845064bcf957e155c5524223979e088c2da85a916611fbe2d189f084471da45e782230fdd2abe6088aae996f2a5c2da89cc99670d044cc4b7b96f6280c2d78b6c96f716ac2d98a1e96971ccc39a8aac955f2cdc2da8a0293e73bcc7778d231dd23bac0328e22863b2dec18e495f97de3b440af825d01b517ae0b485eb0b361c8c3ec45eb82d216720c2c1850bd632dc74b473195c616c456b45f793e6257a17ec731155d0bd617a82fc862317dc1888b4a92bf257c4ff4b3385b22cca656cca905be329e1d983a112212a465488a950b622a82548c5ad0b562a42652c91105bd27ce2d985b113e527f62af89fc99430b34170464f8e22193a5a8ca230b6a2d42557c7330e6a2aba5b4cb69050932568ce83e3190703641124c7f81ea0a1a63dc6ff0d7931c610388be98cb171c97d823f0a4a140c4654c5f8dfa3eba627cc4913ea169c50b4c498b6a16a45a34c39953616d44e74c31a342189a200c4011b5e32942028cb2984f4c8445d4c1d9426169c4f94b458b522d12544ca39067e2a2260cca390686273a60ac78520164c02608c5b30b6227d2605c527000219662df85788a3f196428f49e5874e27925fec6b516ed2fe6027819e916f16b445b888e97af2f5c5b685ad166d2f5e2d5923697ab1bec95e4bd18d6a2a025e0d15d06dd24be06280d909dd1afe35f86b516590a9692182a48cc71c5c35588e5125e198a5dbc11909092dae9b8839a8a3f147c3924b699f720a1a22ac4550bdd2cd62a9855f16bd2ca61ca83c8964f231c2cf49fb8062007c108495f8b6a2cd218ed0b517250c462d88b68861f1ad418e42c985924502111c5a713f504be3a3830f0622088c097895e92c306844b0405587660152590c3b30a552c6698c88ba96272d6c8d34b0d9a862fba17bc2c905ee0b7a04fc5bb18fe165c04f88c685230b44148833894ff1cbc2d185d12161252e464894b01b51ed62d187b4949b0b441a68e9510611ece2e987b28f6315942a98b848efb15a48c7434b89ee0d2a2f2c5b70c5618942f288c88d93058c59345f78b5a16ac59a454b875625d2285c5c50756460a236c5d30a960f3a216c155225622844348897108e226443886c90f622ca44c58727151a29342168b130a16279c1a185f70dea11b2285cc2b0596171c170850b04022c8432883930a562c6c29f87d6885b157c397872d161a1bd482b8b230b5610b4428918516420e4c3be4695868a1a5246ccccd25ae33f47648fc28f8b446c4c546c98f8a279c89588990e4e262c36485f704ae029437b82cb1da22f241a2834f11b225168be8457249511b643f846d0b5e2c4c4a28b228bef17dc6138b0c8d93262c12b8a8d16521d9c53f8ed10d922cb41a78f97043608ac10092a71ec125163c08fae8f8b262c4a287c49617245c2a74a7f84ae29fc7e647c58f8a095c53fc6ff25d23b423e2c2cb06fa3fbc0b087c486530d041a3930d0ba2054c19488ba93d706ec87281e0935f16dc75649ad868640f24d4c33f2079266e23086e0881310242e885db1631262e4c58b2e8f2304ac16383470f221d023fcc34720961ffc4cd90c68f231fe43c88801133717344cd938c9213174448449a18256176c3c8499b82a225524ccc1530b5234824c9c781224d262e5468acd043a2c6a3bec76921662c3c3be871f0976114a3c9c1dd19ee1e4c3814017802e495a349c5c90d251ec63d88b28930b1c1438380da8f4f1e9c6ee497f80a622fa3dac54b0f6925f63b8828a92eb14a406885030a0225ce104820500651eee0dc81368bef17dc3dd8b0a92db057c493406180c22edc233846f17a907ae0f5819c92c3081445f40df9aa200dc06f87a092bb05547fe495b8e3e1c8c4c5410b8366042c5fc495382de0fcc88d494b83be18aa4a3c6b123ad00060008bd692870004618493b800227aa463c001118d22b600088ac8f2700043c944bd800212f2238c00108e1144e00085128613000418445d580021752247c001091d14c600085308feb00043fa4035800200d2036c00100d924e60009354801b000400640ed800203b249ac001183924be0008f36925b0004624492b80024e2a2a7c0010a9d249e000931290bb000442e492580024bf2490c0011b51246e00091f8922f00047d1491580024b02488c001259d243600092cc91ef000496448f180023c12475c00123a919ae000866a91cb000448b48df800245da46cc0012401234e0008de691a3000472748cd80023d2a465c00120cd036e00080da919300048284033800200ca45fc001207d202600090448f8b08c477c47b58b9e1ed23ddc6ed16191ec63778a4c8f4f1f94354477d8dea11742dd91c9216501e603c859a8e1f3f6c3878c4a83db16c41ca87c50e1a1c3c47881ec8e5b1e0c7164693815a4a840ce84492275199631c930a8c53173478946138b924d8a304c11721e117de3768b288bdb095c85181e4816f02dc48a804f0d3517a605b804f22351776296833326d9170626385ee8a5b1bd422e81b10dca18e46ad43cd9f36))) (q (q (ReplayFast.packedGroup 6 0x2522156c01300ca019c2ae80e306c20c642bb8155131633347e182351ef631149bc8c6f0c720acc6c986e911d21f941df841280cf004c03280e30aee15741568067040e18cc37984750eaa06fc3798633016a4cec3f28d6b0982117423988e9210610342048ffa88eb0404984438b855e0982071c01300ca038c18c85770aba0e2c103820b1b5a10060df86f30c660c6405a87e51ad623a4239840d15190e2e2ae85770593055467d40e381c63642156c0e3002601942ae895c81db02bc83480210c7e424a071c01300ca15da057c6e30dca023c1184065863e0302009cbb7059203b436886cf0536081c105820f0cbe1974336857708020c6416d836506b215743b9806504c232f406280d501b20a3438388fd1b2602bc3038013026e1f942db82a102e238546708bd91956321465a8ccf0102038c25840658cbe083c1038c6d016a4cec15687e50e0a1a243428dcd119624ec08c91c525be23a42408475071601942048f7288032edc07685770da21974105820705361b3c164855d08021b8c3aac2611cae2c446c944018d123e9a156c0b526760e346e640ed976e0b2418f877f06d606ec07690cb0ec21c6c38e87190e8635dc1aa907321320ab432e86e281db1dfc5db82c9063e0dac076865d080103b63bf82c9063e0dac36685730c2a077c29e80ec85930d84080921906ce1d5436886cd0e86363c16487608eab082c63b42c986ce0d7408085730eaa185416487730a7a4384379907b0d9a18e47a287e50dd131de83d933a976f31dc6c585770da21b3c2ae8ce304164d6c6d582db176e36b613080d51b312ede63680b5267637341c68bb7119536ae6c5855d0aee0da48718fa69b170c7c3bf837098ef31dc2bb86d10aba0a6c105865d26b64bc416180c31b3131de18f8d8f063e3672208d019202a10446554c539d9247f41b7423b8476495462982351e5108ee7a6823b1e2d01966628c851956305c5ec8c77196a01946654ce19b1608d46704d8b9b8a04f472348078c2e201a032c26700c935ce7e78e6d05d23d7a67dcccd19f6382a1c5cd731b160a84017838a9b530d043c64da7a1c2438c1b54da5878213a41bf840c99f704f467d4d9f9d26333409e8e0a9b03101c8ac90328cd71e04315862517b64e4c25c8d8106dd0eee1dd866a8d1747b4242460f8d16183a6ccc1370909364e06280d503c136460708d8fa19a34aa6c5d09f1ae60f8c150438b8d160e2c849860e987f24e41c08207078903b69ad82df0e420b2c8718c3f00e6007c6bb80ed0fb510062b9861526850fe620083f89b13014c1714c4789721892483c3191856241a616c6a505c12f6e0828c2c881f16fc32e8eac87cf14a4207871b0e3e0f9c1f1919d01b231ba01fcc47007e2f6a6c2c3eb25d603426a8c3a9077a197c6c14c93971a176c5ce49199722176c5d147d18fa224647508c928ac70e946a845518ac615445c34d83863223dc88d89069aff0fac9758b7f85c21c8c2934b238826103427484871f5d0f1e06c83c6959b14d47f54a8d96462a3458d87ab15990f1e063909f078d2cb65968a8d206e2c6a17dcb7f05f50306060887a93d31c841c8426d84da2c744f48b15164a2a3c0e888f9024221126bec6fd091535e65c381d1141d32360958ac085f70bec5c2491992320fbc6464d7781b24442516c1c9145a34e2067c31f019d35ce84f8e8c8d3f0dc434f836c9ae316b42d385b5142127c62d485a713e11936100864c9adf05ac19e45458a8a1cb2349c6930ead083610586fd05c20834390915a841b082c68782e111ee1c8410641ab8eae0e4c0d542238eca088a6b6d2fb01a20ef447b4b93972616a450d42dd8416343c75b82dd07460ed44884d67840a23da25ec4bd1a1e082c656916325f60ef4488466b8df20b8493783a7122118d631a88cb0cd535662c981c321d1355e5f58cf9040a09e26a8c5d505bd353610583b11959352e6548d090752246a6a0c3eb05c534d687193791da134ce1718b2b195134c61a28ae719722d9a696c13723da4dd267dce93026e4dcc0dc8e0b199a051c7844cd3826e47b406181b919a51fbe3f789ee995b24f428982210e4206822eac72319f510b63a5842c83db155c0f644d781e2135a014c0290ba926e607789b883ab03bc0ea466b8c6a19aa486c90d18e334246384c659a1232b23c2c7810f0931366848c64824f07040934bf78b7a444a11fc5c7047d27963638c4c910f16ec44346358c6a2792453c72717ed0c0618088a6903b140440e47c18b461f02495c917125508f62da823c81cf01340734005852a001242cc1af10b1175600e85d480ef06a403b4935a3c624d20ffc0f503fd26e62518ebc83ab06a40ea44bd9a1e12f2289cd0f0a25153e8f1854e9237246c171401593720d0400a49b993aa0cfc4dc4d2ba61e04d24dac34113692436684890c9a43154c4eb495b8e36256a68cc3251ff9148e67c85229a2f2afc2d58aa49a2b3424682c603194e0b82681c20121161942680c5a30b5e284a67ec723103a33ea34cc4fd0d3133ee78889108f530d1c3d44cf9876633d645f887c99e70cfc5734cf18f662bba604d199181133be35d8b028d270e4c3494a5593ea0d0c52a4ced94060d0c5304a7394360d0c5394a5f94be27741a18a4694bf0cfc1a089c093ff297c1a189fe99cf339c4ef833f1385339e1a083431491) (ReplayFast.packedGroup 6 0x315413687810a861b443b6876f0752104c26483b90632055461143b98a8610b458e8b25151e2c5427b85ab0ba636e21d4c4e90fca12dc24d80a309e10e963b7876d08b60c2c24d80a3130909b6136869d000509b6001826d0e061e1425c84ed01f24c02136c00318aa157427486d1003b0074597935b08590076208801d080a101c666401d998a102c81940138b8e17241df40038026000c18f801d1afe19646c2403f94be1d6200ec003063e0c6401f826d003a081c240438986861d62136c013000600fc018831f003a081c0fa81ef0da20554136896b0b8a0e24292871b233a4a7c206848720ae469410b929c871300fc00e820704da25ac001831f06f723a42bc426d80060c7c01f801d040e0554368803100260dec295826d0b7e085a1bdc0130006007418f803f040e1b440aa81f103de07d41028319005a04d42bc85bf1d5a0f9c1fc861b06f611dc8b3437b87f22f6c5f28bbb07ea04ec1c48c1a803b000c01f8031003a360a136d01908263604666403f80060c7c18c801304da0dec01f83a5075205544c5842d055a34d45478b1d025635ec60d8e4b028e08d471883611cbd0ea60098003120e09b401f83a500a622fc1bd831f063219841e18bc7231e085c67d85e70812332c12082391f823b247bc43a580060c7c18c87c4807f004c001826d06f6241c18f83a9007e014c45f83a5178e149410b876f0b8a411c59143a5807e09b402983a907861bdc108406f96062b1410e8b8a807f004c001826d06f6241c49e8f23007e01bc94f840d074a00cc5e383b909d10e9601f8013000609b41bd806f253e103479183a5178e13a2037c013000609b41bd831900de007c170871d0e423254352406f8026000c483893d04da0dec18c803306fe30b201fc01300060c64136837b063e0ea40aa857907860b84037801f00a20ef4114847d06c200fa1dec7210e3a1a948ce8c83111501be48382e119fa0c6431e86a5045211f41b091e9007f01bc01f43a98026000c136837b120e0ef41d483b7117e360c33083c3178e13a420687e522ae330a1e1c003063e004c2bc85211d590dee18f8d510da10a2e60d82e918d509b61368f2304da000c18f80130516034214dc347058e2682136c003120e0c7c0098ce904da0a6c00d801f041e05541bd8527092a14ac61784e9042e0f0c200437b84da000c18f8013120e0a6c1078319003604d42bc85bf07ce0dea1face811be204ec77d437b82aa12041fc861b06f60e241e3cbfb23a6306a1c4c3f51d1237ec09d8efe86f73a04657813d1be10a6e45f8c0a85171964293426d8006241c18f80130da2083c20788bf0af2149a001cd4100050386418834d1a860c32033c6f504d9000e171801326b6019c029800300e611ec59540038026000c03380c100a61bdc10591cb07fe0554239918f05be085c04d84e9080218f41bd8ccc80cf004c03383fb0af20a2a033c0c100074d6c00980030cbe1b4436683890962148429e400380264d6c6958003078e1b44379851d23961b44379829b0af2085c03380e08a3b4de433f933a878f004c9ad800309621b343bf86f3239a16fc1e383e917be13a46d38d2b0fa22cb2258c77f1b4e18e41c486c125ca15ac4fd83c70fb61a7c4f5836b020241ea001c01326b6098c37b820b0412472c36886cd0efe2f7c8e686391a4e1d0c1c492e5183e369c28e8ca50e4a046c3d3868707221b7400191b51b1603d45b440038bce13a489b80030fa210247ee8f5f192e3e2c6a78ec71bc600ec075817d0f4101960328c5c87f716fc1fd4073985601ca240c42d165d0f0e2088ccd080e40ca175c0530785085e175821688f70ea465244738b8a0e942a48ca48803085c20485e720690ffe060857887f7235c29443898efe3262175d1db0aa10a2e46b852684db171424d41459eba051471e426584ca19c43398fea84cb3d5c3378f628027004c1f58d4125d60bac03d857b19420c7c88d869b018a03f407f85770aba262c3688155044a3cec132822f1f8509967b68f6907de3dd2071c0af011a25e4118863525dd00e64bc80ae8027004c2bd8ca1007215dc2ae80e31852042e0aa88d881c700e42ae857700261b4436786f30d360acc171911b01c60d84170871d04ca08341ff8bd481c700e436886cf0566004c34d86f30aba15dc08591b301c60a2c170871d04cb1994344823a81c7004c01c86d10d360b8c379855d0aee15ec8d2847b01c5042e01c857700261b4434d86cf0aba15ec05a8ca10de623f4130820d01c742ac09a84848073004c01c40659eae0fec7ad4013802630ac165806508024d6c90a8d350aee157497292e306c2038c0df810b0fca4a7c66183890d21042e009840100ca4b941b2935b242a34d42bb855d055a0d641b080e30de61dcc97181b7100e06fc107840d19f6042c59990ab11d211ec1368cc30dfe10241e7410b8aba15dc0b78c3f0b1618ec6708cbf190e305c6338cb504ca042a071c1552539008601086e280cb004c03286430416083c32f86550cba038c18c831f1a6a1b3c2bb855d0cda0ab4159840125c611d40db8977100e33846558cc5196a2fd45ec440181c60c7c00982ad0aba15dc24242b38fca1a1c66142ada22e2c32071d2e50025019e23a8fa680cb004c90a86d08027004c03280e30aee019c1568207041618cc379840104c20abc6c986e111d2)) (q (ReplayFast.packedGroup 6 0x8e47a646df818649aa28fc2e10a3e1b7a3aac5c705c2147c1fcc3f30da207ac02783f88e671ccc3c7449d91e212722aac555235d1d368cd9195050d0a5e8858296809b013483f937e85170a2c651474388ae036a39fc2cb067a2f244a946d18ae22dba0f3c5bd02c6079a366cd0912ea0ecc1d08d6700651b068f681e702691a960278808881b1cb454c8a931f2e18bc206469995421cb454a468b87e624f217eca491606496458341fb85fa2dcc0fd8aa48d13337c0014685966e1bc4530467d8de22b6a28fc90d1a96313463882db0a3d132e39f821b0d6219f4630440d899610321f2c66b1f763bb41f2865913ea280c0f68a248acb15944fe467395fa13cc4ef466f8e6a0b1c929466b95fa2b6c58181ed15cd199e4e3833f1369199610d8af48cc328e43788a9a8b4f198450c85a713ed19862da85a91691197636188ce8cb7285c85d8a0c8cb32bf41a08a1e8cab080c1dc45518e6a0f944d48551137914f64d4853c8c7b2acc47c89d0845308a462288f28c772bec57689dd15e607443da4635919218aa303cf7f16e9180e38f86e08b1725ec34d4563954a1cb454d41fb907e1c9c0fd8b670ac62d822b9c5450e4e1d3444c857309f21cb4446862f15b115ce572857315bd15e63768a9a8a8b2b84575854515a515de0d08ca48ae713f493c45638c5e1a6223bc96308ee2a1a2aeca6d01262d0228ec6f30452147431b44f189e22e745828153144d15562b2855314cd154685d89ba80730fcc01c45498d5606fa276c4ed1505150e6808b928a7b29141f289be8a632d345a3903b167d11ce0f58473249d14864e285af14f114360958b8085930b245ac4391872200ca225ca631672024c502434988960d2400444f197524a4c5ce44ed8de22d6225ecf3f1b3630dc09e8e20896f2f8c0a08d64896315d468c4391918e0e42057c0af011a08c44cd803283f72d5c5c781fb16ed125638683b8891f131c35c448789f22d7a240c2a11f7621fa23ec3ff0dde155c530447b96061bbc5244477956a4cbc556447380a20fe2228caa30b622a5a209cadb0b622b9a208cafd0b562b9a207c86d24fd1036393855f09f249ea205c791141d0f3e9b785d7079d1026087885888030eac9af43c78b9a1bfc63c438f872a3ae41c7426d84da2a0a015c02b078d0ffe3778a7687f71bbc4e143f983d602cc06190d687eb05942de850508c216721f5c72313d10f161e28bb28793224c1e48fdb10ea14321bdc63f08a20dea1c8c46107210f9e1c383dd0d710f163768b588787304c14243c18dde1bb44db8a3d145e294c1948a50877f40347d882371ecd0ef637a9078877716bc5a143b98e523d221d4ca83068628aa1d3c9850d450e9613080208707036c46483e1088904960928d5b07090dee22d916686cf15542cc42c9872a2de215ec15f04e50ace3b7836703350a864cb8a7d0de22d4a139c35117dd09b63778bb2842f1bd401041ff85c6082465241e9867e450c96d410b9282398207ccc690cce2782071ca27173a2c146598ac6813739a47e582e91eb5011e0498272805722e40a381411af500a666c8be4804b07a43f540238f3e1ae200ec48f1ad9000e00e800307d6437c03d89652236006c0ed80fd00fa2c7c1b7401d80060074011831f00521724015857303ba00947d9935b25ca454c0cc402b9a12158c65440298006008c18f8029004a170c0ee82e319ba4c02014c003004600742b985c7063e352c29e8d328047007400180230af2077467b85c3004a15dc654819f1b124ab42b191e8804700741bd8003003a15dc2bc93010f0207742e38907004631c425e8d6d041e402c05986610c4e030c0638c1f0be1008e001801d0aee171c2bc81dd26021e044838319255a00a4028896b23d2314c0118283250d00a62e3860319d225d45fc860b186202ca00ec0cf0006007404d85c901c61e4c01483a71982246a014c003003a026c07180f90f26085c0148053078a00ac0178383021614c4023410b81c609b207ccd090ac5038e04d801d0006038c0ee878123c23052071c02905b6241c18c80030136172407c821701c61f0c31a836520a605746cc40e3842e0b22014c0f9013600a437c92d08053000c11f855d003a03e4014857b0215026e9ad809b000600740098c4d215604d415e409b800600740098c4d01f2026c029855d0cc24ab46d283c10056082c8558319026a33ec2428b2f03ae076c35f898501c5026e001801d002603e4614401380260efc04d896b047e25fc29240f981f20074368865f05c503e600e89070da2197c1dd800306321b44626801d215604d42ae83a500060c643688c4d003a42ac09a855d0cbe241c170911b0e3a121407c836103fe2f5207cd0ab026a157436786d10cb612140eb81db05662614332401d803a06fc9ad80f904db34ac15e40f98006315407c87850a8609b43b783650d160662136c003003a1f0c00e826d0de61dca136c26d0006315407c87850a8600743b885bd24de082c1078cd30bce10246658e91027a3822136c01d01f21b3c15982a081f30074001826d03ba170c3c087930e060c6425c805724d24e4c27680f903361c0c2e181dd0be20594335426da6b6000c62a854309d2172400e86f90ee62c5c09b826d074b0d94242426d800613a42e48cc1162e246c1d286ce803b1b440018c5504da1e042a1801d0006) (q (ReplayFast.packedGroup 6 0xc2bd872f076a00d406886ff001e345488d866b2086316434c8aa503da2a6a007c0d10dfe00d400b86f70af61cbc1da911b001e0afc07683c3003e0b841718721234a0084373870508c616e408d866b18b215e2076c6ff1c8a1734895889910021cbc12486dd087a03b408d400fa2361bfc72285cd0dee44ac44c8801076a003c142899104921b7421e823b01db1fec24a40d1806a005c37b80030e962d740688387057e072c1448bed0112029c1f280ec839715ec3a583b500060e1c88d8d150dee44ac44c8801049209dc21e84b52256225c4238899109e1cbc3359043081a377422481cb0a61103639788ab081a1cb44118b56896b16f485b819e870f34545ae86f7001e34348cd80a707ca08c401986e107020e1c25a8575087d0f9601788f681a3005c37b80d11a4a1b8a068c3b5002e00d45ae857b22361bdc89588991002000c124843d07ca24f40688495a256225c82588990e4e23143ac865908824d644e784f3142d110657b85d10ce50f968958899100210f4397811a81a316e405783b301a108ee9bc874b064a08ea08dd04307c900d600b86f70af61cbc20492af135e446c01a86ff02363164668856282371cbc57b8ae70ea2277a01ac0170dee26bc95780030af60ed43a58b5d08823b2401a80170af60ed437b8ead0b424abc88d912b1132200439382890492046c21e89f526b22b6a21ec7670af20c9c487411b802e1bdc5ae874b076a110475692af22361024895872f0235072e39681ca83f744ac44c884f0e5e2b7c95b90390a89072e5528b670fae2d8208dc289011a15ec76482c1057e26bc00183b50e960b8417182c50e3a1c84167811b06c20d5c370861f0d521b2c0fd843d0c0a232409a81ca83f7226429f872d03f615ca220cb5d255e1bdc4d780030af6003c1429379006b0b844c8871d0e420b3c370861f006a4cfc35486cb0881114612b85ed06764c54260896c88271bdc12b8ef91792261401043118af60c42204c6f723950c461da911b00dd055624a8b5481c716c41ca8b650e59005e2bd80170d760ed400b87170e96055407183b5002e0c44150872f076a2d4c5b985b10abe312c19f911b19dd0c4635d8a7c802f000c00b807301c734140714279a2562284434847714d5005e039801704f20c442048bd722562264188872f08261bbc101905d0e2626a48958897108e1fdc82184b688273eec4d68a02881344ac44c887111ba20041ca80e302ee157c2098a910b4a16ac88d8ad518b2389c10e92db068e19bc2598408882744ac44c89a922362b543d98ad0862329843a58da30e5e1cb43da4279802e1e9c1da831104f20a843ac833f22362b5a13cc3b50de21d6419f911b1605005e13c872f0cce1ea400b820320ba1c4c228870b0a2212e45528413043a2d8225cc321097114463d4912b11321c2c39786670406417438989a90973331c8958897108e1fdc25bcaa516c21f5c698874088a31ea400b912b1132080c43888dd0e16170c22885110d8207749808d95009212da228d12b113221c446e83951352446c56d4017876a005c5518b5f043a446c5714017876a005c2d88451167a087488d8730802f000c039866701c60ed43ac833f002e14fc88d8a8715da04ac27b87330b9a13c43c640178006005c3c28703068a12e42738b0313260af449547a98f4e29843d487b5945e293c10e911b14791ea639792a50e591e9e1da8a3714d2087488d8a468f43097c39f47918e920c1213cc0030ad209e23c6c5c303ba4c040cc804923da00aa385c07301c5199e1da82a08c7b0ad41b7463b8116023c2cd40e38e96446c0714635a3422f1204cc0e5013118ae623862a8b4f1bfc99845518de22d1a29ec5690c690c368f2883124860c32110c221085e22ca29bc5c7003607aa186ce8f0619149e0dc830c838f071c4aa450d94c21d5c53844f3868e4c3203cc45d08a616ec0f286b9098e035c03c422f9e5a3d4c1178f9e8783117422986b91c8612ec29b43b5878232b41e08d0f076913c6381843518e5096612c8b0a87830f0434d440b90462a021e0c57b00e60ed600183b5074623da11dc57504750bfe2e884f281c70f04385840b05c203e445389ab05fe22bc42184f10e421c8c07c88a713560bfc45788430ed620143ca929901c6169c31e8347064e447c8879245049205442e686ff0b321dc437144f193c22ba447c8af088171c2c1e082e1059a1c8c0018523135603e42058729158e2e34582879109e1102e83788a9115e21a428680e30ff2102c5598477158114364f08af115fe11de2a690fe87831c2c28682e10e16000c39182cd0a46329c39780d10a4e33a43b785a10a7e0f0423b866714be430444b88470f42430444b88471132154429e44778b422d5462586bb19c90f063758c1f0782339439783c1218218ec18e88991cf2389c427847726c11c2e17082cf059a000c472869a8b4f2d8c3d48aa68a1b2abc1508ce7198e4212205c40b13a10bbe3948bb281c7169c0718a271432274450789f70e520d1c79240e3a532038c39488a90fee0bbc559878d15710bbe16383471332143417740e381c62b1c5ce8c930e160d1c0a988028f431e8469083430aa629023d0c7a10686290c3eb8a408f43275c3eb89d884c34cec661826101b21e7a33ec67d14911e4e97f8f2c8f1f339c5aa4329941e2bc41948ab28ec3) (ReplayFast.packedGroup 6 0x214453881ed079902ae89588972096146429680ab146a1ecc51940ab868e389c0558497235a4a32296ca450f66290228cca5d146228fc71383470ba202ac52d44cb89c640aa24ad2851f2d120635484230d4111ee2d589a888db2a6c5a68b3f117a11b445283450dfe4c5456d44558dea115c25d8d9687cf439c8e043df87be0f9a220c8bf06090f3e4c283ce885b115c48b43fb88ba488a1e7c6f523fe1b8412e8742879b172422e845310ae17ac2e043c78ea60c2c44c43afa556245a185cb4d0f062db217fca5d0e5a294a012c025124904463778654815743741e38796804b097c2a740158d7644ac44c8871004a1d9c23d83af004a0c2c088876711d2000c00a80ab079a0bfc37a890306460d0489588a110d211dc57543cd875e0094185834102221d9c4748003002a02ac480832308810ebe012876722562264438847b004a0c2c1a0811111d2005437a83cd12060eba1e6c8e912020ebe57e832385960fea185c0250ece44ac44c887108f60c2c08880250ece23a40018015015644ac44b904b1132213c08886f50e5e285c35e85d10dfe1dec3708ef90892161c19189de861704444748a1e815744ac44c88710b76491c1e68887015624441d7862d06150ebe0d8842d04aa231a055c0ab075e254200ac111225600943b483cf11d201cc00a8343068214b44748a6f148a0b2c10f8a66802b1d9c08886f52256225c8258899109e21c422a80150c72285c23e871109fa192c10189ba802b1d9c44b904b1132213c438889b0222125400a847b8c5a1c84185d1350c95005635e86ff06161bd43a5847d002a13d42ea92ba88ab1da489589bf067e276c1658480879f01cc001811111d200943b4912b114221a444c88710e9611742dd83cf09960d0c1a08a7708f6114c37f846d148217ac22a447b91d2368c23d44cb91d2000c1e7912b114221a444c8871143e132c22986ff08da2832265c8e90aca11ea00ac6bd0dfe11f437084f908920054165904c892b26f46308a1488fb1af42d3893288ab16ec37a851887f7095c7708bcb014a245a012c49500060094288811116f60f3e22e86f509fe0eac3fd936d03861152012c003092a044437a912b113240f43ac8025099611f41fd8531088230ac1e74531a256225c3fb904b0e5e0d1c1638279261a0bb431c821b173d0fee1fd852d85fe29c223ec6f514ee267c25c83cf84ae3b740528345128a245a012c111079e11f41e684b90a1644ac44c903d0a5a31641a380250966495a296d12b114221a444c887115ce155c23d84530dfe11b457744b989722bf21e6c2571dba14b41e644b984f2208c31c8baa88fb044489588a110d222644388abf08fa11ec29f918f179d11f622986ff08da2ac223dc71f0c5a1c8458782e1072619321e7c1110b76491c3ac912b113240f432184b907fe0f3c29f87fd08f90f3e2dd845d0eb21bd489588a110d20f3c012847b0bd607b428cc3c1036210b4229825f118e1f544c241ed8e3e18fc3208b0f03da0ebc49a4025a256225c3fb889910021cbc62c8347064e0b1c411802505d9144628885a30b52287a288cb970b5e285a265cab7139e0bfc55f44b9a256226481e8a38896b25642ad81792325125e5378a43114a299224ac8e9022110b62298f9b0dfe4afa13cd12b1132200462c83270dfe09248ff41118d7604420aac4cb067a11840b580328223190c08881552256228443489f5169a11dc59f41118d7609e40aa842d001e0804376912b113221c43288393112e412c397811107b633a424a442d8dda003c100912b113221c43288395112e412c397811104f20f6c501935715cd0f6e37b82cb1dc2095c34a42798dda05548958897108e0f6c6b88759085a0b2c24b84b5068609e225ac65b139d125e44b88470e9612041a18555146a299c3eb8a6e8903284410f8a08885b1bb424a43db801e0804376912b113221c43288155072a0f6c89588990e4e33b424041558d7605521edc20107b619420aac003085a003c3938155040a082424b84b50ad233d48c78c2b1216253446a8cb3125112d6216800f0402125c0aa872f20ba44ac31688990e5e1e0439386f70ee626bc2d084cb096a4d645698751159d12d68958897209627244f789d3068e431c2ed89ec892f055421686eb135e27d43978b4708121d4459b4155801e05540018201054244ac44c88710ca20e4c5f54155885a2954007820105422abc0aa442d8d76003c10086ed096a1cd43a7889910e219441c98003085a055425c85bf081215a4590849712f21cfc67344b9801e080437684b50e6a1d3c44c88710ca210b40aa8395022218b467686f7135e12e4265c2cb04ae3fbc01a8bc9005e05ba25cc4b906822b9a25cc9d5043a27e2216c39300060fb42168aae896b1bb400782011872055460c84090dda0804895889910e219441ca8aa488a31124499442d97d610b221ec44904921b9a206c01f00690f961ca851887b70e4c67443878c5e132a1c2c5bf26210d2e6b887ee83971bcc0e543118b4627c216ac9e50eb904be16a812e85ef1ce43db409f817e027a169c54706950a260778f9484ef0bdc83b423b8c760e120f6c5dd0799072e06c8bd282370d0433a40ed85a622b2068c6f70c320f6c73e8089014e114448b8bcb0e4208c40b08fee806b07945e58462801f0c4435d800e802f1f642f7400f8622))))) (q (q (q (ReplayFast.packedGroup 6 0x3fc7ad80dd018e20cc268846f08d23d547ac888b0fca3d7420d814c80cb03fc7ad80c707da01947ae840307ee3d547678f5680cb03fc7ad80c700ca01d47b0840509a901d603283ed09c601940638f6300ea13564458f5487df1dd47a9407580ea3d7c07f8f5b094e03742038c5d01fa03cc07d8f471a6e3b6c23786310bf2135203ac0ff1eb6129c03283ed01ba031c0618c9d0fca3d547ac83e3080e021c233802f003e317403a80fd01e604cc76d8f471a6e38f4318829500b60694881406587da03fc7ad80651eae0fbc9758f548c631a9c8538f0e82071b747a040ff81fe040c316cc5d0c273b6c302c1471b7905360a68c5c8bdf052c6de45dd9d62350c71e4533918636f2208c637245d0eee5eb935b07750f2622e845487770eec01c83c90bba3a6c00143c987920eec2ee840fa6b600e21e4cb7b081e028c20883bb07922eac411935b1a2d0f2620783c9077616ac5fe853316c10eee1dd8bd70c262dea2f5c31f0f5a000a2eecb730b562e9a2ead2f116d1170637b8ee104ae1c84010443383a210ca0e3c5b900061b340e382cf0d91169e39d8347121115e62e888950b4e45a22b9cd75261909ae2e785a3115e09ac42981cd24c5159e8008acd1ce1114e2c99366869b07442d7860085a32ee434042918afa179a0edc1db01b503868f2825f05a20a4422980e085231d1c1a68319052115960e88cba861b0d3418c830c8ac7457473f40e1863203822b0d33b1986187c318455f8b8607744c991eb033510ce2ac84328ab7082c1da454f868e1ee22a5cc8b1ea608e47e8454599fe0ba469b453d8ade000a239c5c7231e4a5c62a850308e514de02983b112f1059e0b382728a63324464b857f184914b65d0821b15710f062b8897880f316ec37a80790781149e32e80028a373fbc39081e488ab02d40e5921687370eb434d86331d361be435c80b51986031c26d84550736013c61e4519876231c2286c4bd2252238a284c04f0506084223ec899112e213c825847c89c71a1c90e44bd8942119c45844bb85061b421fec135026e006c061907c84d3121413483fd0ace052460043fd84d20ff45f044b98b8e25d225bcd9f027e052c60d449d818634fa24cc4bd00562f945dd8241046e04ec602449789761c2224ac6f307b5123e45f80010862149213cc71b04f111ee98e852488db3d5c2578f5e87230f7c1c8445b8d864dc41ef918b1985115e61a8ea5186a346c6c64453a4864b7419b444786ba31fc5b44433a326430c4d343ff8b7e14f21fdcc270ef10f9e37992ac87b718cc01043cfa1aa28aa1e4c6ff0c66114a1e3d24d037d0a960f782a486171dfc185836c861b0c343a38a4c87772ebc2d58b788263146c0988393089221021b3cd29218611da1a5c72907910c2e293830a824b0494019432194f207444e2431388ae365a188c3b324cd0c2e3a2921a85ff0e7c95042fd9a860d9a13cc71f0e460c4a0e3cd43038e09e217dcb19111d056e027815a84f316e413c41fb9ae207ea13cc4ff06cd08ee0bc914883f70d2c18883ba83ef26148ff41f5814e14da0f6c5c90152394a071c48f0dc1028e1fd871f079900e635d801501464abc01c800f01460824102801501c634242e388bf0e5e1d3c44c889710e2412c0f68d0281c71d2c1928753112e412c051803901c607b6376846c81c7028c37b874b0072003c2ba8753112e412c44c883f10e208241028201000600543218fad0ca218b438883db072607d40f680e3078e225c8258899109e1ecc23e8b3a83eb1d2c2de9247118e02ac2e682ab1c0e391483e84470dfe10fc36580af059e425a0f6c74b0ea6225c8258899109e190c2b085e716b62c4c81a92570dfe1b2c6ee84490b0607ec1a38a9e815716f48de823a81471d2c01c800f002a190c05180ab00e627ec2e181dd17f224444bc833d02ca0af410881f50d120fcc0018025069e23242848c7322664d9c2f887490e0a1ba2055c5c303ba2fe43c0930101661a941f340a38f6200e432182a1001e08047cb801500063eb43a9862d1132225c43888470ca20e4c0518c6518aa07dc16d8ce90eaa34d417d8e450dfe12045c78bab173e42ec56440a380721d4c44c883f0146038c18587b3167d028e32180150072003c10082a10ea6225c42387f71f5a1c4c0518321096d028e01c800f0402190c15087531132225c8258fad0e1a2b9c0518bd71351028e17f8a31114a296201cc74b002a00e473a800301560c9473a8003014602ae2e48d090a95028e37e85c9000615d405184330ee6478485b8365123e4de47d340a38dfa17247fe877306ca478201cc8e90c8600542e480030dea417c0518c650a1634541b2867900721bfc17d8e448147410c37a912b112e412c44c887100e600542e4800301561bbc0f682bd04f20bf41e780c50146138c3ea8499093a4bcc22d8393124200941ff864885fb00541e686ef0dea44ac44b904b1132213c4388c6104063eb43888bab08fa2e7a13cc62d250a3eb20f6c0ab225622640f6863904f20bf44d4833f1a2e16ac25c42fd99e22bf213ccaa515ce0cfc13c41ed81561bbc895889910e2190c0f68c6105fa11ec5d541ed91562b9a055c6f5225622844348899107e01cc00a85c9000602ac15e81ed0c720f3c1e680c5014612741c9850c87ff097c34a41ed94c207b453a83ff092907b600180150b56) (ReplayFast.packedGroup 6 0x1ec002c037000a3ac404880971a6d0016002803702ee127201bc005006e3b6c02d8e3d01f6034a02dc1171a9100de00280c3006e3d4c03180599c7a04ec6de403d88de4a0c6ae4037806e3d7c07f8f5b007a34dc0ea80371ebe06a407f8f5b0bf20204252806501ba1f343e9883b09a21dd42348f631eb21b7414c805b10d6017c7ab403d81fe3d6c01b8f5f094a001406e80c301e603dc07a8c5d1e8e3b6c02c803d00c63d4c14981d507ee1f32031c117245900f607a80f3179900de05d803d01323b6c00280c301e634dc08a80371eaa03fc7ad80f31a6e00f400280991db6043c6ae87990f7e018c180816d234238f442d8eb080c703f404c8368807b00dc7aa809900ca03fc7ad8177017603f40798f471a6e11bc6ae87a31076217c7b182d106d100de00280991db6043c07f8f5b01ba040c62e80fd01e63d1c69b808100c63d7464e8f5700be128c093812d1b7a065c01e8037012a1e6403b886b1ea60a543408f62825b026476d810318ba03cc69b80631eba049c218806513cd049e00280c302ee04560bd8d3f1d61043e0d381a51ea60c0471e406381323b6c00287210e3a030c0a180631c79040e03480bb81320014390871d0186018c5e64099800a1c8438e80c7018603ec62e80631b6a051204bc17d1b7900de00287210e3a1c8c062826304ce025c7a04005800a317401b80758bde3d72002c0f301f634dc76d800502fe36f2002c0f31a6e03fc7ad80051eaa11bc01b8f5d01f63b6c2fd806501ba35743d1883b09b10016002837f1ead00160798d3701f63b6c01b8f5d000a03fc7ad80751eaa026423284691eb20e041a984530afa3ac40bd81a30176055c084810f229e38f205dc7c71076227204cc0ff1eb603ec76d80f31a6e00dc7ae8099137101d607d8edb01e634dc07f8f5b08de26e441b881517e236f201bc005006e3d5c0488d3700ea040c7aa80ff1eb611bc05d41039a2601d205dc0fb1db603fc7ad84a300ca037415585f30132134203ac005018e01d46da8eda812303cc07a862c80ef0d141b440758c0a317201bc005018e00dc03a8d3701e603dc6b04075818e001464e8f5500ca03fc7ad80dd08de01d47a38101017609447b190691eaa03fc7ad846f0122001403280dd0d2201dc7ac84a109a217cc15540bb9db6026641a879b0a6501de2c78c21077a428203ac005018e00dc15c8003084a358201bc4230c1e3202002c0ff1eb6031c7af80370bf217d476d8f5d01f6040462e8f47000a3d5c416842309c60fa44ad9096800b030c06280c701fe3d6c7af85f91db6234469b80fb18ba04047a385f51eba01d47ac800508ca11bc7aa8381105a31f432f842f05d5001603a8f590186031406380ff1eb617e476d88d11a6e020407d8c5d00b204047a3806500ee099c7a086dd1ec6176400240778186031406380ff1eb617e476d88d11a6e03ec62e84a500ca03746a3888480eb03fc7ad85f91db6030c06280c711a234dc252837901fe3d6c234806501ba361a01bc0ff1eb63d7c03280bb1eae049c69b80751db603ec0808c5d1e8e00dc0818f5900ee0aec04c410381f631740808f47025a03fc7ad84a500ca037408a84d1106a1e6c4428267020504560808f4701f63174040805f01fe3d6c25280dd018e030c232846f0dba3d547a0879f051e05348849151229626240d78e3d1d620454099414d84ce0a3c1c0824f23e6078c78789390a0e327c41640758102017c07f8f5b00ca0a2409680ff1eb61294032860518ba03f47a38293051e3d4c7a08075106e20d440d88270dba3d641bc8469268e165422685351d6215f471e833302e904b67b1814d0102017c07f8f5b094a019406e829509ae20cc435831503661772093c0bb1eae017c7af806501fe3d6c07b80f51e8e3b6c0938f59010e04b47b18295051104b67ac80f318ba03fc7ad8f5f07c604b47aa43e3897a20d413dc827105104b67ac80f51db606a407b8f4701e6317407f8f5b04f63d04147812d116909ee02880f701e631f413d89790cbe3582093c0f71e8e03fc7ad84a500ca049c41c412d8cda390a093c0f501e6017c07f8f5b094a0374419812d01ee049a0a6cf47020203f431640bb9ebe053405d8f5907c6317407e8127824e3d1a1f1c0bb1eb2049c7a381010c25049e14a828f02063d8a05dc0ff1eb612942018835104e1e6c05d8f4701ee040469b8edb08d214ca05dc0ff1eb60a4c14a828f1ea63d8c7a084051a6e049c7aa80bb105a0dfc62e412791c635742be857f02ee049c758437f818e0dfc20d83e2880b0ae40798d611ec603fc7ad80bb10523d52201c06501fe3d6c06e84d108d234dc07b88391e8d053607f8f5b1ebe129402d8d3701e603dc07a8f4700ea317402c80ff1eb6129406e8833025b0c540a68bcc80eb019407f88391eb5016e07f8f5b1ebe129403280dd018e020403a8e3d00b606cc43587af10662184268846508de11a47aa8f590c3e15f42f0852f11163d7203ac0ff1eb63d7c25280dd018e031405f80751db603ec7de8c5d1e8e016409683f7862a05366a18eb0825b019407f8f5b01ba20cc26884d7105a11bc7b180bb1ea901de62e803700b23d1c04080ff1eb6129403280dd018a11a404c84d104c6099c4198c7d1e820c5409692171d620ccc7a94075810203fc7ad8f5f094a01d403b805918ba4d6c1fe407580ca)) (q (ReplayFast.packedGroup 6 0x21c73b904d12de33d44ce408192622264132884f10021fb40418087010202142ad857b0402241419f832b04e21c543b286f10b12255c1e4898e84cb156c400893104ce099447742678106021419f832b058e2472132c083010a3a8a130c2cb04ae1bdc7f78ee10b1a0d1447d86e4849f093c4d882598a7a033a12acbcb0dee095c1d7424f936248544ce8931049e0c6c48e424f810602141638347065a201446091251301009e013802f0aee0fca0fac6f1150100d638f850309fe1404127803503ea00ca0e4d1ed0391093e01886f70c82093a128c08d0479093e12a823d8dc6244c37340538036014c82d926702dd044631786b1022108ee536803914d108a67048e9102763c1a113c7bb267a18920f1c41f16d507869bc8c570509075635887de817b02f462886ac83930cf4304833a81a7457406941b98562315c1b541b38aa62e2a0d7ce25187604f46d041a98c6613ec1ed8e430ba906962a68db88347342425c4195847646420c6c5bf19f214aa0bfc4550769029e97c80a682fb19fc208417b824210ca0bcc5b107c905d62e386cc80231c14008416d8f02252a0abc0cb04b1053631f83de829716c41c741499856257a0a2c8831176191498c4143975a2b02032c83f109e019209fc089026708b421e823c825f0e8c470412d876e171400041279cbe322409e8dd681bb0d0c06e4119845201d208bc7f710dd04562ae8a0e821f2bc40958a8a821b2e4485d8aca820732345c340ffa1a642ea07ec3b10a9103ee1c5826081eb1eec83b836e81e703cc25584b3203d03ce80e84ad205d03a619b833b05b21ada06ec5b50de22242069c35106dd02ee1328372814f245c19b40478686024c023818d0f961fc2051c5691aad026646b887c812f072434140958b2e435a048c73d07a64caa044c3930a9101ee37c92ad014501de27c847c80eb086c002406589f21a4a031c0a7050d017e64d82351f55016e6478c9a80b308a4002405188324a7a021c76d246a35541b640418b223f4201ed04f18cd00de9728d76801b105c3f2400580b201047ad8c6300823d6c01e8edb000a18447af8f5d21b63d5401b843908423d847ab880b1032204c8cc8dbd00863c3a002cdbd1eba01047ad90db1eaa00f476d8005027e143c71e81b92102315402885c90b7a064c758800d1eb224bc3fa400d801a34dc2358b310afe179c7af4051807a3b6c7ae813f1c7a42040068d43033900360208f5b007a3b6c02881951b7a017c0068465015211e424684891eb23d541bb805b18ba259484483ed08423d741138f5709522fc44088817239a133c1ea405b80823d6c00684791eb21234232805f007a3b6c02881911d6236f4086819502ee04f471e809501224d0c85b8f5f1ea63d1c255857f052603a43c3400d80be01047ad84e9007a3b6c02881951b7a016c62e813d1c7a017c0208f5b01223d7c0dc808900c600341ae83ef1ec5018e0208f5b1b7a016c62e814b1eba10d46b0405b80be01440208f5b12ca436c21b843918aa016c7ae405f807a3b6c6de80411eb6186c7ae814b00c501460208f5b007a3b6c002919b18ba017c0f0861b00e90106020805100c7466c62e405180c6014401e8edb000a01940f0861500e9019601e8edb03721d7c71e405fa33600f402f8eda80c7018c0288041007a3b6c00281d900ca317403b8ff51b7a006c09e81331c7901de002803d1db60104028806303b201943c0828309160a0463e4065932235f488040638082466c01e8edb000a01440f0805f8372018a028c0651eae128c02f8041007a3b6c0bb8191032a36f4758810d00ee317409e814b1c7a3d740dc807b00a209dc09b8279061614a42ba40918372024204ac03d1db606e40d78f5f0123453c08c82fd0bcd014662e80eb00a24d0c85b8f5310563d046b08c7d0cbe207a028c051000a024203dc041007a3b6c6de807718ba052c7ae8195000a18743b9807b1eaa0144048c7f3092247a463e407b808200f476d81911d6236f403b8c5d02963d743068f5f0c3a17cc03d8f590afe143203dc03d1db601040ca877300ee31740758dbd03223ac4086817700ca3d5c251805f09061b6425d8f4118fa20ac1ae8f5280ef466c02040658082466c6de8c5d00ca3d5420380eb007a3b6c09e8e3d1a92350c0178eb100ee46049b8918b1ebe3d647b1857f08ce238c894825080ef00f476d8c5d027a38f40dc814b1eba04dc0328f551a9201dc2118041011200141f0812f11a6358203bcd431d62101c3f28dcf16363d642618f5f0afe174c28640659b7a052c7ae84170005018e0698e3c8083018c0208e3c80c700f476d81b926b604da020c00500823d5417380d280b7410c3b183028083001402083ed080e01ec62e40418082016662e8dbd007a3b6c09e8e3d0372433409b40419a6e016c00c801b00963c3c6de80631ec2191c01b84cd08de010401e8edb00b2019403b8f57102a10941ce850f1eb901de23780e5007a3b6c3ce88371aba13440bb817d0be60bcc758406588de010401e8edb07960dd45fa839904ca204442e88171ebe209429a8d491c79018e002807b0876109c7ae84eb1ead016625384a51ec621747af403d807a016202dc00520f900f66a1860518ba00146de81491eba44646898f551d6236f40bc914f1ebe00dc1f68437084a3d6c23680ef0bf200f48cd8d36806f) (ReplayFast.packedGroup 6 0xd9e1a38ac486a7103c0374351881e2e9a196c40f17150c562ab8f8f114221a444c884f107e12d2132c1e718da0992189c549075a000a044c8f501121c3a128c20f076900d627f85010e3e1bdc128803485df33a400a42e5a66240e2159c6ff16250a6e18c84b0852b165c00a428f92aa0052108c5c70a3e0fe41704019800615a4012818d00320844007426b8b8e0094590891500621904189423f8aae17fa079c697095203ca08cc2e502322ed2052d31504ae1bdc37280a50859071627e888f0eee22ec0a8884f08a2146a0b6c0250005055e27f87810b6e000c29181c50ad222040ab85e503b205b20abc031018a055a0f6c12111f2151c42241eb80060c540ff41a582a20924159891e8027315411f929708e6004c6538960833b0d0c87b412d840a328207fc295053e090a042cfdd1fae15fc75f4067887e000a01cc51900050096406935b00ce00e4012806f1ad224fc103820f0259019e60e8067004a142c00a935b0756171485f8001173207b4194854d065203fc37586fd01f20bbc04240ff89fa03fc22484930992069456540ff81fe0c1c0e889d080cf337c28c85c5075614a428184f50a5614fc9ad80250a16005403381eb015a067413681ed051e2acc5638a8b14761ca419f826a851f09b41478b8d15e229b4394833f0b4d0a3e3d58b0883db2bf4560829b170d067601c8f8f1132225c450884f108e21a40548b830fae2aea054c5a320aa44842ff4067973200e418e402580ce0eac37a84cb0b8a4b6440e80a9051e245c01240a98b8a0eac29487230dea132c0f680a90cf2136c0ce8943014f09740534067983a1bd4033408590fe219419640678b8a0d4c285835117320eac96c85e726b614ac4ba911b0e7e34d440f806708021b7420e84351c5602121a9c00106a317143b9935b007217141d592d90a1606c41a883d902590d4600a85c50a860c746728f8f1132213c16592e506b60ce40a8852909ea16121a6c23b064214847b88a78866b2e5457e432d879e2eba07dc6f30c6603ea189c1f104790bd62dd801482fb00e45c540f18de605f4196401580060054078825b8ade033a078c0150efe0c6c18f85eb037203c45548075171d03c655b80150efe06e42f3812b01e201d417a40159746103c00a8ba31736000c1f38b970a323aaa07dc23d01f6096c90b430d8d1a473c45242bb8c661bcc05a933b047a04bc6038ed0851f136c189413f872a193c0bc40f199aa39b200ac0150bd603c400a831f173e046455b40f186360052040d07f20fa139c5ff40159746000c09f808115ee4d6c00a8ab71736208c078413f989e0aec0078201051e1c9c19a935b0eb200545cd8a71168e285c3798633027d0aee147855114e10a3e9ad855b002a2e6a040c353010103c674d8b9e8103000c393833517360ed42ad86f30c6608045388a1701022d1c62486f1010704cc04487588103263450b855b14e20c3455b83b5040e083c100863307da30ac23280571d360bac0968511172e2e7c8958b67010602042ab821b1142451443482bb01e20a3c1a6433586a20cd45cd435186a20d9c5d1435186a24b9418c801486cf48541a8c35106820d9c57c831b04ee17ac3328a8486cf0d441a0833506a62bca1a8c33514260d4450c8353a6b600521a8c31b04ee17ac4e5821b14290cd619a855b06a226f41a08a4286a30cfc1a189d8866f086c13b4335942e4aa41a18a7083631904016825f05ae0bf40d88f6483a7005451240f181e2074c300432da6f22fa2195cd630c0d01962ac8064862f0e8c28943158b7a1bf40568459073e126a185c12106cd01962e8806486070584118430199420892046c08d011e459a17ec2d706690bce2e18cc8824f2f9409e8443024d0bae3558c5b0d7d0b9e154863c85b3245c0b4833885a3310435184c7002d0a5e0b58b2684830a5c4b4403d848200f2158c1650db616f42b840ed80060c6407642998e4e21fa03fc07f20b10a4e03f878a851f01fc3d2428980fe1eba143c07f10d50a162638d3881db1b0c3798c6d01da0b7a138c4af04e1078662281e083f331bc0fc4145868e0b1c394873b09ee174c8928541028a0bda141c5d10bb62aaa13cc56b019d09de18f85eb00b109c613884b3094a409a138d023094e40ba120c271046a09047bd42718ec23f0a133c6cb0d9e197c21f424f974a086c55d410d99ee07743c08003057a139c26f891712560dba00ec57d123215f400e810d0146179a086c10d02a63b1c5de800106320d941ac8c5f1d960d1c5638ab3153a1bb46d4410d82a63b1c1a085a902ee3a9c0e88319021a35e456084fd068e200a086c7810709007604580c9019a34247078c2b126e23b44ca834102a616a44c385f10bb6342c42a8805223e248c18c8ec6800331b41d8801d041e081c0008771256a22fc08682db06321d243198724821b14646a692e501f20ec45f58ce90bce2e645df90bf040e083c45f8001219a0c5c3b884ed256a22a402c852d108e04340a1413186860442032c0650262219479741cf86ca067a042cf6f1769020e2eb87011c89020639781cf0bb2424203fc07f049e41244c0407f80fe093c20789a280ff225c8258899109e226c127872700fe021404080030ab60ed41008207041e2414041898f08e2386c4ab822d11ce079c132c3f51195021e37989ae81070b2c127807f0106))) (q (q (ReplayFast.packedGroup 6 0x8a041c01100320ed42ad803f02ce0b2c35a851d0c661d2c16191051ac21d2409b8725023a4b8c01540758c6631b402cc749127500fe00c86330de6000c008803f004a23a403c8313002a44ac02c8a0100ee287202ccb77062a2eaa01fc01116ae00fc00c83b50402156c31986f300221c9c0fa8059155e01d41a1808280eb00445144059807e004400c80030e4e03f4895889b01ba28a201fc0190ab60044540403d85b64aea00cc03d0d6a006437b800300221d2c46d803f06ee0094007874904120814037840f04ae0b2c76e833d08820d140b5831d24ad00fe00c86f711b600f44a7889720960044397803f00b201d412b82cb1dba09846b781a1025a049203ac03d00df103c581882315890166207801512ce0d1476e80f0807f00f400880190dee0784207874b00b200fc4e68a1b104639d403a89dd001e095c1658edd0e9a260c0e48357010d01664a7889720961bdc008872f081e26bc1278abb00b2208c57e8edd04c210aa01fc72f002a0da40088019007a1cbc00a803f04360164411894f113e1f8435a86f703c21d2c73a800f0402451412282b900d201bc12b82cb13060724043c6cb093101be2078372807f103c3a88aa2807b006437b80110e5e103c511803d174a26bc8e580150ea22dc201ec40f0022288c2d78b890ba6159200cc0110306103c00c8ba7081e44ac4508869144a11dc0be40198022103c3a588e9054200640ac8a2314f62d441c44019881e000c00c88e9001e00443a586cb054200fc62282010bd21ad410d803d1b8e34f420791450eb2061c13789c0807f0044397840f146e2b0c54b89cd196e1ad437881128033103c00188e9003200f62fb877d16890066008874b0542056401f4011811a00f404f808700220064037863913f6170c0ee810d057a3e245fc8c73232e2f9c9b386e880df00f41a94019807a103c9ad809f010e004403980190bee2d140ab806e8033004401e840f010e0a8400c8a5f0366421200cc03d010e027c61580b502ae1e8400c40b5807a021c008840f166a3e3c44c883f05420a644ff8a2506860dfa01fc40f007d027e008800f007a103c5d38087007a03ec04f85c700221b440a8832d117a3b041a280b51972005207dc087002200f49ad82a1081e1c9c83280fb10fe1d6444c8ba70d1e335a07dc40f0e961c9c5398ce51f1e228444d886901f608ec59e80dd141503ee20784771449027e043840f007a00443a583bb06563e3c44c883f054242140c08087002200f49ad808d013e103c3a5832b1f1e225c4238b83157608743eb80fb15f9027e01e80870022103c3a5832b011a3e3c1dd80b50596027c07dc2b10029027e2078851043e2d7a046c00f002300f4207935b00de00f42078003004a1bd482b811b00224b946b18f8f112e412c5f7842b0b760d1418e90ce802318e4046801101f6036c207800311e200943a586f520ae0b2c0a8801706563e3c44c884f020e0f3422e81b1013d046e01e840f0006009437a90570596004431c808d018609cc16c81511ac63e3c44c884f020f00541dd831d0b0a342c24340fb8c72023406280d504ba07da043c6391a4e021c191808704ae18e40f28d27001e3b741658209040a09540aa40ed8582249c48b81690675021e0438e75007a103c9ad8003004a1d2c1958f8f112e412c07680f1219d03b601e840f010e39d45be40878dee021c4d780b5881e00f49ad80b501da03c61b38b0281db103c45e8b8a816b00f41a84087881e00f49ad8b4b002a1bdc31c8087016a2d1419685db01da33bc3a78e4511321bfc42782e481db4d6c01e83470236074a05ac03d081e2e2c9578015010e103c01e935b16961bdc31c84fd043a33bc57e847d0e9d021e207803d26b62b12040c63926f2089438384fa807b0ed41038c6d04a21bcc001812f010e02043a58e9b0c7208f4470855b01f6097400a80ed01e21cbc1c980330d864ad40b38575064a04dc8608899112e20fc8258757016a00f420d82b30d4502d68b684751b961212040c6f3000604bc470855b076a3a6c04380fb0c7208f400a8c6d04a2081c07680f10e5e0e4c01986c3256a1d2c1f387810446059c0408c0904a63582040c0031d361bcc31c812f010e08f4470855b076a03ec12e8c6d04a2081c01980ed02ce23241f380b70f023ab439786c3256a0ab414b82d10102041c05a42d187ce02dc3c086151a2602d214bc74b07ce088c00a83930ab6094e8b688df0c6a14fc39390c1113220fc3ab868510fe29841a18384816b02d48f5836e820f077c30a8382816b31b498392e30ac2041c4c2408784a231b43798003025e0ed410380331222156c36180ed01e211c41298691052e02d43838e9b0c7224ec95a874b05a2021c2ba930707fa04dc36f844485a335bc0f3858d22460b7c8d28ead0e960eec8218575077e339c842867d068e198214bc38b0dba05ac63a82d1052d094e2ad80031d36094463686f3025e0ed4103803303ce02dc31c8911127603b4078872f11c20e4c36192b50e964cec351841b135e0c948608899107e0e540b58253260d0e561dd92ed242e364c0148384871f1d244b843859822280a0c0c40f14e627fc1c28343030229a21c2c40f0f66282a1bfc8f914d10dde051800286e71d4457143698ea22db20c0c5af0ba632ec0c0851483d716f40568d1f039e07aa1a9d35b06a5) (ReplayFast.packedGroup 6 0xca200ec0070039000600380008287001c2254139800e050a08ac0070229043e003810e825f001c5da4127800e0c82092c0070591047600384ec8237001c1e24113800e09b2084c007075103e600380f8820f001c4d54105800e139207fc00721a103f600389b281f7001c5c840df800e2aca06ec00715e102d60038b38815f001c54e40ab800e295a054c0071681029e0038b58813f001c5a74089800e2882043c0071455020e00389c480ff001c531407b800e29e203cc007175d01de0038ac080eb001c56e406f800e292a031c007161101860038a3a80b3001c4f0404f800e29b2025c007141d012600389d0807f001c5bc403d909a412c74390c680731ef40a74023800e2b2a010c007150500668de8014802313fc00a400f84620952003c0070ab600443a5815900720084207800f002a3a149ad80f0801f003c00380390032103c2f981c716e5003e008874b0046056489588a110d2001c37b88db00721dbc00c85570b5600f400a81eb001e082410280ab0b9a08fc72281cd0dfe02bc0b18198807b3e3c45088691132213c01c80230ede00642e884f9015100e60108011081e00e45d28afd10464d6c55d4039800e4abc00c402380221d2c0ac86cb0046001c00c86f705e637043a5829a8047004400386f70032370420782f31ac63e3c44b904b1e3a0054010802316022b0c2798ba4804700840374007800e4d6c2078ac5000e00442078bb1000e008420788231605001e0108019002231b431983e7076a115422480070b9205b41bd82eb07921a7489580151132213c48d83650332054473b858716d9001e00c80390e96008400883b508aa18cc3798023000e0fb41cb4023807e29840108cf2800f00fc024801907ce008419f8afd0aae00f489588a110d2227c3f08899107e0ed422a820118da001c0118014809300fc9ad802100222a242058a48807f00641f383bb007a4d6c010803f00b21d6201fc01116ae07d43ac403d80320f9c01080110d6a1afc5e88cdb01fa0c3c5838b7717561bc42d6833f0111001e53f87571d0a3aa48c98467000d008e23081e71195008600c802107ce00640108c6d007a005401186f300060ed429f826b208500f601083b500324aa403d8264804700640108f8f113220fc01189a7059600e45b688972096226c01f904c804700640108f8f112e412c01c803d00462db401fc44918f6330a01ec02107b200449548f8f113220fc01e86f300060ed431982a507da103c01f875708920e4c022839b1986072c35c81bf1c86125c24f80b30ca611ac2338d451a76357c11a90a700c1008e01192e700920062011c019004601260b080190042000c1da86f305960f6410380390cc62db4932912a804715f401083b500324aa431986f3002206640cb85c90b8e013c0598b6d018e2fbc01183450a923a1201fc0210eae0e4c2a4912b1132213c73b815101c24b9c00880190afa00f401086f300060ed4319874b255206640cb876f0b92013c05991c10576031c19786b9071e118a01ec00300420ed400c92a918da18cc379801122da457423a92f10d72036c1f88449020a06b4132879f002a15248958899109e00f49148e76807b000c01083b500324aa43a58c6d07ce45748b686330de64bc406d810507e206b413280110d721e7c2a4912b1136118c16580e1005e007c01e8015089241345b6402180221d2c070803f02b21b2c895889f0fc2008415c915d009208041f98247027201a497283610055012600c800f0d3a0d8c84a402185960b8401f8019057a103c008874b02b244ac45088690d9603841f98d350272008412f8979103e012c031855f17ee049c24c828b19ca00540e691931575008600c803f057a03841f98139185600443a586cb02b23b441a780630462008410b877125ca0d640cf80490055018e00c803f057a03841f9813900221d2c365815900964b941ac802a807f095c37b801902ee00443a581590d96236c895889f0fc20344955803f00c60b2c7f7808d0606104a01fc20104ae098c15c82bf04fa090c12385c106ae037c7c6403b87820b82003c4a1034e17e40778e451b0e03fc003807e80334d6c00180110e961cbc00c86f30c6600fc4a788a110d200ec01288e900f2005403b875116da174419290d48077004400c83b50ab609443198c6d0e9600ec0bf807508e2118448892ba80eb00642ad803f0e5e00ec02c86b500ea07ec3c740758032156c01f872f0076016435a86f31d5a16843c740598cc2208c33e403b800600443978019076a156c01f86b5040e094431986f318da1d2c165803b006623941c88015007a021c3c08059068a45f437f838f198501665f7856302dd00f6636820705961d24220403b80320ed410382510c6631b4008874b005e00ec45f803d194900ee00c83b5005e0b2c008820704a218cc3798c6d0e9600ec06386b900b2118a01dc00300221cbc00c83b50ab600fc4a78aaf0106197c0b38109059602dc28e820704a218cc3798c6d0e96441404680db093e01d400a821f010e3ab4464874908b604dc39287cf04ce13d408e86151f3a177c5068457030a07f41a48bc3042a08641ba803b01d60a4a043c94f11321c9c03b87510d0a2db46068a6080ef253c5018077143d020e1658019076a081c12886330de631b40df80870106023606c80a6810f00443a580c700b2)) (q (ReplayFast.packedGroup 6 0xa3a04bc17902cd023e2ed8b8e81170e4c0be407f85ea071c249406b85964d6c3578003025e05b401f8021010e0424011872b043604440b38121011a1bcc24a824905c201ac10086ff045a330c0539057038e05ec03c406b84920b846e482010dba08b41cd80a6807b0b2c01e4061836e4e4202bc02d05ae07cc0f88bc9272100f65e49391067900ee01d86f30033000c956935b0032015c01f84f90b4a00ec01180790ba20b2c030803d064a1aac41e83c680c3006495680790ba24d6c0118057007e13e42d2803b059600f419287dd107a218c70281ab23261d5c100814707260914470821b025d015e01d8001000500ee030807901f600ec02b80e105960b84972806b02a243ac01140578b8e015a01dc061001e038415e8575026e0c9403f92e525c6022c0c2803a81170a4407f822880ff018419280e1057a04dc2ba83bb02a20594148810501fe1614748884f020621948c981cd045101ae165833d25c6207c0cb406180c2003c165806b02be04340038c730c721f9c6ac84c722da1ba41998992803f007c312406b867a170c00783c12235015e007803b82ca0b2c01d833c803f18ac3f3401982ca061400c808f017e032406580cd003e4ab44964019a55a061400c81bf003e072c26386028033061402b82fd00d623ac0198017003101ae2b8911a80cf075c0ed4057831a06cc0e5400fa036058404582cb06fa003c770403183fa3fb200fc165030a074a004c0070de618cc35c80090b161a6c1d1851701d900260038057000e18cc37986b918da1e0403f87730b7e060428b802f003e0e041c6800901c20b2c3c8400980d2001c379814d00620f9c05b811d0c66013407c83a5018a441400480670a7e01aa03fc00700d2139c31986f30d7231b43c087730c2e060428b803100fe0e9417392f12676395c1b7407f81520262034c0070df603b403f8069000501fe00184df018e001c10686fb255e1e046648633012e01fc33482211c3a188c4be836105b9025e25f80e280ff082c0034069800e4abc10680691986145c017801f062d01a637d86b30351001e47480a7000e10240b38159000e1e040348181199101a6097862f009a00fc27c814a800f059c034800704060082034c15902ce04bc9ad862f0042008c33d8c60800f04bc0ac81670236475c43c87e310de1fdc365804d26b601fc0118677000e153c0ea824300c601a415c80bd17c901fe0108387004501ae0b6814300d60452023c1811d5a1bcc023808700c30b2c0c081dd02ca066c19e881f05c1011e0c0878101c2000c03982cb011a02a4464809d1da2097c0bf80470686018403f804f012e18a40f64047809a03840c0878120be3ab4379800300e602a404e8ed104be05fc0bb816702da1bac0238203015601fc9518b2881531e040ec80d2808f013407081810f02417c75686f30596023403980030dd6232404e83391da205449bc86d90daa097c36b817f015e17340d6809701b6077c1b782b9008e02a405a40af82ce05dc0b68181009a1e0431390af052a073438d818909021f24097815910e5027602680e103021e0482f80030596023403988c902ee4b942f483590c4e0ffc2e6800900ea050c6df8114812f018403f8dbf009d01be47f806f031d01d60308093015d01be037809300e90136001825b009a025c01f409981b61e041a7922b01d1025e001825b012e048404340978f0207742e1930101320c7c3c085c303ba025c3139301255e4ab4246860b2336402c0cc800309e2350c015809d07ae059a04ec09d01ee04ec61d8647186503de6018647181d02760a3813d035e191c70f409783ba1e0498081a701ee470406380c50b86066404b81dd0b8606643c09301034e03dc8e08371013a031c0e18cf701c20be4178824d060a1f9c08c41a783ba170c0cc92af2602069c6a1919b1b3a07bc10ac4151cce0ccc12541ef83ba170c0cc9301034e356467b88cd0b861e041f386e90c821c8428482e0834f4abc0ee878106de0b0c2e18199038645b495682a92602208467b892b0fce069c0f782098e321ba20f7c19903860dbc8b687e7034e093441086e90e420b8432b908f0a1102661b8877301ee0a04021404d84f216fc3c0800326b62fac2b489a5044e0264026890704d2077c0ec81ef130a056436584b683df07641b0835903be16fc3c08003120e2fac1d983a10ad221f467a80a311ee1c7c0f78537056e232406d86210dd107f67fb857f1d8507ee0c1829483ef00440c1852483eb0bd40e381d283d70fb41cc41e787da134a0f1c3ed07a907862be85ca82e315f40b841738afa05ca00ac5990029074e2cd80148397167400a41c98b3e00520e3c45d002906fe22f801482d305a400a41b388c200520d8c459002906b62f18014834f164c00a416b82d600520b2c165002906362828014830b16f400a41838b7200520c0c5b70029004e6268012827f1bb409f405180a2078a013c2cf004d05fe2b4818c82fb15040be408d818a0232000c2d50001011e2da804682fb16ac17d40ed935e0052068c6f704ae18645e580d101da10341e140a9815202ac1a182d282df149c0b3416d82fa05b40b7417d814e16d4043416f807e16cc04341639dd61d6c77e401d803a022402487ab009504660b18014800f001c08c4167800e2eca081c0070205055e003833482ab001c1a6414f800e) (q (ReplayFast.packedGroup 6 0x14ec00ec0df08ee01da00dc009026a03fc1488173003a043c0ab8e2e802f00240de935300420a3a009c00f001a1bdc004800300020b3c49e802700261eec1b2811f0ee606dc0b8818280270024007800d0006005c23d8012802f24f4167802f0dee18e400180250ede060c00b921917da1b9c3828516802f03d41b780a9023d004e006802d010200240018001127a009c00d801f001e002c37b8d27004a123c8d28499026e030c0588028801f003437b8d270012000c01285c7001e34540ba8c650026068c6e08035040a0b6c0ae91a5085e10a4689841706ca020405083a6801b00240018001004a1a2c0398135001a171c01d8d1518ca004c16d82110e360c44933847b2346344c20b86a30e0a1c1c033819f0d4a1262006c00900060004345813500e6007c012806500a617a400b800d0092012c044812b0ba6341a006c009003e01cc02980170596023400180250bd20194000868b00aa07440118011051e07ec0b481bf0366036c019825f1da200341ad835f1a45003602a8009003e01cc0298017000600043458065004a17a40e8800d004703fc6978d4f00c24b8a006c009003e01cc02980170596023400180010d1604d40c1801103f61dcc36c8ed1001a34d4180400d801200440fd801f001a008a02ac01f00f1014e0328009000600040128107003e03e400580790012000c00081670e52010e0e8816d001222a4457904b0f9621a40c5847702a203740a780df0132228a005c00b011100360088183000610ac36981f705de11ec00686a2806700cc029807100a9005e165808d0c720a4415581bd002e1f640c18011130a12fc3f486e903961db402182c3042a0dba032c01f010e00e60048003000200940838039022a0194049854d013d00e60418555007101960048003004a04540b6800102ce00e404989ad013e219423b40398012000c012811500ea04ac00081670e5201ec093815508ee061c01c404d826a03fc14881731a0e34740a9810e804703ec011858100f1008600e8062803f011c004868902da000c2b485bf0f02013400081670e520094204811d01f2021c03288af0f9601bc0e6801f00422f02032c009000615a40fb404780121a240018c2b02fe00b4032804704be00f2032c0091856028a02cc0d5218901160d9816b006500fe57e8341011100865f9801e803304bc03d8afd00ee04e41a382c705da045c630400b8092012c3d58058801300fc0058087001201e418580fa801300fc005808700120484084876911d202cc034806b014e059c0bc8097107a213405580fa801700240018769007e03f401d8063067e008495780790016029c00c82dd02ce4d6c0318023061a03ea00cc0090076018c19f8021255e01e418c80910045002e0018d1f015a019400c800b03fd00660d882fe80170d9403e40098012002c00c80a4801702d41dd803f008a002c04380fb0e5622bc42188f88017018c05a83bb001200fc39580450ed6201400580ad1a3e4d6c0118327034a447a005c063004200fc3958045016a0eec03c80090b92022c16383470e76169c0f4800b02a201fa05ac8e9001102ce2938068815f1cac27b87390f1102ae2ed8f430b0a112431c815303ca018a04bc6f701d901ae27b80fa801300fc05385b10e560114457884300121bdc04b807900d6059c34680fa80d701ac004820b0af501ae011806b01f5025e053803f009a01a4076852709f2025a035c009007e1cac02280a70b6222bc42184f700d601e4026806902f205ba035c0a70b621cac17b88b70d1a018c37f89e302cd0026010803f0e56011405385b1115e210c3b58795015e02ac0978009040215ec011854f00c600ec0354009807e029c2d8872b008a22bc4218021015e02ac09786f30c661dac3ca80090d3615ec1c980230266153c043803b00c5002601f80a70b621cac02288af1086008405780ab0de618cc001887f1176081c059808700d608b41d2824901b24cec00486ff00f2223c07d40b3804202bc1078207007e029c2d8872b008a22bc42180ab025e1cdc37986331152213407e83e7007601e422a83a50af206cc062809d030a246c05981ce81571bcc00180ab11c102be01f872b008a029c2d888af1086224c43a8167024a080c1a5813f009a0c92055c0fb072633aa052c087007e011416980fa80331bd400c407f838e1bd40fa81cb0e3e038a005c6f5038e18e400586e70dfe09241fd4045808a0474022811b041615ec03f86eb01da011403c811b00464aa403180918f5603ea03fc045007e046c03f80630416149c034869b0af601e41c98023064a0d1c2b9407f808a4aa408d4045808a059c01f811300fe022e9ad802280ff03ec07e87650dd61d9c03f82f51d5a071c17a80fb00f2051403180a503ca17b438f8285052901fe82b8079028a018c0e286ff0149011602286eb20ad011607d803f041a1bac03c8045038e330c37f808b038e330c31986e7055e0bd4334807f0936485c00c815a808b0c9403c803f01f613dc32184650eca1bac2e780031d360eb4097873d0156024429c83d1008a498441e884d0b0611241cd40458b9e13dc0578865107e213c6948583008a113c68881ea815f17fc2fe80ef03ce20dc41a8815104e07ac4148045111102ae2e784f71092212c41f884f10ce34a43e08195010d02a60e08170813b06143b940998b9a) (ReplayFast.packedGroup 6 0x20c7c000831b05c600042f58001001e31bc00280070006004c0068009171e41dc3bf8c0925ca448c51683550376362c34f8263018209fc13e842f086a108c4f9800b00320044095809d1cd202e42fc8a1c801739b40a08c96800f002c0078017045600040028007045e1e4c00a847f019d002e003800a802f0004001800f000e1b140fc80150009004e0018001019e004c007866d04560014006853f002e34ac00e801b017610ec217843500b6007c1488d39093e12fc0108fdf1ff23fcc075846711c6203c41981e68043017414f86771cca3f8c7ea8fe101d6238c41781290511007e000800f0cda08ac05d80050ace19dc7328141046a058c1ae8fa0803b0014003801b2665005e009800f0cda001c00b870901ae131c2628137266a3f3a00bc00f0cda0072009c00f0cda08ac0098009002e007601b8708802f19b40038709092e127c26084c51f963f247e3804106f210bc0f18fc504f62062009cd2b001e19b41158005000e003400b8009003a3f4c7388275002602ea00ec0050ce219dc00e80bb1cca004e21d805b0282004a00ec007001a09d42118fd0802f003c336822b002e002400dc005000e108c212801d00363f4c3388fd08037001400d86711dea0d746b0401b8036400a00ecc430ce2006e11c8c9a802f003c336822b000a003405d90bd170a002421d843500b6004c2fc8fe30cee3fe2009c0072666004c775835d1c21004e33b8ef706ba017a007c00100260a9c6c584e1019e000c5038005056a017c6b08423001e00040068007002617ac00180cf0ada0a9c6c581cd077614fc5c791d1175500567e88213046608dc2a58f2d232a3e7a009c001000e035409b8e610efe0db42708940802300042f5821b011d001e000800d068a1dfc2f5836d06d60734080935b002211249b88007002600541418017055209dc85e801a802f000400685eb0efe0d141b681cd26b60044224836b0202001c009801500360a0c9b8801704ed006e5c783071579005e85e84c10e110056000800d0efe0d141b6836b02020044003801326b633542f581b91ae60cdc0474013800217ac00893710efe000c067935b19aa06e41a2836b06da04040098177013a061437582df0e460b1438e82cb002a21ec0c886ab0d8e10ec217843505c61f3c100827f058641ec146801b1ae606d400b401b800217ac00180cf0ada4d6c55280f11592475c317886f015e2ac200bc0010bd600449b8877f26b633540dc83450a8a35cc138827701360ba40728e63050e1e646ae401380021dfc1a2836b06da04040068d9305860b8c000800d0efe0d141b6836b025a45cc5ee8273002209fc90c9137239a0bd416f82cf12720004006877f068a0db484f836b0bd641a408084ef04c600449b8935b19aa06e413b8017068a4bdc9638775002500665c785d31579005e6b98f8b217a0902009c5671fd60cc46a9401180021dfc1a2836b06da003400881bd17ba004c46b81c8802700043bf834506d6004400180cf0ada003400981e10ee60db46c98101058609fc17140138002000c067877f068a0db400680111b2617ac9ad8cb106d6040416f82e30e3a0b3c89b887b00a20b0c21783eb12e50046000877f068a0db4008819300260612008c0010efe0d141b5836d0202003400880d9029201640eb801705be1c8c1678094802f0034008805903a6004e000800d002201643bf8003019e4d6c66a83451c2a004c1b582a9051a17ac13b805d002e10ec21784350a620214079803101d60a244178019011e086c141401990523fc200bc00100221dfc1a2836b05520a8c104887a8027000400180cf08460302008c0010efe0d141b681d70bd64d6c658800306d6040406d801107ba07fc161401180021dfc1a2836d06d6040416180010bd64d6c6588003019e07fc16f871d07d610bc43d400f8cee3844647400d84b20002005c2df09ba042c8cc829c8013033c000400780b20c22000d35b000600346588749001e004c0008069002e446c00482cb03421d2410284408003001c00582010012000c0008025020e00343a4800f002605b4658812f02ce011c972801100da0bbc07f8019109a006c0a88d0b009e04c4025401b8012000c0008167001a04bc01281070016080400c904b25323b645f7401990de251a008c0570022423a005c01b05c1001e0068009000600040038003001200343a4800f002603e40008025020e4a640b38729001600e402180188037002400180250002003c006874900260b2c1668cb1194e1c8c291800b0072006c07c810702da4a640b3872916fe0bbc29f80ff02aa067400c401b801600247ec804d05dd004e0048001004a00ec68a817518ca0b6c108400f801200346588003000200b4345893d004e0564365800f0b8e068c0738d2d024600aa007c00900060094000868b0236059c006812f0c5e24f410081590c9621dc43486cb196200b40bf802702da003c00583b9007e0d0423b80dc801f0ab437b8edd04ae111c3a6802a801b002400180250c720034693800f00260b2c0f280d11796095c7f781a1040a011401e802f0a2d004e007800d0012007c00180170a06004a00bc009004a00040b387290236002c0b6801700360084147815100c60d049ac88a910ca1ffc88f801c8043002c0b685cd00c60d049ac88a910ca)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34013 : (runProg 6 (evenMask 217) (s34013,get4 s34013 0) p34013).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.H4 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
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
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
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
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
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
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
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
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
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
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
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
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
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
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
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
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2752 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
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
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4073 := (m.poolC true [13, 35] [2] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 37] [2] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [2] 1 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4637 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5957 := (m.poolC false [3, 9] [57] 0 0 (by decide))
  have Z6021 := (m.poolC false [3, 51] [57] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6281 := (m.poolC false [12, 46] [57] 0 0 (by decide))
  have Z6557 := (m.poolC false [27, 46] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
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
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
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
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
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
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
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
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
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
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h12 h20 h28 h56 h63 h64 h74 h76 h84 h90 h94 h96 h107 h117 h120 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u32 := (R u96 Z1606 96)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s34013 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3591,(R Z7767 u28 28),(R u1 Z4 1)⟩,⟨Z864,Z5016,Z864,Z864⟩,⟨Z1828,Z6749,Z1828,Z1828⟩,⟨(R Z2480 u64 64),(R Z7161 u74 74),(R Z2480 u64 64),(R Z2480 u64 64)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3821,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1118,(R (R Z5304 u56 56) u120 120),Z1118,Z1118⟩,⟨Z1959,Z6833,Z1959,Z1959⟩,⟨Z2642,Z7270,Z2642,Z2642⟩⟩,⟨⟨(R u71 Z368 71),Z4228,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1379,Z5572,Z1379,Z1379⟩,⟨(R u121 Z2117 121),Z6909,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u63 Z2842 63),Z7474,(R u63 Z2842 63),(R u63 Z2842 63)⟩⟩,⟨⟨Z664,(R (R (R Z4611 u56 56) u107 107) u120 120),Z664,Z664⟩,⟨(R u65 Z1692 65),(R Z5794 u107 107),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2313,(R Z7056 u74 74),Z2313,Z2313⟩,⟨(R u126 (R u96 Z3306 96) 126),Z7634,(R u126 (R u96 Z3306 96) 126),(R u126 (R u96 Z3306 96) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3651,Z7823,(R u65 Z25 65)⟩,⟨Z958,Z5040,Z958,Z958⟩,⟨Z1851,Z6766,Z1851,Z1851⟩,⟨Z2501,Z7191,Z2501,Z2501⟩⟩,⟨⟨Z287,Z3863,Z287,Z287⟩,⟨(R u7 Z1149 7),Z5466,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u7 Z1981 7),Z6852,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2661,Z7300,Z2661,Z2661⟩⟩,⟨⟨(R u12 Z453 12),Z4362,(R u12 Z453 12),(R u12 Z453 12)⟩,⟨Z1447,(R (R Z5684 u56 56) u120 120),Z1447,Z1447⟩,⟨Z2173,Z6934,Z2173,Z2173⟩,⟨(R u121 Z2962 121),(R Z7512 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z705,(R (R Z4682 u56 56) u120 120),Z705,Z705⟩,⟨Z1740,Z5830,Z1740,Z1740⟩,⟨Z2348,(R Z7074 u74 74),Z2348,Z2348⟩,⟨Z3378,(R Z7690 u28 28),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3710,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u20 Z989 20),(R Z5226 u107 107),(R u20 Z989 20),(R u20 Z989 20)⟩,⟨Z1867,Z6788,Z1867,Z1867⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7220,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u71 Z319 71),Z3886,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u96 Z1222 96),Z5492,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R u71 Z2019 71),Z6871,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2694,(R Z7356 u28 28),Z2694,Z2694⟩⟩,⟨⟨(R u12 Z551 12),Z4494,(R u12 Z551 12),(R u12 Z551 12)⟩,⟨(R u62 Z1510 62),(R Z5723 u107 107),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨Z2243,Z6983,Z2243,Z2243⟩,⟨(R u57 Z3034 57),(R Z7568 u28 28),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u71 Z745 71),Z4931,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1760,(R Z6713 u74 74),Z1760,Z1760⟩,⟨(R u126 Z2388 126),(R Z7101 u74 74),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3443,Z7727,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3757,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1070,(R (R Z5274 u56 56) u120 120),Z1070,Z1070⟩,⟨(R u117 Z1914 117),Z6811,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2605,(R Z7248 u28 28),Z2605,Z2605⟩⟩,⟨⟨(R u7 Z336 7),Z4100,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R (R u90 (R Z1339 u74 74) 90) u94 94) u122 122),Z5543,(R (R (R u90 (R Z1339 u74 74) 90) u94 94) u122 122),(R (R (R u90 (R Z1339 u74 74) 90) u94 94) u122 122)⟩,⟨Z2067,(R Z6890 u74 74),Z2067,Z2067⟩,⟨(R (R u117 Z2766 117) u125 125),Z7428,(R (R u117 Z2766 117) u125 125),(R (R u117 Z2766 117) u125 125)⟩⟩,⟨⟨Z631,Z4558,Z631,Z631⟩,⟨(R u96 Z1649 96),(R (R (R Z5758 u56 56) u107 107) u120 120),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2259,(R Z7037 u74 74),Z2259,Z2259⟩,⟨(R Z3120 u122 122),(R Z7595 u28 28),(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨(R Z806 u76 76),Z4977,(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1797,(R Z6733 u74 74),Z1797,Z1797⟩,⟨Z2423,(R (R Z7133 u28 28) u74 74),Z2423,Z2423⟩,⟨Z3512,(R Z7748 u28 28),Z3512,Z3512⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3610,Z7782,(R u1 Z12 1)⟩,⟨(R u90 Z907 90),(R Z5022 u107 107),(R u90 Z907 90),(R u90 Z907 90)⟩,⟨Z1833,Z6753,Z1833,Z1833⟩,⟨Z2485,(R Z7167 u74 74),Z2485,Z2485⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3830,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1127 u94 94),(R (R Z5428 u56 56) u120 120),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z1963,Z6837,Z1963,Z1963⟩,⟨Z2646,Z7276,Z2646,Z2646⟩⟩,⟨⟨Z387,Z4322,Z387,Z387⟩,⟨Z1386,(R (R Z5584 u56 56) u120 120),Z1386,Z1386⟩,⟨(R Z2131 u107 107),Z6918,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R (R Z2876 u120 120) u127 127),Z7484,(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨Z675,Z4624,Z675,Z675⟩,⟨(R u65 Z1700 65),(R Z5802 u107 107),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2320 u61 61),(R Z7061 u74 74),(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨Z3321,(R Z7648 u28 28),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3665,Z7827,(R u65 Z29 65)⟩,⟨(R Z967 u84 84),(R (R Z5048 u56 56) u120 120),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1855,Z6771,Z1855,Z1855⟩,⟨Z2505,Z7196,Z2505,Z2505⟩⟩,⟨⟨Z291,Z3873,Z291,Z291⟩,⟨(R u71 Z1165 71),(R Z5473 u107 107),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u7 Z1990 7),Z6858,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2665,Z7308,Z2665,Z2665⟩⟩,⟨⟨(R u12 Z500 12),Z4380,(R u12 Z500 12),(R u12 Z500 12)⟩,⟨(R Z1470 u61 61),(R (R Z5695 u56 56) u120 120),(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨(R (R Z2187 u74 74) u122 122),Z6939,(R (R Z2187 u74 74) u122 122),(R (R Z2187 u74 74) u122 122)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7518,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z4698 u56 56) u120 120),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1746,Z5841,Z1746,Z1746⟩,⟨(R u62 Z2358 62),(R Z7078 u74 74),(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3385,(R Z7695 u28 28),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3718,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1023,(R (R Z5232 u56 56) u120 120),Z1023,Z1023⟩,⟨Z1871,Z6793,Z1871,Z1871⟩,⟨Z2581,Z7224,Z2581,Z2581⟩⟩,⟨⟨(R u71 Z324 71),Z4062,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u121 (R u90 Z1265 90) 121),(R (R Z5500 u56 56) u120 120),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨Z2030,Z6876,Z2030,Z2030⟩,⟨(R Z2713 u120 120),Z7364,(R Z2713 u120 120),(R Z2713 u120 120)⟩⟩,⟨⟨(R u12 Z559 12),Z4516,(R u12 Z559 12),(R u12 Z559 12)⟩,⟨(R u63 Z1568 63),Z5730,(R u63 Z1568 63),(R u63 Z1568 63)⟩,⟨Z2247,(R Z6993 u28 28),Z2247,Z2247⟩,⟨(R (R Z3069 u107 107) u127 127),Z7581,(R (R Z3069 u107 107) u127 127),(R (R Z3069 u107 107) u127 127)⟩⟩,⟨⟨(R u71 Z751 71),Z4955,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1764,Z6718,Z1764,Z1764⟩,⟨(R u126 Z2394 126),(R Z7106 u74 74),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3454,(R Z7735 u28 28),Z3454,Z3454⟩⟩⟩,⟨⟨⟨Z141,Z3762,Z141,Z141⟩,⟨Z1082,(R Z5279 u107 107),Z1082,Z1082⟩,⟨Z1928,Z6815,Z1928,Z1928⟩,⟨(R Z2611 u122 122),(R Z7252 u28 28),(R Z2611 u122 122),(R Z2611 u122 122)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4112 u56 56) u120 120),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1358,Z5549,Z1358,Z1358⟩,⟨(R Z2077 u120 120),(R Z6894 u74 74),(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R (R u117 Z2771 117) u125 125),(R Z7445 u28 28),(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨Z641,Z4568,Z641,Z641⟩,⟨(R u96 (R Z1653 u94 94) 96),Z5768,(R u96 (R Z1653 u94 94) 96),(R u96 (R Z1653 u94 94) 96)⟩,⟨Z2279,(R Z7041 u74 74),Z2279,Z2279⟩,⟨(R u62 Z3193 62),Z7608,(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨(R u1 Z823 1),Z5000,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1816 u107 107),(R Z6737 u74 74),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R Z2449 u107 107),(R Z7143 u74 74),(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3524,(R Z7752 u28 28),Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3632,Z7799,(R u1 Z16 1)⟩,⟨(R Z913 u84 84),Z5029,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1837,Z6757,Z1837,Z1837⟩,⟨Z2489,Z7176,Z2489,Z2489⟩⟩,⟨⟨Z247,Z3839,Z247,Z247⟩,⟨(R u7 Z1135 7),Z5454,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1969,(R Z6842 u28 28),Z1969,Z1969⟩,⟨Z2651,Z7287,Z2651,Z2651⟩⟩,⟨⟨(R u1 Z401 1),(R Z4334 u107 107),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1390,Z5665,Z1390,Z1390⟩,⟨Z2154,(R Z6922 u28 28),Z2154,Z2154⟩,⟨(R u57 Z2945 57),Z7494,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z680,(R (R Z4640 u56 56) u120 120),Z680,Z680⟩,⟨Z1706,(R (R (R Z5814 u56 56) u107 107) u120 120),Z1706,Z1706⟩,⟨Z2334,(R Z7065 u74 74),Z2334,Z2334⟩,⟨Z3333,Z7661,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3677,Z7834,(R u65 Z33 65)⟩,⟨(R u20 Z973 20),Z5212,(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z1859,Z6776,Z1859,Z1859⟩,⟨(R u121 Z2535 121),Z7200,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨Z295,Z3877,Z295,Z295⟩,⟨(R u71 Z1172 71),(R (R (R Z5478 u56 56) u107 107) u120 120),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u7 Z1996 7),Z6863,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u20 Z2670 20),(R Z7322 u28 28),(R u20 Z2670 20),(R u20 Z2670 20)⟩⟩,⟨⟨(R Z540 u76 76),(R (R Z4411 u56 56) u120 120),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1485,Z5709,Z1485,Z1485⟩,⟨Z2198,Z6950,Z2198,Z2198⟩,⟨(R u57 Z3020 57),(R Z7526 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z4723 u56 56) u120 120),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1752,(R (R Z5854 u56 56) u120 120),Z1752,Z1752⟩,⟨(R u62 Z2365 62),(R Z7084 u74 74),(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3415,Z7701,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3737,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1047 u53 53),Z5260,(R Z1047 u53 53),(R Z1047 u53 53)⟩,⟨(R Z1895 u53 53),Z6801,(R Z1895 u53 53),(R Z1895 u53 53)⟩,⟨Z2586,(R Z7238 u28 28),Z2586,Z2586⟩⟩,⟨⟨(R u71 Z328 71),Z4074,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u121 Z1274 121),(R Z5533 u107 107),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2052,Z6881,Z2052,Z2052⟩,⟨(R (R Z2718 u84 84) u120 120),Z7386,(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩⟩,⟨⟨Z599,Z4528,Z599,Z599⟩,⟨(R u96 Z1582 96),Z5738,(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨(R u12 Z2251 12),(R Z6999 u28 28),(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨(R (R Z3094 u28 28) u64 64),Z7586,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u12 Z771 12),Z4964,(R u12 Z771 12),(R u12 Z771 12)⟩,⟨Z1779,Z6723,Z1779,Z1779⟩,⟨(R u63 Z2404 63),(R Z7123 u74 74),(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3471,(R Z7739 u28 28),Z3471,Z3471⟩⟩⟩,⟨⟨⟨Z180,Z3776,Z180,Z180⟩,⟨Z1101,(R (R Z5289 u56 56) u120 120),Z1101,Z1101⟩,⟨Z1949,Z6820,Z1949,Z1949⟩,⟨Z2620,(R Z7256 u28 28),Z2620,Z2620⟩⟩,⟨⟨(R u7 Z344 7),Z4196,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1368,(R Z5557 u107 107),Z1368,Z1368⟩,⟨(R Z2081 u120 120),(R Z6898 u74 74),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u62 Z2792 62),(R Z7449 u28 28),(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨Z649,(R (R Z4580 u56 56) u120 120),Z649,Z649⟩,⟨(R u96 (R Z1658 u94 94) 96),Z5774,(R u96 (R Z1658 u94 94) 96),(R u96 (R Z1658 u94 94) 96)⟩,⟨(R Z2289 u107 107),(R Z7046 u74 74),(R Z2289 u107 107),(R Z2289 u107 107)⟩,⟨(R u126 Z3207 126),Z7616,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u65 Z843 65),Z5005,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1820,(R Z6741 u74 74),Z1820,Z1820⟩,⟨(R (R Z2453 u107 107) u127 127),(R Z7150 u74 74),(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,⟨Z3533,(R Z7756 u28 28),Z3533,Z3533⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3644,Z7813,(R u65 Z20 65)⟩,⟨(R u20 Z924 20),Z5034,(R u20 Z924 20),(R u20 Z924 20)⟩,⟨Z1847,Z6761,Z1847,Z1847⟩,⟨Z2497,Z7182,Z2497,Z2497⟩⟩,⟨⟨Z270,Z3859,Z270,Z270⟩,⟨(R u7 Z1143 7),Z5459,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1974,(R Z6846 u28 28),Z1974,Z1974⟩,⟨Z2657,Z7295,Z2657,Z2657⟩⟩,⟨⟨(R u65 Z428 65),Z4350,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u96 (R u90 Z1421 90) 96),(R Z5673 u107 107),(R u96 (R u90 Z1421 90) 96),(R u96 (R u90 Z1421 90) 96)⟩,⟨Z2161,Z6926,Z2161,Z2161⟩,⟨(R u121 Z2955 121),Z7498,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R (R Z701 u74 74) u94 94),Z4654,(R (R Z701 u74 74) u94 94),(R (R Z701 u74 74) u94 94)⟩,⟨Z1735,Z5821,Z1735,Z1735⟩,⟨(R Z2344 u125 125),(R Z7070 u74 74),(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3372,Z7675,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3694,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u20 Z980 20),(R (R Z5219 u56 56) u120 120),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨Z1863,(R Z6783 u28 28),Z1863,Z1863⟩,⟨(R u121 (R u117 Z2544 117) 121),Z7209,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R u7 Z304 7),Z3881,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1182,Z5486,Z1182,Z1182⟩,⟨(R u71 Z2012 71),Z6867,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2680,Z7337,Z2680,Z2680⟩⟩,⟨⟨(R Z545 u107 107),Z4474,(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R (R Z1496 u94 94) u125 125),Z5715,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨Z2210,Z6965,Z2210,Z2210⟩,⟨(R u63 (R u57 Z3030 57) 63),Z7559,(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨(R u71 Z736 71),Z4927,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1756,Z6021,Z1756,Z1756⟩,⟨(R u126 Z2380 126),(R Z7095 u74 74),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3430,Z7714,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3752,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1060,(R Z5268 u107 107),Z1060,Z1060⟩,⟨Z1902,Z6806,Z1902,Z1902⟩,⟨Z2596,Z7243,Z2596,Z2596⟩⟩,⟨⟨(R u71 Z332 71),(R Z4086 u107 107),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u121 Z1280 121),Z5537,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2056 u56 56),(R Z6886 u74 74),(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R u117 Z2755 117),Z7412,(R u117 Z2755 117),(R u117 Z2755 117)⟩⟩,⟨⟨Z623,(R (R Z4544 u56 56) u120 120),Z623,Z623⟩,⟨(R u96 Z1638 96),(R (R Z5750 u56 56) u120 120),(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨(R u12 Z2255 12),Z7022,(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z3116,(R Z7591 u28 28),Z3116,Z3116⟩⟩,⟨⟨(R u96 Z794 96),Z4971,(R u96 Z794 96),(R u96 Z794 96)⟩,⟨Z1790,Z6727,Z1790,Z1790⟩,⟨(R u63 Z2411 63),(R (R Z7128 u28 28) u74 74),(R u63 Z2411 63),(R u63 Z2411 63)⟩,⟨Z3503,(R Z7743 u28 28),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),Z3783,(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1106,Z5296,Z1106,Z1106⟩,⟨Z1954,Z6826,Z1954,Z1954⟩,⟨Z2633,Z7265,Z2633,Z2633⟩⟩,⟨⟨(R u71 Z364 71),Z4216,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1374,Z5564,Z1374,Z1374⟩,⟨(R u57 Z2089 57),Z6903,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 Z2815 126),Z7455,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z653,(R Z4594 u107 107),Z653,Z653⟩,⟨(R u1 Z1672 1),(R (R Z5786 u56 56) u120 120),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2293 u76 76) u107 107),(R Z7050 u74 74),(R (R Z2293 u76 76) u107 107),(R (R Z2293 u76 76) u107 107)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),Z7627,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u65 Z851 65),(R Z5012 u107 107),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1824,(R Z6745 u74 74),Z1824,Z1824⟩,⟨Z2463,(R Z7155 u74 74),Z2463,Z2463⟩,⟨Z3574,(R Z7762 u28 28),Z3574,Z3574⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3595,(R Z7768 u28 28),(R u1 Z5 1)⟩,⟨(R u20 Z877 20),(R (R Z5018 u56 56) u120 120),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z1829,Z6750,Z1829,Z1829⟩,⟨Z2481,(R Z7162 u74 74),Z2481,Z2481⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3823,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1121,(R (R Z5310 u56 56) u120 120),Z1121,Z1121⟩,⟨Z1960,Z6834,Z1960,Z1960⟩,⟨Z2643,Z7273,Z2643,Z2643⟩⟩,⟨⟨(R u71 Z369 71),Z4232,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1381,(R (R Z5574 u56 56) u120 120),Z1381,Z1381⟩,⟨(R u121 Z2119 121),Z6911,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R Z2848 u53 53) u56 56),Z7476,(R (R Z2848 u53 53) u56 56),(R (R Z2848 u53 53) u56 56)⟩⟩,⟨⟨Z666,(R (R (R Z4612 u56 56) u107 107) u120 120),Z666,Z666⟩,⟨(R u65 Z1694 65),(R Z5796 u107 107),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2316 u61 61),(R Z7057 u74 74),(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨Z3317,Z7637,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3656,Z7824,(R u65 Z26 65)⟩,⟨Z961,Z5042,Z961,Z961⟩,⟨Z1852,Z6767,Z1852,Z1852⟩,⟨Z2502,(R Z7192 u28 28),Z2502,Z2502⟩⟩,⟨⟨Z288,Z3864,Z288,Z288⟩,⟨(R u71 Z1158 71),Z5467,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u7 Z1984 7),Z6854,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2662,Z7301,Z2662,Z2662⟩⟩,⟨⟨(R Z465 u26 26),Z4364,(R Z465 u26 26),(R Z465 u26 26)⟩,⟨Z1450,(R (R Z5690 u56 56) u120 120),Z1450,Z1450⟩,⟨(R Z2183 u122 122),(R Z6936 u28 28),(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨(R u121 Z2963 121),Z7513,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z4683 u56 56) u120 120),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1741,(R (R Z5835 u56 56) u120 120),Z1741,Z1741⟩,⟨(R u62 Z2351 62),(R Z7075 u74 74),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3380,(R Z7691 u28 28),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3713,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R u20 Z992 20) u28 28),Z5227,(R (R u20 Z992 20) u28 28),(R (R u20 Z992 20) u28 28)⟩,⟨Z1868,Z6789,Z1868,Z1868⟩,⟨Z2560,Z7221,Z2560,Z2560⟩⟩,⟨⟨(R u71 Z320 71),(R Z3939 u107 107),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R Z1231 u84 84) u120 120),Z5494,(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R u71 Z2021 71),Z6872,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z2695,(R Z7357 u28 28),Z2695,Z2695⟩⟩,⟨⟨(R u12 Z553 12),(R (R Z4502 u56 56) u120 120),(R u12 Z553 12),(R u12 Z553 12)⟩,⟨(R u62 Z1520 62),Z5725,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2244,Z6986,Z2244,Z2244⟩,⟨(R u121 Z3046 121),Z7569,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z4934 u56 56) u120 120),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1761,Z6715,Z1761,Z1761⟩,⟨(R u126 Z2390 126),(R Z7102 u74 74),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3446,Z7728,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3758,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1076,Z5275,Z1076,Z1076⟩,⟨Z1919,Z6812,Z1919,Z1919⟩,⟨(R Z2607 u122 122),(R Z7249 u28 28),(R Z2607 u122 122),(R Z2607 u122 122)⟩⟩,⟨⟨(R u7 Z337 7),Z4102,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R (R u90 (R Z1340 u74 74) 90) u94 94) u122 122),Z5545,(R (R (R u90 (R Z1340 u74 74) 90) u94 94) u122 122),(R (R (R u90 (R Z1340 u74 74) 90) u94 94) u122 122)⟩,⟨Z2069,(R (R Z6891 u28 28) u74 74),Z2069,Z2069⟩,⟨(R (R u117 Z2767 117) u125 125),Z7438,(R (R u117 Z2767 117) u125 125),(R (R u117 Z2767 117) u125 125)⟩⟩,⟨⟨Z632,Z4560,Z632,Z632⟩,⟨(R u96 Z1650 96),(R Z5759 u107 107),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u12 Z2260 12),(R Z7038 u74 74),(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨(R Z3123 u122 122),(R Z7596 u28 28),(R Z3123 u122 122),(R Z3123 u122 122)⟩⟩,⟨⟨Z811,(R Z4993 u107 107),Z811,Z811⟩,⟨(R Z1813 u107 107),(R Z6734 u74 74),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨Z2429,(R (R Z7134 u28 28) u74 74),Z2429,Z2429⟩,⟨Z3515,(R Z7749 u28 28),Z3515,Z3515⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3611,Z7785,(R u1 Z13 1)⟩,⟨(R u90 Z908 90),(R Z5023 u107 107),(R u90 Z908 90),(R u90 Z908 90)⟩,⟨Z1834,(R Z6754 u28 28),Z1834,Z1834⟩,⟨Z2486,(R Z7168 u74 74),Z2486,Z2486⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3833,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1128 u94 94),Z5429,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z1965,(R Z6839 u28 28),Z1965,Z1965⟩,⟨Z2647,Z7278,Z2647,Z2647⟩⟩,⟨⟨(R u1 Z389 1),Z4328,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1387,Z5657,Z1387,Z1387⟩,⟨Z2136,Z6919,Z2136,Z2136⟩,⟨(R u57 Z2936 57),Z7489,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨Z676,Z4628,Z676,Z676⟩,⟨(R u65 Z1701 65),(R (R (R Z5804 u56 56) u107 107) u120 120),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2325,(R Z7062 u74 74),Z2325,Z2325⟩,⟨Z3324,(R Z7649 u28 28),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3666,Z7828,(R u65 Z30 65)⟩,⟨(R Z968 u84 84),(R (R Z5054 u56 56) u120 120),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1856,Z6772,Z1856,Z1856⟩,⟨Z2506,Z7197,Z2506,Z2506⟩⟩,⟨⟨Z292,Z3874,Z292,Z292⟩,⟨(R u71 Z1167 71),(R Z5474 u107 107),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u7 Z1992 7),Z6859,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2666,Z7309,Z2666,Z2666⟩⟩,⟨⟨(R u12 Z503 12),Z4382,(R u12 Z503 12),(R u12 Z503 12)⟩,⟨(R Z1472 u61 61),Z5696,(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨(R (R Z2188 u74 74) u122 122),Z6940,(R (R Z2188 u74 74) u122 122),(R (R Z2188 u74 74) u122 122)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7520,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4699 u56 56) u120 120),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1749,(R (R Z5844 u56 56) u120 120),Z1749,Z1749⟩,⟨(R u62 Z2360 62),(R Z7079 u74 74),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3386,(R Z7696 u28 28),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3719,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1025,Z5233,Z1025,Z1025⟩,⟨Z1873,Z6794,Z1873,Z1873⟩,⟨Z2582,Z7225,Z2582,Z2582⟩⟩,⟨⟨(R u71 Z325 71),Z4064,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u121 (R u90 Z1268 90) 121),(R (R Z5506 u56 56) u120 120),(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨Z2035,Z6878,Z2035,Z2035⟩,⟨(R (R Z2714 u84 84) u120 120),Z7367,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩⟩,⟨⟨(R u12 Z561 12),(R Z4518 u107 107),(R u12 Z561 12),(R u12 Z561 12)⟩,⟨(R Z1574 u32 32),Z5732,(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨Z2248,(R Z6995 u28 28),Z2248,Z2248⟩,⟨Z3071,Z7582,Z3071,Z3071⟩⟩,⟨⟨Z754,Z4958,Z754,Z754⟩,⟨Z1765,Z6719,Z1765,Z1765⟩,⟨Z2396,(R Z7112 u74 74),Z2396,Z2396⟩,⟨Z3456,(R Z7736 u28 28),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u20 (R u12 Z155 12) 20),Z3763,(R u20 (R u12 Z155 12) 20),(R u20 (R u12 Z155 12) 20)⟩,⟨Z1086,(R (R (R Z5282 u56 56) u107 107) u120 120),Z1086,Z1086⟩,⟨Z1931,Z6816,Z1931,Z1931⟩,⟨(R Z2612 u122 122),(R Z7253 u28 28),(R Z2612 u122 122),(R Z2612 u122 122)⟩⟩,⟨⟨(R u7 Z341 7),Z4114,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1361,(R Z5551 u107 107),Z1361,Z1361⟩,⟨Z2078,(R Z6895 u74 74),Z2078,Z2078⟩,⟨Z2772,(R Z7446 u28 28),Z2772,Z2772⟩⟩,⟨⟨Z644,Z4570,Z644,Z644⟩,⟨(R u96 (R Z1654 u94 94) 96),Z5769,(R u96 (R Z1654 u94 94) 96),(R u96 (R Z1654 u94 94) 96)⟩,⟨Z2280,(R Z7042 u74 74),Z2280,Z2280⟩,⟨(R (R u62 (R Z3194 u61 61) 62) u64 64),Z7613,(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩⟩,⟨⟨(R u1 Z825 1),Z5002,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R Z1817 u107 107),(R (R Z6738 u28 28) u74 74),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R (R Z2450 u107 107) u127 127),(R Z7145 u74 74),(R (R Z2450 u107 107) u127 127),(R (R Z2450 u107 107) u127 127)⟩,⟨Z3525,(R Z7753 u28 28),Z3525,Z3525⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3633,Z7801,(R u1 Z17 1)⟩,⟨Z917,Z5030,Z917,Z917⟩,⟨Z1838,Z6758,Z1838,Z1838⟩,⟨Z2491,(R Z7178 u28 28),Z2491,Z2491⟩⟩,⟨⟨Z267,Z3840,Z267,Z267⟩,⟨(R u7 Z1137 7),Z5456,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1971,(R Z6843 u28 28),Z1971,Z1971⟩,⟨Z2652,Z7288,Z2652,Z2652⟩⟩,⟨⟨(R u1 Z402 1),Z4340,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1391,(R (R Z5669 u56 56) u120 120),Z1391,Z1391⟩,⟨Z2157,Z6923,Z2157,Z2157⟩,⟨(R u57 Z2946 57),Z7495,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z682,Z4642,Z682,Z682⟩,⟨Z1712,Z5817,Z1712,Z1712⟩,⟨Z2336,(R Z7066 u74 74),Z2336,Z2336⟩,⟨Z3337,Z7667,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3689,Z7844,(R u65 Z34 65)⟩,⟨(R u20 Z974 20),(R Z5213 u107 107),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨Z1860,Z6779,Z1860,Z1860⟩,⟨(R u121 (R u117 Z2538 117) 121),Z7203,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨Z296,Z3878,Z296,Z296⟩,⟨(R u71 Z1174 71),(R Z5479 u107 107),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u7 Z1997 7),Z6864,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2674,Z7326,Z2674,Z2674⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R (R Z4412 u56 56) u120 120),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨Z1487,Z5710,Z1487,Z1487⟩,⟨Z2204,Z6953,Z2204,Z2204⟩,⟨(R u57 Z3021 57),(R Z7528 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4724 u56 56) u120 120),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1753,(R (R Z5860 u56 56) u120 120),Z1753,Z1753⟩,⟨(R u62 Z2367 62),(R Z7088 u74 74),(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3425,Z7706,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3739,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1049 u53 53),Z5261,(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R Z1897 u53 53),Z6802,(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨Z2589,Z7240,Z2589,Z2589⟩⟩,⟨⟨(R u71 Z329 71),Z4078,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u121 Z1276 121),Z5534,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2053 u56 56),Z6883,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u117 Z2748 117),Z7398,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z609,Z4532,Z609,Z609⟩,⟨(R u96 Z1584 96),(R (R Z5740 u56 56) u120 120),(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨(R u12 Z2252 12),(R Z7000 u28 28),(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨(R (R Z3097 u28 28) u64 64),(R Z7588 u28 28),(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨(R u12 Z776 12),Z4968,(R u12 Z776 12),(R u12 Z776 12)⟩,⟨Z1782,Z6724,Z1782,Z1782⟩,⟨(R u63 Z2407 63),(R Z7124 u74 74),(R u63 Z2407 63),(R u63 Z2407 63)⟩,⟨Z3475,(R Z7740 u28 28),Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z3778,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1102,Z5292,Z1102,Z1102⟩,⟨Z1951,Z6822,Z1951,Z1951⟩,⟨Z2623,Z7258,Z2623,Z2623⟩⟩,⟨⟨(R u71 Z361 71),Z4210,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1369,Z5560,Z1369,Z1369⟩,⟨(R Z2082 u120 120),(R Z6899 u74 74),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u126 (R u117 Z2803 117) 126),(R Z7450 u28 28),(R u126 (R u117 Z2803 117) 126),(R u126 (R u117 Z2803 117) 126)⟩⟩,⟨⟨Z650,Z4582,Z650,Z650⟩,⟨Z1659,(R (R Z5776 u56 56) u120 120),Z1659,Z1659⟩,⟨(R (R Z2290 u76 76) u107 107),(R Z7047 u74 74),(R (R Z2290 u76 76) u107 107),(R (R Z2290 u76 76) u107 107)⟩,⟨(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126),Z7619,(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126),(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126)⟩⟩,⟨⟨(R u65 Z845 65),Z5006,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1821,(R Z6742 u74 74),Z1821,Z1821⟩,⟨Z2454,(R Z7152 u74 74),Z2454,Z2454⟩,⟨Z3546,(R Z7758 u28 28),Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3645,Z7818,(R u65 Z21 65)⟩,⟨(R u20 Z926 20),Z5036,(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1848,Z6762,Z1848,Z1848⟩,⟨Z2498,Z7183,Z2498,Z2498⟩⟩,⟨⟨Z271,Z3860,Z271,Z271⟩,⟨(R u7 Z1145 7),(R (R Z5461 u56 56) u120 120),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z1975,(R Z6847 u28 28),Z1975,Z1975⟩,⟨Z2658,(R Z7297 u28 28),Z2658,Z2658⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4358 u56 56) u120 120),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u90 Z1424 90),(R (R (R Z5677 u56 56) u107 107) u120 120),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2162,Z6927,Z2162,Z2162⟩,⟨(R u121 Z2956 121),Z7499,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R Z702 u94 94),(R (R Z4662 u56 56) u120 120),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1736,(R (R Z5825 u56 56) u120 120),Z1736,Z1736⟩,⟨(R Z2345 u125 125),(R Z7071 u74 74),(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3373,Z7676,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3696,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u20 Z982 20),Z5220,(R u20 Z982 20),(R u20 Z982 20)⟩,⟨Z1864,Z6785,Z1864,Z1864⟩,⟨(R u121 Z2547 121),Z7210,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u7 Z316 7),Z3882,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u20 Z1183 20),Z5488,(R u20 Z1183 20),(R u20 Z1183 20)⟩,⟨(R u71 Z2013 71),Z6868,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u20 Z2681 20),(R Z7343 u28 28),(R u20 Z2681 20),(R u20 Z2681 20)⟩⟩,⟨⟨(R u12 Z547 12),(R Z4478 u107 107),(R u12 Z547 12),(R u12 Z547 12)⟩,⟨(R (R Z1497 u94 94) u125 125),(R Z5717 u107 107),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨Z2212,Z6966,Z2212,Z2212⟩,⟨(R u63 (R u57 Z3031 57) 63),Z7562,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R u71 Z739 71),(R Z4928 u107 107),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1757,Z6245,Z1757,Z1757⟩,⟨(R u126 Z2382 126),(R Z7096 u74 74),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3437,Z7716,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3753,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u117 Z1062 117),Z5269,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u117 Z1903 117),Z6807,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2598,Z7244,Z2598,Z2598⟩⟩,⟨⟨(R u71 Z333 71),Z4092,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u90 Z1316 90),(R (R Z5539 u56 56) u120 120),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨Z2057,(R Z6887 u74 74),Z2057,Z2057⟩,⟨(R u117 Z2758 117),(R Z7413 u28 28),(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨Z625,Z4546,Z625,Z625⟩,⟨(R u96 Z1639 96),(R Z5753 u107 107),(R u96 Z1639 96),(R u96 Z1639 96)⟩,⟨Z2256,Z7023,Z2256,Z2256⟩,⟨Z3117,(R Z7592 u28 28),Z3117,Z3117⟩⟩,⟨⟨(R u96 Z798 96),Z4972,(R u96 Z798 96),(R u96 Z798 96)⟩,⟨Z1791,Z6729,Z1791,Z1791⟩,⟨(R u63 Z2413 63),(R (R Z7130 u28 28) u74 74),(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3505,(R Z7744 u28 28),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),Z3784,(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨Z1108,Z5298,Z1108,Z1108⟩,⟨Z1955,Z6827,Z1955,Z1955⟩,⟨Z2635,Z7266,Z2635,Z2635⟩⟩,⟨⟨(R u71 Z365 71),(R Z4220 u107 107),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1375,Z5566,Z1375,Z1375⟩,⟨(R u57 Z2091 57),Z6905,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u126 Z2816 126),Z7466,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z654,(R Z4598 u107 107),Z654,Z654⟩,⟨(R u1 Z1674 1),(R Z5790 u107 107),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R Z2294 u76 76),(R Z7051 u74 74),(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z7628,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u65 Z853 65),Z5013,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1825,(R Z6746 u74 74),Z1825,Z1825⟩,⟨Z2472,(R Z7156 u74 74),Z2472,Z2472⟩,⟨Z3575,(R Z7763 u28 28),Z3575,Z3575⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3596,Z7770,(R u1 Z6 1)⟩,⟨(R u90 Z895 90),Z5019,(R u90 Z895 90),(R u90 Z895 90)⟩,⟨Z1830,Z6751,Z1830,Z1830⟩,⟨Z2482,(R Z7163 u74 74),Z2482,Z2482⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3824,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1124 u94 94),Z5423,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z1961,Z6835,Z1961,Z1961⟩,⟨Z2644,Z7274,Z2644,Z2644⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4243 u56 56) u120 120),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1384,Z5575,Z1384,Z1384⟩,⟨(R u121 Z2126 121),Z6912,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u117 Z2863 117),Z7479,(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨Z667,(R Z4614 u107 107),Z667,Z667⟩,⟨(R u65 Z1695 65),(R (R (R Z5799 u56 56) u107 107) u120 120),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2318 u61 61),(R Z7059 u74 74),(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨Z3319,(R Z7646 u28 28),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3661,Z7825,(R u65 Z27 65)⟩,⟨(R Z964 u84 84),(R (R Z5044 u56 56) u120 120),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1853,(R Z6769 u28 28),Z1853,Z1853⟩,⟨Z2503,Z7194,Z2503,Z2503⟩⟩,⟨⟨Z289,Z3866,Z289,Z289⟩,⟨(R u71 Z1161 71),(R (R Z5470 u56 56) u120 120),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u7 Z1986 7),Z6856,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2663,Z7302,Z2663,Z2663⟩⟩,⟨⟨Z493,Z4374,Z493,Z493⟩,⟨Z1461,Z5691,Z1461,Z1461⟩,⟨(R (R Z2185 u74 74) u122 122),Z6937,(R (R Z2185 u74 74) u122 122),(R (R Z2185 u74 74) u122 122)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z7515,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z4684 u56 56) u120 120),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1743,Z5838,Z1743,Z1743⟩,⟨(R u62 Z2354 62),(R Z7076 u74 74),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3382,(R Z7692 u28 28),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3715,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R u20 Z994 20) u28 28),Z5228,(R (R u20 Z994 20) u28 28),(R (R u20 Z994 20) u28 28)⟩,⟨Z1869,Z6790,Z1869,Z1869⟩,⟨Z2566,Z7222,Z2566,Z2566⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z3963 u56 56) u120 120),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1235,(R (R Z5496 u56 56) u120 120),Z1235,Z1235⟩,⟨(R u71 Z2022 71),Z6874,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z2700,(R Z7358 u28 28),Z2700,Z2700⟩⟩,⟨⟨(R u12 Z555 12),(R (R Z4504 u56 56) u120 120),(R u12 Z555 12),(R u12 Z555 12)⟩,⟨Z1553,Z5726,Z1553,Z1553⟩,⟨Z2245,Z6987,Z2245,Z2245⟩,⟨(R u121 Z3048 121),Z7572,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u71 Z748 71),Z4935,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1762,Z6716,Z1762,Z1762⟩,⟨(R u126 Z2391 126),(R Z7103 u74 74),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3447,(R Z7733 u28 28),Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3759,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1077,(R Z5277 u107 107),Z1077,Z1077⟩,⟨Z1924,Z6813,Z1924,Z1924⟩,⟨(R Z2608 u122 122),(R Z7250 u28 28),(R Z2608 u122 122),(R Z2608 u122 122)⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4110 u56 56) u120 120),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1341,Z5546,Z1341,Z1341⟩,⟨Z2071,(R Z6892 u74 74),Z2071,Z2071⟩,⟨(R (R u117 Z2769 117) u125 125),Z7442,(R (R u117 Z2769 117) u125 125),(R (R u117 Z2769 117) u125 125)⟩⟩,⟨⟨Z635,Z4564,Z635,Z635⟩,⟨(R u96 Z1651 96),Z5761,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u12 Z2261 12),(R Z7039 u74 74),(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨(R u62 Z3191 62),Z7599,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u1 Z814 1),Z4994,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1814,(R Z6735 u74 74),Z1814,Z1814⟩,⟨Z2431,(R Z7138 u74 74),Z2431,Z2431⟩,⟨Z3519,(R Z7750 u28 28),Z3519,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3613,Z7792,(R u1 Z14 1)⟩,⟨Z909,(R (R (R Z5026 u56 56) u107 107) u120 120),Z909,Z909⟩,⟨Z1835,Z6755,Z1835,Z1835⟩,⟨Z2487,(R Z7170 u74 74),Z2487,Z2487⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3835,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1129,(R (R Z5451 u56 56) u120 120),Z1129,Z1129⟩,⟨Z1966,(R Z6840 u28 28),Z1966,Z1966⟩,⟨Z2648,Z7283,Z2648,Z2648⟩⟩,⟨⟨(R u1 Z392 1),Z4330,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1388,(R (R Z5660 u56 56) u120 120),Z1388,Z1388⟩,⟨Z2145,Z6920,Z2145,Z2145⟩,⟨(R u57 Z2939 57),Z7490,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z677,(R (R Z4637 u56 56) u120 120),Z677,Z677⟩,⟨(R u65 Z1703 65),(R Z5805 u107 107),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2330,(R Z7063 u74 74),Z2330,Z2330⟩,⟨Z3326,(R Z7650 u28 28),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3668,Z7830,(R u65 Z31 65)⟩,⟨Z969,Z5208,Z969,Z969⟩,⟨Z1857,Z6773,Z1857,Z1857⟩,⟨Z2507,Z7198,Z2507,Z2507⟩⟩,⟨⟨Z293,Z3875,Z293,Z293⟩,⟨(R u71 Z1169 71),(R Z5475 u107 107),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u7 Z1993 7),Z6860,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2668,Z7314,Z2668,Z2668⟩⟩,⟨⟨Z519,(R Z4386 u107 107),Z519,Z519⟩,⟨(R Z1473 u61 61),(R (R Z5699 u56 56) u120 120),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨Z2194,Z6941,Z2194,Z2194⟩,⟨Z3018,(R Z7522 u28 28),Z3018,Z3018⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z4700 u56 56) u120 120),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1750,Z5845,Z1750,Z1750⟩,⟨(R u62 Z2362 62),(R Z7080 u74 74),(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3388,Z7698,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3733,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1044,(R (R Z5255 u56 56) u120 120),Z1044,Z1044⟩,⟨Z1893,Z6795,Z1893,Z1893⟩,⟨Z2584,Z7227,Z2584,Z2584⟩⟩,⟨⟨(R u71 Z326 71),Z4066,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R (R Z5529 u56 56) u120 120),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨Z2041,Z6879,Z2041,Z2041⟩,⟨(R (R Z2715 u84 84) u120 120),Z7377,(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩⟩,⟨⟨(R u12 Z564 12),Z4524,(R u12 Z564 12),(R u12 Z564 12)⟩,⟨(R u96 Z1580 96),(R (R Z5735 u56 56) u120 120),(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨(R u12 Z2249 12),(R Z6996 u28 28),(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨(R Z3092 u64 64),Z7584,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨Z758,Z4960,Z758,Z758⟩,⟨Z1770,Z6720,Z1770,Z1770⟩,⟨Z2401,(R Z7121 u74 74),Z2401,Z2401⟩,⟨Z3469,(R Z7737 u28 28),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u20 (R u12 Z158 12) 20),Z3764,(R u20 (R u12 Z158 12) 20),(R u20 (R u12 Z158 12) 20)⟩,⟨Z1088,(R Z5283 u107 107),Z1088,Z1088⟩,⟨Z1933,Z6818,Z1933,Z1933⟩,⟨Z2613,(R Z7254 u28 28),Z2613,Z2613⟩⟩,⟨⟨(R u7 Z342 7),Z4116,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1363 u28 28),(R Z5553 u107 107),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R Z2079 u120 120),(R Z6896 u74 74),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u62 Z2789 62),(R Z7447 u28 28),(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨Z646,(R (R Z4578 u56 56) u120 120),Z646,Z646⟩,⟨(R u96 (R Z1655 u94 94) 96),(R (R Z5771 u56 56) u120 120),(R u96 (R Z1655 u94 94) 96),(R u96 (R Z1655 u94 94) 96)⟩,⟨Z2282,(R (R Z7043 u28 28) u74 74),Z2282,Z2282⟩,⟨(R u126 Z3201 126),Z7614,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u1 Z827 1),(R Z5003 u107 107),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1818,(R Z6739 u74 74),Z1818,Z1818⟩,⟨(R Z2451 u127 127),(R Z7146 u74 74),(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3528,(R Z7754 u28 28),Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3635,Z7808,(R u1 Z18 1)⟩,⟨(R u20 Z921 20),Z5031,(R u20 Z921 20),(R u20 Z921 20)⟩,⟨Z1844,Z6759,Z1844,Z1844⟩,⟨Z2493,Z7179,Z2493,Z2493⟩⟩,⟨⟨Z268,Z3854,Z268,Z268⟩,⟨(R u7 Z1139 7),Z5457,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1972,(R Z6844 u28 28),Z1972,Z1972⟩,⟨Z2655,Z7290,Z2655,Z2655⟩⟩,⟨⟨(R u65 Z424 65),Z4344,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1392,Z5670,Z1392,Z1392⟩,⟨Z2159,Z6924,Z2159,Z2159⟩,⟨(R u57 Z2947 57),Z7496,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z693,Z4644,Z693,Z693⟩,⟨Z1729,Z5818,Z1729,Z1729⟩,⟨Z2339,(R Z7068 u74 74),Z2339,Z2339⟩,⟨Z3339,Z7673,Z3339,Z3339⟩⟩⟩,⟨⟨⟨Z35,Z3690,Z7849,Z35⟩,⟨(R u20 Z976 20),Z5215,(R u20 Z976 20),(R u20 Z976 20)⟩,⟨Z1861,Z6780,Z1861,Z1861⟩,⟨(R u121 Z2541 121),Z7204,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨Z297,Z3879,Z297,Z297⟩,⟨(R u71 Z1175 71),Z5482,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u71 Z2007 71),Z6865,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u20 Z2675 20),Z7332,(R u20 Z2675 20),(R u20 Z2675 20)⟩⟩,⟨⟨(R (R Z543 u76 76) u107 107),Z4414,(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨Z1490,Z5711,Z1490,Z1490⟩,⟨Z2207,Z6960,Z2207,Z2207⟩,⟨(R u57 Z3022 57),(R Z7529 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u7 Z725 7),Z4922,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1754,(R (R Z5866 u56 56) u120 120),Z1754,Z1754⟩,⟨(R u62 Z2368 62),(R Z7089 u74 74),(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3427,Z7712,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R Z87 u74 74),Z3741,(R Z87 u74 74),(R Z87 u74 74)⟩,⟨(R u117 Z1056 117),(R (R Z5265 u56 56) u120 120),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1899,Z6803,Z1899,Z1899⟩,⟨Z2590,Z7241,Z2590,Z2590⟩⟩,⟨⟨(R u71 Z330 71),Z4080,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u121 Z1277 121),Z5535,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2054 u56 56),(R Z6884 u74 74),(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R u117 Z2749 117),(R Z7401 u28 28),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨Z620,(R (R Z4542 u56 56) u120 120),Z620,Z620⟩,⟨(R Z1605 u127 127),Z5741,(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨Z2253,Z7003,Z2253,Z2253⟩,⟨Z3105,(R Z7589 u28 28),Z3105,Z3105⟩⟩,⟨⟨(R Z782 u32 32),Z4969,(R Z782 u32 32),(R Z782 u32 32)⟩,⟨Z1787,Z6725,Z1787,Z1787⟩,⟨Z2408,(R Z7125 u74 74),Z2408,Z2408⟩,⟨Z3500,(R Z7741 u28 28),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),Z3780,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1103,Z5293,Z1103,Z1103⟩,⟨Z1952,Z6823,Z1952,Z1952⟩,⟨Z2629,Z7259,Z2629,Z2629⟩⟩,⟨⟨(R u71 Z362 71),Z4212,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1372,Z5561,Z1372,Z1372⟩,⟨Z2083,(R Z6900 u74 74),Z2083,Z2083⟩,⟨(R u126 (R u117 Z2806 117) 126),(R Z7451 u28 28),(R u126 (R u117 Z2806 117) 126),(R u126 (R u117 Z2806 117) 126)⟩⟩,⟨⟨Z651,(R Z4590 u107 107),Z651,Z651⟩,⟨(R u1 Z1663 1),Z5777,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2291 u76 76) u107 107),(R Z7048 u74 74),(R (R Z2291 u76 76) u107 107),(R (R Z2291 u76 76) u107 107)⟩,⟨(R u63 Z3231 63),Z7623,(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z5009 u56 56) u120 120),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1822,(R Z6743 u74 74),Z1822,Z1822⟩,⟨Z2459,(R Z7153 u74 74),Z2459,Z2459⟩,⟨Z3550,(R Z7759 u28 28),Z3550,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3647,Z7820,(R u65 Z22 65)⟩,⟨Z943,Z5037,Z943,Z943⟩,⟨Z1849,Z6763,Z1849,Z1849⟩,⟨Z2499,Z7185,Z2499,Z2499⟩⟩,⟨⟨Z284,Z3861,Z284,Z284⟩,⟨(R u7 Z1146 7),Z5462,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z1976,Z6849,Z1976,Z1976⟩,⟨Z2659,Z7298,Z2659,Z2659⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4359 u56 56) u120 120),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u96 Z1427 96),(R Z5678 u107 107),(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨Z2163,Z6929,Z2163,Z2163⟩,⟨(R u121 Z2957 121),Z7501,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R (R Z703 u74 74) u94 94),(R (R Z4663 u56 56) u120 120),(R (R Z703 u74 74) u94 94),(R (R Z703 u74 74) u94 94)⟩,⟨Z1738,Z5826,Z1738,Z1738⟩,⟨(R Z2346 u125 125),(R (R Z7072 u28 28) u74 74),(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3375,Z7677,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3707,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u20 Z983 20),Z5224,(R u20 Z983 20),(R u20 Z983 20)⟩,⟨Z1865,Z6786,Z1865,Z1865⟩,⟨(R u121 Z2548 121),(R Z7217 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u7 Z317 7),Z3883,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R Z1206 u32 32) u56 56),Z5489,(R (R Z1206 u32 32) u56 56),(R (R Z1206 u32 32) u56 56)⟩,⟨(R u71 Z2016 71),Z6869,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u20 Z2682 20),Z7347,(R u20 Z2682 20),(R u20 Z2682 20)⟩⟩,⟨⟨(R u12 Z548 12),Z4484,(R u12 Z548 12),(R u12 Z548 12)⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z5719 u107 107),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨Z2214,Z6969,Z2214,Z2214⟩,⟨(R u57 Z3032 57),Z7564,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u71 Z740 71),Z4929,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1758,Z6281,Z1758,Z1758⟩,⟨(R u126 Z2384 126),(R (R Z7097 u28 28) u74 74),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3439,Z7718,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3754,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u117 Z1064 117),Z5270,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u117 Z1905 117),(R Z6808 u28 28),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2599,Z7245,Z2599,Z2599⟩⟩,⟨⟨Z334,Z4096,Z334,Z334⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),Z5540,(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨Z2058,(R Z6888 u74 74),Z2058,Z2058⟩,⟨(R u117 Z2761 117),Z7417,(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨Z626,(R Z4554 u107 107),Z626,Z626⟩,⟨(R u96 Z1640 96),(R Z5754 u107 107),(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨(R u12 Z2257 12),Z7025,(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨(R Z3118 u122 122),(R Z7593 u28 28),(R Z3118 u122 122),(R Z3118 u122 122)⟩⟩,⟨⟨(R u96 Z800 96),Z4973,(R u96 Z800 96),(R u96 Z800 96)⟩,⟨Z1792,(R Z6731 u74 74),Z1792,Z1792⟩,⟨(R u63 Z2415 63),(R (R Z7131 u28 28) u74 74),(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3508,(R Z7745 u28 28),Z3508,Z3508⟩⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),Z3789,(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨Z1114,(R (R Z5300 u56 56) u120 120),Z1114,Z1114⟩,⟨Z1956,(R Z6829 u28 28),Z1956,Z1956⟩,⟨Z2637,Z7267,Z2637,Z2637⟩⟩,⟨⟨(R u71 Z366 71),Z4224,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1376,(R (R Z5569 u56 56) u120 120),Z1376,Z1376⟩,⟨(R u57 Z2095 57),Z6906,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u126 Z2818 126),Z7470,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z657,(R Z4602 u107 107),Z657,Z657⟩,⟨(R u1 Z1675 1),(R Z5791 u107 107),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2295,(R Z7052 u74 74),Z2295,Z2295⟩,⟨(R u126 Z3302 126),Z7630,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u65 Z854 65),Z5014,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1826,(R Z6747 u74 74),Z1826,Z1826⟩,⟨(R Z2475 u64 64),(R Z7158 u74 74),(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3579,(R Z7764 u28 28),Z3579,Z3579⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3608,Z7776,(R u1 Z11 1)⟩,⟨(R u90 Z899 90),(R Z5021 u107 107),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨Z1831,Z6752,Z1831,Z1831⟩,⟨Z2484,(R Z7165 u74 74),Z2484,Z2484⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3825,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1126 u94 94),Z5425,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z1962,Z6836,Z1962,Z1962⟩,⟨Z2645,Z7275,Z2645,Z2645⟩⟩,⟨⟨Z386,(R (R Z4244 u56 56) u120 120),Z386,Z386⟩,⟨Z1385,(R (R Z5578 u56 56) u120 120),Z1385,Z1385⟩,⟨(R u121 Z2128 121),Z6914,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u117 Z2864 117),Z7483,(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨Z669,(R Z4616 u107 107),Z669,Z669⟩,⟨(R u65 Z1698 65),(R Z5800 u107 107),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2319 u61 61),(R Z7060 u74 74),(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨Z3320,(R Z7647 u28 28),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3663,Z7826,(R u65 Z28 65)⟩,⟨(R Z966 u84 84),Z5045,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1854,Z6770,Z1854,Z1854⟩,⟨Z2504,Z7195,Z2504,Z2504⟩⟩,⟨⟨Z290,Z3868,Z290,Z290⟩,⟨(R u71 Z1163 71),Z5471,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u7 Z1987 7),Z6857,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2664,Z7304,Z2664,Z2664⟩⟩,⟨⟨(R u12 Z499 12),Z4378,(R u12 Z499 12),(R u12 Z499 12)⟩,⟨(R Z1469 u61 61),Z5693,(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨(R (R Z2186 u74 74) u122 122),Z6938,(R (R Z2186 u74 74) u122 122),(R (R Z2186 u74 74) u122 122)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7516,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u7 Z713 7),Z4686,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1744,(R (R Z5840 u56 56) u120 120),Z1744,Z1744⟩,⟨(R u62 Z2356 62),(R Z7077 u74 74),(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3384,(R Z7693 u28 28),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3716,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R u20 Z996 20) u28 28),Z5229,(R (R u20 Z996 20) u28 28),(R (R u20 Z996 20) u28 28)⟩,⟨Z1870,Z6791,Z1870,Z1870⟩,⟨Z2576,Z7223,Z2576,Z2576⟩⟩,⟨⟨(R u71 Z322 71),Z4056,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u57 Z1248 57),Z5497,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u71 Z2023 71),Z6875,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2706,(R Z7359 u28 28),Z2706,Z2706⟩⟩,⟨⟨(R u12 Z557 12),Z4514,(R u12 Z557 12),(R u12 Z557 12)⟩,⟨(R u63 Z1566 63),(R (R Z5729 u56 56) u120 120),(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R u12 Z2246 12),Z6990,(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨(R u121 Z3059 121),(R Z7578 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u71 Z749 71),Z4952,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1763,Z6717,Z1763,Z1763⟩,⟨(R u126 Z2393 126),(R Z7105 u74 74),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3449,(R Z7734 u28 28),Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3760,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1079,(R Z5278 u107 107),Z1079,Z1079⟩,⟨Z1925,Z6814,Z1925,Z1925⟩,⟨(R Z2610 u122 122),(R Z7251 u28 28),(R Z2610 u122 122),(R Z2610 u122 122)⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4111 u56 56) u120 120),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1355,(R (R Z5548 u56 56) u120 120),Z1355,Z1355⟩,⟨Z2074,(R Z6893 u74 74),Z2074,Z2074⟩,⟨(R (R u117 Z2770 117) u125 125),(R Z7444 u28 28),(R (R u117 Z2770 117) u125 125),(R (R u117 Z2770 117) u125 125)⟩⟩,⟨⟨Z637,Z4566,Z637,Z637⟩,⟨(R u96 Z1652 96),(R (R Z5765 u56 56) u120 120),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u12 Z2262 12),(R Z7040 u74 74),(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨(R u62 Z3192 62),Z7601,(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z4999 u56 56) u120 120),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1815 u107 107),(R Z6736 u74 74),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R (R Z2448 u107 107) u127 127),(R Z7139 u74 74),(R (R Z2448 u107 107) u127 127),(R (R Z2448 u107 107) u127 127)⟩,⟨Z3522,(R Z7751 u28 28),Z3522,Z3522⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3620,Z7798,(R u1 Z15 1)⟩,⟨(R u90 Z910 90),(R Z5027 u107 107),(R u90 Z910 90),(R u90 Z910 90)⟩,⟨Z1836,Z6756,Z1836,Z1836⟩,⟨Z2488,Z7173,Z2488,Z2488⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3837,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1132 7),Z5452,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1968,(R Z6841 u28 28),Z1968,Z1968⟩,⟨Z2649,Z7285,Z2649,Z2649⟩⟩,⟨⟨(R u1 Z398 1),Z4332,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1389,(R Z5663 u107 107),Z1389,Z1389⟩,⟨Z2151,Z6921,Z2151,Z2151⟩,⟨(R u57 Z2940 57),(R Z7491 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z678,(R (R Z4639 u56 56) u120 120),Z678,Z678⟩,⟨(R u65 Z1704 65),(R (R (R Z5808 u56 56) u107 107) u120 120),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2332,(R Z7064 u74 74),Z2332,Z2332⟩,⟨Z3328,Z7654,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3670,Z7831,(R u65 Z32 65)⟩,⟨(R u20 Z971 20),Z5211,(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z1858,Z6774,Z1858,Z1858⟩,⟨(R u57 Z2509 57),Z7199,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨Z294,Z3876,Z294,Z294⟩,⟨(R u71 Z1171 71),(R Z5476 u107 107),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u7 Z1995 7),Z6861,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2669,Z7320,Z2669,Z2669⟩⟩,⟨⟨Z531,Z4398,Z531,Z531⟩,⟨Z1484,(R (R Z5705 u56 56) u120 120),Z1484,Z1484⟩,⟨Z2196,Z6943,Z2196,Z2196⟩,⟨(R u63 (R u57 Z3019 57) 63),(R Z7525 u28 28),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4722 u56 56) u120 120),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1751,(R (R Z5850 u56 56) u120 120),Z1751,Z1751⟩,⟨(R u62 Z2364 62),(R Z7082 u74 74),(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3390,Z7699,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3735,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1046 u53 53),(R Z5259 u107 107),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R Z1894 u53 53),(R Z6796 u28 28),(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨Z2585,Z7232,Z2585,Z2585⟩⟩,⟨⟨(R u71 Z327 71),Z4073,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u121 (R u90 Z1271 90) 121),Z5532,(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨Z2048,Z6880,Z2048,Z2048⟩,⟨(R (R Z2717 u84 84) u120 120),Z7383,(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩⟩,⟨⟨(R (R u12 Z569 12) u28 28),Z4526,(R (R u12 Z569 12) u28 28),(R (R u12 Z569 12) u28 28)⟩,⟨(R u96 Z1581 96),Z5736,(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2250,(R Z6998 u28 28),Z2250,Z2250⟩,⟨(R (R Z3093 u28 28) u64 64),Z7585,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨Z762,(R (R Z4963 u56 56) u120 120),Z762,Z762⟩,⟨Z1773,(R Z6721 u28 28),Z1773,Z1773⟩,⟨Z2402,(R Z7122 u74 74),Z2402,Z2402⟩,⟨Z3470,(R Z7738 u28 28),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u20 (R u12 Z161 12) 20),Z3775,(R u20 (R u12 Z161 12) 20),(R u20 (R u12 Z161 12) 20)⟩,⟨Z1090,Z5285,Z1090,Z1090⟩,⟨Z1937,(R Z6819 u28 28),Z1937,Z1937⟩,⟨Z2619,(R Z7255 u28 28),Z2619,Z2619⟩⟩,⟨⟨(R u7 Z343 7),Z4195,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R Z1364 u28 28),(R (R (R Z5556 u56 56) u107 107) u120 120),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R Z2080 u120 120),(R Z6897 u74 74),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u62 Z2790 62),(R Z7448 u28 28),(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨Z647,(R (R Z4579 u56 56) u120 120),Z647,Z647⟩,⟨(R u96 (R Z1656 u94 94) 96),Z5772,(R u96 (R Z1656 u94 94) 96),(R u96 (R Z1656 u94 94) 96)⟩,⟨Z2285,(R Z7044 u74 74),Z2285,Z2285⟩,⟨(R u126 Z3202 126),Z7615,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u65 Z840 65),Z5004,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1819,(R Z6740 u74 74),Z1819,Z1819⟩,⟨(R (R Z2452 u107 107) u127 127),(R Z7148 u74 74),(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,⟨Z3531,(R Z7755 u28 28),Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3642,Z7810,(R u65 Z19 65)⟩,⟨(R u20 Z922 20),(R (R Z5033 u56 56) u120 120),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨Z1846,Z6760,Z1846,Z1846⟩,⟨Z2495,Z7180,Z2495,Z2495⟩⟩,⟨⟨Z269,Z3858,Z269,Z269⟩,⟨(R u7 Z1141 7),Z5458,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1973,(R Z6845 u28 28),Z1973,Z1973⟩,⟨Z2656,Z7294,Z2656,Z2656⟩⟩,⟨⟨(R u65 Z427 65),Z4348,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1393,(R Z5672 u107 107),Z1393,Z1393⟩,⟨Z2160,Z6925,Z2160,Z2160⟩,⟨(R (R u57 Z2948 57) u61 61),Z7497,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨(R (R Z699 u74 74) u94 94),Z4652,(R (R Z699 u74 74) u94 94),(R (R Z699 u74 74) u94 94)⟩,⟨Z1734,(R (R Z5820 u56 56) u120 120),Z1734,Z1734⟩,⟨(R Z2342 u125 125),(R Z7069 u74 74),(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3341,Z7674,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3691,Z7852,(R u1 Z36 1)⟩,⟨(R u20 Z977 20),Z5216,(R u20 Z977 20),(R u20 Z977 20)⟩,⟨Z1862,Z6782,Z1862,Z1862⟩,⟨(R u121 Z2542 121),(R Z7205 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨Z298,Z3880,Z298,Z298⟩,⟨Z1177,(R (R Z5485 u56 56) u120 120),Z1177,Z1177⟩,⟨(R u71 Z2010 71),Z6866,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u20 Z2676 20),(R Z7333 u28 28),(R u20 Z2676 20),(R u20 Z2676 20)⟩⟩,⟨⟨(R (R Z544 u76 76) u107 107),Z4416,(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨(R (R Z1495 u94 94) u125 125),(R (R Z5714 u56 56) u120 120),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨Z2209,(R Z6961 u28 28),Z2209,Z2209⟩,⟨(R u63 (R u57 Z3029 57) 63),Z7533,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R u71 Z733 71),Z4926,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1755,(R Z5957 u74 74),Z1755,Z1755⟩,⟨(R u126 Z2377 126),(R Z7092 u74 74),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3428,Z7713,Z3428,Z3428⟩⟩⟩,⟨⟨⟨Z88,Z3750,Z88,Z88⟩,⟨(R u117 Z1058 117),Z5266,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u117 Z1900 117),Z6804,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2593,Z7242,Z2593,Z2593⟩⟩,⟨⟨(R u71 Z331 71),Z4084,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u121 Z1279 121),Z5536,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2055 u56 56),(R Z6885 u74 74),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u117 Z2752 117),Z7409,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨Z621,(R (R Z4543 u56 56) u120 120),Z621,Z621⟩,⟨(R u96 Z1637 96),(R (R Z5744 u56 56) u120 120),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2254,Z7017,Z2254,Z2254⟩,⟨Z3107,(R Z7590 u28 28),Z3107,Z3107⟩⟩,⟨⟨(R u96 Z787 96),(R Z4970 u107 107),(R u96 Z787 96),(R u96 Z787 96)⟩,⟨Z1788,Z6726,Z1788,Z1788⟩,⟨(R u63 Z2409 63),(R Z7126 u74 74),(R u63 Z2409 63),(R u63 Z2409 63)⟩,⟨Z3501,(R Z7742 u28 28),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),Z3782,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1105,(R (R Z5295 u56 56) u120 120),Z1105,Z1105⟩,⟨Z1953,Z6825,Z1953,Z1953⟩,⟨Z2632,Z7262,Z2632,Z2632⟩⟩,⟨⟨(R u71 Z363 71),Z4214,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1373,(R (R Z5563 u56 56) u120 120),Z1373,Z1373⟩,⟨(R u57 Z2086 57),Z6901,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u126 (R u117 Z2807 117) 126),(R Z7452 u28 28),(R u126 (R u117 Z2807 117) 126),(R u126 (R u117 Z2807 117) 126)⟩⟩,⟨⟨Z652,(R Z4592 u107 107),Z652,Z652⟩,⟨(R u1 Z1666 1),(R (R Z5780 u56 56) u120 120),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R Z2292 u76 76) u107 107),(R Z7049 u74 74),(R (R Z2292 u76 76) u107 107),(R (R Z2292 u76 76) u107 107)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z7625,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u65 Z849 65),Z5010,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1823,(R Z6744 u74 74),Z1823,Z1823⟩,⟨Z2461,(R Z7154 u74 74),Z2461,Z2461⟩,⟨Z3572,(R Z7760 u28 28),Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3649,Z7822,(R u65 Z23 65)⟩,⟨Z956,(R (R Z5039 u56 56) u120 120),Z956,Z956⟩,⟨Z1850,Z6764,Z1850,Z1850⟩,⟨Z2500,Z7188,Z2500,Z2500⟩⟩,⟨⟨Z286,Z3862,Z286,Z286⟩,⟨(R u7 Z1148 7),Z5465,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z1977,Z6850,Z1977,Z1977⟩,⟨Z2660,Z7299,Z2660,Z2660⟩⟩,⟨⟨(R Z436 u74 74),(R (R Z4360 u56 56) u120 120),(R Z436 u74 74),(R Z436 u74 74)⟩,⟨(R u96 (R u90 Z1433 90) 96),Z5680,(R u96 (R u90 Z1433 90) 96),(R u96 (R u90 Z1433 90) 96)⟩,⟨Z2164,Z6933,Z2164,Z2164⟩,⟨(R u121 Z2961 121),Z7506,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R (R Z704 u74 74) u94 94),(R (R Z4664 u56 56) u120 120),(R (R Z704 u74 74) u94 94),(R (R Z704 u74 74) u94 94)⟩,⟨Z1739,(R (R Z5829 u56 56) u120 120),Z1739,Z1739⟩,⟨(R Z2347 u125 125),(R Z7073 u74 74),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3376,(R Z7688 u28 28),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3708,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u20 Z986 20),Z5225,(R u20 Z986 20),(R u20 Z986 20)⟩,⟨Z1866,Z6787,Z1866,Z1866⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7219,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R u71 Z318 71),Z3885,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u96 Z1210 96),(R (R Z5491 u56 56) u120 120),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨(R u71 Z2018 71),Z6870,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u20 Z2686 20),(R Z7354 u28 28),(R u20 Z2686 20),(R u20 Z2686 20)⟩⟩,⟨⟨(R u12 Z550 12),Z4486,(R u12 Z550 12),(R u12 Z550 12)⟩,⟨(R u62 Z1509 62),(R (R (R Z5722 u56 56) u107 107) u120 120),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2242,Z6976,Z2242,Z2242⟩,⟨(R u57 Z3033 57),Z7567,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 Z742 71),Z4930,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1759,(R Z6557 u28 28),Z1759,Z1759⟩,⟨(R u126 Z2386 126),(R Z7100 u74 74),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3441,Z7719,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3756,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u117 Z1067 117),Z5271,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u117 Z1911 117),Z6810,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨Z2602,Z7246,Z2602,Z2602⟩⟩,⟨⟨(R u7 Z335 7),Z4098,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R (R u90 (R Z1337 u74 74) 90) u94 94) u122 122),(R Z5542 u107 107),(R (R (R u90 (R Z1337 u74 74) 90) u94 94) u122 122),(R (R (R u90 (R Z1337 u74 74) 90) u94 94) u122 122)⟩,⟨Z2061,(R Z6889 u74 74),Z2061,Z2061⟩,⟨(R u117 Z2764 117),Z7421,(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨Z628,(R Z4556 u107 107),Z628,Z628⟩,⟨(R u96 Z1642 96),(R Z5755 u107 107),(R u96 Z1642 96),(R u96 Z1642 96)⟩,⟨(R u12 Z2258 12),Z7027,(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨(R Z3119 u122 122),(R Z7594 u28 28),(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨(R u96 Z804 96),(R (R Z4976 u56 56) u120 120),(R u96 Z804 96),(R u96 Z804 96)⟩,⟨Z1794,(R Z6732 u74 74),Z1794,Z1794⟩,⟨(R u63 Z2417 63),(R (R Z7132 u28 28) u74 74),(R u63 Z2417 63),(R u63 Z2417 63)⟩,⟨Z3509,(R Z7747 u28 28),Z3509,Z3509⟩⟩⟩,⟨⟨⟨Z194,Z3818,Z194,Z194⟩,⟨Z1115,Z5301,Z1115,Z1115⟩,⟨Z1957,Z6832,Z1957,Z1957⟩,⟨Z2640,Z7268,Z2640,Z2640⟩⟩,⟨⟨(R u71 Z367 71),Z4226,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1377,Z5570,Z1377,Z1377⟩,⟨(R u121 Z2115 121),(R Z6907 u28 28),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z2825,Z7472,Z2825,Z2825⟩⟩,⟨⟨Z663,(R (R (R Z4610 u56 56) u107 107) u120 120),Z663,Z663⟩,⟨(R u65 Z1689 65),(R (R (R Z5793 u56 56) u107 107) u120 120),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2310,(R Z7055 u74 74),Z2310,Z2310⟩,⟨(R u126 (R u96 Z3303 96) 126),Z7631,(R u126 (R u96 Z3303 96) 126),(R u126 (R u96 Z3303 96) 126)⟩⟩,⟨⟨(R u65 Z856 65),Z5015,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1827,Z6748,Z1827,Z1827⟩,⟨(R Z2477 u64 64),(R Z7160 u74 74),(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3589,(R Z7766 u28 28),Z3589,Z3589⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34013 ok34013)
