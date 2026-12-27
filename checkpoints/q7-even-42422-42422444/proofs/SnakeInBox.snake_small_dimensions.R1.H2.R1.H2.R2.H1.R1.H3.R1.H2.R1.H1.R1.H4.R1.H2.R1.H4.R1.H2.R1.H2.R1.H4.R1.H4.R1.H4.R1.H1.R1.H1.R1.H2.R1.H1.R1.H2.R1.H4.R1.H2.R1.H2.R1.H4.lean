import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1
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
private def s23010 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 900805692213231644) (lf 90117) (lf 90117)) (node (lf 97318390243469) (lf 1026938369496268886) (lf 97318390243469) (lf 97318390243469)) (node (lf 6107603027) (lf 936856486981271620) (lf 6107603027) (lf 6107603027)) (lf 210014640652350)) (node (node (lf 106507) (lf 100059450884136) (lf 106507) (lf 106507)) (node (lf 105015777091751) (lf 7969741112153366380552) (lf 105015777091751) (lf 105015777091751)) (lf 53332287332425) (lf 3440955)) (node (node (lf 12013723795) (lf 9150503889449974857772) (lf 12013723795) (lf 12013723795)) (node (lf 97926681079912863791333380) (lf 7969876222341210996748) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 123710025179345) (lf 3252619)) (node (node (lf 14966579351) (lf 1117009263874179130) (lf 14966579351) (lf 14966579351)) (node (lf 1663051) (lf 7969930271034297679894) (lf 1663051) (lf 1663051)) (lf 15168258218) (lf 963870384875814966))) (node (node (node (lf 1335431) (lf 819740897981153308) (lf 1335431) (lf 1335431)) (node (lf 7449600047) (lf 9150612004428334268512) (lf 7449600047) (lf 7449600047)) (node (lf 14564368595) (lf 8191246189211708604484) (lf 14564368595) (lf 14564368595)) (lf 3244301)) (node (node (lf 6346382602072256233604) (lf 1008916274136809512) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 16711622839) (lf 7674701293364533772296) (lf 16711622839) (lf 16711622839)) (lf 123709622493385) (lf 3244363)) (node (node (lf 84023517546408279781031942) (lf 9150620983040286703660) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 8412670172896167501956) (lf 7969849205141493235732) (lf 8412670172896167501956) (lf 8412670172896167501956)) (lf 1859779) (lf 3539325)) (node (node (lf 11476983971) (lf 918844281186779208) (lf 11476983971) (lf 11476983971)) (node (lf 114912724082829) (lf 7305658340891777351716) (lf 114912724082829) (lf 114912724082829)) (lf 974965) (lf 125351036928011))) (node (node (node (lf 4630618117) (lf 7822320292945868685340) (lf 4630618117) (lf 4630618117)) (node (lf 1369121227842846736) (lf 5534689829625983565832) (lf 1369121227842846736) (lf 1369121227842846736)) (lf 122610110882003) (lf 3195163)) (node (node (lf 1433735) (lf 1117010363385823272) (lf 1433735) (lf 1433735)) (node (lf 12819292319) (lf 6124985642184786214924) (lf 12819292319) (lf 12819292319)) (lf 1843413) (lf 3391835)) (node (node (lf 85231410240267290920763402) (lf 9150503894947532996662) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 7896134315035445444742) (lf 7010456384819777716246) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 13208400242012121219142) (lf 1116978477548142603)) (node (node (lf 30239321546787) (lf 9150620998433449492552) (lf 30239321546787) (lf 30239321546787)) (node (lf 7449731143) (lf 828759099599880230) (lf 7449731143) (lf 7449731143)) (lf 958565) (lf 1117004867103031372))) (node (node (node (lf 319495) (lf 1026906483659063324) (lf 319495) (lf 319495)) (node (lf 12013838485) (lf 7305586267904576503816) (lf 12013838485) (lf 12013838485)) (lf 8191327264458147414166) (lf 3457321)) (node (node (lf 14026940557) (lf 918828887084318764) (lf 14026940557) (lf 14026940557)) (node (lf 15235326147) (lf 7305586270103599759372) (lf 15235326147) (lf 15235326147)) (lf 123710025162959) (lf 3506533)) (node (node (lf 10537312397) (lf 8486529194683838267446) (lf 10537312397) (lf 10537312397)) (node (lf 114912455614661) (lf 882806692101259286) (lf 114912455614661) (lf 114912455614661)) (lf 9076870067985174806694) (lf 136348502523944)) (node (node (lf 1333088032240467976) (lf 9150611993433217990732) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 12396576851988690042896) (lf 7969885243834116915238) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 16577781943) (lf 125353654517850)))) (node (node (node (node (lf 286731) (lf 1008892084880736284) (lf 286731) (lf 286731)) (node (lf 95119165653132) (lf 8486511197877514797142) (lf 95119165653132) (lf 95119165653132)) (node (lf 14295916739) (lf 972886383511928902) (lf 14295916739) (lf 14295916739)) (lf 3318163)) (node (node (lf 1155211) (lf 1026920777309929512) (lf 1155211) (lf 1155211)) (node (lf 105015642841239) (lf 7231916385199915925512) (lf 105015642841239) (lf 105015642841239)) (lf 5973385289) (lf 3350935)) (node (node (lf 7748434236364146507923) (lf 8486457131592242069548) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 125908377182403) (lf 7674584206371291693076) (lf 125908377182403) (lf 125908377182403)) (lf 1843417) (lf 3449251)) (node (node (lf 1286289) (lf 1117010363385823290) (lf 1286289) (lf 1286289)) (node (lf 13758980291) (lf 7010501423015074758682) (lf 13758980291) (lf 13758980291)) (lf 7315497005) (lf 1026920779659116598))) (node (node (node (lf 1597579) (lf 8264961085922410414108) (lf 1597579) (lf 1597579)) (node (lf 16040468655) (lf 101164465954828) (lf 16040468655) (lf 16040468655)) (node (lf 14564368533) (lf 7969930297422576746566) (lf 14564368533) (lf 14564368533)) (lf 3211535)) (node (node (lf 253969) (lf 963882476215304232) (lf 253969) (lf 253969)) (node (lf 11584834534455804051482) (lf 7969876220142187741192) (lf 11584834534455804051482) (lf 11584834534455804051482)) (lf 9150593986187843240136) (lf 3178833)) (node (node (lf 963870385950048390) (lf 1026920777309962294) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 98530627489893313900199942) (lf 7969876226739257507860) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 59930162274341) (lf 3441023)) (node (node (lf 15235113123) (lf 8265096218100487585864) (lf 15235113123) (lf 15235113123)) (node (lf 14027432133) (lf 828759099465662500) (lf 14027432133) (lf 14027432133)) (lf 811091) (lf 136348770959418))) (node (node (node (lf 11074084997) (lf 9150485866255372320796) (lf 11074084997) (lf 11074084997)) (node (lf 1450157) (lf 828743704423596040) (lf 1450157) (lf 1450157)) (lf 135804653084887) (lf 3375389)) (node (node (lf 1695919) (lf 1026943867054456872) (lf 1695919) (lf 1695919)) (node (lf 1564849) (lf 7010429357724455305228) (lf 1564849) (lf 1564849)) (lf 1745053) (lf 3277151)) (node (node (lf 85772310036618) (lf 8486457137089800208438) (lf 85772310036618) (lf 85772310036618)) (node (lf 8486466157489704943750) (lf 7305649325995941199894) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 15504007367) (lf 100064886702120)) (node (node (lf 88859811120685952419553286) (lf 8486457149184428113996) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 14966989007) (lf 882806693175001126) (lf 14966989007) (lf 14966989007)) (lf 8121147495) (lf 1035944471588290644))) (node (node (node (lf 1368199) (lf 8486511165991677591580) (lf 1368199) (lf 1368199)) (node (lf 101167016476820) (lf 828747002958528520) (lf 101167016476820) (lf 101167016476820)) (lf 9076798001593970114710) (lf 3326251)) (node (node (lf 1450129) (lf 1008900880973905964) (lf 1450129) (lf 1450129)) (node (lf 14161633475) (lf 6272586616372495335436) (lf 14161633475) (lf 14161633475)) (lf 123160269275294) (lf 3457383)) (node (node (lf 6375596059) (lf 109957203165242) (lf 6375596059) (lf 6375596059)) (node (lf 119311039013063) (lf 999900282413105174) (lf 119311039013063) (lf 119311039013063)) (lf 16711999689) (lf 918828891312324652)) (node (node (lf 11745468587) (lf 8412679184486756958292) (lf 11745468587) (lf 11745468587)) (node (lf 14027448521) (lf 8191327239711350259754) (lf 14027448521) (lf 14027448521)) (lf 1693419988264583256) (lf 136347495645195)))) (node (node (node (node (lf 548899) (lf 7379472334386467536924) (lf 548899) (lf 548899)) (node (lf 3288719399) (lf 9150621006130030886998) (lf 3288719399) (lf 3288719399)) (node (lf 963886882651390098) (lf 972891881070067792) (lf 963886882651390098) (lf 963886882651390098)) (lf 3383707)) (node (node (lf 1155085) (lf 6040272936) (lf 1155085) (lf 1155085)) (node (lf 7010591510958326464662) (lf 882806691161735176) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 8120967257) (lf 3227973)) (node (node (lf 14295408787) (lf 1008900880974168108) (lf 14295408787) (lf 14295408787)) (node (lf 117111478853765) (lf 7674593213570546450452) (lf 117111478853765) (lf 117111478853765)) (lf 6913040483) (lf 3187075)) (node (node (lf 1335331) (lf 136347495645242) (lf 1335331) (lf 1335331)) (node (lf 44535388921869) (lf 7969786158045244817434) (lf 44535388921869) (lf 44535388921869)) (lf 1958119) (lf 1116992771199516683))) (node (node (node (lf 7158066364012550996100) (lf 900805692213379100) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12819226791) (lf 6272523563778688778248) (lf 12819226791) (lf 12819226791)) (node (lf 1761367) (lf 8781650096957661364312) (lf 1761367) (lf 1761367)) (lf 3326223)) (node (node (lf 1187975) (lf 1035940071326973992) (lf 1187975) (lf 1187975)) (node (lf 4094124077) (lf 8191246156226359771144) (lf 4094124077) (lf 4094124077)) (lf 1117015867454570696) (lf 3375445)) (node (node (lf 5972877333) (lf 900819987072614454) (lf 5972877333) (lf 5972877333)) (node (lf 98531217821735768159698950) (lf 7969885233938512265236) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 107598678076771388835266596) (lf 9060024331)) (node (node (lf 11611185315) (lf 8265105225299742343240) (lf 11611185315) (lf 11611185315)) (node (lf 5436465227) (lf 972878685588357156) (lf 5436465227) (lf 5436465227)) (lf 2023651) (lf 109960223211592))) (node (node (node (lf 13221601413) (lf 954848888949997596) (lf 13221601413) (lf 13221601413)) (node (lf 3959873587) (lf 7674512142180183867400) (lf 3959873587) (lf 3959873587)) (lf 135804250415255) (lf 3522845)) (node (node (lf 3288473613) (lf 7379517379178834346028) (lf 3288473613) (lf 3288473613)) (node (lf 4765294659) (lf 7674512144379207122956) (lf 4765294659) (lf 4765294659)) (lf 53332690034775) (lf 3408225)) (node (node (lf 1279055281468424204) (lf 9150548930943806783542) (lf 1279055281468424204) (lf 1279055281468424204)) (node (lf 40136939708425) (lf 8191102048734865047574) (lf 40136939708425) (lf 40136939708425)) (lf 16040911015) (lf 116557292929064)) (node (node (lf 1035927981061849222) (lf 9150548943038434689100) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 16040714443) (lf 972878685722574886) (lf 16040714443) (lf 16040714443)) (lf 974935) (lf 117656804606038))) (node (node (node (lf 4899086345) (lf 9150620974244193681436) (lf 4899086345) (lf 4899086345)) (node (lf 30239992635415) (lf 828752500516749320) (lf 30239992635415) (lf 30239992635415)) (lf 66526426882133) (lf 3244337)) (node (node (lf 1543675923) (lf 900814489514475564) (lf 1543675923) (lf 1543675923)) (node (lf 55530505150531) (lf 7453232280287582666764) (lf 55530505150531) (lf 55530505150531)) (lf 53332690018385) (lf 3285391)) (node (node (lf 1302683) (lf 112156226453562) (lf 1302683) (lf 1302683)) (node (lf 14027399365) (lf 7305793441184017317910) (lf 14027399365) (lf 14027399365)) (lf 136354878750920) (lf 1026915282369413164)) (node (node (lf 26941055131685) (lf 1035944469373599828) (lf 26941055131685) (lf 26941055131685)) (node (lf 15101206733) (lf 7969876242132420296752) (lf 15101206733) (lf 15101206733)) (lf 16712130777) (lf 1117015861950873696)))) (node (node (node (node (lf 1204357) (lf 8264916049926136627228) (lf 1204357) (lf 1204357)) (node (lf 4228243499) (lf 1035953265466703962) (lf 4228243499) (lf 4228243499)) (node (lf 12544308436063486623764) (lf 7969876249829001691198) (lf 12544308436063486623764) (lf 12544308436063486623764)) (lf 3293449)) (node (node (lf 81000834017446539126980612) (lf 918844280247222312) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 9076653869361651826838) (lf 999900281473581064) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 136903762043093) (lf 3260743)) (node (node (lf 954848892909928580) (lf 8412724198492798189612) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 7822338331541218279556) (lf 882806691967041556) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 15369789603) (lf 3416479)) (node (node (lf 11208532131) (lf 1035953265466703930) (lf 11208532131) (lf 11208532131)) (node (lf 44535388872717) (lf 8191210137324945391642) (lf 44535388872717) (lf 44535388872717)) (lf 1958097) (lf 9060433978))) (node (node (node (lf 2483101701) (lf 1026906483658801180) (lf 2483101701) (lf 2483101701)) (node (lf 26941055115281) (lf 7231754255613330292744) (lf 26941055115281) (lf 26941055115281)) (lf 52232641470535) (lf 3293463)) (node (node (lf 1302667) (lf 1026937269984591912) (lf 1302667) (lf 1302667)) (node (lf 4228341815) (lf 8781623031379431981064) (lf 4228341815) (lf 4228341815)) (lf 1558297154224275530) (lf 3490133)) (node (node (lf 153937533632520) (lf 918834385582129206) (lf 153937533632520) (lf 153937533632520)) (node (lf 118211393151171) (lf 8191291198819703324692) (lf 118211393151171) (lf 118211393151171)) (lf 125909249589412) (lf 85771235573788)) (node (node (lf 125905692565637) (lf 1117002666804461640) (lf 125905692565637) (lf 125905692565637)) (node (lf 5302214727) (lf 7969885242734605287460) (lf 5302214727) (lf 5302214727)) (lf 1859763) (lf 1008918475777507404))) (node (node (node (lf 7231862348606289805445) (lf 8265105201110486532124) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 12282388643) (lf 5682272789415183171592) (lf 12282388643) (lf 12282388643)) (lf 122609976533143) (lf 3227943)) (node (node (lf 5436219409) (lf 8264961094718503436332) (lf 5436219409) (lf 5436219409)) (node (lf 6644359235) (lf 5682272791614206427148) (lf 6644359235) (lf 6644359235)) (lf 6510338127) (lf 3375461)) (node (node (lf 1286299) (lf 1116992771199811638) (lf 1286299) (lf 1286299)) (node (lf 48933703852101) (lf 7674638250666331865110) (lf 48933703852101) (lf 48933703852101)) (lf 127008828350631) (lf 123154362794024)) (node (node (lf 22542605918217) (lf 8412724216084984234060) (lf 22542605918217) (lf 22542605918217)) (node (lf 1712209) (lf 7305793449980110340134) (lf 1712209) (lf 1712209)) (lf 7986667575) (lf 1117010364392734806))) (node (node (node (lf 900799099506311300) (lf 954857684640038952) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 11437512784544503578646) (lf 7010510420318724866056) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 6510288983) (lf 3424567)) (node (node (lf 10403094675) (lf 7896125292435443646508) (lf 10403094675) (lf 10403094675)) (node (lf 55531042054213) (lf 909828289194442764) (lf 55531042054213) (lf 55531042054213)) (lf 193520556769360) (lf 3359091)) (node (node (lf 10671579287) (lf 1117004865827602490) (lf 10671579287) (lf 10671579287)) (node (lf 14564335817) (lf 7453376400973216923670) (lf 14564335817) (lf 14564335817)) (lf 15235375275) (lf 900819990092513334)) (node (node (lf 33538393350157) (lf 9150593983432754987092) (lf 33538393350157) (lf 33538393350157)) (node (lf 15101206673) (lf 8191327243009885143088) (lf 15101206673) (lf 15101206673)) (lf 892989) (lf 1117018061242564708))))) (node (node (node (node (node (lf 286725) (lf 918820090991149084) (lf 286725) (lf 286725)) (node (lf 792728653582860428) (lf 1035945568885227606) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 5704933395) (lf 972885284000301124) (lf 5704933395) (lf 5704933395)) (lf 210014640521278)) (node (node (lf 221195) (lf 900819985864507432) (lf 221195) (lf 221195)) (node (lf 105015777091735) (lf 7674611221371986198536) (lf 105015777091735) (lf 105015777091735)) (lf 66526963769429) (lf 3506491)) (node (node (lf 14161207443) (lf 954857685043019820) (lf 14161207443) (lf 14161207443)) (node (lf 112713432342723) (lf 7674737324360576057356) (lf 112713432342723) (lf 112713432342723)) (lf 15101321433) (lf 3375481)) (node (node (lf 14966841503) (lf 1008923970718318650) (lf 14966841503) (lf 14966841503)) (node (lf 99739700883462732043010058) (lf 8191327228716233981974) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 130857051963562) (lf 100064618561590))) (node (node (node (lf 1597575) (lf 7379517370382741323804) (lf 1597575) (lf 1597575)) (node (lf 11879702699) (lf 9150621011627589025888) (lf 11879702699) (lf 11879702699)) (node (lf 119311307530437) (lf 7969930296323065118788) (lf 119311307530437) (lf 119311307530437)) (lf 3260685)) (node (node (lf 7526974222789667537028) (lf 1026930672914726952) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 2039993) (lf 7969849198544423469064) (lf 2039993) (lf 2039993)) (lf 136904298930389) (lf 3293515)) (node (node (lf 118209782145171) (lf 900819985864540214) (lf 118209782145171) (lf 118209782145171)) (node (lf 1630279) (lf 7305793440084505690132) (lf 1630279) (lf 1630279)) (lf 1859747) (lf 3359103)) (node (node (lf 12013854883) (lf 8265060189303468556360) (lf 12013854883) (lf 12013854883)) (node (lf 13758980293) (lf 7969741127546529169444) (lf 13758980293) (lf 13758980293)) (lf 958547) (lf 125353654517818))) (node (node (node (lf 4630683653) (lf 900805693421453340) (lf 4630683653) (lf 4630683653)) (node (lf 11879702701) (lf 6051198663690790535176) (lf 11879702701) (lf 11879702701)) (lf 119311441748167) (lf 3277083)) (node (node (lf 1695879) (lf 123151745499176) (lf 1695879) (lf 1695879)) (node (lf 105015575691422) (lf 6272559594774731063308) (lf 105015575691422) (lf 105015575691422)) (lf 1843405) (lf 3440987)) (node (node (lf 85232590831888008332066826) (lf 954863182601158710) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 8486430125394151096454) (lf 7305604289999667413014) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 13208400242012121219110) (lf 1116978478823964700)) (node (node (lf 56628540153895) (lf 954875277229064268) (lf 56628540153895) (lf 56628540153895)) (node (lf 7449862223) (lf 7305703377987562766374) (lf 7449862223) (lf 7449862223)) (lf 958549) (lf 963886877550231636))) (node (node (node (lf 581639) (lf 1035913683048022044) (lf 581639) (lf 581639)) (node (lf 12416491669) (lf 7674521149379438624776) (lf 12416491669) (lf 12416491669)) (lf 9076798002144061571222) (lf 3195179)) (node (node (lf 1187977) (lf 954857684640153644) (lf 1187977) (lf 1187977)) (node (lf 13624729795) (lf 7453160222693544607756) (lf 13624729795) (lf 13624729795)) (lf 123160269340878) (lf 3359079)) (node (node (lf 1302559) (lf 9150611981338590085174) (lf 1302559) (lf 1302559)) (node (lf 119310502125765) (lf 891813891356016662) (lf 119310502125765) (lf 119310502125765)) (lf 1892581) (lf 136348770959400)) (node (node (lf 1400875) (lf 9150621000632472748108) (lf 1400875) (lf 1400875)) (node (lf 12396644407632502259728) (lf 7969930279830390702118) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 16577650871) (lf 126452897726554)))) (node (node (node (node (lf 548875) (lf 1026906483658653724) (lf 548875) (lf 548875)) (node (lf 96768634421388) (lf 9150593984532266614870) (lf 96768634421388) (lf 96768634421388)) (node (lf 14295916691) (lf 999907981276201030) (lf 14295916691) (lf 14295916691)) (lf 3449251)) (node (node (lf 1269899) (lf 1116992771199516712) (lf 1269899) (lf 1269899)) (node (lf 105015642742935) (lf 7305703361494888349704) (lf 105015642742935) (lf 105015642742935)) (lf 8120901717) (lf 3547567)) (node (node (lf 1220629) (lf 9150539918246993887276) (lf 1220629) (lf 1220629)) (node (lf 117111747322053) (lf 828753600833699860) (lf 117111747322053) (lf 117111747322053)) (lf 1843409) (lf 3473785)) (node (node (lf 1843357) (lf 123151745499194) (lf 1843357) (lf 1843357)) (node (lf 927853687049044106) (lf 6272640667264605274138) (lf 927853687049044106) (lf 927853687049044106)) (lf 1957999) (lf 1026920777309929483))) (node (node (node (lf 1335443) (lf 8412535038512355262492) (lf 1335443) (lf 1335443)) (node (lf 11745452199) (lf 999883787524096026) (lf 11745452199) (lf 11745452199)) (node (lf 119311307415701) (lf 8191291226307494019142) (lf 119311307415701) (lf 119311307415701)) (lf 3244303)) (node (node (lf 647199) (lf 112156226453544) (lf 647199) (lf 647199)) (node (lf 11584834534455803985946) (lf 8191237149027105013768) (lf 11584834534455803985946) (lf 11584834534455803985946)) (lf 1008925627905638600) (lf 3211601)) (node (node (lf 963870386419851398) (lf 1116992771199549494) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 98531217785703672605851654) (lf 8191237155624174780436) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 13134604257418382426180) (lf 3473791)) (node (node (lf 1351717) (lf 8412670170690432434248) (lf 1351717) (lf 1351717)) (node (lf 14027432077) (lf 7010555471708161441828) (lf 14027432077) (lf 14027432077)) (lf 811059) (lf 918844284475113544))) (node (node (node (lf 13221568645) (lf 8265060165114212745244) (lf 13221568645) (lf 13221568645)) (node (lf 11879686289) (lf 7010429355525432049672) (lf 11879686289) (lf 11879686289)) (lf 122610110881943) (lf 3391773)) (node (node (lf 7600842271574581133446) (lf 1117015860944044072) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 1515697) (lf 7231790286609372577804) (lf 1515697) (lf 1515697)) (lf 1679517) (lf 3318163)) (node (node (lf 1286173) (lf 9150539923744552026166) (lf 1286173) (lf 1286173)) (node (lf 1646665) (lf 828753600967917590) (lf 1646665) (lf 1646665)) (lf 15504007335) (lf 9060171816)) (node (node (lf 88859811120685952352403462) (lf 9150539935839179931724) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 16040730831) (lf 891813892429758502) (lf 16040730831) (lf 16040730831)) (lf 8121147479) (lf 1117009264881107028))) (node (node (node (lf 1630343) (lf 9150593952646429409308) (lf 1630343) (lf 1630343)) (node (lf 11946721428) (lf 7305604282303086018568) (lf 11946721428) (lf 11946721428)) (lf 1777753) (lf 3457325)) (node (node (lf 1712273) (lf 1026915279751823404) (lf 1712273) (lf 1712273)) (node (lf 15235375299) (lf 6493947545257412608012) (lf 15235375299) (lf 15235375299)) (lf 1008928926440472734) (lf 3539303)) (node (node (lf 4228112407) (lf 1008916274136809530) (lf 4228112407) (lf 4228112407)) (node (lf 14027399367) (lf 7305766419586253045782) (lf 14027399367) (lf 14027399367)) (lf 2040037) (lf 954857688331354156)) (node (node (lf 11611234467) (lf 8486466160781729382484) (lf 11611234467) (lf 11611234467)) (node (lf 123709085556937) (lf 972878686393663536) (lf 123709085556937) (lf 123709085556937)) (lf 206716307161204) (lf 136348770959450)))) (node (node (node (node (lf 77978150488493595035746308) (lf 7527046286976412385308) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 4228259887) (lf 1026943867054456922) (lf 4228259887) (lf 4228259887)) (node (lf 1744981) (lf 999913478834339920) (lf 1744981) (lf 1744981)) (lf 3178761)) (node (node (lf 42334217805837) (lf 123151745237032) (lf 42334217805837) (lf 42334217805837)) (node (lf 9076653869361651925158) (lf 891813890416492552) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 8120901705) (lf 3162439)) (node (node (lf 10537312389) (lf 1026915279752085548) (lf 10537312389) (lf 10537312389)) (node (lf 125907840311429) (lf 7674611227969055965204) (lf 125907840311429) (lf 125907840311429)) (lf 15504023779) (lf 3219847)) (node (node (lf 2617548835) (lf 1026943867054456890) (lf 2617548835) (lf 2617548835)) (node (lf 59928551710789) (lf 936849887898239002) (lf 59928551710789) (lf 59928551710789)) (lf 1958095) (lf 1116992772475125814))) (node (node (node (lf 1089541) (lf 918820090991296540) (lf 1089541) (lf 1089541)) (node (lf 16040452263) (lf 6493884492663606050824) (lf 16040452263) (lf 16040452263)) (lf 52232775721031) (lf 3162391)) (node (node (lf 1302673) (lf 1117004865827602472) (lf 1302673) (lf 1302673)) (node (lf 4094124061) (lf 7969930263337716285448) (lf 4094124061) (lf 4094124061)) (lf 1117015867454554312) (lf 3391829)) (node (node (lf 5972877321) (lf 8265042165009354391606) (lf 5972877321) (lf 5972877321)) (node (lf 118210990497987) (lf 8191246162823429537812) (lf 118210990497987) (lf 118210990497987)) (lf 13134604257418382180388) (lf 123154362793995)) (node (node (lf 15369281699) (lf 9150548940839411433544) (lf 15369281699) (lf 15369281699)) (node (lf 5436465223) (lf 7674728330355460833316) (lf 5436465223) (lf 5436465223)) (lf 2023635) (lf 1008916276754251848))) (node (node (node (lf 11074183301) (lf 8486457122796149047324) (lf 11074183301) (lf 11074183301)) (node (lf 1499315) (lf 7969660047360073564168) (lf 1499315) (lf 1499315)) (lf 122609976631495) (lf 3227941)) (node (node (lf 5435957261) (lf 7527091331768779194412) (lf 5435957261) (lf 5435957261)) (node (lf 5033730115) (lf 7969660049559096819724) (lf 5033730115) (lf 5033730115)) (lf 6510338139) (lf 3440993)) (node (node (lf 1279055281468375052) (lf 1008906378532306998) (lf 1279055281468375052) (lf 1279055281468375052)) (node (lf 48933703852103) (lf 7305676347593705472022) (lf 48933703852103) (lf 48933703852103)) (lf 16577781959) (lf 117656804573224)) (node (node (lf 1035927981531652230) (lf 1026932871938129996) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 14966972615) (lf 999900283486847014) (lf 14966972615) (lf 14966972615)) (lf 974903) (lf 117653784674315))) (node (node (node (lf 4899282953) (lf 94561892663336) (lf 4899282953) (lf 4899282953)) (node (lf 34638307581975) (lf 7674584199774221926408) (lf 34638307581975) (lf 34638307581975)) (lf 5973401685) (lf 3309873)) (node (node (lf 1812111379) (lf 8486403088396713525292) (lf 1812111379) (lf 1812111379)) (node (lf 55531042021443) (lf 7969741114352389636108) (lf 55531042021443) (lf 55531042021443)) (lf 1585320401457315920) (lf 3309935)) (node (node (lf 1302679) (lf 1008918473160097850) (lf 1302679) (lf 1302679)) (node (lf 14564270277) (lf 7674728322658879438870) (lf 14564270277) (lf 14564270277)) (lf 16040878283) (lf 1116987273641295883)) (node (node (lf 26941055131661) (lf 1117009263874228308) (lf 26941055131661) (lf 26941055131661)) (node (lf 14027432081) (lf 7674737344151785357360) (lf 14027432081) (lf 14027432081)) (lf 16711884985) (lf 1117015860944044043)))) (node (node (node (node (lf 1335429) (lf 8412490002516081475612) (lf 1335429) (lf 1335429)) (node (lf 7449468971) (lf 1117018059967332442) (lf 7449468971) (lf 7449468971)) (node (lf 102762974708232082422267924) (lf 8191327250706466537534) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 3326217)) (node (node (lf 95117487743109) (lf 954873077803057192) (lf 95117487743109) (lf 95117487743109)) (node (lf 9076653868811560468630) (lf 1071957875511640072) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 123709622509769) (lf 3293511)) (node (node (lf 1237015) (lf 9150593961442522431532) (lf 1237015) (lf 1237015)) (node (lf 8412634141899923931268) (lf 891813891221798932) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 1892579) (lf 3441021)) (node (node (lf 11476967587) (lf 1117018059967332410) (lf 11476967587) (lf 11476967587)) (node (lf 12249124497688531386380) (lf 7305793443383040573466) (lf 12249124497688531386380) (lf 12249124497688531386380)) (lf 1958065) (lf 6040272907))) (node (node (node (lf 4630585349) (lf 1035913683047759900) (lf 4630585349) (lf 4630585349)) (node (lf 11215841098488869093392) (lf 7305541231908302716936) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 47834326425623) (lf 3326231)) (node (node (lf 1433739) (lf 1117009263874179112) (lf 1433739) (lf 1433739)) (node (lf 4228309039) (lf 5534689831825006821388) (lf 4228309039) (lf 4228309039)) (lf 1558297154224275482) (lf 3359063)) (node (node (lf 1269787) (lf 8265060179407863906358) (lf 1269787) (lf 1269787)) (node (lf 127007486173379) (lf 8191327227616722354196) (lf 127007486173379) (lf 127007486173379)) (lf 1892455) (lf 900805696441352220)) (node (node (lf 15369281669) (lf 8412724213885960978504) (lf 15369281669) (lf 15369281669)) (node (lf 6375989323) (lf 7969930278730879074340) (lf 6375989323) (lf 6375989323)) (lf 1728691) (lf 1008918476045942860))) (node (node (node (lf 1105927) (lf 8412679153700431380508) (lf 1105927) (lf 1105927)) (node (lf 12282388627) (lf 828744803935240200) (lf 12282388627) (lf 12282388627)) (lf 135804653068439) (lf 3260711)) (node (node (lf 9731940489) (lf 8412535047308448284716) (lf 9731940489) (lf 9731940489)) (node (lf 13356277955) (lf 6051207673089068548108) (lf 13356277955) (lf 13356277955)) (lf 6510338079) (lf 3391845)) (node (node (lf 10537312397) (lf 8412724203990356328502) (lf 10537312397) (lf 10537312397)) (node (lf 44535120437257) (lf 7969786155846221561878) (lf 44535120437257) (lf 44535120437257)) (lf 135805726941383) (lf 125353386082344)) (node (node (lf 26940786663433) (lf 8486511192379956658252) (lf 26940786663433) (lf 26940786663433)) (node (lf 53331750395977) (lf 7674728331454972461094) (lf 53331750395977) (lf 53331750395977)) (lf 16712130775) (lf 1117010363385823243))) (node (node (node (lf 900799099506311300) (lf 94564040146984) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 11437512780695877238806) (lf 7231871349203642138632) (lf 11437512780695877238806) (lf 11437512780695877238806)) (lf 66526426882121) (lf 3522871)) (node (node (lf 12013707411) (lf 918828888023990316) (lf 12013707411) (lf 12013707411)) (node (lf 55531042086981) (lf 936849886958714892) (lf 55531042086981) (lf 55531042086981)) (lf 15101321433) (lf 3391859)) (node (node (lf 12819095707) (lf 1008922871206674490) (lf 12819095707) (lf 12819095707)) (node (lf 14027399305) (lf 7674737329858134196246) (lf 14027399305) (lf 14027399305)) (lf 15973761226) (lf 918834388870463542)) (node (node (lf 90673421238059478307651620) (lf 8486529211176512684116) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 8265082710607389065360) (lf 972881985465417790) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 208914994790460) (lf 1117019160754192486))))) (node (node (node (node (node (lf 548869) (lf 954848888546983964) (lf 548869) (lf 548869)) (node (lf 96768634470564) (lf 1117010363385856086) (lf 96768634470564) (lf 96768634470564)) (node (lf 6107619411) (lf 1071964475802632260) (lf 6107619411) (lf 6107619411)) (lf 3187075)) (node (node (lf 352267) (lf 918834384642424872) (lf 352267) (lf 352267)) (node (lf 101717107859607) (lf 7969759126551875895304) (lf 101717107859607) (lf 101717107859607)) (lf 6510288981) (lf 3522875)) (node (node (lf 12013756563) (lf 8265096202707324796972) (lf 12013756563) (lf 12013756563)) (node (lf 117111478853827) (lf 828744804740546580) (lf 117111478853827) (lf 117111478853827)) (lf 15101321425) (lf 3408249)) (node (node (lf 1302685) (lf 1026938369496236090) (lf 1302685) (lf 1302685)) (node (lf 12175202411205714526218) (lf 6272631660065350516762) (lf 12175202411205714526218) (lf 12175202411205714526218)) (lf 7315693645) (lf 1008906381149601846))) (node (node (node (lf 1204363) (lf 7527091322972686172188) (lf 1204363) (lf 1204363)) (node (lf 11879702695) (lf 9150621013826612281444) (lf 11879702695) (lf 11879702695)) (node (lf 14295916693) (lf 8191291225207982391364) (lf 14295916693) (lf 14295916693)) (lf 3326221)) (node (node (lf 7527046280383705464964) (lf 1117002666804314152) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 34638576050203) (lf 7305793433487435923464) (lf 34638576050203) (lf 34638576050203)) (lf 136903762026697) (lf 3342667)) (node (node (lf 819742003734659206) (lf 100061598400566) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 56630151028807) (lf 7453367392674450538516) (lf 56630151028807) (lf 56630151028807)) (lf 1876069) (lf 3383707)) (node (node (lf 15235080355) (lf 7896161336625625464904) (lf 15235080355) (lf 15235080355)) (node (lf 112713566560397) (lf 6494019616045590200356) (lf 112713566560397) (lf 112713566560397)) (lf 974947) (lf 136348502523962))) (node (node (node (lf 9463472261) (lf 8265042150715703230492) (lf 9463472261) (lf 9463472261)) (node (lf 1450159) (lf 6124985639985762959368) (lf 1450159) (lf 1450159)) (lf 119311441748119) (lf 3293467)) (node (node (lf 1433759) (lf 125351037190184) (lf 1433759) (lf 1433759)) (node (lf 12819308721) (lf 6493920523659648335884) (lf 12819308721) (lf 12819308721)) (lf 1843357) (lf 3490139)) (node (node (lf 85232590957989897410068490) (lf 8265096208204882935862) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 8486466154191170060422) (lf 8191048005539336503318) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 13208400238163494748198) (lf 100064618266664)) (node (node (lf 88858040197222780681601030) (lf 8265096220299510841420) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 14027448523) (lf 7969786164642314584102) (lf 14027448523) (lf 14027448523)) (lf 2023543) (lf 1008922873824018516))) (node (node (node (lf 1122439) (lf 1116978477548650524) (lf 1122439) (lf 1122439)) (node (lf 12349489316) (lf 7969669054559328321544) (lf 12349489316) (lf 12349489316)) (lf 9076770979996205891734) (lf 3244331)) (node (node (lf 11879456905) (lf 963864884029112364) (lf 11879456905) (lf 11879456905)) (node (lf 14161600707) (lf 7674521151578461880332) (lf 14161600707) (lf 14161600707)) (lf 1008928926440472734) (lf 3408231)) (node (node (lf 2080595991) (lf 9150620988537844842550) (lf 2080595991) (lf 2080595991)) (node (lf 13490512069) (lf 936849887629803542) (lf 13490512069) (lf 13490512069)) (lf 2040039) (lf 819749699509993516)) (node (node (lf 10994466657705893576714) (lf 963886874530332756) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 114912858317001) (lf 8191327237512327004198) (lf 114912858317001) (lf 114912858317001)) (lf 1117028512710705334) (lf 136347495645191)))) (node (node (node (node (lf 286739) (lf 1116978477548240924) (lf 286739) (lf 286739)) (node (lf 1433647) (lf 8486529212276024311894) (lf 1433647) (lf 1433647)) (node (lf 14430134467) (lf 1071965575314260038) (lf 14430134467) (lf 14430134467)) (lf 3514795)) (node (node (lf 1400971) (lf 112155286781992) (lf 1400971) (lf 1400971)) (node (lf 135802505322663) (lf 7674638242969750470664) (lf 135802505322663) (lf 135802505322663)) (lf 66526963769417) (lf 3178821)) (node (node (lf 5704491029) (lf 8412679162496524402732) (lf 5704491029) (lf 5704491029)) (node (lf 112713432342661) (lf 7231871355800711905300) (lf 112713432342661) (lf 112713432342661)) (lf 15101272273) (lf 3506553)) (node (node (lf 1843345) (lf 125351037190202) (lf 1843345) (lf 1843345)) (node (lf 1679437) (lf 828753601236353050) (lf 1679437) (lf 1679437)) (lf 7449927759) (lf 1026920779927552054))) (node (node (node (lf 1597587) (lf 8486322014807327686684) (lf 1597587) (lf 1597587)) (node (lf 12819226795) (lf 5460866824533992112136) (lf 12819226795) (lf 12819226795)) (node (lf 14295802005) (lf 8191327255104513048646) (lf 14295802005) (lf 14295802005)) (lf 3260687)) (node (node (lf 81605370723245044590002182) (lf 1008918473160097832) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 11584825526706189451290) (lf 7674737322161552801800) (lf 11584825526706189451290) (lf 11584825526706189451290)) (lf 1117015867454570708) (lf 3244369)) (node (node (lf 7896026205551422750854) (lf 7527172402059630149686) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 98531217821732469624815622) (lf 8781532965983954173972) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 13134604257418382426148) (lf 3506559)) (node (node (lf 55528357437477) (lf 9150539933640156676168) (lf 55528357437477) (lf 55528357437477)) (node (lf 936861435992506508) (lf 7305703376888051138596) (lf 936861435992506508) (lf 936861435992506508)) (lf 679987) (lf 954873081225707592))) (node (node (node (lf 10000375941) (lf 8486421093999130017820) (lf 10000375941) (lf 10000375941)) (node (lf 1450129) (lf 7231790284410349322248) (lf 1450129) (lf 1450129)) (lf 135804250415303) (lf 3440925)) (node (node (lf 1187857) (lf 1117018059967332392) (lf 1187857) (lf 1187857)) (node (lf 12752191664) (lf 7305577262904345001996) (lf 12752191664) (lf 12752191664)) (lf 123159531061404) (lf 3342687)) (node (node (lf 15944730714125) (lf 963870381855916086) (lf 15944730714125) (lf 15944730714125)) (node (lf 44535120453701) (lf 7305658333195195957270) (lf 44535120453701) (lf 44535120453701)) (lf 16577847527) (lf 109960223064104)) (node (node (lf 819750800901554310) (lf 8412679180088710447180) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 13893198023) (lf 909828290939273254) (lf 13893198023) (lf 13893198023)) (lf 8121147447) (lf 1117009263874179083))) (node (node (node (lf 4899020805) (lf 8486529180390187106332) (lf 4899020805) (lf 4899020805)) (node (lf 12349374612) (lf 7969687068957837836296) (lf 12349374612) (lf 12349374612)) (lf 53332287348821) (lf 3178801)) (node (node (lf 14027202705) (lf 1035922479140782124) (lf 14027202705) (lf 14027202705)) (node (lf 8338874188302428700867) (lf 7010501415318493364236) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 122609909481630) (lf 3162479)) (node (node (lf 6375596055) (lf 1117002666804314170) (lf 6375596055) (lf 6375596055)) (node (lf 14564270279) (lf 7969849206241004863510) (lf 14564270279) (lf 14564270279)) (lf 1876169) (lf 94567328858156)) (node (node (lf 783720904639398026) (lf 9150548947436481200212) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 14027432137) (lf 7969849220534656024624) (lf 14027432137) (lf 14027432137)) (lf 1693419988264583256) (lf 1026943869403299936)))) (node (node (node (node (lf 1106053) (lf 7822194192156302082076) (lf 1106053) (lf 1106053)) (node (lf 7449485359) (lf 1035951066443415642) (lf 7449485359) (lf 7449485359)) (node (lf 46734814781461) (lf 999917876880851032) (lf 46734814781461) (lf 46734814781461)) (lf 3211529)) (node (node (lf 80999653353768227677749252) (lf 125351036928040) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 9076653869361651925142) (lf 936849886690279432) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 123709622509781) (lf 3211591)) (node (node (lf 14295474325) (lf 1035922479141044268) (lf 14295474325) (lf 14295474325)) (node (lf 125908377182341) (lf 7305703368091958116372) (lf 125908377182341) (lf 125908377182341)) (lf 1876195) (lf 3375485)) (node (node (lf 2885984291) (lf 1035951066443415610) (lf 2885984291) (lf 2885984291)) (node (lf 42336231399437) (lf 972878684917268506) (lf 42336231399437) (lf 42336231399437)) (lf 1958063) (lf 112159514787898))) (node (node (node (lf 872488965) (lf 954848888547131420) (lf 872488965) (lf 872488965)) (node (lf 16040583343) (lf 828739306377019400) (lf 16040583343) (lf 16040583343)) (lf 52232775720983) (lf 3227927)) (node (node (lf 1433745) (lf 116554273030184) (lf 1433745) (lf 1433745)) (node (lf 4094009373) (lf 8191291192222633558024) (lf 4094009373) (lf 4094009373)) (lf 52232909905947) (lf 3424597)) (node (node (lf 5972860937) (lf 8412616117599299239990) (lf 5972860937) (lf 5972860937)) (node (lf 127007486189767) (lf 7674755343157132083220) (lf 127007486189767) (lf 127007486189767)) (lf 15369789605) (lf 85771235426332)) (node (node (lf 11611185285) (lf 1008916274136957000) (lf 11611185285) (lf 11611185285)) (node (lf 6376005711) (lf 7969876235535350530084) (lf 6376005711) (lf 6376005711)) (lf 2023603) (lf 1035937874518523976))) (node (node (node (lf 13221666949) (lf 9150539909450900865052) (lf 13221666949) (lf 13221666949)) (node (lf 1466531) (lf 8191020976244990836744) (lf 1466531) (lf 1466531)) (lf 122609976631447) (lf 3162407)) (node (node (lf 3288473609) (lf 7822239236948668891180) (lf 3288473609) (lf 3288473609)) (node (lf 5033746499) (lf 8191020978444014092300) (lf 5033746499) (lf 5033746499)) (lf 6510338135) (lf 3490145)) (node (node (lf 10537361557) (lf 1026920777310224438) (lf 10537361557) (lf 10537361557)) (node (lf 44535120453641) (lf 7674611229068567592982) (lf 44535120453641) (lf 44535120453641)) (lf 15503777959) (lf 9060433960)) (node (node (lf 8486322024707295297670) (lf 1035940071327088716) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 16040714439) (lf 1071957877524906022) (lf 16040714439) (lf 16040714439)) (lf 7986798679) (lf 1008923973335646294))) (node (node (node (lf 79791760605864921497911300) (lf 900814488306286632) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 65424633159703) (lf 7969732104954111623176) (lf 65424633159703) (lf 65424633159703)) (lf 53332287348809) (lf 3359031)) (node (node (lf 1812127763) (lf 9150485875051465343020) (lf 1812127763) (lf 1812127763)) (node (lf 46734412161093) (lf 7010555458514021908492) (lf 46734412161093) (lf 46734412161093)) (lf 193520556818520) (lf 3342703)) (node (node (lf 1564831) (lf 1026932871938015290) (lf 1564831) (lf 1564831)) (node (lf 119310502109321) (lf 7969876227838769135638) (lf 119310502109321) (lf 119310502109321)) (lf 16040878251) (lf 1116987274916986924)) (node (node (lf 24741897609229) (lf 8412724220483030745172) (lf 24741897609229) (lf 24741897609229)) (node (lf 15101206729) (lf 7969885249331675054128) (lf 15101206729) (lf 15101206729)) (lf 136905708208312) (lf 1117015862219309152)))) (node (node (node (node (lf 1597573) (lf 8486276978811053899804) (lf 1597573) (lf 1597573)) (node (lf 4228243495) (lf 1117019159478976602) (lf 4228243495) (lf 4228243495)) (node (lf 12544308434414017740820) (lf 7674737355146901635140) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 3178765)) (node (node (lf 95118293082253) (lf 963880277192015912) (lf 95118293082253) (lf 95118293082253)) (node (lf 1515703) (lf 7231979435594699227144) (lf 1515703) (lf 1515703)) (lf 136904298930391) (lf 3342663)) (node (node (lf 3691241495) (lf 8486529189186280128556) (lf 3691241495) (lf 3691241495)) (node (lf 8412670170696942895236) (lf 936849887495585812) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 15504007363) (lf 3473789)) (node (node (lf 12013838499) (lf 1117019159478976570) (lf 12013838499) (lf 12013838499)) (node (lf 114912724082885) (lf 6272640672762163413028) (lf 114912724082885) (lf 114912724082885)) (lf 1712305) (lf 9328869434))) (node (node (node (lf 1409392645) (lf 1116978477548388380) (lf 1409392645) (lf 1409392645)) (node (lf 11215841098488869093392) (lf 7674476113383164837896) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 52232641372183) (lf 3424537)) (node (node (lf 1695883) (lf 117653784674344) (lf 1695883) (lf 1695883)) (node (lf 11732412989545260630046) (lf 5682263784414951669772) (lf 11732412989545260630046) (lf 11732412989545260630046)) (lf 1558297154224209946) (lf 3424599)) (node (node (lf 50031738724379) (lf 8412634131997808754742) (lf 50031738724379) (lf 50031738724379)) (node (lf 127008023044291) (lf 6051225692985136201750) (lf 127008023044291) (lf 127008023044291)) (lf 61029808136231) (lf 85771235835932)) (node (node (lf 1026915284114751620) (lf 9150593976835685220424) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 7449731147) (lf 828755801064947750) (lf 7449731147) (lf 7449731147)) (lf 135255098540210) (lf 1026932874555457612))) (node (node (node (lf 73735) (lf 8486466129995403804700) (lf 73735) (lf 73735)) (node (lf 12416606373) (lf 7010438362724686807048) (lf 12416606373) (lf 12416606373)) (lf 135804116066455) (lf 3309863)) (node (node (lf 1187981) (lf 9150404810258172526636) (lf 1187981) (lf 1187981)) (node (lf 13624713411) (lf 6124994649384040972300) (lf 13624713411) (lf 13624713411)) (lf 6376087639) (lf 3424613)) (node (node (lf 1286293) (lf 8486511180285328752694) (lf 1286293) (lf 1286293)) (node (lf 48933166948361) (lf 8191147084731138834454) (lf 48933166948361) (lf 48933166948361)) (lf 131407143297191) (lf 125353654517800)) (node (node (lf 26940786647049) (lf 9150593979034708475980) (lf 26940786647049) (lf 26940786647049)) (node (lf 53331750395921) (lf 7969876236634862157862) (lf 53331750395921) (lf 53331750395921)) (lf 16712130743) (lf 123154631229530))) (node (node (node (lf 109960827576454) (lf 1026915279751708712) (lf 109960827576454) (lf 109960827576454)) (node (lf 101717107957927) (lf 7305658325498614562824) (lf 101717107957927) (lf 101717107957927)) (lf 5973401673) (lf 3359035)) (node (node (lf 14161191059) (lf 8265060173910305767468) (lf 14161191059) (lf 14161191059)) (node (lf 55531042021381) (lf 7453340366678639755276) (lf 55531042021381) (lf 55531042021381)) (lf 15101321425) (lf 3424627)) (node (node (lf 14966579355) (lf 1026937269984591930) (lf 14966579355) (lf 14966579355)) (node (lf 14564270217) (lf 7969885235038023893014) (lf 14564270217) (lf 14564270217)) (lf 15973761194) (lf 954863185621057590)) (node (node (lf 97318390292645) (lf 9150611997831264501844) (lf 97318390292645) (lf 97318390292645)) (node (lf 1728595) (lf 891820490707484740) (lf 1728595) (lf 1728595)) (lf 7449862207) (lf 774704900767809564))))) (node (node (node (node (node (lf 155659) (lf 85767947091996) (lf 155659) (lf 155659)) (node (lf 96768634470540) (lf 8412724221582542372950) (lf 96768634470540) (lf 96768634470540)) (node (lf 14430150867) (lf 936857586492899398) (lf 14430150867) (lf 14430150867)) (lf 3227907)) (node (node (lf 614411) (lf 1008906378532012072) (lf 614411) (lf 614411)) (node (lf 135802102669479) (lf 828759097586614280) (lf 135802102669479) (lf 135802102669479)) (lf 66526426865737) (lf 3309887)) (node (node (lf 14161240211) (lf 8412670155297269645356) (lf 14161240211) (lf 14161240211)) (node (lf 125907840311491) (lf 7010438369321756573716) (lf 125907840311491) (lf 125907840311491)) (lf 15101272273) (lf 3424633)) (node (node (lf 1843359) (lf 1035945568885194810) (lf 1843359) (lf 1843359)) (node (lf 12175256455500754599946) (lf 6493992588950267789338) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 7315693613) (lf 1008906381418037302))) (node (node (node (lf 1335435) (lf 819740900128636956) (lf 1335435) (lf 1335435)) (node (lf 12819243183) (lf 666607519493423112) (lf 12819243183) (lf 12819243183)) (node (lf 14564368581) (lf 8191327254005001420868) (lf 14564368581) (lf 14564368581)) (lf 3162383)) (node (node (lf 7527046286980775231620) (lf 954875276826345512) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 11584834534455804051498) (lf 7674728314962298044424) (lf 11584834534455804051498) (lf 11584834534455804051498)) (lf 136904298930377) (lf 3391821)) (node (node (lf 963857191810515078) (lf 1008906378532044854) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 56630687899719) (lf 7674728321559367811092) (lf 56630687899719) (lf 56630687899719)) (lf 59930162520133) (lf 3408255)) (node (node (lf 12013887651) (lf 954873078205808712) (lf 12013887651) (lf 12013887651)) (node (lf 13758980237) (lf 7010528450110397169700) (lf 13758980237) (lf 13758980237)) (lf 974931) (lf 136347495383051))) (node (node (node (lf 10000343173) (lf 8412616103305648078876) (lf 10000343173) (lf 10000343173)) (node (lf 11879686289) (lf 6493920521460625080328) (lf 11879686289) (lf 11879686289)) (lf 122610110881991) (lf 3326235)) (node (node (lf 1695903) (lf 136347495645224) (lf 1695903) (lf 1695903)) (node (lf 1564857) (lf 828743704692031500) (lf 1564857) (lf 1564857)) (lf 1745101) (lf 3539291)) (node (node (lf 711654513434574986) (lf 8412670160794827784246) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 8486466157489772093574) (lf 6272631657866327261206) (lf 8486466157489772093574) (lf 8486466157489772093574)) (lf 16040911075) (lf 100059182333963)) (node (node (lf 88859811084653856798556166) (lf 8412670172889455689804) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14027448519) (lf 855785095410728998) (lf 14027448519) (lf 14027448519)) (lf 991351) (lf 1008922874092453972))) (node (node (node (lf 1237127) (lf 8412724189696705167388) (lf 1237127) (lf 1237127)) (node (lf 12349489300) (lf 8191029983444245594120) (lf 12349489300) (lf 12349489300)) (lf 9076798002144061472918) (lf 3260715)) (node (node (lf 14026940553) (lf 94564040261676) (lf 14026940553) (lf 14026940553)) (node (lf 15235342531) (lf 6051225687487578062860) (lf 15235342531) (lf 15235342531)) (lf 123160269340830) (lf 3424615)) (node (node (lf 4228112411) (lf 954873077803057210) (lf 4228112411) (lf 4228112411)) (node (lf 110514274869385) (lf 972878684648833046) (lf 110514274869385) (lf 110514274869385)) (lf 1892553) (lf 94567328596012)) (node (node (lf 10994520702000933650442) (lf 8265105231896812109908) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 123709085573321) (lf 7969786166841337839658) (lf 123709085573321) (lf 123709085573321)) (lf 2039929) (lf 136348502523994)))) (node (node (node (node (lf 548883) (lf 6715389547731715719196) (lf 548883) (lf 548883)) (node (lf 3288719403) (lf 9150611998930776129622) (lf 3288719403) (lf 3288719403)) (node (lf 14430134419) (lf 936859785516154954) (lf 14430134419) (lf 14430134419)) (lf 3547567)) (node (node (lf 1663115) (lf 116553870164008) (lf 1663115) (lf 1663115)) (node (lf 135802505322647) (lf 7969786148149640167432) (lf 135802505322647) (lf 135802505322647)) (lf 6510288969) (lf 3195205)) (node (node (lf 10537312403) (lf 9150548925446248644652) (lf 10537312403) (lf 10537312403)) (node (lf 125908377215173) (lf 7305658332095684329492) (lf 125908377215173) (lf 125908377215173)) (lf 1859683) (lf 3539321)) (node (node (lf 123155906789520) (lf 126450683035706) (lf 123155906789520) (lf 123155906789520)) (node (lf 44535388921925) (lf 828755800259641370) (lf 44535388921925) (lf 44535388921925)) (lf 1648378493358686254) (lf 1116992772206690358))) (node (node (node (lf 1597603) (lf 9150404801462079504412) (lf 1597603) (lf 1597603)) (node (lf 16040452267) (lf 5682227753418909384712) (lf 16040452267) (lf 16040452267)) (node (lf 972894631594852500) (lf 8191327257303536304202) (lf 972894631594852500) (lf 972894631594852500)) (lf 3293455)) (node (node (lf 1187979) (lf 1026932871938015272) (lf 1187979) (lf 1187979)) (node (lf 11584834533905444192282) (lf 7969885227341442498568) (lf 11584834533905444192282) (lf 11584834533905444192282)) (lf 1117012018962530504) (lf 3342673)) (node (node (lf 1543675913) (lf 7822320307239519846454) (lf 1543675913) (lf 1543675913)) (node (lf 98531217821735768226848774) (lf 7674737328758622568468) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 13134604253569890156580) (lf 3539327)) (node (node (lf 10773096719422698307588) (lf 963880277460566088) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 1695823) (lf 7969786163542802956324) (lf 1695823) (lf 1695823)) (lf 13651122103079349665842) (lf 963880280480464968))) (node (node (node (lf 11074117765) (lf 9150503880653881835548) (lf 11074117765) (lf 11074117765)) (node (lf 1466419) (lf 7305577260705321746440) (lf 1466419) (lf 1466419)) (lf 119311441649815) (lf 3490077)) (node (node (lf 1140957193) (lf 819749694074175532) (lf 1140957193) (lf 1140957193)) (node (lf 1597507) (lf 7453151215494289850380) (lf 1597507) (lf 1597507)) (lf 1826911) (lf 3375457)) (node (node (lf 1279055281468424212) (lf 8412679167994082541622) (lf 1279055281468424212) (lf 1279055281468424212)) (node (lf 48933166964805) (lf 7969741119849947774998) (lf 48933166964805) (lf 48933166964805)) (lf 16040911047) (lf 112159246352424)) (node (node (lf 1035923583015338118) (lf 8486466156383682871372) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14966972619) (lf 936849888703545382) (lf 14966972619) (lf 14966972619)) (lf 974951) (lf 1117009265149542484))) (node (node (node (lf 2751602697) (lf 9150611967044938924060) (lf 2751602697) (lf 2751602697)) (node (lf 1499191) (lf 6272631650169745866760) (lf 1499191) (lf 1499191)) (lf 48934106603593) (lf 3211569)) (node (node (lf 1204243) (lf 1116987273641410604) (lf 1204243) (lf 1204243)) (node (lf 1613893) (lf 828753600296828940) (lf 1613893) (lf 1613893)) (lf 1843297) (lf 3244399)) (node (node (lf 6375858207) (lf 963882476215304250) (lf 6375858207) (lf 6375858207)) (node (lf 13490512009) (lf 8191210135125922136086) (lf 13490512009) (lf 13490512009)) (lf 2040009) (lf 1008900883591462956)) (node (node (lf 1417261) (lf 1008922871206723668) (lf 1417261) (lf 1417261)) (node (lf 114912724066449) (lf 7674728336952530599984) (lf 114912724066449) (lf 114912724066449)) (lf 206716307144792) (lf 1035951068658057312)))) (node (node (node (node (lf 1138821) (lf 774704903854850076) (lf 1138821) (lf 1138821)) (node (lf 3154468903) (lf 1117015860944044122) (lf 3154468903) (lf 3154468903)) (node (lf 12544308436063486623812) (lf 7305793463174249873470) (lf 12544308436063486623812) (lf 12544308436063486623812)) (lf 3227913)) (node (node (lf 81000833945388945089052676) (lf 136347495383080) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 9076626847213796245654) (lf 972878683709308936) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 119311441764553) (lf 3227975)) (node (node (lf 14295408773) (lf 1116987273641672748) (lf 14295408773) (lf 14295408773)) (node (lf 8412670172896167502018) (lf 7674638249566820237332) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 15369789635) (lf 3391869)) (node (node (lf 2886000675) (lf 1117015860944044090) (lf 2886000675) (lf 2886000675)) (node (lf 59928820162629) (lf 999900282681540634) (lf 59928820162629) (lf 59928820162629)) (lf 16040911023) (lf 116557561364538))) (node (node (node (lf 1409359877) (lf 85767947239452) (lf 1409359877) (lf 1409359877)) (node (lf 1450033) (lf 7010393326728413020168) (lf 1450033) (lf 1450033)) (lf 48934106488855) (lf 3277079)) (node (node (lf 1695889) (lf 1008922871206674472) (lf 1695889) (lf 1695889)) (node (lf 1564735) (lf 8191327221019652587528) (lf 1564735) (lf 1564735)) (lf 52232909840411) (lf 3473749)) (node (node (lf 153937533648916) (lf 9150485880549023481910) (lf 153937533648916) (lf 153937533648916)) (node (lf 127008023060679) (lf 7969930269934786052116) (lf 127008023060679) (lf 127008023060679)) (lf 15369543845) (lf 774704907143184412)) (node (node (lf 15369347237) (lf 1026930672914874440) (lf 15369347237) (lf 15369347237)) (node (lf 7449747535) (lf 7674737337554715590692) (lf 7449747535) (lf 7449747535)) (lf 1859795) (lf 1117002667811340360))) (node (node (node (lf 13221798021) (lf 963856088204754972) (lf 13221798021) (lf 13221798021)) (node (lf 1466515) (lf 8781316786604770230280) (lf 1466515) (lf 1466515)) (lf 118211661586583) (lf 3211559)) (node (node (lf 5435957257) (lf 819749696221659180) (lf 5435957257) (lf 5435957257)) (node (lf 5570617411) (lf 8781316788803793485836) (lf 5570617411) (lf 5570617411)) (lf 53332690001951) (lf 3514795)) (node (node (lf 10537361549) (lf 1035927976699183158) (lf 10537361549) (lf 10537361549)) (node (lf 48933166964745) (lf 7305703369191469744150) (lf 48933166964745) (lf 48933166964745)) (lf 131407143526599) (lf 9328869416)) (node (node (lf 26940786663461) (lf 1117004865827717196) (lf 26940786663461) (lf 26940786663461)) (node (lf 16040845519) (lf 7969849215037097885734) (lf 16040845519) (lf 16040845519)) (lf 7986798647) (lf 1035945571099918422))) (node (node (node (lf 79174032212100) (lf 918828887084204072) (lf 79174032212100) (lf 79174032212100)) (node (lf 11437512784544503578662) (lf 828753600028393480) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 66526963769431) (lf 3408183)) (node (node (lf 10134659219) (lf 7822338316140471222316) (lf 10134659219) (lf 10134659219)) (node (lf 55530505183301) (lf 882806691430170636) (lf 55530505183301) (lf 55530505183301)) (lf 193520556818512) (lf 3482023)) (node (node (lf 1826975) (lf 1035940071326974010) (lf 1826975) (lf 1826975)) (node (lf 13490495625) (lf 8191237156723686408214) (lf 13490495625) (lf 13490495625)) (lf 16040681643) (lf 100064886734902)) (node (node (lf 26941055082509) (lf 8486511196778003169364) (lf 26941055082509) (lf 26941055082509)) (node (lf 14027399313) (lf 7969930285327948841008) (lf 14027399313) (lf 14027399313)) (lf 958573) (lf 1035953267681312868)))) (node (node (node (node (lf 1204359) (lf 9150359765465805717532) (lf 1204359) (lf 1204359)) (node (lf 7449468967) (lf 8486529217773582450784) (lf 7449468967) (lf 7449468967)) (node (lf 12544308436063486509076) (lf 7969885260326791331908) (lf 12544308436063486509076) (lf 12544308436063486509076)) (lf 3195149)) (node (node (lf 112711552868493) (lf 109957203165224) (lf 112711552868493) (lf 112711552868493)) (node (lf 16711622839) (lf 7305766411889671651336) (lf 16711622839) (lf 16711622839)) (lf 136903762043081) (lf 3195211)) (node (node (lf 5838921751) (lf 9150611975841031946284) (lf 5838921751) (lf 5838921751)) (node (lf 8412670172895966150788) (lf 972878684514615316) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 15504007331) (lf 3506557)) (node (node (lf 15235063971) (lf 7822338331533634011208) (lf 15235063971) (lf 15235063971)) (node (lf 14027432139) (lf 828753601907441700) (lf 14027432139) (lf 14027432139)) (lf 15973613744) (lf 123154631229498))) (node (node (node (lf 2483134469) (lf 7527172387765978988572) (lf 2483134469) (lf 2483134469)) (node (lf 1369121227842879504) (lf 7969624018563054534664) (lf 1369121227842879504) (lf 1369121227842879504)) (lf 103367511432038939215151126) (lf 3162395)) (node (node (lf 1302663) (lf 1026938369496236072) (lf 1302663) (lf 1302663)) (node (lf 12819292335) (lf 6051198665889813790732) (lf 12819292335) (lf 12819292335)) (lf 1558295504352788506) (lf 3359067)) (node (node (lf 50031738740763) (lf 8486421108292781178934) (lf 50031738740763) (lf 50031738740763)) (node (lf 127008023109831) (lf 828747003898052630) (lf 127008023109831) (lf 127008023109831)) (lf 65427854647335) (lf 1026906486276390940)) (node (node (lf 1368103) (lf 9150611991234194735176) (lf 1368103) (lf 1368103)) (node (lf 6375989319) (lf 7969759143044550311974) (lf 6375989319) (lf 6375989319)) (lf 991349) (lf 1117004865827602443))) (node (node (node (lf 188423) (lf 9150548916650155622428) (lf 188423) (lf 188423)) (node (lf 12416606357) (lf 7231799291609604079624) (lf 12416606357) (lf 12416606357)) (lf 9076798002144061571270) (lf 3326247)) (node (node (lf 11879456909) (lf 900814488306401324) (lf 11879456909) (lf 11879456909)) (node (lf 14161584323) (lf 6493929530858903093260) (lf 14161584323) (lf 14161584323)) (lf 105784551419033653416149022) (lf 3457381)) (node (node (lf 1286285) (lf 9150593966940080570422) (lf 1286285) (lf 1286285)) (node (lf 48933703852041) (lf 855785094336987158) (lf 48933703852041) (lf 48933703852041)) (lf 135805189808295) (lf 126452897726504)) (node (node (lf 1333091880732508196) (lf 8486529206778466173004) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 101553310987325458780586000) (lf 7674737338654227218470) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 16577781975) (lf 125351037190155))) (node (node (node (lf 1138699) (lf 1116987273641295912) (lf 1138699) (lf 1138699)) (node (lf 101717107957911) (lf 7674593206973476683784) (lf 101717107957911) (lf 101717107957911)) (lf 8120901719) (lf 3391803)) (node (node (lf 10403111059) (lf 8486421102795223040044) (lf 10403111059) (lf 10403111059)) (node (lf 97926090784102505085681668) (lf 7674728317161321299980) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 1843423) (lf 3506547)) (node (node (lf 12819095703) (lf 1035944469373550650) (lf 12819095703) (lf 12819095703)) (node (lf 7969930299079227113608) (lf 8191246163922941165590) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 15973564586) (lf 954863185889493046)) (node (node (lf 95119232770189) (lf 9150621005030519259220) (lf 95119232770189) (lf 95119232770189)) (node (lf 5839167571) (lf 909834889216999492) (lf 5839167571) (lf 5839167571)) (lf 210014640652382) (lf 85765799608348))))))
set_option maxRecDepth 524288 in
private def p23010 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x23c1c540a78112029a052c0890149073603481cc83ab01a40ea41d180d207420e7c069039d074e03481d283db02340f6434380d60d0a092c067024904ae033812a825b019c096407d80ca01f2051c0890145028604480a08253019c094412780ce049a03dc06500f5051e04581468293022c0a4434580d60d121a3c06b068d0d06035834098cf0b8c6334c538092314a62ac0e718a90dd602583748cb7019c32d4d538a4200c2335c6f70cd533e60338cf88c8702140b382a50c860502660c06702e633026a8c1d70479353e0bb8503031d0d2603583488ccf05dc276464383ce199c32146878d961a1a352c6890d4918fe388863e9a9b020406881f7007e02526a5c02d063d05f6045817d1a8534f60348d3c9a9305cc0654d47833206f2331c66303cd18b6032804900f502b631680ac80ef0114032807698ef012463b4d4586de01ea6a1c0ed1a830f240654cc19982049269fc0671982049a69ec551039d34ee28184649a7302146694d1f8d26184a313c0ad1a3e189a688c05d1a2134de21884ec9a6b16fc33d465d8cba02b265ac217196934ce34a869f8e261a7a698c05d015a189c388861300ea000c65b4d2f81d2063a696c069044a032a694c167010634a2695c0e9019534a607a8d2784e6334a692c035013134460ed8d109a430ec402e82d51a41348e02e8d2186aa0caa688cd11196918ae31580ac9a3f1c4435483e09a3b0374065462b8c56185c03a46318c6202b268dc42b0965346630b86ac847707c411d4d17860e14e268ac6270159344e0f7823c996f32dc0e34d1198e2090237dc7190df616ba653c0c5017e329a32ec65d0391343e07b82669a1b019c0c0844b024d1a4638086908d3b1a2434e46098c1202b2314c6290159190615280ad0c820502664c1991991342e30b86209a13101426884ba99ef01a467b4d0799e6077c330870a9a0b0b2c1034cf38b7e33ca33fc7190cfd199e37886668c4b1abc344862499a3022406f820119a1340e0248c5a9a0308940e64cff8bd633f62fd87050e321c5a330c6f70cc133be0458cee987b01940238c3c99f7019c07b8cf982e60492650c5bf0802122c650460d8c1a1ae267bc225194d33d663f84f499e7171c2f54cf18e4e1b0638c86c099df03e40aa81488e0f1c24383462f8c5e02b22f6c5bf0b8e17b4200870508321ace38c86b299db174426a860299d7094415c82a8995f03746574ce987ae13a265cc06702fe32e2660c0191879198e0568cc10cc5339e280846499cb19b41204ce3832e14f40e546598e02196230bc7010c2d01de06d807699a7017c0568cd3024119f6392867c99c3031c161461f8e26187a622c5af0bf6311437c4cdb8c061c8e2fd8c450e4532f629685af197a1b62668c04f0141332e38986628cbb334432c465580c2336a304c6270e221872302c6550cba181430486130d36332a66fc62b0159332e66580748d2f1c0434b4cdd8cba1b2c34d4cdb832e071a66cc2d5087a0cc262ac04918a9335e04a823b0c3e1c4c3374cd5811e0f1406546358e0218d2669c63519a31c043154ccf815a18bc11f86738c1219ca666cc510b3d332e002832a995f02240ad8cae8c671c443194cc9846201a414081cc998f1bc43214cbf997e1952662c7110ca91a4e3888692998702b4320c64119831c4c314465b81ee049231bc6370de2196a65fc7110c2532f639286f89977182432e4cb98506049265bc65d015a18243174cb5832e0712659c23b196302b433687110c4d32be02680a0995b02cc655c0b5058532a60348231194f06640e64ca580d208c40cc81ce9947171c3008c3b0bd130f607180768cf7171c61e460f8c1e19ea24cc4990be9068e0d181a50b79328620c86b90bda1836306870c993f04f40a746118e0618443918c9d8b8e180a64dc25304cd0a862ee82a10be932660cf8030992f13d42e183ff0da61ad420c4c958ba6180a33ac7250ce9324e35987190da11bf62df8c488d7f1bf42d7464d8c9a1ad638486b48c931afc392864899231b1436b8682991f1c9435f4c8d8d7e1c94381460b8c1619e413c4c8b8d621aee39286ba9913093412280ca990f176423c843f823e10fa642c22d03d9320e2f48c8189e631fe38387090da531f600c802d063131ee58081f717e131e622c8453021131de03280e500ed31ce2608c7298eb130c639c18f02ea0b32233c2e308cd31c632a87110cd931be05b80c7031d31b603583430bbe0d0203cc06501c601e234cc6990de218da635c34318d315242a985bc817b02f406180308dbb17ec36e87090e35067e0ce819f0b79319e03583cd068131962f984b298c70f5c0654c618b6216dc2314c5f82ee139227bc4d309ed31760b9818e98b7038c62cc06500ed0dd6071806506ea01e262bc0f702313156032837b00f5314e03280e500f50dde032837700f5119e04783cd0715118623385b308c1313e0bb84ff031d139e04782dd189d0d861e3806b06c20b6c1a144e389ce031c2714c5182ee14141e484e8989f0e741e2838a989b103420785bb04ca312e0dd81b3006131262e684910bd9311e2fd86bf188b1c9438a4c438b7e17ac2968c418e0a1b6e38c86da987f16fc2e385610b1630f62f5860118771c0c61cc7250e4530de2df85cb08fe17b261ac5bf0b9a17b2205c409081600c2619c4d1080a12e22f4c5bf0bd1) (q (ReplayFast.packedGroup 6 0x1dd23c9c08f002e023401381ef0f251f0659e87750992132c26287cf0f821fac3fa85c308022e145c3810b090a09ac20b85b905de0bec29c87f8970f10042428418970b16241588dba95cf0224046808b15ce2e140f98b86967b022404682cb04051d8e0478017011a009c59e81ef0ec61e4e6af81bc8ec71e4c59e8763011638ac1638b889c57023c04681ad1abe1fe259ece2b0ee929661398a5903b22cf2715c089011a34122a3c5470b791e4e15c87929c531bfc36f852a9c4f06dc1044e2584f21c3c2f547bd9abe1ef2711cd5f0b0206f42dc826a9c431734710460b8c161ca2710c2790bd21c3e307870e9c3f134c25d4e1d8c1a106270dc5db0be9386601280b90249385e35f87289b5736ac37c4e159b76105a6cec5bf1b39384e11581a1039d38461128e0a914f22e445382f71135383e0d381a90b793836042820f0c5d382e0cc81ce9c13140c2754d6f85b635ba703c3bd05aa14f41984e058a7a0cba701c08707761b5a700c21d02de337a0d7c1d9032606ba57ec38f07322bf26ffc17b028d37f60748dfb82ea032a6fcc0e902ee032a6fbcc0306b630426fac3d5068d37ce11181fd1be3066c0f64def805a376420581189bcf019c6f34ded87220e3c5654deb95a604cc55d4de99a0609aa678ccf10975379e03584609bcb03ac06e8ad09bc715740ea4de18daa1c6a6efc08d045a032a6eec0f101ea2af26edc0570061376628e85e10b79375e123809f040d0656107819503e207926eac17901fe04b26dfc3cd1b7d36966d284f29ba70ae461a8c3b9876180a6e8cc390bfd325e26a846d192d373e288852c9b9b0ffc23684189b971b8c36c4dc587fe371265ec5111979372623684d519da371e27a86d50e5937162368ced08321ad43944dc381f2051a6e0c6c10da213d26dfc2e306850c866dd841e862f0c5c00e83209b7b16e429c4dbb8d721c6a6dcc4d309e936de3828cf29b6b1acc36d852b0b52105a6d9c5e308d136c6203842e9b5f14542bd44bd89a612f26d6c6b90e1a17a26d5c6b5083136a634786aa9b4f1c142f44da58da21b4c3598da38e0e10642d385e89b43146428b80309b3f0f6427c4d9d99fa17a26cdc25105720aba6ccc401097d365e030869b0d2e32ec66f8009038d365604383bd0dad34760448d1c9b270b6c1b18340968b01440514b41968205946c94b41968a2d040b68b98968b05ac0b3816f1689364e0b4816716dd364630f86949a3f0cac68f80749a8305dc0758d408d33017c21e87090d3204826c7c51b0af536361a8835717e1011602280a29b1703fc67c4d8982f203fc0a34d87820a051a6c2c0e506ef012c1bb4d8382aa051a6c0c1bd04aa099a6b4c0d300820e6404c4d5380920df403d4caf8a46354a2adc02d01f603f41a485578aae156c2de4201859603a4657815b009a080405184c71ad10b9617382e50b7935fe02681609afb021410c86630c6200446bdc69d0651190604282190c81198e0428219054a198a65fccbf038d35e61e383429aef1afc36184b89aeb32fc0e24d7384a609926b8c3d3069135be1b283429adb019c0bf80ca9ad706040924d4980ce35220a0c2a502ce05026a1c2270306350a631c18318c535a608c80fb04c9359e16883289acb164c0654d638862049a6b0c58f0d12197a631c23518c5357e28a85809abb060c2764d5b8732025a6acc3c70681355e1e383fa82c303840b083ab014519f633e87149aab00bc18d4d258dae18c4309869d1a49351629a81bc9a53067c0de4d2580ea00141944d23887a048268ac44b0255344616d834899c7185c03a4cd799ae049266ec2d10655336616d83650639335e0808266996f14dc18e42e181d6063a16fc2e105be16f263ac1690dad0a660a6829898e71c6c36a84f28e3f08440eb80d1007e07dc38f4c6b81d60fea392c1270c87178c149429981e6190a148c2910b6a0a62390ccdd06551c7e0408cd68e3b018465b465d80c2197238cc06b18d51c5e1088d108c0b018c30246438432190a389c21d1a511c460318ce28e130eec66c4701899631d237bc4c918e51bd60358d448de70ecc69146f18102349203ac05d00e914be2e0852e8a6317042984141810605020e2c06103890266040809883cb02140f241438106050a0a2c08302890cb6031832c8657018c1954095810202521c2c08707090ca603183288663018c198432f80c60cba0e5c0610395071e03081c6839301840e4412180be04821c1c0870705025e04080968837170c20d441f8b86107a20ec5c3083910662e1841883cf02140f34387810e0e1a2f5c5bf0bd517be2df85ee882f170c20b45338b8214ca295c5c10a5514b62e0852c8d7f1c2435f46e78e121b9a35ec7090d7919e638486788c7b1c2431e46ed8e321c5a353c7190d4d192e38c864a80271c0400946538e02194a36bc7111a291a2e38886ec8d0b1a2c34246518d16194236ac6d70da91b1636b86c48d731b5c35c464f8dae193a374c6f70dd11b7e37b86de8c0f1c9430346e38e4a1b8a344c6890de91b3634486cc8d5f1a2435746cb8d961bca364c6f10d911a3e389868e8bf71c842fd471b8e3e17ea38bc7170bf51c5638a85fa8dff1c742fd46f98e3617ea2d7c6ff0b5d181e37c85ae8027181c00942bd854a059c10c82bc996b018465a4d0180d2340224cc5db093132160468c848717) (ReplayFast.packedGroup 6 0x2fd258ec5df0f912c265d2834b093e030c058806b16122cbc1fd8b1d091a120426387ca963b01a40358b0f165e167458a8b1183b62c343b04b09974a0d2c1a883570d462c9c59b842716112c3664085ee96130d5c1a583510d462c9c0348b11093e369458481d91a3d1a8e06180b107f616641d48b2d0d460e7c59246a380d22c3429e821f0782030c05883fb071a0b543514b19974a0d2c06180b100d6300c58e8b1b07f60d441d48b1898072e946f08ba50696030c058806b18163024608835107f60ea46014c0b80d6030c05f835709d2302a6f0c34b093e01ac259842b1b771c046d6cc0706a230026d2c023002a32da68fc7611b4a1d425b1c12f16c52e965d28c49817e02c460bc15d031d2e6e60b871317352e9668f835f18920d2c24f806b00ce36b40978ba516f936b66248d1f06be0d2c24f806b16622e965d284b29b47171c2ff4d1f989201940358c13156112a61a58d1e8847108c2544c49869a0d5406180bf00ca31242748aaa99fb0b541c14c498696312468f8cfc9a9702fc00f84cb028d347e24f84b299fb0d4c67e4c4986a6109c67e4c058022000c68f47658b0e1d923ebc35b16e1127e5e1849e8f6b0194548477d80d61df43c4c35506b62c8a3bec06b00ca1cfe527834d1499127e5d28c05093e31242b78023002a1f5c2b5831d0be61df43a680650ea21cfc3ad477d8ad615940118015063a01ac032877d0f12352c0e18a9115260d343da4d4b80ca1de439fc2f91521127e624849f0e7d1df63be8750893f1f5c602856b189217cc0118015093e0c746a587790e9a070c2b287b49a9701ac1aa835b17f9301662485f30fae3014218849f1a96368c0348023002a2f242b5831c9b47035c05f80b100d601a4033835b00762d2c5e5812f07660b445858329031e056c34a814b15de187c6ad4d4b80d2019453b4d059b22025a602cc05018602fc2724cfd982601ac0328ab706aa30b2671c3ff082d31261518c489787177414f8b86974301ac034806514fa2e840ee8bc28fef01ac034806506a60d7c53e47898f12070c3fb4cbf83ae07645474ab980d6019455c853d155d2eae5d587d5091e1eba5d5c47908fa1eca3e4c06b00ce101c232477d8f92070c3be47d785461f5a54cc7850fde070c3ac47d780ca304c54c8bab1826019c0358461182a302c5b48357086e15bc3d747818fae1e040e187529893030c05f80671892338c0998cbf16d1338e06180bf182a32fe70d84ea9893030c05f80651c3613ac54c4bab98262eaa622c1cb0c6e0482609c0c3017e13a2606c12f16c92eae5d585f318261c0605880c307f616743804bab818602fc24f84eb1755301603482a317a52eae2f9837918252ea66e886ce974f13242658318974b02fc0588b9d8992063a5c5c1db03b22ea25c4c11904d92e1e034806704a60a5a5c2c37d00f92d1e108871c8c0b18140e34b3d85a20d3c1944afd83262bd610f81c695e30f7c67186ac95db00740118029005e102c2174aeb8d221a82573c3d506852b8e2aa8e0a95370e94537c2dd071529660d181cc8d470e142c786cb0d451fd625b814481eb059407a81208fd7017c0b6862e8fc31034175c2eb0b791f7610b81ca8f9f05ac09047c183ca19a4344858e8f5301a40e7802701951e8e38286db0a551e5e20387938bc616f217bc58505ed14c6023807885ef0bdc29544158b521054298478d8bc6117a3c3c257022209aa3bdc4d309711dde00c8d4a8ee3042c136476d980a2a6c1a88c0c8ed732fc03a4769821a1d8a3b2c1ad0a6502ee0fa80bb0172023c046857f0b361d923b3c5110b8231123b2c2c305991d7624f8e1a8e9316ec13347439bc213d239fc56f0955127624e8e1a8e730464133473783ea023c00b808d004e357c2c085b9037a09922d7c6b90b5d19f62c5860083eb0a8c3a181f50cfa19ec3b287490e6e0acc2e685bf0e7e1dac263876d0ed204f439c87578bf61a146754739811e023439c473f8e6e122c6d6810d0e7d1d260ae87a88e7f1dd43b647398b0a357c3b8473581120234713467d83ea1d9c33dc089011a092410341f585461d0c70c80bb004e07d43bb81cd0cf6062c3cf867d09921c143cb86b3011e022433e84830e1a1b543ce8401082e0b1c26584f90f2a0e3c1cc8afd15c609cc578467b8cf616fc39c82b519fa19f62e685ea8cf7023c04685871abe1e8a0fac1f5011e02346af41f583ea0234047857e83eb07d470c82a30e861dec2df858b0cfa19ec0f78027002e06f405d81cd015e023404582b70e6a06b439f878d18b21f8409e8a5917151cd600b859b18b61e4a33ec2b10e6a1d243ae82510b0e19f43ab82ac8cfb16fc33e477f8b7e0ae433d41f5859607bc04482c70f0e0a940fa87c10efd1e1e0f7878715ce1f0613187a88eaf04f43ab47938176009c0e6808d173a2e943c98a6f03b61d220fac1f503e22bd23c3c089011607d40f88aea8eff2bb40f98baa8ef7062c3bf84cb0ef51dfe15881ef0b1213243bf87870f511ef637c87bb8e0e17ba3d4c08f002e02340138e228f0f042c3d487870fba173465047a98b7e120c38d86f90d72368a3bfc5bf0efe1f1c67e8c488ef70ac42df877b0f76312438386f9011e02342c387bc8f272e9c5a3827317391dd620084188ec70ffc23984188e871ea43b187750e8604f43f547758f82022404687931a0a))) (q (ReplayFast.packedGroup 6 0x36b238fc35506a20b64138834b0e3e1f26593850d0d451c7e1aa835105b209c41a587c91802125438f826317651256138801f002a12543fbc4c502311f2606180b10f0b141c1fd42d984e20d2c00a802305b2109c18c42d989860b64138834b084e3192380c06b00ce16dc2d8846889f70ea41fd43fd8a1a1c0216cc34b04e201ac21384fb07fa0b6458d44fb80ca109c16c8a4887fb0d2c011801504e2109c18c8d4b07460ea400784cf00d6019c1aa8b65181e2e4c21e84b71b4a09943e885bb0b6a11a2138c34b0046007c00a827109861314260831907fa046427d44fd8b9617a21fec01f002a0464035806507fa293c1ae8b2287fb0d5c1a78a4c84e309c400784cf1bce0d2c06180b107f60ea41fe8bab09f701ac0328a5316620d4459443fd8696300c138c2711892007c00a84c5064f130408c427586962eaa138c06b04e209d4598835f165d09d61ab8355166d09c603580651612293a007c34b001e09c413a83fd064e0d541a8835709f6309c27e8c228e67065c38e4327801e09c413a83fd00d6019c193873306be04cc5bd473380d60d2c614835b09f6307a32ac2170ca90c9e1fe8271001e09d427e83268c0f08dc0ed8ba0864f0d2c0358c2d06ba0d7c610832718550ff613a8271001e0d2c035806507fa181c5578aad06b213ec552460780ca0d2c3038ab3069a13ec554460780ca0d2c1a9834f09f62a9a29fc61119e50b66011801505b113ee0118015085a12a6261831887fb09c4007827509fa0ff2220c659038d10ee0eb8b4687fb0d2c0358065156e2ac41a9834f156a2aac193c023002a0ea4216831884eb09c42838275001e0d2c0328023002a0c9c1fe8ab5069a2aac21582d887fb140c138432784ea0194035827109f62ac213ac27104ea0d441ad850700d6140c6154275801e09d413842d997760c6213ac34b0046007c00a827508562bfc18c427580d609d41aa8503184109d62868503184909c60078b1904ea29cc00780c3017e0ff4138835506ae0b6419387ef163a13ac03487f718290c9e1a580c3016201a4193843b0faa2f8c3e483fb073a16642d8857a84e30ff413a8a73018602fc034806504e22adc540843b0fde2c74275443b893e1fc429f853d083717a46e8870287fb09d4539849f0fe201a403287c5090e12a454083fd15520d3417c8ab30c0e1fb21fec06914e6127c3f887c5090e01942548a8100ce299413a806b05de17bc38287030d6630e420d83fd0b4e10ec3ea84650bc6110430146078b32158c55c87ee895329cc24f87f10f8a121c13a834b06aa0b646d280690f090b661a8835500d2308c5ee859d0e66363213aca73093e1fc4035806900ca09d416c87c5090e12a45578be1183e0d6c614859d0e662fd216cc00f085201ac03282d904e22aba16cc2750696030c058806b04e2307c1ad8b0d185109d6539800f00d6019413a83d9144e10ac303827105b1289e1ec849f0fe201ac03287c5090e289c16c8606944f0d2c68d47f784c61e16592875884eb29cc007849f0fe21e141d4827484e329cc24f827084eb0d2c035806900ca301c5ef8aad1a3609d23c2c34b018602c4011801507f60c6421586070f0a11ec3ea87c90bc6177c54c47858696030c05883fb0046005418c842b0c0e01ac03282d9955e302413ac26305b209d2303c06b00d22f843fb8bde84eb2ee41af8bb6801f09d4007806b00ca293c539860684eb003c0358065149e09d4597835f1662140c599427580d6003c59984fd14e6003c032806b149e01a4587859d0e662c52007c00f14e609d4303473383b61d62303c0730eb11106139878485b307643ac4275801e0d5c1aa827485af030c05f84ec84eb09d459d850d167109d62828503166d003e0328a55001e0b5c24f400f85b2019452a8a73001e0b5c138c4930fe1003e218806514a6110422484fb00ca294c0348a4500ce29045138a490696016c39987f11a3e29443be83b304ea181c1388a57001e14ec2cd8a4700ca01a452287590ae2075c29b8a42801f1ccc00787ee8c0f019406c82cb148d09d60338065148205ac1638a4a801f019413a8069148a019c5208a2700b609c40078a57049e151a16cc06514aa0d2c16b849f175612c452942d780ca2e9213ac06500d2291410f821114ae166c523400f99be1a5c198800f05b20b5c66982750c0d09c629e821f19be1a5c198800f05b20b5c669827504e2181e2f486070e052e9628185051613294c1a98a5094e701942778ba51612127c6088a7314a2294c68fc34b018602c4640c3fb1827131c2594a7389de29ca608c4ef093e030c05f806b00ce11ac24684750fb22a3e274846094e7123c6088ba516122a3c1a580651806098c5394c03818602c460183fa9823127c584834b00ca2c4454b4c0b8b6e16c42324a8f8696127c5888a8e9807131c5ddc01f002a2bfe2658118951f2c2457f859d174a127c5dd8a8f091a12043e54a8f80d201945408a8f03ae347a5ddc34b018602c4586c4c707f52bfe0328ba518262ad238fc0bf016201a45ed818f0596056c0a58bef0e3e2bfa584cb09161a2c661a5849f162310a42594b0d974a2c441ab8b0d16312cb6288852a96332c441ab8b0916322e9424f806904c61d84592cb2503b207745f1859d17892c965d18bbb03b616745d74b11891e2e9424f806b00d230a45f0859d1622) (q (ReplayFast.packedGroup 6 0x2c343704b3b89aa17fa59cc5110b92310a59bc5e1052d2cce2e18e149663177c19b845e965317242f54b2587b2162c2cf4b23809e029a175c2e905d52c6e2388483140d0c6629c856d06312c6602780a2962b03840514b0f81e631042f74b0d8d72107a527c3c5149d2c262c2807095ff28842368a0e95eb13543a146dd8dba14b2578c13d108d2b862e884dd19b5280626a8a008f6f003c3db40e781ce01ea1f7c3ef01952ae62068030956b16942f4441d883a1ae43704a9b948a1ca254ac5b70b62117a4f2c4d309aa2792549c477091a2692548c4010ef52956200877b0b8e2952547c40f0b7929ce26e8a0894d703643134a639bee2a5a367cc8f0d9d295e0868ca094ab32342f54a4f87a2167a526c483083d291e63f85ee8c2318442f445af8a2216ba0dcc313037214e2522c70719e5290e0b880ca948309242cf4a358dda36da3fac36b06f2118239dc00f0e751eb600787ac89031204241846d13651f8626a83fc8fbb035c57847d78ba6374a320c1670c81198e0b386628fab038c03e47b581b209023d1c0611c011a660b686988ab70f542ad471781aa1c5a38fc2b3193d00fe01f871e8efb05a43fa4771878238123b6c0d31ab51c461138dfc8e1305dc70446f184361c42351c0630e111a3e0b981268ca708cc6f14645819e1bc221dc53d087518361e984471b25181e3068c368c0b06640e6452b835a161c6e744fb83320742254c0d5087512562dd829688773014302418387ae060c27442f9832e1f7206dc2fb05f22262022c0db0089106e0cd81bc882f147c01843fd8b8e106a1d2c54f15cd09d60718b8484e303fc65c41598a420e242bd414782b2051a0ecc2530fc106be11281ce82c30d641cc804101a60ecc1688161167a1a5434b868f0d5a0bfc24283de82c30d641cc804101a611cc23c82ff1b520f7a0abc47308f211fc4fc40f38b0a14aa038c5c90a221e8c2f54037806e1f1423b87c2806f120c23887d4804314f457a400f818602c4033834b0042003c01b807106ae0d441aa8b75170213ec01b800f004201c41ab806706aa142c5c0407180ce01941a58a65069e297c1388070801f003c01bc0370a1203ca0a0c34d156903ce1a580bf016217cc5ce84b28183100420b40a5832610ea02dc50109d5003e007812f00b501c613a80c3017e01ac0338a8e80b7003c098806500420d2c02d8aa9069a1254559405b869602fc0588023002a016c5d3818e80b70d2c1384037801e019401b805b025e04c454b405b806e0084033806514b60d5c5b34037801e0194010834b00ce00dc52d835106aa2d8402d8c0c806f003c097803700ca00841a587b5069a0ff454a4037801e00dc3b8405b818602c428684fa806f0d2c3514021801e01ac033816116c600840078161025e01ac033813516f900861a584a9001e0584165806b00ce181c35181d9025e01c45bd8b5716920b1c5b5803715c20304010815701e62d0a01bc06700d601a40978b4d006e02c402d808103ee02940a58d4f035e2dfc32983b51c0102960fb876d0c42194c0d7402180ce01ac0348b4d04220d2c3038b7b0162016c00a80c102ae00845a18645198e020c0b38673015a0ec411e8b7903de0e9405240c1817e02c4284818e8043019c0358069169a084406180c100b600840a581571686020c0b3814116a62a6c0f68b7903de0ec4659476d83ee0252351c4271b4912a60b0800f095204bc03580670fae2dea303c0c3017e02c416bc50d05ad12a61a58495818602fc058850b05af1a8c1fd41d98c0e01ac5d081d9175905860358065001e2a4c0b0806b00ca0b5c557806714c203c41a580c301621254254876d155a132c1fd476d80ca01ac0338a61058e2a7c0b5806914fa0b2c545821104e6125406c876d19a61c4c0408a6b02ae28ea3b6c06500d6030c05f83b509d22ac2254c06500d60b5c557818b092b01a4035806514fa019c53080bf0162007c6a7818f15620b2c163850d15162a7c55680d9076a1c4c0a38a6a85b3178c14d42d780ca01ac033813114c10586032806b00ce29842188161155e10d416b8ab084e3008c00a84c109510586284806500d62a4c218806500d60d2c5d58aaf054612c2007c27114821df4007834b018602c41fd85f31825003e3be849505b2003c035806900ce019402d801514922a4c53b8a5b15220efc0b6843d05a216642ce876d150e14f4198869d1486058451a477d892a0b6403580650efa2a4c548834d15291df624a82d90efa09c405f8a410162063c1a5811518c9290624a82d9148209c2521c081042203443184a41803e005428384c1098a04643be47c9869a298a3bec0650efa294224ac271092a141c24a834b018602c41fd80bf0d47132c0c744958d460d6c24a827100d61f245974a27898a12ca3e4c50918911e162ef84688e3f07dc04c46a3892a0b64138800f00d62ff459186a30a1201ac60e85f3076a035c1a584b1086201ac0348bd900ce2dc405f80b1031e0b1c0aa8b9a8d4701ac16c849517fa09c4591834b0f0a143413844958d4601cc1aa8351001e0b64033871f16e62c9c21e84950ea51c7e35183f10e3d1a8e1aa835105b209c41a587c90f0a1a8a3e4c34b00d636ea3c2c5f316211a8e3518b268e3f0d2c13882d906a20d543e4871f0f0a17cc21484ae8f0b0d5416c82710696030c058806b0f0a) (ReplayFast.packedGroup 6 0x34f272ec54b0b790c6e00c831a9cb709441544e59830204aa658c08501062ba2581c3b707822c0a3dac21519621ed218dc02d06352ff61db81f717f9395e0f88cb29087211426988429cab20a440481c310d1394e0d0822b039905e607f81789ca3287c4fd84831449393e1e682e3069139366a38e4b84a60a7402982669c93002c008871c9c8f0f0c1db84f29c8b03dc09441d38466074a721c4d109e939061d883e08f7711dc3dd441f821a107a601c3ff08e2300a71fc1151935385e70b86029c7b16ec2da84629c77242c242891a981b12446064e3993260ae44ad4a4f949e164c2bd4e378b2615f271ac58b148138ce14e8c9a9c6316fc1598a349c5f0a746b94e2d81b20ed46594e2b80ae36ea648cc91097512a610884a88c17174c3058c949c4f03641f0462b80ba18aa711c5551add387e1d9843716793876046822b0195348e1dc82d5065106a60f681a90af534260b68d22968714542be4a9981aa01d23f8c5d10c1633b23f7c3810af51fb600787ae8fa304f468447c584a209da3dcc75909aa134c3e847b3801e13543d7476f80d2019c2dc85b1052d1d663ac876f0fe2003c2b787b28edf1dbc70e87ef001e1ecc2b687ed0a22172412487b90b1617ac69a870b056e1ba41668543053a2a623dcc76f001e1ecc52083ed001e1ecc2b687ed0f7216143b78e1d0fde14442e480b1002a01c462182fb03561f146d684c901451dbe70e87ef001e1ecc2b687ed0a2217243b785871685387600785670f65386e14e8290806f10c401b87cb08da1fc22aec55d193d1ed610a87b4807f034401f4e1981ee1a3a6f7c02f1bdd35f60b38d7c9c2b012464c4b578b822d5a63ec05518fa0462704c6db0a651c7e12b82668c9b100408684190c9a1c7a702c2291bf138062698c949bfb048c14b4d1b84b2346a6fbc5b30b6a04226f1c5b90b620a525b2c3c507f527be5b289ef142d2e6e2f18b9a9bb3094c6ec4de18922271258fc595163e167a6e9c5910af92a3e2ef8a8e9b77023c6dd4ba5879213aa58fc223045215f23f0c22303d91db6025807888df02cc5d2417982f2049a011c18b0992008a18cc0410ed9008e0af84cb0312061425980230492081c124867b03d2378427483fb01962904033806b1bce1edc007858b08de1ebc3f087b280470c640ae81850312132c58f8023059a326c6e982c280470a7439b8d4f1bc20e2c1fd80230b3e16540654b1f9b8e0c6254bca97163e04bc5b34de18b26293c6d74dd3819208d46e8478d89d21e326e8c3fb0b3d371e6f985151b83166c2be4dbb85ba00c218cc15f1b5a132c0ae826b04da16e41658539063236de16e8a4f07150c666d7851519e2006c01783189b5b09241054da985d20e2a6d2c297052605fc0934d8d8b1634d25f5ca9717d6076c5e84c218166308225ac67f0df612d41544d6b8462073a6adc3d3068511be235846108dd353e28a8daf0b02066c6784c1184a61c923c9c2530f252fa655b8be917f21c5c5f247258e4a0a425f9c4b308c12fbe5468bef06a22fca5a9cc1116a627ca4b7c96f09aa25ca6a5c89b1b8a22825b6c92f1266120c49b4b2196da2c825c5c5e104b216f2543c2db197129c65438a7117162e7a5c2c4911709347e14b81030b79346e2f18a8e99e316042ca81ec99b7043c0184cb984aa095c0184c3b8b8e17bc15b8c3a84b3096465c4c8d818e0d0a543cc8d150d32e612d803099430f241fd474d801e1d3264fc233039d2e9e2458491135127be26a8a0493cb27944f7447588ea2e9c4fc4c8f8f0e09ac12a8030991b07740eb8a7698ff178c207825b0b790b660c184e909c6060416c4c7b836e082a632c78d0bc616ec1494b6d98ca2db24f7c9e709ba27ba632c12f15452eb62428bac950f2f045c58a86989317942de4c418cf21ca2619c5dd184d30ae07d80fd0b7930962e38c24984f096c1494b7382021192331c1970cc52a6e46581c31445091e54d8da2813b0274123820696e30054011806500d60c7c1bf448996e2122423989b296e327b423e89ac94bf2dcc52f835516e1117e2328d6b08bd10fe26e8405087d2ed663d8bb4890f121c38a4c258ba2174c4a84c21816e13b2608c401080a27b2503c47f140d147623b89e8882f177c2de851d082d2de65bc8030981b122c4824c09805e06f2603c5ad097518462e386108f7733b43dd8728980b015c69441fb846e07ea601ce1d0bdd2ff606c821519651b2605686c909bd2f8e2e8840509ba33c43014be19b8e180a5ddc5110df52ee623c8dc118652ea65d484f487df070c2a143e587ca0fba5dbc02f08212df620284d116fa34225d9c46308ca0f4c2744bad891e11e44d24bab891211cc4d84ba7891e26b25d2c0c707f52e860e18b50973710342de4a93853e326a243cc8f097512062008e1e88f717342e4894888eb121424489bc88a7177c274845307ae1582237c46f09022a4c23a446f88f6121c237447b93ce27e423d89a8890f11c424389b088df26f42378a0a88eb27b423a89ac9727049c1484b8588fe124c4d84b8189aa11dc1fe4b7f89aa13d25bec6c30d7a321a500c4d314012de62f0851f0b792dae02680df01412d9626e84d314150f6e1ed84f296c7137450347bd8b7e1ef25b0c5df0b792d5e2c386ec96a70ffc5024b4d8b0a0bec5994b4988022cca5a3c2fb1b692d0e0d68c42961b)))) (q (q (ReplayFast.packedGroup 6 0x2b5a0f8cec903320684561855d02e205d455e8ac9054a166c5618abf158a080c0f888728abb157455d80b3018a37745168c59003619bc0e64ddd8aba2aec0628ec515ae2b1c75f82850c0915760628ecb04de06545168ec500e62b5c75f817102ee06647058ddd15aa157429d8acd1a1210f41df863b0d3a0cba765c0b3018a073400d819918b228b47628ebf15ad3b260628d3c9d7f2afc0ee8ebe9d8f05cc6f54e7387820f0c1db83bd159a2b545688acf06d239ca762c175159205dc74f4ec38b3a2b42760ce53010a2b0a754c26f03993a8e06b862a967b31645164afd87aa0d2234ac0e91a9109d61d882d30709075e2fe8ad6832b3a8c566819515ae3afc0ca8ad704ea2b4c0eb83b30b322b420ebc0e306ee2b2c34a8ac1032a2b5c70f8ea9167a2bf434d8abb1976330413781d69d470dbc3ea41d79d46064c0e281d71d7f166c5624ebd846a0e941ea802901953a8e6818abe9c1b08cc56b80c9018a17f42768ad4867b2b5c1db80d90a7608340648431066e0cf455d805f02d631c4560822b15863834365c6cb0b1d31c60b5805f04e6311466f8cd30cb200340e54c45800e0024622468b81b20834118822d15822b0c7528ea7157e1954638868a867b0cf47514ebb841a08941138ac11592065c1398eb9839618dc07a4eb7840607c40ee88749d6b2aec1458ac88477083c11d4eb3824a2aea758c431087a04b269fc16d02d234fa755c36b15a13a4e1aa835715a214045694219810a086466f4e7987660ec41db8acd159e2b5c2a78e4e9bb70b7c6ed4e5f82d62b1c1428aba9c3f08341078211042a2b0c5608e5f15ad37560eb8193042203641eb83d115aa2b3c04383b300c61bbc755869b0d2e32ec66f81c502da05a41378d3f9576362c55e4d218dde018c56280d903ba00e403a86130d2633146908ac10422064c64281c515ae09bc1eb83d115aa2b3c7018d2302da05a42188abb1baa2af2690c6ef158a03640ee803900ea186c35786190ce6184c34983af1a4214ec11e8ad707ae0f4456a8acf010e348c218843d157639e40bc828b157a2b240b38e92847b2b140ee80d9042a384c11e81f1158534861d780d91a422b3c1e88ad709af135c1f14b3581c6379451686ef03ba00e46a8412d825a2aea57ec69515820844071827506ee2b4c5658ac71a0601f455f837b0326075c5688e1f0d3632ec0e286f184e61bc234ac19515ae08cc2a881cf0036316a0cacead158a038c62c80e306ee2b2c69f83c100ca012455f8afd158209d403e8ad306960dec59e8ad10d2a1a5c06c8ccb0d5a0f841f18b3509e22b540bb83cf1c3a06545614afd83ae34ec29e869b19762bf2757cac51d5b0b2c5634eab9a4634fe218827515a610dc69f4ea988623aa47558d3f957605cc69f4eab886210dc21e8ad30e122b52754c431018e0f5c56a8433087a2b4c55d837d024e361600c80789aa3035c03a47c181b20f8a377c35506a60d345168ad306ea2b2a345c1f11aa11a267528ac10332036434586a90dde1a5c36583c100c60d541f184d70a76384c7058ac304623834564816b15760744337c285158d135e1aa83c10de634841978689159e135c6c28ad4847f083c0ca81f1199619bc11f421b84361f02140c281158d1cce04287329d4f075c0ed8abf145a31567528c5515a13a966428d03145932ce29e83c10d2e196419580110041321606c821f03b60d5421d439d873a2b2a0c8c21100c21c746598191032e07bc6428ac284e309c4563476b800200243b5436786ce01ea6c2c3b31b0a1bbc34586970d520cac71382d1071a39845654d85842a0ecc2c74b038e422b1a344c2d5159e0b4456580050016085406c83b300c618c431386af0d120e342c7853b0a7a2b045818e6115a92c0e06c83e3042a13c42fe8ad315920dd41188a2d1c1618ac0ee8abe8e43362c55e81670de30b1c56440e581ca0d2c6c28acb06de0dec5668b030a7a0b4439086f104de3302751c3411d43116474fc5fd15a934ee29e82d107820cc22a6cd3b08d1151e2a68546974f0d941d24ab395662aa41aa8c2295670d341a88ab288eb11d42498ba69d3b099464d8e9b80a6046274cc48b092227d274bc981090a265a71dc44d088616f22a2c5110a8930366068e3a9d2b11742de4b359d2a2cd41ca8ad09d2b0e641c78ace9d27084c3154e9180ae0c7a747c3e10d561a7c1c24e41871e3902746c62507c10bb62858c6a80b316e412f825d04aa095c176805900610396072807c9d17134c3d84b61880e2d82238c3ff08e21062744c401021a1062743c089011a081a25dc40509753a16047808d0b013a0e1e8838a9d03082406f80a29cff0ad4376462d81c618b2375c60f0dd539f604f820a8d1b1a4c3464d0581a6348c1c88d049cf712444fb4e79824a00ac0ea4e77867e11823dac0d90f6939d628d857c87df175c1f74b7396e6117a739c44718cd29661188a589ce30a4c14b817f1a3e1e5c0934db59b6a369a6aac01b1aa939be02680a69cdb340467b8e6b84aa099268dcd1b006138161eb8e048e1f0ae42e687c50e1e33ca3e2c1c30f89368e2698da29cd3172c2688c8295d70b4c1c28aeb06010a9e15c8251054d374e28d8dd29ccf16446c7443b878210ea732c0cf00e906060c084ec9cc7007403d4299832e0a625a7c1db169d383e70781ec9cc30f3c5374e5f8342) (q (ReplayFast.packedGroup 6 0x2b3c568816d010e035c3188cd30d5e10c421a8ad305f20d141a583631c822b2a17cc0e707a62b540308abb075e05b41e38ad101ae03bc69e83cd159e021c669843515a610c419a8ac70be60b5e28484b081cf006417c834915a20b5c0738a2c85af0d2456882f903e2157c6f282d68abf01846f54349805a0be41a0855f15aa06541a48a2c8abf035c01682f9068614ec1a0840f0862018455d8d3d01de05b41da8cd30106311455e8ac1020a157a0c0c0610301155e2ab80748ae7076c3908557800607121a4c061064b111c6f542f980c20654516818186da37aa072c63705f102b6669806f84de0742030cd3d01de00b407f810102062af404180ad030201bc56b8229046a08bc1198ac515922b0c5608ec9054a018476380e5159a155c56a8573159e1df41dd8cc281cb006405680b500de2b5c1198ac104522b141a4822f158603940cb8d3d038e316451680611d92060407f8abd0106195c30a862907720ecc1928acf15a21c842738ed68caf02b40378ad7046a03fc1178abd15922b0c15282330e210d260ed8b3c81cb02b40378ad704662b0407f8abd046a2b241178ac3054a065c69e86f50cad01be0c080ad01fe2af40418103020234f43318ac5044a1c7403780e518d22b32072cac100c20f0431480d71d8501be38e8657015a198c56282251582018407f8abd04462b0c0cb8181010634f4767862906922b3401080e500de28b21a4c0ad0cc62b1407f822715920404064802d069231e474f471d81fe2af40568663158a089c564822315860a9411287119582065c69e86f59996079a331c66315822b1c080810300560a1476281d08cc702b405a80190cc6076c7538a2d0dea2b32331cec90cc62b541e187111d7d0296764853d014a315455f47118302018407f8abd010634f466f86970c5e32ec0f88711159a14f4010865d002209bc198843102551c460c080ff157a020c69e80ad0192040c080802d0e220d2c38c47119a6218ac29d803b1db5198e0168663076e0f045688acd08b23562331cec91d7e060403080ff157a020c69e8cdf015a032401681f10cc62b3429e8cb30cba0d5c1378d1515a5198e22c8349068214ec1a58d30830302b406480b501fe2af408181011a7a00b400f8025015205a40b38ad51592318c0ca871104622b5c5168ac51582076c3318acd08760d5c569844b0301198e22c8c69069102b60568ac903e20b0c1418ac688bb035c56881951d9628b21fcc3af07aa0f5c1e88acd15aa0fe456740ad9bba2b0403080ff157a020c69e81670e3a1dc405683af07aa0f5c1e88631159a2b5456786a507f312dc16a8386815b1c7408181010a8e00b438e80ad0ee203fc55e8ddd158204040818025003e07c406583f900c207c422e85bd0aea198a22ec45b09d902b638e877101fe2af40418d3d02ce37745608061005a04040818025003e07c406583f90c621a940568cc701de2b546b88acf096e1df41528ac30aea16f41c382d5159a117457e4d71957a01842bb86638cc62b0a1fcc3f915aa0efc1dd8acd159e15ce57e85731d290fe60f88557159a0ecc56883f907722b3a1fcc3f90ae616f422d84ea8aaf116457e40ad8e3a1dc407f8abd02ce377456080610106040c0808d3d005a02b46b88ad51d420ecc1d88acd159e11642ab8e4e9d431c7407f8abd02ce020c69e8ddd158201843b880ad004a007c0f883af1cb337940654d71876a0efc56685571d562b9a3b8c01f004a07c406680d701960f2c568471d803e00940f88ad70e3a033406b80cb15a20f2474f471d95ae03fc55e81671bba2b0403080831a7a3b1c7678cdf0d2e35c42188ea1159a14f469d877106622b2c1a580110e3a1db40398a2c9ae33a7c767802d1ae22b3472c8ddd158214f403080ff157a020c69e81670c5e32ec13782f90396197456181931d4e2afc6f98ac49d9f040407f83c307820ef456a8acd159e31e47274ec783e23b1c2ef85e102553b1e08181010a3616f26eec66f1bb9157e2ac855f0b793b160f8812b1cbb177c72e4eb98056073a6eec02b039934f675c820d0056073475c8d3d15ae08846ee4d3d9d7208340158d3c9d732b041088ac5043a398e1648ac89a3334643e0427182da05a40b78abb157a09c45644e5783e2049a6f6c127157506960d281a10af935661b58d589533087c21e853d1d711c860ed8a9884330864560859d1d4e2b1210cc2d107820d3c29d832b0d2e018c23582cb158a03540ee8abf1bd633241428ac91ca61c8410c8ac28c4f021472b420399760be20f8c203145a07c41a58ed2840707c47678ad11daa2b34063835b159635bc2a7820283e33b3c56881f1076a05dc56a41f19d9e2b4406b862703e22b040b1819502e205d45168abd1592020c10e8d3103b63b14562859b15ad035e06b8ebe8c4f14ec76a8acd0c4e28b41b78ed5159a031c0598e630685189e29d8ed5159a3b3c56881f1158201840b180c71da23b1c1a18dbf05b62b3c0438ded0c4d3b460f88ac1043a3b42763ced91d8d3b6e6b78aca9db33b541b68acc9dab3b540b98aba9daf00ec5654d67869a359a76acecf15a20ecc0f88ac1032a05c40bb8175145a2af456a8ac901ae10f43894ed3816601f2768c17515913b3e7628ecd8b322b5a765c0d50b3a2b12764c0d51d7f06545164ddd85022b222aec555039d07c60f882039d8a) (ReplayFast.packedGroup 6 0x2b5c052800b15aa01cc01080ad1582039c56680611576017c69e801f004a065470286ef145a2b1469281050d361a7465d861b023a15ca082c0e7159a1bbc0548ad700162b5401083d7005a348c1948acf05a20e2c1d18aca81db02a456b80ad1582002c56a801f004a06547028a2d03b62b12054c05b00162b540548ac50042018455d80ad158201cc69e80e7159a14f46388e628153039c56680ad1582002c56a805b003e00940ca8d41145a3214568405b804202b456080e7159a018455d8d3d0152016c56b853d18e22b24113822d158a2b0c753868b0caa2b4432f869d1c0e34ec56784e7159502a60648021015a2b040058ad501ce2b340308abb01de02a406b8ec915a22b1407682290446048456b8ac30c7214f4101405b804202b45608061157634f40778235045e2b24561816b04e634e2010c00b15aa039c5668061157607c4218843715a6008406b807315a2032402d402181ce2b340308abb086e2b4c21880ad1582002c56a801f004a00840b58ac9032a04ec5168ad7020a35045688c85035d041606487088043018455d811f01ce2b340308abb086e2b4c218800b15aa008409d8ad6804304140568ac100162b540108abd01ce2b340308abb00be34f400f853d020e337c32e86970cb23a9c0e58ac50022064c0be832b157e2b441aa8c771459041e0058ad5003e00940f88087159e0f3c0c8410580162b540f880c909d902b6056818104622b240108abd020e041472e8e0c815b002c56a818104562b0c0428d3d044a2b147648061157608c4564816b019203bc01581f11a6e02b20c0c021157a041c0168019003e009401581cd039e152c5c5413b87ae1c22072c3cf18bd01ce00f802503e2033406b80cb07922b42005c02b00e62b0407282311d5201cc56080e50462018455d816d01ce2b3421e8021157a041c0828d3d01de00ac684863b0d3a04ec6698085010e002c5618acf066214ec0ea8579051a16f209dc02b030103960398ac100562b24072813b1d922b141128181830214ec0e7413b9592039c56680ef00c22aec072816d087a34f466980a503ad03960398ac104de018407384cf00422af4083802b03a207343c28e0c80e7018455d807304e60a04564407380e62b140738acd02762b5c29e80e500c22aec0b6843d1a7a03bc0c08c4519a50a0603981af85022b12072c0e7159a018455d80ef0446089c5618ac904e60394684413b80e62b140308abb02da039c566843d1a7a03bc1148771014a06bc669407380e63afa037c53d1d4e01ba039cec900c22aec0b680e7159a10f469e81db00de14f456b8073014b02140438ac30aee2b3a039c061157634f40b68ac701ce2b3421e80ef0de2334a037cd971c920cc2010c06f00422b5c00f802503e208a43b88d2b00422b5c0308abb02ca020c0738acd00be34f41d783d107ae0f2c3188acf15aa2b4434e82d5087a1bbc194406f80c22aec0378ac1014a09cc564826f158a01cc0f882c2814b2b1403980e7159a007c01281f1014a2b1409d8ac91d92008456b80611576059404180e7159a34f40778cd3086210f456a83d71ab904ee0398ec900422b5c0378ac100c22aec0b2808301ce2b3402f8d3d003e00940f8813b0c521c4c34f8431087a2b541fc81919842032a09dc0e7159a007c01281f1014b0ebc1d98e5880e73b240108ad700de2b04030813b1bee2aec0738acd03e2032411a822f15922b0c1398191077e0ecc56a8ad109da33a42078ce6804301bc56080611576059404180e7159a34f429e83c100420af45628ec9014a01cc51682730c6e2b2215ec0210192039c566806f158214f40308abb03e2088c1138ac31592065c75d8273153210c421b807315aa2b4c06b805b15a100860738acd00de2b0429e8061157600847648181035e2b12140c2c5158d00860738acd078201bc560853d00c22aec0b2808300be34f4317863119761a740398281158a3a9c0108011023e0cc2140c061157601bc5608073035f2b1c13982c5159101ce0738acd0782018455d81651a7a020c02f86310d3a18bc65d806f158214f432e81cb1d4e00440c98ac506562afc1a5807318a628b20c0c0e7159a018455d80ef003e00940f880cd01ae032c56883c9078a2b5434c8ace80df00ac0c0806f1d9206bc562406f82760604140802b057a08ac1188ac3159201bc0c842bd83023ae2140c0e7159a018400f8025005607c41d783c1077e2b5c56a823303aa032c12d8109081e30820c0c02b030208c414081cc83031174757806115762b242a88ad70a9606040738acd0782059469e808301de334c2188e0d0056064456181ed03de039c56683c100c22aec0b2808300be34f4667419180c22aec04181651a7a017c3178687057906061378e530af9039e0738061157604740308abb01ce157c5608ac704e62b240c082c51589060669e8349030214ec21a8a2d03b6018455d80e704e62b2476481910482002422086708c6f089c1168ac515863b240ed87328abf15540c0443586de36121a4cebf01ce09bc0308abb005637ac7398ac715ae194c3788ac0866b0edc2a78ad681db018455d801f004a07c46a180ed159234b41398ac083033afc016833503020d0a19ac0e704de018455d802b01920754560827315920be61638ac681cf018455d805f1a7a03bc01680e7075e0f4c1e683c715aa))) (q (ReplayFast.packedGroup 6 0x4fc0be83431bbe032c1a08ac9045e0cf20bec195145a01747578ec900662b04108805b159a0f3456781db07a62b547018ce4828f0294568806f00b62b347578033158208440ca8a2d03b63b2402e80850e66337c29d8617025a2b2c16d813f15ce1ed456b413f832a28b475780331582076c0528ad10c2e04b4565805b159a0d2c1b180ec825b00ec1ad8d50814b166402d8acd078e01ac0ca8a2d1d5e00cc56081db03e2051c09f8ddf158602943508659023a32d2052c12d00b62b341e3817d0a760d0c16780a5159e01bc1c2838d0a16355a0becad700b62b341e381f100d6051c09f8ddf158600cc560806f1d5e08440ca8a2d03b6358432a41479d5e00cc56082111d9202945678195145a017456b8d950cda076c0be413f95920f1c0f8816b02de2aec56a84590a0a13aa096c05b0349029602d8acd014a016c566853b06d604b4564805b159a319c0378eaf1d9200cc5608211086231c455d845705c60f1c38c813b801607c4092827f158d04b602d8acd078e01ac0f88ddf06d602ae6e98dbe814b0dac6df406f832a28b40378deb00b62b3403581f11ce62b5c0528ad5076a0eec5688acf06d233542cb8dbe814b39cc56b805b159a18342238acb014a2b441b480a98a9e37d2052c195145a00ec055805b159a3abc0198ac103b60ec41ad8d51159e184c0548e4e80df016c566800b03e2049c22c8ad5076a0f0c7668ad080b7002c0f8805b015601ba02dc0a500b60476137800b03e20474759405b80b62b440ca8a2d1d5e00cc560821103b604842cc8ad71ac20722052c00b03e201be0528d6300dd048629e8ecc80df01bc1dc83bf159e048456a406f80b62b44757803315820844764806f1d99048602d8ad107920654516812106960d44749839d07f5048602d8ad11d5e00cc5608211032a28b40ed8ec908763b32052c05b15a23b340ca8a2d1d5e00cc5608abb00b62b4410881db1d9207c421d83c100de0d5c218843d15a62b542808ba480b70c8c7578033158208440ca8a2d03b63b240f88c8500b60d541d98ad7014a2b0c046822f0196019c55d812d0e62000e02e8cdf0c56349432c8003023e0712052c033158206545168eaf03b608441d98355190a2b5c191805b0016065c0528ac9046a04840968abb1ada022c0478abd159e05a416a8ad51a1a03b433286a103ce04fc1c3412d801607c40b28147157904860198ac1032e02141d98195145a0d54757821103b63b2402e800b03e2337c69286590862071408f8dec814b00cc5608197010a0ecc0ca8a2d06aa3abc10881db1d92017400581f1014a337c6928659086204b40e240a58766065451683551d5e00cc560821103b6002c0f8816b157602940e2865f198a184c3908005024e10c46bd40a582d6064a019ceaf006608cc05282370b3d0296019822b158608cc56b8eaf1d9206545168121069604ec55f81af158e0dac1bc8371159a2b4c5658219014906be106822b158608c456480c91d9206bc67280851d920654516805d03e21b5c0b78ad50a0a13a20d7c23315ae0f040d2c36b159904ee01c81dd00ea1864339823a824300cc115823302422b342aa8d791b7e0b9c2c14121806608ac561813b02423abc76481a5047e2afa0d2c53709f62a4c2b8413b832a28b45658351024200cc1158ac31d5e08dc09d84fb1d6e2afa09dc195145a2b2c1a8803b024200cc1198ad7078208ac561808504622b2410680c91d5e04ec0ee8abf158e02942f9850d190104ee7648195145a397c3154121806608ac6e9403380d23abc7648195145a01740f8803315a23354567808702422b3409d83b905aa07742cc8abf158e2b5c7058cc90c0a0a1413e8287042a14ec2a58ac9157616f40b58cdf0d2e0cac19886a306960d5c1a8843115aa2b4c5658e930be6108a09dc03315a201a40f8838102762b541e48e1d0b3215fa09dc03315a23abc00581f10b322b5c09d82151d920654516805d1b2a19b40bec215048104ee09d816d1d6500ce7578195145a048456683b302fa14ec2a88ad7042a069401981dd157e1a242c740339d92065451681910066001401d80390de62b2c55f869b0a6e06643398d13037906961d98195145a0d5476486130c361a4c35784d682fb04845668eaf046e065451681f11c162afc01c81dd03221864339823d039e05f43d44121824215540f883d50f51068e56482731d65064e1378b03157504b61378273025906461aa8d508303068c0e740e78016395a06bc3b3069a337202dcacd1582016c55f818115ae321475f405b8422018c06b83af016e002c0f88ea515ae0f441eb8acf15aa021c16a86ef00b618bc36b8cdf1976184c34b83291d6210cc1378ad30aae354c516405b801607c40b68abb032a016c5168d230d361a7465d861b01ce155a0c0c237019207c46ea8d21145905f656b83d715aa018c06b83af0332068455f8ac3041e189c69f813b82da05bc75a4121834a1572083c039019a01d40ee810581d22b12076c211001607c430b86590ae637ac073c26f024902b676483e28153076c1088ec900ba14ec3b583350dad029656982151d920d5c0528ac11d4e10ea052c4fb050a37aa039c5150a71018616d8ba680b7002c0f88d628017039c566800b00430efc1d98ad518a22b42005c01f004a07c40058ad500b602a456b83d701963794076805b0152) (q (ReplayFast.packedGroup 6 0xee467e4357871e09d21a9c3b31acd0d3e124820482b700d4732414782b6051a1a4c081196100a60148dee83b3178c0ec433d80ca385219ac0631af90cc612d8d1e85b30f5c16c432f8ba210fa11dc23b09110cb64d784d513690c9606e8b448643014c64c42f98b661252010c02115660d5c1a9834f154d008601082f906ba0d6455642f9983a0d7c55240218042307a17bc2fb090636d217ac491148e13d2167c48d07b61b4436986db0e0e2ad417b41938e362d24362819309710b1633c8276857b175c3e242a986da0e92146c11f05190a6e67a84fc851b0ae412887f0850f170c6d54285827a121a072c5c301c90a062df8a3484fb14441f74021804230a2138c6b30ec509063928124847f162473f423d8ada008a11dc49308fe122c4d24233975a2eac4d4847d13cd08c62868c6a8457119407b845e844f070c08f827a83030a5414b82310301089615182650b6a17d210cc51101e5083615c88ee8407094437d41f185461d720f3c3b307c1075e24885ee83ab32bc2c041d38aa2074a0e7cc9d03971c9c33f86c1180e0aa20e4c2b5056623ba0e3c06b150d06962e1832081b7036c0d288ae838b0b941a041af803600ac08c41a5914e036c17a88a281b7036c45341a388ce0dfc0d0c3c5071506561b58d5683270e3c1c98c7282fb03f455c416f8f8a1bac1f7415784a637645bc404d809a2c520a3c0dd014701340514011802236f41354143997216f209fc4d3175104ee2c48585122504b627a86cf097104860158019037904761598d9c820f16546b24105997209aa079c2fb01e503b67258e2e81cf169c6d540e5821a36aa052c157014a122c24889e681af122c73d40ad89a22ee2052c1571416055c24289ec80df280c26a8a1480db2a5c02d8b05026a296a02dc1330262292201dc0c5039d00ce12482cc80432acc1ad8aae80230c2418a842d191d003626e898a80170ae4128811f08fe3882004c1b5022e09aa003c3b502de1b5a002c2351bf5000e1da80d3072212dc0a18647198e1a943118383000a025a000c001006603a470f8ac48003000402d83b515aa00845668011032a28b41928e7880030be4019810500020654516800303ba076c0378abf03322b02001c033019a0654516805d00222aec564816b0006337c32c86350dae184c05b80071596002456082730cba15cc052805b0a7601b400681910f9e2b342188d10801300040088abb159205ac0ca8a2d00ba00cc06680030dae184c0038acb016a181401d8abe800700045648011157600cc05a80b100160214043800915862b3c0018abf033638ac565806f000e184c66280a50c0a2b02052c273038901be01980b5032a28b40ed81cd1581001e0198195145a04b46f240038002004455d8ac9032a28b40ee8003158209cc3a340039d82000656480011582000c0378acb0016021456181a1010e2b3c01980b11c562afc003826f00222aec05b8195145a3ab45628deb0076184c31987cf0862364c5668d0915aa140c072403b806602dc01d406f806604140018087159e021456180331bca029434981a1006602d4709855d00dd02960ca8a2d06b600cc05b86a91c262b1c2a585e104fa16f4713838d1b51000e0088abb02d600cc06680b5032a28b402e86d719be184c34b805b1d5a000c5628acb025a077455f8ae31c1601be566853b01ad000e0088abb02d60654516805d0066033436b8613016e02c4057800b1d5a2b14563827d050e000c55f803b966a388c56640038332376a000c26f00222aec564816b0066033405b8195145a37ac6f280e9158a076c037803b1596364c5668355000600040048d750e4100ee01d812d06b618ac3098009198a0712037c011037e178c129829a802300cc07480e700222b342278ad3032a28b4037835f00b7016c568406f81ce0044566845915aa113c5698195145a2b140378ac10066033407686ad00b62b441da84f107c5016e075803280232b140378ac10422065451681db01ce10c405286130d26331402d80ad0242071c008832c815b039c21880a50c261a4c02d8ac500de2b041088195145a076c662800b15a20ecc1948011038a09bc67c405b814a184c0378ac101ce10c40ca8a2d06aa0d5c5688ad30242112c02d8ad4814b002c0f88125032a28b4562806f1582076c07384310066033405880af001609bc2f180a515aa11542258ad306ae041c03a8abf007604ec0cf8ddb159502961088195145a076c01983bf1bca1bbc0c88573000a35ec32f406f801607c4337812480b70efc3498033032a28b419783551bc900ce02d8acd027e00cc1e9827115a900ce09f805b159a01ac0198ac11d5e065451681f100de2aec0b58ac91bbe2b0c08e871680df039c09f805b159a0654516806f157605b41928ad480df0294568806f00b62b340198ac11d5e0654516844f08b22b4c56a835f09e203b435680ac827f0294568806f00b62b340358eaf00662b041088195145a076c764800b03e2051c561813f159600ec1ad812d0c56184c0438009198a2b3c0e283cd04de377c0d1413f828e2b0c04680a515a201bc02d8acd00d63abc0198ac10422065451681db1d9201740f882db027e337c0438acf079a377c0658ac9045e05f429d833d0ed60d2c633417d80b62b340438acf079a35ba09fc147158602340528ad100b62b340358eaf03e2) (ReplayFast.packedGroup 6 0x184e0c586068c170ac45ab460796da17bc38686d5126636e4498432d865a134c26e89b08c0b047c3f845f3823e137430545cb827a1d5a2cbc48b1355160e24588408ae7122c4b3455f891624ba2aecaf1136d0be617c8d8e8aaf1704714447785ca1c6214dc4770535155620384168aa321242488844896f26fc24889ba872b05cc0954359896e0d621c7c3950aa20e441c78af68aa32ffc1cc8af8872b2bec60783951801149e646865a879716dc2dd83ca8a0307dc43a4487835e09aa007c00f090d10fe007843e87c7003c1f14321801e0c820eac00f03a90416007810482fb003c0be4417801e105a008c00f0021050e007814282af003c0ab4107801e041a27ec00f1d7913ce0078e2a800b003c00244eb801e368202cc00f00b113960078e0489a3003c6dd44a7801e32e2251c00f191d0966007825887cb003c1f24029801e00a2250c00f1bf1127e0078dde891b003c68e440b801e32221eac00f18950f3e0078c4c8197003c0654031801e00c2185c00f08150a6e268829a85f3319c2b042038b960ffc6ce85e90e0a1acc101852719c5030e1c18da6817f0e0473340b19cce15c2036c2030a4e0302034c02b176d019e2de8065801e32ba01bc3d5079d007e007811319b5005607b8126801f00dc1518037002a007c007849d0fd9003e0078037093e1d64745801f806e2f0c00a80370186007c25384eb006e1d743dc401f806e1d742b480690f022f4200ac015016202fc0338065003e01b408a84c1031d007e00a8431006e128c25282f8802b0c2c00a8759006e135424f4015806e007c00a84a70bea16d40c5873886170c2c284806700ca007c00a87f700d90c2e218830a864f0d445ed430b806e0be624f87b30eb1030e061846b006e127c2678de705f217d42da82670eb202fc058848508f2063c08a87c285f30a8c01b40c3806e0a8c2358037003e00542fa85b503160c9c133406b85a20bfa01bc2f90e9a01ac17c8761006e0f641bc830b01861d6424885e90e1a1b5427c430b8eb20a7427e85eb09221c3436a87551cd213cc2aa875280d70be401b83f50e9900de24682f90aae123427280370ace0be43af84c30e9e2c24035806505de0bec1bf84a10ea1030e2e28b8709f900de17c848d09ca1404035806506fe0c2c3a882ef01861d4c303803681871d643a8848301850c2e1778759061e0c2c3ad874f0b0a12442a88b1d0ebe144458745518eb212443a98c370e0a1c0c36d86bb0a6606ac71785510e891406246846b0eb2139417c8501092e1d4c61b870d0daa390c3aa45518ea60cbc3aa450188d612b427282f9018513f62e6874481871d6406180bf09d21c042c185ef0eaa1c0c61c87451c020ae43a544e585f21d82246c74d05f30be43db82f9001e12343bc84fd0f5a122c61a87050d6613943ac87ad001e062c39d8e890f61139617c84fd0f5a122c007848d0ef213bc2598c350e1a1b5400784e50f5e379c26784f489fb130400782f9091a1de43ac86fd0e1a1b542488db90f61123617c848d001e1ebc23f806900ce386c00782b70c2213743d8448d85f212340358067080e178c2328db308d6133c61d806700d2386a246c06900ce1eb42468e1b09160adc30884cf053a1402246c7ad0916003c3d784fd0e0a1acc246873b03161d642bc8dcc85f315cc17c44e580ce047c5b382cb0ab90be62af843105f215443ac80c3017e01a403380650f1e047c3f384e509a2299c5b48b5103b60b2c5ae455f8ae61f9c17c85730f1e174c3ec85510eb2030c05f84d309d2379c235855f17c115ce17c85510eb2165c2f984cf09a61c042b987828be7154417a87588b2f1d6424881d70e1a1b543dc84f485f315443ac806900ce019414e8e2f05f20a443b78793056e17cc3ec8491194618142c58df30b2e167a2f9c0bf0aa20a743b7806700d20be43c98291056e38cc08587590162184c5ce85f28c27019c14e806905220adc2a887bb0eb11816651858b0af917ce3e58dc50fb1174615a84348b2f0de45f5458f8ba60ae45f043bb85660eea2c1c06900ce0a7417c87928af3042c719457389a61e6403580690e1e0ae43f185df187d157e15c87a48aa30fd426184c10a1215422aec06700ca15745324037806e338a2aec06900ce2d3c5ad45578ada1d6a2aac4cf1bcd0bde2c282f68aa315b45b8450180d601a403382f91b6513b61fa859e89d7129c24f41dd83ba2a02273c47709aa0a6a26bc2b10566207a25cc2b10566204224ac57b0b0208bc7074493919e0ad4410448d821a11c2244c3910c89121e0458a4288bb286c2698a20888304f45f1443f8bc6119460585bb07c510ee2e085c313f910de1d8839107be189404c43e39736346a10bc2e91bb107961db83e2832f065c10b81e4886b16fc67f443386a636446b44423810631d21fdc17b1b0d0f061e08c6087f30ad447143db876e29aa1ebc25719f10f562188b8508f226f21acc3591a66348a1e9c2fb161a03ca1e7cb851366123c50543cd879a27842c4891e879b161c2c28900879707142b043c98b9e134c30143c7904a161441541cf89a6073a1e2ca4b02662c1a1e0cd5b18150eee09e84010773324472d41cf827a073a1d7c0570a6e33621d2c083096e0eec364439d8b7206021c9c48b1bc10e1e15c8cec870b0ae464a43838b0a2d1a1b4c5d116750d761db8e2686b3))))) (q (q (q (ReplayFast.packedGroup 6 0x16442b885e50a2a01cc390810519e20e8c6db432d9c5e099416685b90e310ba611d84870492166c38b82250fc21ce211dc55b053a0a8c0fa825d058e0b2c257823b0dde164c2ca85990b22074c6fa85710bca06dc29b8535004216f43338df1037606dc39982e91b520f542618103065a306c5c18be504e62fa2377c59f01d6142c398839f1b5e15c22adc55b1c66099c2dc86ef059a1c660ba82e1163e0b0a377c2490b3637cc38b87190e71156e08581af00a60464012802d0e6a0b3415b817505c2167c2c88c9f0ab6041c0c684ab0dde32dc010473584921cd239ccdd3168615c239ac1af00a6371c0de47338b02357c29181bc8e631644733839f0b3d0416082832518f50d565e58355179d1bbe11986ee82832aac0a08ab08e4b0cb460a47238afa15fc04780648deb31bc37a41dd83ba32fc53a81db175d07765e281dd17451c8602a861a8e3f234447a88f30e1e237a38ec05506390b8628582e08e3315ac2fa85b50ca51c5e28484aa873f0e7c5b2471380a6067c2de83210a2e06f2379c5370e251bbe5f586ee8757081c30c83ab14810c9e19386f28e27302418e471185660a12383ccf719520b32380c02d003a046237ec0b5018a063a37ac34100410a0e12985e105260b0412985e1050507162a78020817b154c17280bd03891bce53f8a7b069a29f2193c32706b60d545ec4327864e2f7a378ca39147a0d3451d46ef9a962272375ca89069a2a2a367c35b06a22dea366c05500ae09b2364c1cf059907d614e81f4891f283c26e8a1a88fb123c23e8a0a8c5b0a740fa84a28a6314c4316826c8d7714c4316876d04d616ec21746a587e2099a351c11f12c51a6e4f6811f12951a6608f895e8ab30324670454b84ca099c0298c568413156414b41b98a9635aa036c6b300d902260468089041104160db826b020a16e468b4105836e1cd413581050b7206e2349c97b018625ca345c33306fd1a262da84b30cad16860d688e0878316d432b8333094d079628983c081b303640f2443b8b7e10ea0b7c5d702dd01662dd805881cf1684073468784a63a721edc21507b5114e2db8452800705a400144a983b612a21fcc68705660fe2343c83505622052339ce450e3e04a2338c2b3101d0f2e2d983ca863f015418f466f8bbe0cdc203849708bd18be31787ff056a21ca336c867056a2462334c66910720ad4475466985620acc40d44058922281a142c40509ba0a12331c4910cc5199615985ca8b4f125c6d845839402160a04dc1b50136082a23dcd9d0b4e17342e4847b0cca24fa28ecb1b0a3919965a689608cc7122c4a2406f80de134c539465f90da0ad448e465d8cba207415988ec8cbb0ad4158883a87f72574241894882f70fec0bd8dc304cd19661888305094d195e2dd8b728cab09941368113094d007e00f84a704cd194e132826702423a6a323cda31319121e12a84868c77043452646198c32081231cc0dd040d18de18a8309006103860708b188c67171c300462f85660ac43fe4627885e189626084b08c3730ac08c43698e460da230ccb19040d0f0628b83c088ff11fc24589e88c2716143764607805e00740de4597880e11a22c1cb6314250a4670c8290835306a42bf45738582157e14e803285070a0c14b455d87d20fdc065451d8a3a27d22a8c121082100a600e80288507094c1418d0f024d0fc608b83f089bf171c2698c82897303e40a444b7853a38fa20bce9d035e048c21f43f1822200c2198c0f7052d080e1988da4832f103420b40bf832e24dc4b68203109202fc4de89b903970acc15c8e0109a604f40e540bf937e25b42608849135a26e415982510b82174c09e840119d61a0434186bf0d8a144405f8d988407065c4df893712da062c4de8203099226b2101c251057226e42e085d31c02134c20087271c2e1b042888a91017f02fc4e041cf82ea32ac0c741978c26157c0cb820307e212e426f84b7039e12444da41cf85660ae42df81cf0b96161426389a289bf12444b544b98982065a1f8c6130abe065c10184c10aa1080e2f787050e1a19fc36a820307e20ae41598ca31cb6162c09e855d0982189431943f18bde1c3436a84c10c3225aa101c8310fae130442141978abe184c0cb85830ae6080c15c83f11352269c0e7c2b3039d0fc624189b5056604f431742038b0615cc2cb848b134e0acc2df85cb0b0a130c4cf41978abe184c2f7870507e212e40cb82030bde1c0c15c87050cfe0acc675813d1946162c38686d51872189c4da42038cfe0acc2ae8cea832f17bc382867f05660a9c675813d04a21c0c33a85cd057209dc3eb8ca3078638840b684ef0aba0acc2df89a70c16080c0cb84df0d9a19a225cc6130abe0fc42f787050d66259c744896887e317bc38285cd1082211c41882b90fae328c2c584b907e2210a25cc4b916ae20421f8ca4107e2030c41f406d880201b22afc55f1266124430d455f8c2624d426086071046171c491855f023a1614261892c8c6704f44da462f99d618a652286808c27132430946238bde1c3436a8db88c3724d449189330bde1c0c61c87050b8e24c42698da30c16320c2c5862311a1184e0c584750316184c30d82b91946162c1288e2102361f5c26784b309960cb4630846108ce15ea313c2b91c02189630584f911e2188e1ec8a408c37062c4b585ef0e1a1b5430ccdb912d1) (q (ReplayFast.packedGroup 6 0x6246ab8ca1152a118467c802b0032095c05f857080230b2c00840218a9238ea008c01b03ea004412e80b104c600dc2638537036e06cc0dd82a3053a130c0788c1318de02f42cf802118ba313c05084611b7e0eb2010c2c709f611d460984310166033406e84e9075a0e046df8577004211846c580d101b6052438f81db15e607cc5df41499136229444f8a551141036e5298a6d15022a1451f8299154502f62cc86ee816300dc15185710022097414e801b0986131c25980bd0162167c06d854f081e33e4230817708a502c61518571006e130c0584037806e142c0c6818703ea041c2cf41418a3602fa078c513017d036e2a3859e81a32fdc5f68bf51722055c5f34037806e133205fca8f032e00c2039cdbf15ce36ba01bc01b080e004412e80730a2a16f42e281b70376029c14e803709f6098c15184310a6e293c6d8846b1c7611242288d4f071600b40a482c70dfa31ac3778b411be2162c1a480d1017e065438f80db01e20504097800101260e644218b2a8283050456e81db15bd0506049839910862dda078c0f1025e000458b81f3162503c65728b5503e62d6206dc0db01e208e40a08a37147628bc518815787660cd20a0c0930732210c55540f195120e6451940db951a28f40f98a8281a311f419380d1025e1e245938351165d03460a086f101b603c40e2815701a2034c54641c5877e0ed45564195934604fc4d0415782ae1bac1088cd304e6073c54e415797de2a841098d2681b71cfc52840bf90ea0cb42c4889880e7004400d825d006e0a8c2b840378a362d82008c01109860044284803700220a7400d856301b614e42608c7d04d616d432b806106c2167a01bc011098600dc00882a30ae2141c02cc5910b3d00de0088037062e0a8c2b8829d0a16016405f4037898200460088037098e121c15184c7096607d414e801b0ac6036c29c8307020a0c4c1d484a70062167c13580f700e6118206dc5b70b7216c428b81e504d6149c1154037853a006c01b826b0b6a0a8c00884c70966195c06d8105875201842cf403781b6015401b8119005a0c7206dc29d054600dc2598011017e15c402c80b187e61cc202cc1c50b3d00de263801183ea0a8c14e801b006e09ac2da825700b212cc0088c6f19f208c42cf85710a9e165c039c17719d1016614e801b006e09ac2da82570b7633e471e8177176500de1518b1118de31ac0a3829d19f60b1c151803708ea121c63e815700e6077406d8aa916022ed46118c1916ea2fc45ee805d010208740b582731c5a220c442888711160b3c444403783ea1e1c08b803709d610b429c4037822e1e1c00d825f03ea0a8c2aa8570803700dc00d818900f900de02c82d70ad600dc082801a80b300dc00d80b100b1041626484cb062d02c615185f50ad616d42658267022a0c5a02cc037003613242658023062d00de00d84c9098a12ac01b801b0ad6008a01bc10500b2006c26484c50466132c01b8c9b04ce1c1c2da85b90bea15c405f8a630b3202c42b0833b05d9041602c801b09920a8c12e8571020a0a0c01085490aa6153c2de82e514821542082c59d0b320a8c3774059803601640ae826c80b30894717801b0ae200dc05f80590042153c165859e80b309ac262810500b206241cf4105898a132c0c4819480b307d40af8058806f057400dc105006e0a8c00d86250d75055e37e81cc803700dc0fa82a3020a006c13181d3036614dc0dd815683a700dc00d82a3020a074c02b8571098e0c6c6aa84d11ccd074e01b82a3053a02fc01b82a30ae200dc00d8263020a0a8c26084b1053a10bc57685b30b6e02f405886f4817b329c0cc82e103a502c62cc8d590ac1006e05e81050f0e00dc0fa80b1062a0c2400d8030816302c401b828385460a7405f40bd816200dc0fa82a3053a041405f8421050502c605e8037020a006c0584325864a36b200dc01b005e10b431640b1817a04143c3803703ea18dc01b82a30ae2041426380bd053a1304216826b0b6a16e41d180b103a734040e9859e817b041401b80bd003600bc3168429017a1024210c5190a71102605e801b020a00dc017862d04aa0a8c21285710a3e131c26085bd0aa6108205ec037054604140fa82830ae20be43c38409096210bc263811704be02f4210c3a3004110262608104850714e42dc851705050cb643a88a510020ad414042f98b761024141c3f104d5073e54f834d1541055e1858626806f14c408280371c5e099413685bb0b6a16e42ad8429085a089403985710163164417c4037820a00dc02b842d084e38cc13380bb0b6a095c12a84a70bea13cc18480b0806f041426084c707461084258832d022e0444130842502ae00dc39b8713039e158c2f241cf8ae2106c6e94037898212c41968117006e073c2b1846f18ce37d46d741cf9a8e0a0a0abc4c1036e19ec0e781570ae1108608284c709820e8c2b58667039e181c210832d022e106c3998c6f0715108626385f1084210a413385b9163e12547078e370715073e0e780328ccf38cc21482a08ab739b452c82cc86ab0d5453b447d94be1b3c23e4535895e3692141c2830ae112be6528e11059911f63e48a6088df138c0108724874711bc1704037874600da1eac4a70d490e8e5c2847c865b1d2421742e997a204cc5a5423b9d4618ac0678afa820b1f5411d8e2f090e0ba419682a30dde) (ReplayFast.packedGroup 6 0x29c10e82090bca309408580a70c36143c21d8b53099a03441fa82eb065a0dfc23583d31282094413940fd8022159c142804704d603f416b810b0bca171c2de850f06920a041fc82ed0cd20d46317865d00e22ce438782fb0b410d260c085eb18061c1411c86db121a03cc47c42858f0e011a10ec92b107a266c4c488ef12f2225c08f81ad01262b6a078c0f110de2194417885f0b820ae457040f1984a03c42e087150cea08744a8828512b1087612882b90b96087413c40f181e2258c50d848f0b460ae409e83b8808f011c19fc5670021011e02384cd04d6179408b80688677217c4c481cb12a101a62128066808f09ac26081190e02011c02a801107ea121c2f2806905d60cb4284837e85d715d43f0859e80d316f4208806905d6036a19cc80d1166024c43f432d9c9e2bf42bf4327923a0ac44cc431f8a56303218ec31312b508c645b848b04610c6e4fb80c313b50c562e6869286272514061893a85ef220444a85cd111e224c17b888c838f1ef40e3843486130c7c748826a860f17341288e2485db124c15886708487070c4c7422d816a090c11683aa85cf260c159885885cb07b46f8848685c306b408242d78ada0042167c1d109f639aa14dc993130a0a6c4c642c58b7e030c2f488a911621c141ff8bba85332bfc4fe427b87ca0eb2139c9d7109e278c2d78e88841309cc4fe88cd10de28945078963038609443b482090d6219d413d422790da089c42d428b801209940d883d48507157452041c9878e0724494427384e625442ea896484e7175c2ec8a10849b17a438286b308e208e4486838311f108e62c38589139907960f28a1b133604f4437422b89ea08aa119c8fb0186240a118c8c9115a030c45b422b91d2047440c41a187d60682112c7870cdd087608f8a04842328444ff846d1445060e0f5818284131a8c50741f593fa121451041e59442286c5078b7d12c506462be857f0a420e2a0bec03102fa03dc2314039807206420e9c1070af9073e2d28104839b14442a141c992aa1f444a741c78b9217341fd41c588f62d5c2c288e08377391c26c83fc837316142c388fc836b04ec4e941b385f6107407941a58b6a0cdc32b419993aa2ce44e941978dfe069459986df082906562e98601058a1ca20c0c1810b0a161c47b41839d0208120c0c9070b12271a0acc5870b0a204c47088d311fa072c47d41578b6e3a1418541058b821b7206dccf10af5034642a89811216272c4f9869b012604f456c40bd8b7201cc25340ab88021d9a050c4ad00b3138c02c40738712160202cc9ef182900de4ff84851445006e231836d08d100463ea80110036008e0ae8e328023006c0c5801b0022008c124803302be081c0c2822d0585007e32a81b1036a007a011c02300220b3439b801b0312156400284cb1ba1008e00d80110046057413340238b7609142da8e0f0b72370200dc0370022006c0118e3301da178c12984c10d0e152c207854d01420602011c0370022006c02c82cd031a061c011850b0a1213fc2cf84fd08c1016601b80110036092439b81870816008c27084c100b2142473b8461067201ca02cc023093a194c2dd85b50a9a0cfc2b840378022006c02c85db093200dc71980ed04a606bc30d854b1bc606e414b4037806e016602c8011003602ac7178e3301da02f40db867b098e15c42f180a101b502f600d80ab01da38cc02c80110bc6094c26380bd0a96055c30d40bd84a6194a055c059017a02ac082801101a236fc0c182cd02ea13f42cf81591af1060e1f980dd0759052626b81c9107903c64378a1b133619944b140d1802202f41668175058602d439840bf9d0e1cda05ec0ab00b200441248737017e36fc068826d04ce334405e859d0759034605f824900b202ac0688b6b01e2014c2ce8dbf0de60eb2078c249017e02ac39b801104ca16e405e85390ae102fe1248737048a02ac06880110036177c19f840b02e602fc13385bb0966128423140bf8022092439b801b0bbe03440ca801b0bbe092412282650b76383c6e940ab81a2004400d80ab059a03c405f814881e3060c66640ab81a2004400d81490022034407882610036093462780aa832b09843298261079e1c4c2de80f702af12cc0f241498d12099a078c01b0d120992068c4c700b102c613082e48143094c30d854b04110166008801b00b2176c24c85650142094c343854b081e0602050c059006f004400d85db0ad6159424c80370492194c39b85bb04ae31bc050801d0c0e2e22050c24508160d0c05840598022006c02c8249014238bc71980ed04a6178c06884b30a96194c0f2861a81b7094c259841681a3178c12984070f2e067c6a240bf99f62fca055c4b30a961182050c4cd18de0164008801b080e09341248737048a032c050826d04ce37cc2da85b9016202ac2c040bd8d9a071a058c173094211a2050c059049209141268737019605cc00d81170222128405e80a1016102f623380b188521182050ce6703aa0d0c01787e080b301642598037085238ca02cc011059a05d40c780af18de1bf400d80371c5e38cc07682530bc6016462b81230516101c738832105ce1e3202cc5e3052e0664571843e806f0044364402399f6335a008c01109960b2c00880370546008a01bc011006e0a8c2648a26806f0a8c01b80590ae100de008818b002207d4151829d0036))) (q (ReplayFast.packedGroup 6 0x8ac0e482318b8e295c40c422b99e61c2c37486610e0a1acc488891510f6205c0e1827d0b16167c11b81df0a5218ea0e7c8d911aa235c0e4c4831b7106ee26180478022159c29281bb039e011c6798703187208c412481c9009a12441248cf30e0630e411581c513a901360268938846322b41248491038a22aa115c70d0daa1c2c374851107de162c6cf8a40839324ec4ed870f12e5011e292833f039e072414081bb0372011c17a41c9808606ac2fc8b390391073e0dd81cf0022159c1248585008606ac6798b390e0630e40e88e31132a01344c741d190d220b443181d11075073e02181ab002216141408b390ace19720e4c8ff056a21320ddc0430376073c0d58b390022010c0d585670982171c0cc884d14ae27220ddc01107ea072433d81ba8393161c0e781c9098223ec40985cd14ae06020e7c1cf0b9a161402181ab0bd61c1436d853305f62ce400885670982214c07e82b312fd077633d8a410066164c0c68004839f004402185670356171c2608585167217ac4a4870505f638220e3c8290566249a048c9d90b122462039c52100e501c60b483a4808f011c03881b509a62462038c1b90b0a134c47d40478b0e06d42698046809b12440e24043809a010c33d8dad069e09240088e2f03d207ac0e381cf09920be419280710122162c1238147085e125c4b7877f1272134c49d40918b3e35fc1bc842e80e31324192834f03d619ec17c80111b5a07a40e3824919e61c3436a870318721c2c37487050d4e0d2c2e385bf0b0a0a04048858b0b22091c69a814704d610bc127846b092e01bc28880710a82150c37d82f1077e10e4173832909f2368c34b83dd0fa61e8a0e7c0111b5a0d3c0f481c702be1332048c0910b3e0f646bf839b04d60e042dc857a838f0fd45208593030e12320e2cda3164a137a026ce2f038e0714264804305ae0044124834f1b5a19ec19281e31ca607ac02282f9039e11ac202842f009a1a2c1f841cf99e61c0c61c81dd039e38c4415886703a221820e7c70d0daa1c1433f85f9039e0a9c6dc895483bb225414d849703b9073e4ad82a7132507160e38043038a010c0af8dac838b36b40228091069e078c00882d7038a073c405882b10721c3c2b3886c839f0d3c729824905ae0044679870b0dd21c143598e311252264c44a897d0906159c0ee899906f2043452084190b1616a41f741c585ae17e40e7880b1056071441c41cf85ae33cc382867f0c9608ac15381cf128d08ae16b864b12fa073e0868152838f010c0dfc0110cf60fd40ddca4101e3061c07840fd839e10d2021ce2f0085011e4ec866d0439010e00885670086179c39b84c9008d010e0df85c705ae010c118849105ae03f467987050252182c17b412990ee030c43c40fd85ae03f443e82b105ed010e67987050db606fc16b85e700863a6418f80d6808733cc382804302521b6c0dd89090c1625fa0ddc52b11aa1c3c471412999e61c141c186db025223fc3058976825314ac09488e0808706fc16b80430302241c0e382b112f9010e16b81bf0b8e33cc38286b30086071c0dd810b0eea0c9c0ac82b1131906ee0df82d70b8e010c0e3826b064e16e412a81590562264c06d838114aa26320acc8db0e1e23aa021ccf30e1a1b5438186750e0a1acc008834b05ae08ac0da8775008606ec71c8159063a0af450f41bf83161cdc2f38046837706ec26f8a55072e2baa053c1bf014d08ce2458180845717a438286b3030203040da85870465089e0698436844b162c3f7421d8b120a02104c5b70739074615c8e0081e306340834047808e0b5c07841c98b0a161c46941bf8b0a161c43b40f18b8e07240088cf30e0619d40e8820905da087407882b90efe09442ef83370a7e0c1c13b858b099e046c0df84690b6e158210eccf30e0a1b6c10e83f9044a23842458382844b0ad43b282fb1065087667987050db60044112865d0a56130447488e70437134c17a420983a233cc382867f0b8e10d40f2c5850b0e238446982a70e1e078c6e988fe83a3171c334843502b2071446d85891279071615c81c4839318bc07e41c599e61c0c33a87050cfe34d429f83c30b8e1c3c12882a704ee078c0e08dd3043616244ef415992ea162447540fd8b8e33cc21a8705014e2d5c2c2887681e30bb4387865c808f011c16b80fd029210ec1e6871b0d7205640a483cd01e1056641e89810ed2262207ec2d7008e13041e6814901fa17040f240fd8e361b540788989132e034623c8b7e814f21f42c488ae808f011c16b80a7067e16e412780d101fa171c21a83f906a20bb207ec66908fe1ef2068c0110b8e17e40c080d1014a17a438280fd0b0a161c0e282c511fe04a638788d281fb17a438686d501fa253c5bf895a81fb17a43818675187203f4126810d044d03f644a88bf070e2322068c3f5163e0b942be858b01a216142c388d30efe2382068c47f036a0ff426e82391219029e19f804705ae00442dd82550982196412b8129049e0744068825f014e0a0417686690c5e197459c81c3035a2d2c08f870f11c9029e0ac8405014d03462e3842f08d6029c3de82ed0cd218bc32e85e90a222ce40e1870b0e061c340d686e90cea1b541f782770bfa08aa053c5c702b217a414d85830e0a18443eb86c1039238e2023c047050a03f400c802d005609ac07c80f700220b5c3bb8c5b0ace) (q (ReplayFast.packedGroup 6 0x740668e8d0c8901460758bcf016602d405b848d15de0ed416a80eb179e0e4400e80cd1d1d00865e980211796037457780e301d2001c0288bcc800f038c53b80e91782001c0758bcf076a0074066807507be1aac30f864503e608c203ac0eb179e02dc1c6839914de2f22003cbd50526020403180eb179e0ed400e80cd016e02cc11b821501b21ab435586a90c2e187c36b80070846038c01c816d178e2e3453b8051169600d45e680ff044a0e341cc812517920a3c6d4819f09e500e653b8a7100722e7a010cbd3004201d45e68293042a083c1188bd480eb03ac5e783b500ea1aac34f8293042a2f540758bcf00c20d5c5e44075803a03ac5e780cd07be0e4457780df0f822f02010c02100bf0374577402181d62f3c5e983b5003a033404080751696017c0b6802080eb03ac5e78bd3076a007406680b7016a02bc071869514ee2f0402e803500a22f34171807908462e341418d1900e90a0e53b80af14e203fc6c581790bc6113c22b8bd10642084609a8b0a80f300740758bcf019a1aa41ef80d907322f540308bc880a329dc01a8bc101d62f3c1da801d016a0e4411387dd03de07cc5388df11779008636b86a900420f7a00ec0eb179e00745e8835f00f100861c6839108ce2f3200ec28301d602dc00e854f01c6084200ec283016e00741428bc91ade0b6c6c9853b0042113c5a58051052703a45e0405197a62f5405980b5015e0a4c577805104b20b0c14ac5fd178d0a4e0758bcf17aa08545e983b7019a020436587ea850b03ac5e7835b00f3038c53b401d81d62f3c141834b016e18342238bc906820d6c00e807914ed0a0e1a580eb179e0d545e5834d0eda2f2213dc061179508c62bb8bbc844b025c0a58dfe842329dc5e7835506b635bc5e4406984b2190a01bc99d05ae084450e806912ca131415c8a231c021cb436a84c9006e36e2108ca1d144a1704034896504a221c4159813d042227fc20085d3057233ac34086830d0a1afc362872f0a1e36641c0867d0af5084650e806912ca13040e58a2280d301a40c5821113fe288c2bc8a1d006e0892108c4b700d308444f18e2f046206dc51285850b820a74008899d10e20acc3fd803304060b0415f855d148207742c58a2300d20da450842319c66042c14e821113c6267443882b3124239bc0498a29012616242fd865102a5084614e8e2f0ff6131c4ff8e330216130c5118011040601a450e8211044900ee14f85dd002207c42b48231007507c60f88010817f1314260859b04f602fc078427b802215b414e825303ba194a065c189019509ce2e9827718823252134c2b90c09097e242822484b70ae415e422f8cc6252c242895e841b0ae40e88e9683b7083446e419b81ba2c6206dcbed17ae076c55140c987ea37cc2cf822f1be1012626584c505ae00442b785671c26106c0298049003a0d2c0cd81ed1be6132406280c9045e0e2c274859f01b60dac1bc8a951c66029412d89ef009a160a12dcc31185e2f946168bf9156e0ef429e84a8837328744ac81c3118d02460dc809084ab0acc269813d0bfe1c9c33f86c1180e0ab2070c249040e0d3c520857f07420382126c1ad1115079e1a681e6848b15bc008413196420f1409a813114b907262d981c8847314dc6b942098b620822118c4a5054108ae31c8618844b36e4649877483ff178c0ff421b99161dd20ccc5e10331080e2b384ae835f38cc0ae806984a6178c14b81231c6603b4034854a821f1704309403b84a6043c64d803b036235ca0cbc5c1032d043e129810f035e09a40908534821f094c6b98c9b0226043c6a38da4835f06bc01dc03b1ad60cc46d2403b852a0a4c01d801483ff096c6fe41e598662e4a0e4c5b70b76080a0e3c5c11979066659b80f71b4904a6391858107a2001206bc68d00d5030e1818073071207fc0f4827a80db041c141404d808e062c02384c9009a004402384cb008606ac1c985851672159c06b404d808e132400880470996010c0d585670b8e17a438287030db619fc3608c39018604a4124804d0b0a06642e081c700da071418a41c793aa25c438788aa8253161c2fc81e5025106660e389c4818714942968dcf0a1e16a418d81c90332030c4f841d18922122c4bd404d99e61c0c61c85c7062601340e280c31285071e0e289c28377161c17041a9827a1202023c011008e130c0dd8cf30e0630e438586e907da159c0d48a410b160744159821b1b46224c0e3827d1329086e11c892483a3171c0e885110a8639546d1822b104d06a60dd8047098e00442b383ed098617e467981a9056a089410d8231120908966798047098606ec26385f900220fb42b381a9056a073e15988e683531c0c61c87050d821b6c0e782251b46162c2cf8245049a1dec1c081a8849b16a4200852d102a06b44024225903220242958868839f205c403852b10c507266d182250ef506ee0dd8cf30e0630e438586e90e0a011c00884c707da2d5c1408567039229042c581cf0efe08e46d1899504fa224a11cc89104fa263a115c86304fa201a0e7ccf30e0630e433181cf128a368c4a141cf99e61c0c61c87050d66073c6d18775021a20a20e7ccf30e0a2d5c38686d50e161ba4359864b0b8e254c4138957170213e42888541021a29342198152839333cc38686d5008e131c0e7801107da0724482821b12050726679870d0daa) (ReplayFast.packedGroup 6 0x29dc0978c171615000e01a8aef000e05cc00a8e190256049c0bc8b0b004a03bc5c6814d003229dc09a802b17a20084258850317a6000c5e6804b17aa00e4147829480730b24613402182e604ac16481e4803305cc0938019004100ae00a8e19161600b45e4813506e62f4200ac173005a2f240038039024a196c00c8b0b002a113c5e8813506ce29da00acaef02e600e432d8b0b007a362c5c6814d006a04940128051003210c406983d9000e2f2c0318015179a34141a5807b06a900560b9865b161600f46c58b8d029a0494077802b05922f1c0b38641177a088c00a404b84520f446a4403983fe05cc01a82c904a6090201ac02d17922bbc003837714ee00d4029814b00722f44174835f026a2c2c70c8cfb009610c40ec82db179a34145e5404b80a6001c0168bc906ee29dc01c8bd1026a2c2c1748e1919f6178c218805501ee0d7c0a58aef006a012c1b28bcb1a0a2f34047806904b2015c2db8239003e195420d812880af023c02a80668097017c08a871c8073001c0168bc906ee0f640308b4b02e600e41a5835505b6012c227834502560724634403980a6052c5778007005a2f241bb8a77006a2f0401c8b9f14e235346858d50807301ac029802d179200e45e6808f05ba015c29b801f1b0100e6029814b15de001c0168bc906ee29dc01a8391076200e2035c0611696014c0a58aef000e00b45e4837714ee00d41ec8e1901ee33ec02a843108a2113c2228d73033e2f2c1aa84d11a0a2f32030c0530296001c0168bc906ee29dc0978b0b02aa2e340b2842b15de29dc01a83d906e601845e583550766017c18b838d0071018653b805d1782020403083af17aa2e7c5388bfc80bf2f045778537173e29c4105850080a7001c0168bc906ee29dc008837317a20ba409a8b0b00aa1bdc62b403981a63a3404b402d800e00b41a5835b00fa29da016caef07320bbc1ec805f005a014c164803880a701441cc80d300a6052c746831880a70b245e3805114ee01741cc80d307c21aa4357805300a2034c04083d9017e2f5411086d702d6059c5a58d891719014e1648bc714ee01740408d2f02c618c4110859b17a900e65e3808b011a023c5c68bbd075a0a943ca402d80be29dc5778bc100721a4402f8a7717822bbc01c869700ba0e6402082ef01020f64016808d002e00940478bbd179a0eb403a81f305a61eac035822705fe2f2c242836d17a100e61cc86210d421ab4322835d03e62f545de857704ea2f32016cbc114ee01741cc804101021a5c30b815b14e201d45858053005a01ac5e5807919f638642f1803908ae113c0cf80b102f901e6174836d002101ae58582d107660cac035835306021754209843102323864138815516961b945c6816507b60732016cb0b00ba00b407b80f916960ba45c6816507b62f541548bcb05a20ecc195806b06a60c042ea81cd04e21b9203ac10b026a04bc5e88b4b00ea2f2c1b6804b089e1a3c016810318d20d1203ac17306a610c464d812a80bf2bbc003807d06fa0dbc5e88161179501461db83b517aa13945e94021800e316200ec00700f9005604081ed0aee07bc5ea809504421822003c015016e02cc05a848d01d22bbc5e0800703de07cc5de81a703d9001e0038621016602d405b848d15de038c53b803501d62f3c0668d69091202645e48bcd071a29ba003c05f161602cc05a80b7091a2bbc0718a7700422f4c00a801d0d2e04bc09a8b4b17a20404347804b08622f2c0288d23000d017e0108bd3002a33bc5c6816904c202cc05a80b7091a2bbc04080e314ee00d40748bc101d62f3c0108bd3076a00745388b9f02b608ec0fb8615042a083c30f8bd5177a12242bb8bcc80970404227868e800f001c5e640218042308201fc07517a100860718021179203ac5e78a7700722f2c01f844b17a2058402f403f80422f240758bcf14ee00e45e580150b6a16ec05b80b3016a11942468aef073200fa01cc44708b20ba2010c0eb179e00841db83b304f62f52010c02117a2112c5a58375002a29dc0978b0b01f60154215818902310086010801508d600e453b82e9026a0a2467d8b0a807311ac00a85b50b7602bc025803908ca0b6c12c8cac807300542da85bb0512040422c845e804302dc05a80af178e037457780e3094229dc5e0821300422f4401c8167171a01d609a8cef161500e653b80350102005400e80cd0c5629c409a8261161500865e380af016e02d42508bc10426037457780e314ee00d402e80810862005400e80cd088e112c5e58b4b02d618c4315812f0d3a29c45858d23033a03ec2798bcc802b017c0718a7700f22f4401080eb179e02cc01c8bc905d204d40b08b0b1796116400a403980ea02bc05b8021016a12840718a7700f22f440758bcf01660ba409a8b0b002a03dc22d845908aa0b7c1908039179501d601080eb179e0e3403a4079804202dc059850309d100fe05b80eb179e03340f386ad0d2e1c24218835280732f045cf80391a1600fa03ac391179a0e647308bc8804303ac5e780b717a600842788bd100a22f2c1b6807501520d1c1e58c6880eb0db4226844308ed014605980b5016e2f4c2468aef00a22f3403a8051179a02cc05a80b701d62f3c2468aef0102038c53b805d01d22f0400e807903e62ef42bb8bd509b60f6a03cc0b3016a02dc0758bcf091a2bbc0718a77076a)))) (q (q (ReplayFast.packedGroup 6 0x5042f088570b7a300c00488508173201c16b803b012a159441381c310c501be03781cf102d01be15882b5106d0096008856d029600440128a1b0b0e245c014833f04920fb44ac81b90b3e094415c858b0329009626181f105461594263803b059e01bc0128953128602b44a6406f917a230c05688b4804b0944012806f04d22852014c29d1c6603b433d80290a36019407b820880530a742af82bf058219ec71781b7007606c471980ed04a600441f1802902220adc2ae8a4103ba162c25680a519460162014c67b01da38bc0d8829d0abe05ec15f82c1036e00ec71980110062030c0148d6b049201e42ae819b187a29040ee8577023210b4214838f0172015c4eb808d12f102e6401884f109612445f540298cf638bc0d880ed006238cc129802880af0a74008803300ae0adc1608d350aba38d205bc1b50276161c47d40b590ce295c50940b18a3a0a62057c2fb032d02b60868c96812f166404b407f849639f2037c245006e01bc50482d7141a261c26189cf03161614718885c80df01bc16b8a0c80df00dc03789eb09060134719810b0bda280a037c04d0a4a0a740378e2e802701fc00940a980fe333a051cc0504d502664378a210396266a004c0090615025e2bb83ac812b0a8c2b28020811f09fc1eb408d805e023426089ee811b00bc04684c109c5023609e8b97145600bc2b6829d058e131c5cc82b912c625444a085850e21022e2c3852b006e374c2c881e303f6167a043c33f006d02162b380368107159c00a8036810313642c6824680ff01fc679808080ff0b5c38286c10cfe1b6c040807f1c5e01343c5808b0f4101fe00880810106021c03f87a10f36013425e80ed053a38cc046800c80ff020403f804d01161e2a03fc1ab002201fc0418087010a0a747198203035e0a4415b82ab055e17e42d585ad0a5a12fc3ef408d8106021426283f50972077420d8b8e8117020c0428d9a8113178461582170061020612280810ee6022426187bf0b12022c3a082b50106021c26087e90f9a36642e18c468103022426087cd011a1a0c3d3808b0e82020c040808505660aac15682b704a21e4414e8d731c6612e41668cd103fa2ba2046c083010e1b146cc87e88117062c044c089048a1fa404180870102004425e86c70ca2022c3ed808d0f9a00bc26487730e820ad40a8408d811209143f48083010e12f4362872d0d861ad42698401090a10640858e330f220e143d3408b811209143f480870159022612287f280df00ec2b884c1193600ec01b820305220adc037853e80fb27ec52b8a1880f7053c32484ba808b0614065402f80ea02ec2b380451482091403e81e300f600bc2648407098219640d5830f05de01d42c585750b7a1714044804d0bd61c0c61c808b0c8e0032045c5eb0e0630e42ff86330efe38e4269895481130224510886f143609544cd4089806e144429786d90dc607340dc804b0112022c0e182551019022e12a882e8113225c13e892a80fb1324263807880f700bc188830500ea02ec2518075017613240178311060a131c0c183f0808b0dc4017c2491d0e169c0178261092e098c1458d030dee0ccc075837e805f092404484c9098e169c24b820b008a35fc1bf833307e200bc29181eb00ed01e6124822a80ef15f4741858080eb38cc20387930a42148c33d83f080e327cc2428a1680d71304261830880d3094c14e80111c5e178409082031b49019e0d8820a80c710040e34007869a001a030c10d04bd017e74281d280af08d4116405584a60f02029ce9903e9014612981a480972a6c4af400d848a265c16b8993009a38bc6798703187238cc14e85c700221e7c10181af13060a4415b800d0c0501061678024807f19d436c403d9312047c49540398d32282a015c02b11b900d613e8dcb165900b62b5823c805709344b140258386000a010c2cf00050076008856f05ae27d44fc804d003327e400c890504921f1c008829d1c5e080c16681af056e279429f4019916e0b5c4fa8587035a09144fc80fd056225ea00ac5110375001e1a980410732035a001c011003229dc00e82e917a204d458580f702e6360c0108bc1003229dc00e82e902e6000c5e7802b07ce001c012849f177a083c2828bd309de2f4409a8b0b1c3210c467d801515de033c02e8b8d00e22f340ec81a0804b000c5e7802b0a0a2f4c1f584ef00422f0400c8a77003a0ba45e88135161638642188cfb002a2bbc067805d178e319410980248057006453b801d17a204d4585800705d205cc60b4025807e119c5c680711799008600c8a77003a0ba45e88135161633ec07b81730592304200ec01100060de45e7401980062f3c1bd801c802b057c0018bcf000e01dc53b8015031e14345e881351616051c1f58010802b01dc00c8a768007000c00a807714ed005600a8003000e00840c7850909862f4405182108043000c00cc17502e62d2c09782cd04022c2a00ac15f000700b45e480031696005405c80c7004a29dc174812f16160154215801905b60d8c6c9871d18da0d0c221851302850066577801502e22e340bb8bd3179600941ec835500062d2c21e8021179a05d45e38035017201440698019178e2e342bb8335177900960168bc9000e0dda010c39106b10056001802d1792001c00a82e906ee29da00cc5fd17a9005628480031696001c0168bc906ea) (q (ReplayFast.packedGroup 6 0x14e00088b2809b000448740438002230201dc00110fd00d6000888a804b000442f4023800220ba00dc0011175006600088548017121405740018016000433d8019148216542c980448033002c00084cb00220fa400c81e90b2a064200cc00b000200441f4867b0089002e00c82d70016000400d802312520ac4265821d1279008e16b8001067e006c2f380231332131450f84c91ca200d43eb402380020094594870f0e1a1b54262800d09920744023401985ae002c19f80250036056448e400b800200b40444001800200ec005804300020044076856d0c0e106c0de852300ed002e26180010036131c16b8e990bce171c04c80b50031000616b800b0002004400d8023098200bc202858316521c3436a87031872006c27a808280470094005801b004620ac38788388047002c01285c70012008c387801b00ad008e00d8a57128d002e19f85c7003621b40058a1f098201f2005c01b067e0004008800b005e139c506400b80360cfc02689fa8003006c0058cf30e0a1acc00084c70046219c00e80091d323a22011c01b001633cc38686d50002131c74c80468003014c00d833f004a16fc67987050002070c436891d047e277a000c0250002002c0488cf30e0630e402181ab1a0e08dc24880228003006c005833f19e61c2c330802500862c8c27d81210356014c140866d0cbe02040e180211a0e0784131805d01aa000417a849109b602a404382bb194500060fc8001025e33e456e40538b8e006c46d893d105616242e8400b803619a42e3801109861cdc02180610242181c26080c900d6002403d85b70b620cf4032846b0936002c2f487050d66014c1404065834603c42bf40618086181c00885b9019201ea026c04d0011015e52b897c809b120c311402585ae009400d88950992006c405804d0022131c2e385e70922075c08e870d014e1b5401d802f01a201c2012c01b00ae0b5c40588951172132c02684830b8e17a43818c3900c21ef401280a680c301342e385e90e0630e400d82b1004a21f202bc01b00ae0b5c44a4057809a015c24185ef0e0a1b04030405780360b5c45c404d8036013416b85c70316202c260808511710136008801b0ada232200dc04d012a19ec719815d00ad004e2b385e307da130c009859f0b6e148c0328c9f02460b6400d40998c460022033ce2f0242019a04ac04d0a4a02267178e3301da0a747268121037a106c01387230b1606bc69a82b7052101ee261807680cf0a740c584c10d0d01860d4800880a706041198e88803f01ec00488cd0022266c00f886f056604f4029849b00c2258c2e982b904a2396c340867904b609e42608037023627f419b8461099e0eea030c0110bc6094c719829d1c5e03b425c8b951a0629a403381330a962cfa029c009003e21bc03d801114420264030896313fa178c71780ed00cd007e00f818b08b9007e264801f053a258c0c5899b0572174c510805317c1007e03d84c913361fe40c58a2100a6022400f840d0a421e4c2c7896280f7266c507848f012a258c719829d00f621bc0c584b70162028203dc10b00120acc09e807a812b266c12882b9141e17cc004404184de010401b4089811221bc4fe809380c20022044c4cb01260f344f084ef00a627f421d891f00120224158899a812713bc22e40898802064a043c215043e077a042ca570011020e006838512b5002e42d8839001620aa038c8c1009a22fa037c253053a0662033c02f080e34a2023cdb9001100d62698008804b0924011c1c5001300442b78023004a0134719815d0011008e011802d0011008e4c688c5004a0024008856714321c3c0118954804b021c4c888c7004a275c01a8a1b0b0a002402381ab1b9e1b6433a825b12b212dc00488c7132200944eb80351436161402381ab1b9e1b6433a825b12b214444f98e330216062c03883d2808f231c02386d90cea096c7178958808f00d450d802513ae002410c84c913e500d611e8008804b132c004401398fe0f8c0f58067074e0752004c24500220b5c02380091436170401a8a170026275c2c2810f0dfe1b4436f802500de27cc17d8b2d0109009602382d71436231c00880090049004e02382d71436231c00880090026009604189168027011c4328013004a2642009c1ef071a011c01a8a1705ae286c2e087e5118e219400880090dda1b4403789f30b8217ec32886f90d6a19e431e8485015a04340a78743083e039409c813701ce054c0b682fd05e616b420186450c42187431a80130c7e03d40e08145057209da037c02f01a2281201ac035008e0b5c50d858500dd00d6023886505ae286c0048035122e01bc04988c7098227cc17d810d0eca1b843278152806b130c023801105ae286c4eb8567006e0fd4520858b118e13040ee89f3053a0bec01a895880df130c4eb4047802215b4023825300de022414e84c70ca501be0378011011215b405b40898052011a037c0090501011e16b8009008e25544c688c50e1e2864044862900de0a9a044c77f12a901be0f1858b1ce900ee33d805680130b5c00482b3112201bc4c8803b012a1594121892480df002415982d7131a1e7403785f90b8e011c7198e2f01da06ac0d88c431672143c4c7855f01120adc6c6857a801301bc16b85f90e7a218405c88650b8e011c1298e331c5e03b408581ab0362310c59c850f10c6) (ReplayFast.packedGroup 6 0x2bd41588065005e01aa00bc005010201340678dc900f9002e00080a48007000405280011c66042c0028003003a01f404180ad05ae0ffc00f8e4d00161062001c001000a00540018081016a0b5c21d8af505620192005c6b70dbe14ac0128036800738cc0858001000a005464b804d015e0ac406482868003001416b8001004e005c05d81bd1ae5000616b8005000238bc72681ae80030044000826504da00642b3846b0042012c02a81130045000616b801f000a004400a87070006002c05c8653049e159c01b804b0002173c1c6800901560102005c0110996159c000c00505ae007c0d580290e0e000c00a804b00020214030800b00d500a6002803b00ae0ac4014401985ae007c008826d0ace042c010804b0046132c0168019003500b601b851104da042c000808507a602a2011c02d000202140498022805b006c0498094801f004c002800f0022126c0c582d70ca6095c12984ff1c7a061c092400f8026003c0088033006a00242b38001005a010a01ac01300660b5c00f801107ea003c002803f00c200d405880cb00d60ac43b186b70dbe19ac045403f800a0b5c033403385ae00140198067010900ce00d80318022159c000401380220a74009801b05ae007c04280050102159c03280370a5600fc12d40138062004a016c47304360cba009c005053a00442b380370b9e004c0c5802d001a007a009c29d0022159c01b85cf000a00cc2b6801f0026003601b807d001a01ec02580830572094413b803f0a55004e0088567006e170c002801505ae00242618013003d00ce007810d011100c62e1829d0022001400a8019021a00c40118095017201742fd860f0ace096c01b4031890a006408580050b8600442b3802d001200dc00f84d30802173c288803104d616ec12785b50b7235dc1c0849480630024269804900620e040964031801215fc2c5813e80170ac400580a8805f12141ff84d5190e1af436980468033097c0044015802a001416b80b6802b0044002801505ae007c2b380370b9e14442c38071019e018401d82510bee17e40e182bd04e619dc25a8008802b0b5c00284cb04a60a74329401380321bfc36f80130036005404040138a22004a00cc511003210040d980a7056a024200cc019056a0202009c0f30a5a004c0534007802215b42b38245005e132405c8245003e00dc28885c1098e00bc05b8031008a00ac2fd86f90e36194437386d50aae091424b84c90b9e00bc263841308620bbc2608db10012042c01981ad038601f4043854509ee001c0a9403380660252022c245003e00dc28884c7005e02dc0824033819a054a018c2d70bc601d42038031022e34a471740318bc601d420382530022028c2d3400f8a1213fc12284c1031600c400c810b001e011401980b5056e0914004844100c900ce71e8032808b003c0858e3302fe049412b8033858e099a007c4ff002209142608031021638cc042801b030e00cc1658045001e013c0478cf9198209ac0818b31006e13ec0e180db026a29e2027ce3d1bd204c2022c10b0982091401884ff1c66021405a8395023e003c5b784dd001100ce71980850036099c000826d04ae01440078d03024e2fec02d8b5e806300c400882450316042c719810d012a008c04385d300ba094416b84c3003e02dc0d68567006e018c0044031848a0012012c06f1c65004e0d68052801f021415c8064800b00442b38037002600140f48031018e384c2b98033099200bc260800909c602fc1ca800f004a015c035803d17410096017808d0112008c14680248067004c00281e9006215cc01981bf02ee05cc02283ed013201dc054828d0fea0282022c013000a07a4018817302ee06fc33d80c7049201142b98567006e173c16b801f0a22167c2c58009009e11ac11780a508c2083419185410dd21cac1e4808302de0032027c13f003a0224326800c806719ec124803301e213b2019c38d099a004c00281e9030a00c633d806c8053020c029801b0b0a002a002c249040a06c401480c7018a081c02780130cf601641f68073017a0e9c2cf80310b0216dc0028033001e3524131810880b300a41248013030a1862014c0130cf6041c02f80e1148215fc29084cb07d20e2a009c0130052027403c4029831a09241fb859f0136159c2ba81eb002600a414e818901ba36b412e84cd005e055c6244029806632b40c48028802709241fb859f0b1602cc33d82d7003e159c01b8511071a131c26584c31bae027c03f800903d6025c0d580c305de0c341b980310a5e095c36c86e10dc61ae4060829d0026029402c40c1806e173c0e6804b0082121406040418082131c042801903960192020c0910152072c03b40018002010200fc001003d00e6000803881a7000419d408d80020232045c001011500ae000802a80970004025403d800200f2067c00103b500de0008036819b000419c40cb8002093202cc00100b103260008b52817f00044f740b98002052205bc001079902d600089ec816300044a840af80022622056c001141502a60008940814f000448040a18002274204cc00113b90256000880c812300044274089800221aa043c001103d0216000894a8107000446540818002242a03ec001123501ee000895e80ef00044bc4071800223ba035c00112550196000898080c3000446e405d800220f202bc001112d))) (q (ReplayFast.packedGroup 2 0x6009800f0002000c136810b0016006c0418c970085002e00080a500220014717856d003e000433984ad16ce2ec401c803d005606b4146804c800700442b68013001e002c0008005002a10ec001803b0106010c57a82b100ad000e009800f0006000401880b100f6004c00780010006002c21d8017002a) (q (ReplayFast.packedGroup 1 0x144405c81048007001400084c100220004003833f001202e42b684c7016e309400f85c100060032004c4c90001000e00080070e361b5406880d30011) (ReplayFast.packedGroup 0 0x91400080070022131c2b6801f000638bc14e8e3f0356001403480b7006e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23010 : (runProg 6 (evenMask 217) (s23010,get4 s23010 0) p23010).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1.H4 := by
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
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
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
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
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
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
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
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
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5957 := (m.poolC false [3, 9] [57] 0 0 (by decide))
  have Z6061 := (m.poolC false [5, 27] [57] 0 0 (by decide))
  have Z6281 := (m.poolC false [12, 46] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h12 h28 h63 h64 h76 h80 h84 h90 h93 h94 h96 h109 h116 h117 h120 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
  have u26 := (R u90 Z1288 90)
  have u32 := (R u96 Z1606 96)
  have u52 := (R u116 Z2666 116)
  have u53 := (R u117 Z2719 117)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u128 := (R u126 (R u120 (R u96 Z3305 96) 120) 126)
  have u118 := (R u126 (R u120 (R u117 Z2800 117) 120) 126)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have u110 := (R (R u126 (R (R (R (R Z3210 u94 94) u118 118) u122 122) u125 125) 126) u128 128)
  have u46 := (R u110 Z2348 110)
  have good : Claims4 f s23010 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4909 u84 84),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1114,(R Z5790 u109 109),Z1114,Z1114⟩,⟨(R u57 Z2089 57),(R Z7743 u28 28),(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z5088 u84 84) u93 93),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1372,Z6814,Z1372,Z1372⟩,Z2253,Z3593⟩,⟨⟨(R u65 Z427 65),Z5266,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1735,Z7012,Z1735,Z1735⟩,Z2485,Z3854⟩,⟨⟨(R u71 Z749 71),(R Z5549 u93 93),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1871,Z7283,Z1871,Z1871⟩,(R (R (R u117 Z2770 117) u118 118) u125 125),Z4334⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4952 u93 93),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u7 Z1149 7),Z5841,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u110 Z2163 110),Z7800,(R u110 Z2163 110),(R u110 Z2163 110)⟩,Z3375⟩,⟨⟨Z294,(R Z5131 u84 84),Z294,Z294⟩,⟨(R u96 Z1427 96),Z6851,(R u96 Z1427 96),(R u96 Z1427 96)⟩,Z2279,Z3665⟩,⟨⟨Z519,Z5305,Z519,Z519⟩,⟨Z1764,Z7141,Z1764,Z1764⟩,(R u121 (R u117 Z2550 117) 121),Z3879⟩,⟨⟨(R u65 Z849 65),(R Z5655 u109 109),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1954,Z7494,Z1954,Z1954⟩,(R u57 Z2933 57),(R Z4399 u93 93)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4992,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z1207 u32 32) u56 56),Z6731,(R (R Z1207 u32 32) u56 56),(R (R Z1207 u32 32) u56 56)⟩,Z2216,Z3443⟩,⟨⟨(R u71 Z328 71),(R Z5163 u84 84),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u96 Z1585 96),Z6888,(R u96 Z1585 96),(R u96 Z1585 96)⟩,(R u126 (R u110 Z2386 110) 126),Z3735⟩,⟨⟨Z620,Z5462,Z620,Z620⟩,⟨Z1813,Z7179,Z1813,Z1813⟩,(R Z2634 u52 52),Z4115⟩,⟨⟨Z919,Z5700,Z919,Z919⟩,⟨(R u7 Z1996 7),(R Z7578 u28 28),(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u62 (R u57 Z2970 57) 62),Z4548⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z5030 u109 109),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u90 Z1322 90),Z6757,(R u90 Z1322 90),(R u90 Z1322 90)⟩,Z2237,Z3512⟩,⟨⟨(R u71 Z364 71),(R Z5224 u93 93),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u65 Z1695 65),Z6910,(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z2432,Z3782⟩,⟨⟨(R u110 Z696 110),Z5494,(R u110 Z696 110),(R u110 Z696 110)⟩,⟨Z1845,(R Z7249 u28 28),Z1845,Z1845⟩,Z2665,(R Z4182 u84 84)⟩,⟨⟨(R (R Z994 u28 28) u52 52),Z5741,(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨(R Z2053 u56 56),Z7614,(R Z2053 u56 56),(R Z2053 u56 56)⟩,(R u121 Z3059 121),(R Z4628 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4914 u84 84),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R (R Z1127 u94 94) u118 118),Z5797,(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨(R u121 Z2117 121),(R Z7750 u28 28),(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3326⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z5096 u84 84),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1379,Z6831,Z1379,Z1379⟩,(R u12 Z2257 12),Z3613⟩,⟨⟨Z436,Z5272,Z436,Z436⟩,⟨Z1746,Z7090,Z1746,Z1746⟩,(R u110 (R u80 Z2493 80) 110),Z3861⟩,⟨⟨(R u96 (R u80 Z798 80) 96),(R Z5557 u93 93),(R u96 (R u80 Z798 80) 96),(R u96 (R u80 Z798 80) 96)⟩,⟨(R u117 Z1903 117),Z7311,(R u117 Z1903 117),(R u117 Z1903 117)⟩,(R u62 Z2792 62),Z4346⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4959,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u71 Z1165 71),(R Z6061 u28 28),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u110 Z2175 110),Z7823,(R u110 Z2175 110),(R u110 Z2175 110)⟩,Z3384⟩,⟨⟨(R u7 Z304 7),(R Z5139 u84 84),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R Z1470 u61 61),Z6859,(R Z1470 u61 61),(R Z1470 u61 61)⟩,Z2289,Z3689⟩,⟨⟨(R Z543 u76 76),(R Z5425 u93 93),(R Z543 u76 76),(R Z543 u76 76)⟩,⟨Z1787,Z7148,Z1787,Z1787⟩,Z2579,Z3883⟩,⟨⟨(R u65 Z856 65),Z5665,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u110 Z1961 110),(R Z7512 u28 28),(R u110 Z1961 110),(R u110 Z1961 110)⟩,(R u57 Z2945 57),(R Z4416 u93 93)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5000,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u120 (R u96 Z1223 96) 120),(R Z6738 u28 28),(R u120 (R u96 Z1223 96) 120),(R u120 (R u96 Z1223 96) 120)⟩,Z2221,Z3451⟩,⟨⟨(R u71 Z332 71),(R Z5172 u84 84),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u96 (R u80 Z1640 80) 96),Z6892,(R u96 (R u80 Z1640 80) 96),(R u96 (R u80 Z1640 80) 96)⟩,(R u126 (R u110 Z2393 110) 126),Z3754⟩,⟨⟨(R (R Z650 u93 93) u109 109),Z5468,(R (R Z650 u93 93) u109 109),(R (R Z650 u93 93) u109 109)⟩,⟨Z1817,Z7208,Z1817,Z1817⟩,(R u116 Z2642 116),(R Z4132 u84 84)⟩,⟨⟨Z942,Z5712,Z942,Z942⟩,⟨(R u71 Z2012 71),(R Z7589 u28 28),(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R u57 Z3020 57),Z4570⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z5037,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R u90 Z1338 90) u122 122),(R Z6769 u28 28),(R (R u90 Z1338 90) u122 122),(R (R u90 Z1338 90) u122 122)⟩,Z2241,Z3525⟩,⟨⟨(R u80 (R u71 Z368 71) 80),(R Z5228 u93 93),(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨(R u65 Z1703 65),Z6920,(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R (R Z2451 u109 109) u127 127),Z3789⟩,⟨⟨(R u7 Z720 7),(R (R Z5524 u93 93) u109 109),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1849,(R Z7254 u28 28),Z1849,Z1849⟩,(R u116 Z2700 116),Z4212⟩,⟨⟨(R u117 Z1053 117),Z5755,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u120 Z2062 120),Z7682,(R u120 Z2062 120),(R u120 Z2062 120)⟩,(R (R Z3092 u52 52) u64 64),(R Z4643 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4925,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u7 Z1135 7),Z5809,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2131 u109 109),(R Z7759 u28 28),(R Z2131 u109 109),(R Z2131 u109 109)⟩,Z3341⟩,⟨⟨Z247,(R (R (R Z5107 u84 84) u93 93) u109 109),Z247,Z247⟩,⟨Z1388,(R Z6840 u28 28),Z1388,Z1388⟩,(R u12 Z2261 12),Z3635⟩,⟨⟨(R u90 Z476 90),(R Z5285 u109 109),(R u90 Z476 90),(R u90 Z476 90)⟩,⟨Z1753,Z7102,Z1753,Z1753⟩,(R u57 Z2509 57),Z3866⟩,⟨⟨Z811,(R (R Z5564 u93 93) u109 109),Z811,Z811⟩,⟨Z1928,Z7349,Z1928,Z1928⟩,(R u120 (R u117 Z2852 117) 120),Z4363⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4967 u93 93),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u71 Z1172 71),Z6719,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2189,Z7850,Z2189,Z2189⟩,Z3390⟩,⟨⟨(R u71 Z319 71),(R Z5143 u84 84),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u62 Z1509 62),Z6866,(R u62 Z1509 62),(R u62 Z1509 62)⟩,(R Z2293 u76 76),Z3707⟩,⟨⟨(R u12 Z550 12),(R Z5446 u109 109),(R u12 Z550 12),(R u12 Z550 12)⟩,⟨Z1791,Z7154,Z1791,Z1791⟩,Z2585,(R Z3903 u84 84)⟩,⟨⟨(R u90 Z895 90),Z5673,(R u90 Z895 90),(R u90 Z895 90)⟩,⟨(R u7 Z1981 7),(R Z7527 u28 28),(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u121 Z2955 121),(R Z4482 u109 109)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5013 u109 109),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u57 Z1248 57),Z6743,(R u57 Z1248 57),(R u57 Z1248 57)⟩,Z2225,Z3458⟩,⟨⟨(R u7 Z337 7),Z5210,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u1 Z1663 1),Z6896,(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2402,Z3759⟩,⟨⟨(R (R Z676 u16 16) u46 46),Z5479,(R (R Z676 u16 16) u46 46),(R (R Z676 u16 16) u46 46)⟩,⟨Z1822,Z7224,Z1822,Z1822⟩,(R u116 Z2646 116),(R Z4150 u84 84)⟩,⟨⟨(R Z967 u84 84),Z5723,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u71 Z2019 71),(R Z7593 u28 28),(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u63 (R u57 Z3030 57) 63),(R Z4590 u109 109)⟩⟩,⟨⟨⟨(R u12 Z159 12),Z5049,(R u12 Z159 12),(R u12 Z159 12)⟩,⟨Z1355,(R Z6796 u28 28),Z1355,Z1355⟩,Z2245,Z3547⟩,⟨⟨(R u1 Z389 1),(R Z5250 u109 109),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1718,Z6965,Z1718,Z1718⟩,Z2459,Z3823⟩,⟨⟨(R u80 (R u71 Z733 71) 80),(R (R Z5534 u93 93) u109 109),(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨(R u116 Z1856 116),Z7265,(R u116 Z1856 116),(R u116 Z1856 116)⟩,(R u116 (R Z2716 u84 84) 116),Z4232⟩,⟨⟨Z1077,(R Z5763 u109 109),Z1077,Z1077⟩,⟨(R u120 Z2070 120),Z7708,(R u120 Z2070 120),(R u120 Z2070 120)⟩,(R u116 Z3105 116),Z4666⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4930,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u7 Z1143 7),(R Z5823 u109 109),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2159 u46 46),Z7772,(R Z2159 u46 46),(R Z2159 u46 46)⟩,Z3357⟩,⟨⟨Z270,(R Z5127 u84 84),Z270,Z270⟩,⟨Z1392,(R Z6845 u28 28),Z1392,Z1392⟩,Z2271,Z3647⟩,⟨⟨(R Z488 u76 76),Z5292,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1760,(R Z7129 u28 28),Z1760,Z1760⟩,(R u121 Z2542 121),Z3875⟩,⟨⟨(R u65 Z840 65),(R Z5572 u93 93),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1937,Z7367,Z1937,Z1937⟩,(R u120 (R u116 Z2910 116) 120),(R (R Z4390 u93 93) u109 109)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4973 u93 93),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1194,Z6723,Z1194,Z1194⟩,Z2200,Z3428⟩,⟨⟨(R u71 Z324 71),(R Z5151 u84 84),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u63 Z1566 63),Z6880,(R u63 Z1566 63),(R u63 Z1566 63)⟩,(R (R Z2316 u46 46) u61 61),Z3713⟩,⟨⟨(R (R (R u12 Z572 12) u16 16) u28 28),(R Z5456 u109 109),(R (R (R u12 Z572 12) u16 16) u28 28),(R (R (R u12 Z572 12) u16 16) u28 28)⟩,⟨Z1802,Z7164,Z1802,Z1802⟩,(R (R Z2611 u118 118) u122 122),(R Z4068 u93 93)⟩,⟨⟨Z909,(R Z5685 u109 109),Z909,Z909⟩,⟨(R u7 Z1990 7),Z7548,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u121 Z2962 121),Z4526⟩⟩,⟨⟨⟨Z87,Z5022,Z87,Z87⟩,⟨(R u121 Z1276 121),Z6748,(R u121 Z1276 121),(R u121 Z1276 121)⟩,Z2233,Z3501⟩,⟨⟨(R u7 Z344 7),Z5215,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u1 Z1675 1),Z6901,(R u1 Z1675 1),(R u1 Z1675 1)⟩,(R u63 Z2409 63),Z3775⟩,⟨⟨(R u110 (R u80 Z682 80) 110),(R Z5486 u109 109),(R u110 (R u80 Z682 80) 110),(R u110 (R u80 Z682 80) 110)⟩,⟨Z1829,Z7243,Z1829,Z1829⟩,Z2655,(R Z4162 u84 84)⟩,⟨⟨Z973,Z5732,Z973,Z973⟩,⟨Z2030,Z7605,Z2030,Z2030⟩,(R u57 Z3034 57),Z4614⟩⟩,⟨⟨⟨(R Z189 u76 76),(R Z5063 u84 84),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R Z1364 u28 28),Z6809,(R Z1364 u28 28),(R Z1364 u28 28)⟩,(R u12 Z2249 12),Z3575⟩,⟨⟨(R u65 Z418 65),Z5259,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1726,(R Z6995 u28 28),Z1726,Z1726⟩,(R (R (R Z2480 u16 16) u46 46) u64 64),Z3833⟩,⟨⟨(R u71 Z742 71),(R Z5540 u93 93),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u116 Z1861 116),Z7272,(R u116 Z1861 116),(R u116 Z1861 116)⟩,(R u117 Z2764 117),Z4322⟩,⟨⟨Z1090,Z5772,Z1090,Z1090⟩,⟨(R u120 Z2076 120),Z7727,(R u120 Z2076 120),(R u120 Z2076 120)⟩,(R u62 Z3192 62),Z4688⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4910 u84 84),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z1123 u94 94),(R Z5791 u109 109),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u57 Z2093 57),(R Z7744 u28 28),(R u57 Z2093 57),(R u57 Z2093 57)⟩,(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5090 u84 84),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1373,Z6824,Z1373,Z1373⟩,Z2254,Z3595⟩,⟨⟨(R u65 Z428 65),(R Z5269 u109 109),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1739,Z7017,Z1739,Z1739⟩,(R u80 Z2487 80),Z3858⟩,⟨⟨(R u71 Z751 71),(R Z5552 u93 93),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1893,Z7287,Z1893,Z1893⟩,(R (R u117 Z2771 117) u125 125),(R Z4338 u109 109)⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4954,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u71 Z1158 71),Z5845,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2164,Z7808,Z2164,Z2164⟩,Z3376⟩,⟨⟨Z295,(R Z5132 u84 84),Z295,Z295⟩,⟨(R u96 (R u90 Z1433 90) 96),Z6852,(R u96 (R u90 Z1433 90) 96),(R u96 (R u90 Z1433 90) 96)⟩,Z2280,Z3668⟩,⟨⟨Z535,(R Z5419 u93 93),Z535,Z535⟩,⟨Z1765,Z7145,Z1765,Z1765⟩,(R u121 (R u117 Z2551 117) 121),Z3880⟩,⟨⟨(R u65 Z851 65),Z5656,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u110 Z1955 110),Z7497,(R u110 Z1955 110),(R u110 Z1955 110)⟩,(R u57 Z2936 57),(R Z4400 u93 93)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4994 u109 109),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u120 Z1212 120),Z6734,(R u120 Z1212 120),(R u120 Z1212 120)⟩,Z2217,Z3446⟩,⟨⟨(R u71 Z329 71),(R (R Z5165 u84 84) u109 109),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R Z1605 u93 93) u127 127),Z6889,(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,(R u126 (R u110 Z2388 110) 126),Z3737⟩,⟨⟨Z621,(R Z5465 u109 109),Z621,Z621⟩,⟨Z1814,Z7181,Z1814,Z1814⟩,(R Z2635 u52 52),Z4116⟩,⟨⟨Z926,(R Z5709 u109 109),Z926,Z926⟩,⟨(R u7 Z1997 7),Z7581,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u62 (R u57 Z2971 57) 62),Z4554⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z5031 u109 109),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u90 Z1328 90),Z6759,(R u90 Z1328 90),(R u90 Z1328 90)⟩,Z2238,Z3519⟩,⟨⟨(R u80 (R u71 Z365 71) 80),(R Z5225 u93 93),(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨(R u65 Z1698 65),Z6911,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R (R Z2448 u109 109) u127 127),Z3784⟩,⟨⟨Z705,Z5497,Z705,Z705⟩,⟨Z1846,(R Z7250 u28 28),Z1846,Z1846⟩,(R u120 (R u116 Z2693 116) 120),(R Z4184 u84 84)⟩,⟨⟨Z1023,Z5745,Z1023,Z1023⟩,⟨(R Z2055 u56 56),Z7623,(R Z2055 u56 56),(R Z2055 u56 56)⟩,(R u121 Z3060 121),(R Z4630 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4915 u84 84),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R (R Z1128 u94 94) u118 118),Z5800,(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨(R u121 Z2119 121),(R Z7751 u28 28),(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3333⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z5100 u84 84),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1384,Z6832,Z1384,Z1384⟩,(R u12 Z2258 12),Z3620⟩,⟨⟨Z440,Z5275,Z440,Z440⟩,⟨Z1749,(R Z7097 u28 28),Z1749,Z1749⟩,(R u110 (R u80 Z2495 80) 110),Z3862⟩,⟨⟨(R u96 (R u80 Z800 80) 96),(R (R Z5559 u93 93) u109 109),(R u96 (R u80 Z800 80) 96),(R u96 (R u80 Z800 80) 96)⟩,⟨(R Z1919 u109 109),Z7320,(R Z1919 u109 109),(R Z1919 u109 109)⟩,Z2825,Z4347⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4960,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u71 Z1167 71),Z6281,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2177,Z7824,Z2177,Z2177⟩,Z3385⟩,⟨⟨(R u7 Z315 7),(R (R Z5140 u84 84) u109 109),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R Z1471 u61 61),Z6860,(R Z1471 u61 61),(R Z1471 u61 61)⟩,(R Z2290 u76 76),Z3690⟩,⟨⟨(R Z544 u76 76),(R Z5429 u93 93),(R Z544 u76 76),(R Z544 u76 76)⟩,⟨Z1788,Z7149,Z1788,Z1788⟩,(R Z2581 u52 52),Z3884⟩,⟨⟨Z864,Z5666,Z864,Z864⟩,⟨(R u110 Z1965 110),Z7513,(R u110 Z1965 110),(R u110 Z1965 110)⟩,(R u57 Z2946 57),Z4472⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5005,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u120 Z1224 120),Z6739,(R u120 Z1224 120),(R u120 Z1224 120)⟩,Z2222,Z3452⟩,⟨⟨(R u71 Z333 71),(R Z5176 u84 84),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u96 (R u80 Z1649 80) 96),Z6893,(R u96 (R u80 Z1649 80) 96),(R u96 (R u80 Z1649 80) 96)⟩,(R u126 (R u110 Z2394 110) 126),Z3756⟩,⟨⟨Z652,Z5471,Z652,Z652⟩,⟨Z1818,(R Z7217 u28 28),Z1818,Z1818⟩,(R u116 Z2643 116),(R (R Z4134 u84 84) u93 93)⟩,⟨⟨Z943,Z5715,Z943,Z943⟩,⟨(R u71 Z2013 71),(R Z7590 u28 28),(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u57 Z3021 57),Z4582⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z5040,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R (R u90 Z1339 90) u94 94) u122 122),Z6772,(R (R (R u90 Z1339 90) u94 94) u122 122),(R (R (R u90 Z1339 90) u94 94) u122 122)⟩,Z2242,Z3531⟩,⟨⟨(R u80 (R u71 Z369 71) 80),(R Z5229 u93 93),(R u80 (R u71 Z369 71) 80),(R u80 (R u71 Z369 71) 80)⟩,⟨(R u65 Z1704 65),Z6921,(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R Z2452 u127 127),Z3792⟩,⟨⟨(R u7 Z722 7),(R Z5525 u93 93),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u116 Z1850 116),Z7258,(R u116 Z1850 116),(R u116 Z1850 116)⟩,(R u120 (R u116 Z2703 116) 120),Z4216⟩,⟨⟨(R u117 Z1056 117),Z5756,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z2067,(R Z7693 u28 28),Z2067,Z2067⟩,(R (R (R Z3093 u28 28) u52 52) u64 64),(R Z4644 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4926,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u7 Z1137 7),(R Z5817 u109 109),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2136,(R Z7760 u28 28),Z2136,Z2136⟩,Z3351⟩,⟨⟨Z267,(R (R Z5108 u84 84) u93 93),Z267,Z267⟩,⟨Z1389,(R Z6841 u28 28),Z1389,Z1389⟩,(R u12 Z2262 12),Z3642⟩,⟨⟨(R u90 Z483 90),(R Z5286 u109 109),(R u90 Z483 90),(R u90 Z483 90)⟩,⟨Z1757,Z7113,Z1757,Z1757⟩,(R u121 Z2535 121),Z3868⟩,⟨⟨(R u1 Z814 1),(R Z5566 u93 93),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1930,(R Z7357 u28 28),Z1930,Z1930⟩,(R u120 (R u117 Z2854 117) 120),Z4364⟩⟩,⟨⟨⟨Z35,(R Z4968 u93 93),Z35,Z35⟩,⟨(R u71 Z1174 71),Z6720,(R u71 Z1174 71),(R u71 Z1174 71)⟩,Z2194,Z3422⟩,⟨⟨(R u71 Z320 71),(R Z5146 u84 84),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u62 Z1510 62),Z6874,(R u62 Z1510 62),(R u62 Z1510 62)⟩,(R Z2294 u76 76),Z3708⟩,⟨⟨(R u12 Z555 12),Z5447,(R u12 Z555 12),(R u12 Z555 12)⟩,⟨Z1793,Z7155,Z1793,Z1793⟩,(R Z2586 u52 52),Z3947⟩,⟨⟨(R u90 Z899 90),Z5678,(R u90 Z899 90),(R u90 Z899 90)⟩,⟨(R u7 Z1984 7),Z7541,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u121 Z2956 121),Z4486⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5016,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u121 (R u90 Z1265 90) 121),Z6744,(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,Z2226,Z3491⟩,⟨⟨(R u7 Z338 7),Z5211,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u1 Z1666 1),Z6897,(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R u63 Z2404 63),Z3760⟩,⟨⟨(R (R Z678 u16 16) u46 46),(R Z5481 u109 109),(R (R Z678 u16 16) u46 46),(R (R Z678 u16 16) u46 46)⟩,⟨Z1823,Z7231,Z1823,Z1823⟩,(R u116 Z2647 116),(R Z4154 u84 84)⟩,⟨⟨(R Z968 u84 84),(R Z5726 u109 109),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u71 Z2021 71),(R Z7594 u28 28),(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u63 (R u57 Z3031 57) 63),(R Z4591 u109 109)⟩⟩,⟨⟨⟨(R u12 Z161 12),(R (R Z5059 u84 84) u93 93),(R u12 Z161 12),(R u12 Z161 12)⟩,⟨Z1358,Z6801,Z1358,Z1358⟩,(R u12 Z2246 12),Z3550⟩,⟨⟨(R u1 Z392 1),Z5253,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1720,Z6967,Z1720,Z1720⟩,(R (R Z2475 u46 46) u64 64),Z3824⟩,⟨⟨(R u80 (R u71 Z736 71) 80),(R Z5535 u93 93),(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨(R u116 Z1858 116),Z7267,(R u116 Z1858 116),(R u116 Z1858 116)⟩,(R u117 Z2757 117),Z4247⟩,⟨⟨Z1079,(R Z5766 u109 109),Z1079,Z1079⟩,⟨(R u120 Z2072 120),Z7713,(R u120 Z2072 120),(R u120 Z2072 120)⟩,(R u116 Z3117 116),Z4667⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4931,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u7 Z1145 7),(R Z5826 u109 109),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2160,Z7791,Z2160,Z2160⟩,Z3359⟩,⟨⟨Z285,(R Z5128 u84 84),Z285,Z285⟩,⟨Z1393,(R Z6847 u28 28),Z1393,Z1393⟩,Z2273,Z3649⟩,⟨⟨Z493,Z5296,Z493,Z493⟩,⟨Z1761,(R Z7130 u28 28),Z1761,Z1761⟩,(R u121 (R u117 Z2544 117) 121),Z3876⟩,⟨⟨(R u65 Z843 65),(R Z5575 u93 93),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1948 u46 46),Z7370,(R Z1948 u46 46),(R Z1948 u46 46)⟩,(R u120 (R u116 Z2911 116) 120),(R (R Z4391 u93 93) u109 109)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4974 u93 93),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1203 u32 32),Z6724,(R Z1203 u32 32),(R Z1203 u32 32)⟩,Z2204,Z3430⟩,⟨⟨(R u71 Z325 71),(R Z5155 u84 84),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u63 Z1571 63),Z6884,(R u63 Z1571 63),(R u63 Z1571 63)⟩,(R (R Z2318 u46 46) u61 61),Z3716⟩,⟨⟨Z599,Z5457,Z599,Z599⟩,⟨Z1803,Z7167,Z1803,Z1803⟩,Z2613,Z4074⟩,⟨⟨(R u90 Z910 90),Z5687,(R u90 Z910 90),(R u90 Z910 90)⟩,⟨(R u7 Z1992 7),Z7557,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u121 Z2963 121),Z4528⟩⟩,⟨⟨⟨Z88,Z5023,Z88,Z88⟩,⟨(R u121 Z1277 121),(R Z6754 u28 28),(R u121 Z1277 121),(R u121 Z1277 121)⟩,Z2234,Z3503⟩,⟨⟨(R u71 Z361 71),Z5216,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u65 Z1689 65),Z6903,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u63 Z2411 63),Z3776⟩,⟨⟨(R u80 Z689 80),Z5488,(R u80 Z689 80),(R u80 Z689 80)⟩,⟨Z1831,Z7244,Z1831,Z1831⟩,Z2656,(R Z4166 u84 84)⟩,⟨⟨Z976,Z5733,Z976,Z976⟩,⟨Z2041,Z7607,Z2041,Z2041⟩,(R u121 Z3047 121),Z4615⟩⟩,⟨⟨⟨(R Z190 u84 84),(R (R Z5065 u84 84) u109 109),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R Z1365 u28 28),Z6810,(R Z1365 u28 28),(R Z1365 u28 28)⟩,Z2250,Z3579⟩,⟨⟨(R u65 Z421 65),(R Z5260 u109 109),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1729,(R Z6996 u28 28),Z1729,Z1729⟩,(R u110 Z2481 110),Z3835⟩,⟨⟨(R u71 Z745 71),(R Z5544 u93 93),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u116 Z1863 116),Z7273,(R u116 Z1863 116),(R u116 Z1863 116)⟩,(R (R (R u117 Z2766 117) u118 118) u125 125),Z4328⟩,⟨⟨Z1098,Z5774,Z1098,Z1098⟩,⟨Z2078,(R Z7737 u28 28),Z2078,Z2078⟩,(R (R u62 (R (R Z3194 u46 46) u61 61) 62) u64 64),Z4704⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4911 u84 84),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R Z1124 u94 94) u118 118),(R Z5794 u109 109),(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨(R u57 Z2095 57),(R Z7747 u28 28),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3318⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5091 u84 84),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1375,Z6825,Z1375,Z1375⟩,(R u12 Z2255 12),Z3596⟩,⟨⟨(R u65 Z430 65),Z5270,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1740,(R Z7043 u28 28),Z1740,Z1740⟩,(R u80 Z2489 80),Z3859⟩,⟨⟨(R u96 (R u80 Z787 80) 96),(R Z5553 u93 93),(R u96 (R u80 Z787 80) 96),(R u96 (R u80 Z787 80) 96)⟩,⟨(R Z1894 u53 53),Z7308,(R Z1894 u53 53),(R Z1894 u53 53)⟩,(R u62 Z2789 62),Z4342⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4955,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u71 Z1161 71),Z5855,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u110 Z2169 110),Z7809,(R u110 Z2169 110),(R u110 Z2169 110)⟩,Z3380⟩,⟨⟨Z296,(R Z5136 u84 84),Z296,Z296⟩,⟨Z1461,Z6856,Z1461,Z1461⟩,Z2282,Z3670⟩,⟨⟨(R Z540 u76 76),(R (R Z5423 u93 93) u109 109),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1771,Z7146,Z1771,Z1771⟩,Z2560,Z3881⟩,⟨⟨(R u65 Z853 65),Z5663,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1957,Z7501,Z1957,Z1957⟩,(R u57 Z2939 57),(R Z4414 u93 93)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4995,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u120 (R u96 Z1217 96) 120),Z6735,(R u120 (R u96 Z1217 96) 120),(R u120 (R u96 Z1217 96) 120)⟩,Z2219,Z3447⟩,⟨⟨(R u71 Z330 71),(R (R Z5166 u84 84) u109 109),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u96 Z1637 96),Z6890,(R u96 Z1637 96),(R u96 Z1637 96)⟩,(R u126 (R u110 Z2390 110) 126),Z3739⟩,⟨⟨Z625,Z5466,Z625,Z625⟩,⟨Z1815,Z7185,Z1815,Z1815⟩,(R Z2637 u52 52),(R Z4130 u84 84)⟩,⟨⟨Z938,Z5710,Z938,Z938⟩,⟨(R u71 Z2007 71),Z7584,(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z3018,Z4562⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z5034 u109 109),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),Z6760,(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,Z2239,Z3521⟩,⟨⟨(R u71 Z366 71),(R Z5226 u93 93),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u65 Z1700 65),Z6912,(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R Z2449 u109 109),Z3786⟩,⟨⟨(R u7 Z716 7),Z5501,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u116 Z1847 116),(R Z7252 u28 28),(R u116 Z1847 116),(R u116 Z1847 116)⟩,(R u120 (R u116 Z2697 116) 120),Z4196⟩,⟨⟨(R Z1046 u53 53),(R Z5753 u109 109),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z2057,Z7627,Z2057,Z2057⟩,(R Z3069 u127 127),(R Z4641 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4919 u84 84),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1129,Z5802,Z1129,Z1129⟩,⟨(R u121 Z2123 121),(R Z7753 u28 28),(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3337⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z5104 u84 84) u93 93),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1385,Z6834,Z1385,Z1385⟩,Z2259,Z3632⟩,⟨⟨(R u12 Z453 12),Z5279,(R u12 Z453 12),(R u12 Z453 12)⟩,⟨Z1751,Z7099,Z1751,Z1751⟩,(R u80 Z2498 80),Z3863⟩,⟨⟨(R u96 (R u80 Z804 80) 96),(R (R Z5560 u93 93) u109 109),(R u96 (R u80 Z804 80) 96),(R u96 (R u80 Z804 80) 96)⟩,⟨Z1924,(R Z7322 u28 28),Z1924,Z1924⟩,(R u63 Z2842 63),Z4348⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4961,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u71 Z1169 71),Z6713,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u110 Z2180 110),Z7827,(R u110 Z2180 110),(R u110 Z2180 110)⟩,Z3386⟩,⟨⟨(R u7 Z317 7),(R Z5141 u84 84),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1472 u61 61),Z6864,(R Z1472 u61 61),(R Z1472 u61 61)⟩,(R Z2291 u76 76),Z3691⟩,⟨⟨Z545,Z5443,Z545,Z545⟩,⟨Z1789,Z7151,Z1789,Z1789⟩,(R Z2582 u52 52),Z3885⟩,⟨⟨Z877,Z5670,Z877,Z877⟩,⟨(R Z1973 u118 118),Z7515,(R Z1973 u118 118),(R Z1973 u118 118)⟩,(R u57 Z2947 57),Z4474⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5007,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u120 (R u96 Z1228 96) 120),Z6740,(R u120 (R u96 Z1228 96) 120),(R u120 (R u96 Z1228 96) 120)⟩,Z2223,Z3454⟩,⟨⟨Z334,(R Z5181 u84 84),Z334,Z334⟩,⟨(R (R u96 (R Z1654 u94 94) 96) u128 128),Z6894,(R (R u96 (R Z1654 u94 94) 96) u128 128),(R (R u96 (R Z1654 u94 94) 96) u128 128)⟩,(R u110 (R Z2396 u109 109) 110),Z3757⟩,⟨⟨Z657,(R Z5473 u109 109),Z657,Z657⟩,⟨Z1819,Z7220,Z1819,Z1819⟩,(R u116 Z2644 116),(R Z4142 u84 84)⟩,⟨⟨(R Z964 u84 84),Z5719,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u71 Z2016 71),(R Z7591 u28 28),(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u57 Z3022 57),Z4583⟩⟩,⟨⟨⟨(R u12 Z156 12),Z5042,(R u12 Z156 12),(R u12 Z156 12)⟩,⟨(R (R (R u90 Z1340 90) u94 94) u122 122),Z6775,(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R (R u90 Z1340 90) u94 94) u122 122)⟩,Z2243,Z3545⟩,⟨⟨(R u71 Z370 71),(R Z5230 u93 93),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1706,Z6950,Z1706,Z1706⟩,(R (R Z2453 u109 109) u127 127),Z3818⟩,⟨⟨(R u7 Z723 7),(R Z5530 u93 93),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u116 Z1852 116),Z7261,(R u116 Z1852 116),(R u116 Z1852 116)⟩,(R u120 (R u116 Z2704 116) 120),(R Z4224 u109 109)⟩,⟨⟨(R Z1070 u93 93),Z5759,(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u120 Z2068 120),Z7701,(R u120 Z2068 120),(R u120 Z2068 120)⟩,(R (R Z3094 u28 28) u64 64),Z4650⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4927,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u7 Z1139 7),(R Z5818 u109 109),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2145,(R Z7763 u28 28),Z2145,Z2145⟩,Z3352⟩,⟨⟨Z268,(R (R Z5109 u84 84) u93 93),Z268,Z268⟩,⟨Z1390,(R Z6843 u28 28),Z1390,Z1390⟩,Z2269,Z3644⟩,⟨⟨(R u90 Z485 90),(R Z5287 u109 109),(R u90 Z485 90),(R u90 Z485 90)⟩,⟨Z1758,Z7121,Z1758,Z1758⟩,(R u121 (R u117 Z2538 117) 121),Z3873⟩,⟨⟨(R u1 Z817 1),(R Z5567 u93 93),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1931,(R Z7358 u28 28),Z1931,Z1931⟩,(R u120 (R u117 Z2855 117) 120),(R Z4380 u93 93)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4969 u93 93),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u71 Z1175 71),(R Z6721 u28 28),(R u71 Z1175 71),(R u71 Z1175 71)⟩,Z2196,Z3425⟩,⟨⟨(R u71 Z321 71),(R (R Z5149 u84 84) u109 109),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u62 Z1520 62),Z6875,(R u62 Z1520 62),(R u62 Z1520 62)⟩,Z2308,Z3710⟩,⟨⟨(R u12 Z561 12),Z5448,(R u12 Z561 12),(R u12 Z561 12)⟩,⟨Z1797,Z7158,Z1797,Z1797⟩,(R u116 Z2590 116),(R Z4052 u84 84)⟩,⟨⟨(R u90 Z907 90),(R Z5680 u109 109),(R u90 Z907 90),(R u90 Z907 90)⟩,⟨(R u7 Z1986 7),Z7542,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u121 Z2957 121),Z4494⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5019,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u121 (R u90 Z1270 90) 121),Z6745,(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,Z2228,Z3498⟩,⟨⟨(R u7 Z340 7),Z5212,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u1 Z1672 1),Z6898,(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u63 Z2407 63),Z3762⟩,⟨⟨(R u80 Z679 80),(R Z5482 u109 109),(R u80 Z679 80),(R u80 Z679 80)⟩,⟨Z1825,Z7233,Z1825,Z1825⟩,(R u116 Z2649 116),(R (R Z4158 u84 84) u109 109)⟩,⟨⟨Z969,(R Z5727 u109 109),Z969,Z969⟩,⟨(R u71 Z2022 71),(R Z7596 u28 28),(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u57 Z3032 57),Z4594⟩⟩,⟨⟨⟨Z164,(R Z5061 u84 84),Z164,Z164⟩,⟨Z1361,Z6802,Z1361,Z1361⟩,Z2247,Z3572⟩,⟨⟨(R u1 Z398 1),Z5256,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1723,Z6983,Z1723,Z1723⟩,(R (R (R Z2477 u16 16) u46 46) u64 64),Z3825⟩,⟨⟨(R u80 (R u71 Z739 71) 80),(R Z5536 u93 93),(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨Z1859,Z7268,Z1859,Z1859⟩,(R u117 Z2758 117),Z4248⟩,⟨⟨Z1082,Z5768,Z1082,Z1082⟩,⟨(R u120 Z2073 120),Z7714,(R u120 Z2073 120),(R u120 Z2073 120)⟩,(R (R Z3120 u122 122) u128 128),Z4668⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4932,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u7 Z1146 7),(R Z5830 u109 109),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2161 u46 46),Z7798,(R Z2161 u46 46),(R Z2161 u46 46)⟩,Z3372⟩,⟨⟨Z287,(R Z5129 u84 84),Z287,Z287⟩,⟨(R u96 (R u90 Z1421 90) 96),Z6848,(R u96 (R u90 Z1421 90) 96),(R u96 (R u90 Z1421 90) 96)⟩,Z2274,Z3651⟩,⟨⟨(R u12 Z499 12),Z5298,(R u12 Z499 12),(R u12 Z499 12)⟩,⟨Z1762,(R Z7132 u28 28),Z1762,Z1762⟩,(R u121 Z2547 121),Z3877⟩,⟨⟨(R u65 Z845 65),(R Z5579 u93 93),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1951,Z7489,Z1951,Z1951⟩,(R u120 (R u116 Z2923 116) 120),(R (R Z4392 u93 93) u109 109)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4977 u93 93),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1205 u56 56),Z6726,(R Z1205 u56 56),(R Z1205 u56 56)⟩,Z2207,Z3434⟩,⟨⟨(R u71 Z326 71),(R (R Z5157 u84 84) u109 109),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R Z1574 u32 32),Z6885,(R Z1574 u32 32),(R Z1574 u32 32)⟩,(R (R Z2319 u46 46) u61 61),Z3719⟩,⟨⟨Z609,Z5458,Z609,Z609⟩,⟨Z1805,Z7174,Z1805,Z1805⟩,Z2632,(R Z4092 u109 109)⟩,⟨⟨(R Z913 u84 84),Z5691,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u7 Z1993 7),(R Z7568 u28 28),(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R (R (R u121 Z2964 121) u122 122) u125 125),Z4532⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z5024,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u90 Z1316 90),Z6755,(R u90 Z1316 90),(R u90 Z1316 90)⟩,Z2235,Z3505⟩,⟨⟨(R u80 (R u71 Z362 71) 80),Z5220,(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨(R u65 Z1692 65),Z6904,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u63 Z2413 63),Z3778⟩,⟨⟨(R u110 (R u80 Z691 80) 110),Z5489,(R u110 (R u80 Z691 80) 110),(R u110 (R u80 Z691 80) 110)⟩,⟨Z1833,Z7245,Z1833,Z1833⟩,Z2658,(R Z4168 u84 84)⟩,⟨⟨Z982,Z5736,Z982,Z982⟩,⟨Z2045,Z7608,Z2045,Z2045⟩,(R u121 Z3048 121),(R Z4624 u109 109)⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),(R Z5067 u84 84),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨Z1369,Z6811,Z1369,Z1369⟩,(R u12 Z2251 12),Z3589⟩,⟨⟨(R u65 Z422 65),Z5261,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1732,Z7003,Z1732,Z1732⟩,(R u110 Z2482 110),Z3837⟩,⟨⟨(R u71 Z746 71),(R Z5545 u93 93),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u116 Z1864 116),Z7274,(R u116 Z1864 116),(R u116 Z1864 116)⟩,(R (R (R u117 Z2767 117) u118 118) u125 125),Z4330⟩,⟨⟨Z1103,Z5777,Z1103,Z1103⟩,⟨Z2083,(R Z7741 u28 28),Z2083,Z2083⟩,(R u63 Z3231 63),(R Z4904 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4913 u84 84) u109 109),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R Z1126 u94 94) u118 118),Z5796,(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R u121 Z2112 121),(R Z7749 u28 28),(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z3321⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5095 u84 84),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1376,(R Z6829 u28 28),Z1376,Z1376⟩,Z2256,Z3611⟩,⟨⟨(R u65 Z431 65),Z5271,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1744,Z7044,Z1744,Z1744⟩,(R u110 Z2491 110),Z3860⟩,⟨⟨(R u96 (R u80 Z794 80) 96),(R Z5554 u93 93),(R u96 (R u80 Z794 80) 96),(R u96 (R u80 Z794 80) 96)⟩,⟨(R Z1897 u53 53),Z7309,(R Z1897 u53 53),(R Z1897 u53 53)⟩,(R u62 Z2790 62),Z4344⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4958 u109 109),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u71 Z1163 71),Z5957,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u110 Z2173 110),Z7812,(R u110 Z2173 110),(R u110 Z2173 110)⟩,Z3382⟩,⟨⟨Z298,(R Z5138 u84 84),Z298,Z298⟩,⟨(R Z1469 u61 61),Z6858,(R Z1469 u61 61),(R Z1469 u61 61)⟩,Z2285,Z3672⟩,⟨⟨(R Z541 u76 76),(R Z5424 u93 93),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨Z1773,Z7147,Z1773,Z1773⟩,Z2566,Z3882⟩,⟨⟨(R u65 Z854 65),(R Z5664 u109 109),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u110 Z1959 110),Z7503,(R u110 Z1959 110),(R u110 Z1959 110)⟩,(R u57 Z2940 57),(R Z4415 u93 93)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4996,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u96 Z1222 96),Z6737,(R u96 Z1222 96),(R u96 Z1222 96)⟩,Z2220,Z3449⟩,⟨⟨(R u71 Z331 71),(R (R Z5170 u84 84) u109 109),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u96 (R u80 Z1638 80) 96),(R Z6891 u28 28),(R u96 (R u80 Z1638 80) 96),(R u96 (R u80 Z1638 80) 96)⟩,(R u126 (R u110 Z2391 110) 126),Z3741⟩,⟨⟨(R Z646 u93 93),Z5467,(R Z646 u93 93),(R Z646 u93 93)⟩,⟨Z1816,Z7203,Z1816,Z1816⟩,(R u116 Z2640 116),(R Z4131 u84 84)⟩,⟨⟨Z940,Z5711,Z940,Z940⟩,⟨(R u71 Z2010 71),(R Z7588 u28 28),(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R u63 (R u57 Z3019 57) 63),Z4564⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z5036,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),Z6761,(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,Z2240,Z3522⟩,⟨⟨(R u71 Z367 71),(R (R Z5227 u93 93) u109 109),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u65 Z1701 65),Z6918,(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R (R Z2450 u109 109) u127 127),Z3787⟩,⟨⟨(R u7 Z719 7),(R Z5522 u93 93),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1848,(R Z7253 u28 28),Z1848,Z1848⟩,(R u120 (R u116 Z2698 116) 120),(R Z4200 u93 93)⟩,⟨⟨(R Z1049 u53 53),Z5754,(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨Z2061,Z7639,Z2061,Z2061⟩,Z3071,(R Z4642 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4922,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u7 Z1132 7),Z5805,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 Z2125 121),(R Z7754 u28 28),(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3339⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z5105 u84 84) u93 93),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1386,Z6835,Z1386,Z1386⟩,(R u12 Z2260 12),Z3633⟩,⟨⟨(R u90 Z472 90),Z5283,(R u90 Z472 90),(R u90 Z472 90)⟩,⟨Z1752,Z7100,Z1752,Z1752⟩,Z2507,Z3864⟩,⟨⟨(R u80 (R Z806 u76 76) 80),(R (R Z5561 u93 93) u109 109),(R u80 (R Z806 u76 76) 80),(R u80 (R Z806 u76 76) 80)⟩,⟨Z1925,(R Z7333 u28 28),Z1925,Z1925⟩,(R (R Z2848 u53 53) u56 56),Z4362⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4964,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u71 Z1171 71),Z6715,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2186 u122 122),Z7837,(R Z2186 u122 122),(R Z2186 u122 122)⟩,Z3388⟩,⟨⟨(R u71 Z318 71),(R Z5142 u84 84),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R Z1473 u61 61),Z6865,(R Z1473 u61 61),(R Z1473 u61 61)⟩,(R Z2292 u76 76),Z3696⟩,⟨⟨(R u12 Z548 12),Z5444,(R u12 Z548 12),(R u12 Z548 12)⟩,⟨Z1790,Z7153,Z1790,Z1790⟩,(R Z2584 u52 52),Z3886⟩,⟨⟨(R Z885 u26 26),(R Z5672 u109 109),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨Z1977,Z7518,Z1977,Z1977⟩,(R (R u57 Z2948 57) u61 61),Z4478⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5010,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1235,Z6741,Z1235,Z1235⟩,Z2224,Z3456⟩,⟨⟨(R u7 Z335 7),(R Z5208 u93 93),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1659,Z6895,Z1659,Z1659⟩,Z2401,Z3758⟩,⟨⟨(R (R Z675 u16 16) u46 46),Z5475,(R (R Z675 u16 16) u46 46),(R (R Z675 u16 16) u46 46)⟩,⟨Z1820,Z7223,Z1820,Z1820⟩,(R u116 Z2645 116),(R Z4146 u84 84)⟩,⟨⟨(R Z966 u84 84),Z5720,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u71 Z2018 71),(R Z7592 u28 28),(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u63 (R u57 Z3029 57) 63),Z4584⟩⟩,⟨⟨⟨(R u12 Z158 12),Z5045,(R u12 Z158 12),(R u12 Z158 12)⟩,⟨Z1341,Z6794,Z1341,Z1341⟩,Z2244,Z3546⟩,⟨⟨Z387,(R Z5233 u93 93),Z387,Z387⟩,⟨Z1712,(R Z6961 u28 28),Z1712,Z1712⟩,Z2454,Z3821⟩,⟨⟨(R u7 Z725 7),(R Z5533 u93 93),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u116 Z1854 116),Z7262,(R u116 Z1854 116),(R u116 Z1854 116)⟩,(R u120 (R u116 Z2709 116) 120),Z4226⟩,⟨⟨Z1076,(R Z5761 u109 109),Z1076,Z1076⟩,⟨Z2069,Z7707,Z2069,Z2069⟩,(R (R (R Z3097 u28 28) u52 52) u64 64),Z4654⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4929 u109 109),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u7 Z1141 7),(R Z5821 u109 109),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2157 u46 46),Z7769,(R Z2157 u46 46),(R Z2157 u46 46)⟩,Z3353⟩,⟨⟨Z269,(R (R Z5113 u84 84) u93 93),Z269,Z269⟩,⟨Z1391,(R Z6844 u28 28),Z1391,Z1391⟩,Z2270,Z3645⟩,⟨⟨(R u90 Z486 90),(R Z5290 u109 109),(R u90 Z486 90),(R u90 Z486 90)⟩,⟨Z1759,Z7123,Z1759,Z1759⟩,(R u121 Z2541 121),Z3874⟩,⟨⟨(R u1 Z823 1),(R Z5570 u93 93),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1936,(R Z7359 u28 28),Z1936,Z1936⟩,(R u120 Z2858 120),(R Z4384 u93 93)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4971 u93 93) u109 109),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1182,Z6722,Z1182,Z1182⟩,Z2198,Z3427⟩,⟨⟨(R u71 Z322 71),(R Z5150 u84 84),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1553,Z6878,Z1553,Z1553⟩,Z2310,Z3712⟩,⟨⟨(R (R (R u12 Z569 12) u16 16) u28 28),Z5452,(R (R (R u12 Z569 12) u16 16) u28 28),(R (R (R u12 Z569 12) u16 16) u28 28)⟩,⟨Z1799,Z7163,Z1799,Z1799⟩,(R u116 Z2602 116),Z4056⟩,⟨⟨(R u90 Z908 90),(R Z5681 u109 109),(R u90 Z908 90),(R u90 Z908 90)⟩,⟨(R u7 Z1987 7),Z7547,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u121 Z2961 121),Z4506⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5021 u109 109),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u121 (R u90 Z1271 90) 121),Z6747,(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,Z2230,Z3500⟩,⟨⟨(R u7 Z341 7),(R Z5214 u109 109),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u1 Z1674 1),Z6900,(R u1 Z1674 1),(R u1 Z1674 1)⟩,Z2408,Z3763⟩,⟨⟨(R u80 Z680 80),(R Z5483 u109 109),(R u80 Z680 80),(R u80 Z680 80)⟩,⟨Z1827,Z7241,Z1827,Z1827⟩,Z2651,(R (R Z4160 u84 84) u109 109)⟩,⟨⟨Z971,(R Z5730 u109 109),Z971,Z971⟩,⟨(R u71 Z2023 71),Z7601,(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u57 Z3033 57),Z4602⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R Z5062 u84 84),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R Z1363 u28 28),(R Z6808 u28 28),(R Z1363 u28 28),(R Z1363 u28 28)⟩,Z2248,Z3574⟩,⟨⟨(R u65 Z415 65),Z5258,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1724,(R Z6993 u28 28),Z1724,Z1724⟩,(R (R (R Z2478 u16 16) u46 46) u64 64),Z3830⟩,⟨⟨(R u80 (R u71 Z740 71) 80),(R Z5537 u93 93),(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨(R u116 Z1860 116),Z7269,(R u116 Z1860 116),(R u116 Z1860 116)⟩,(R u117 Z2761 117),(R Z4316 u93 93)⟩,⟨⟨Z1088,Z5769,Z1088,Z1088⟩,⟨(R u120 Z2075 120),Z7723,(R u120 Z2075 120),(R u120 Z2075 120)⟩,(R u62 Z3188 62),Z4674⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4935,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u7 Z1148 7),Z5838,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2162 u46 46),Z7799,(R Z2162 u46 46),(R Z2162 u46 46)⟩,Z3373⟩,⟨⟨Z289,(R (R Z5130 u84 84) u109 109),Z289,Z289⟩,⟨(R u90 Z1424 90),Z6849,(R u90 Z1424 90),(R u90 Z1424 90)⟩,Z2276,Z3663⟩,⟨⟨(R u12 Z503 12),Z5301,(R u12 Z503 12),(R u12 Z503 12)⟩,⟨Z1763,(R Z7133 u28 28),Z1763,Z1763⟩,(R u121 Z2548 121),Z3878⟩,⟨⟨(R u65 Z847 65),Z5653,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u110 Z1952 110),(R Z7491 u28 28),(R u110 Z1952 110),(R u110 Z1952 110)⟩,(R (R u120 (R Z2928 u118 118) 120) u128 128),(R Z4396 u93 93)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4991,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z1206 u32 32) u56 56),Z6727,(R (R Z1206 u32 32) u56 56),(R (R Z1206 u32 32) u56 56)⟩,Z2212,Z3441⟩,⟨⟨(R u71 Z327 71),(R Z5159 u84 84),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u96 Z1584 96),Z6887,(R u96 Z1584 96),(R u96 Z1584 96)⟩,(R (R Z2320 u46 46) u61 61),Z3733⟩,⟨⟨Z615,Z5459,Z615,Z615⟩,⟨Z1808,(R Z7178 u28 28),Z1808,Z1808⟩,Z2633,Z4100⟩,⟨⟨Z917,Z5696,Z917,Z917⟩,⟨(R u7 Z1995 7),Z7574,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u62 (R u57 Z2966 57) 62),Z4547⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z5027,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u90 Z1317 90),Z6756,(R u90 Z1317 90),(R u90 Z1317 90)⟩,Z2236,Z3506⟩,⟨⟨(R u71 Z363 71),(R Z5223 u93 93),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u65 Z1694 65),Z6906,(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2423,Z3780⟩,⟨⟨(R u110 (R u80 Z693 80) 110),Z5492,(R u110 (R u80 Z693 80) 110),(R u110 (R u80 Z693 80) 110)⟩,⟨Z1836,(R Z7248 u28 28),Z1836,Z1836⟩,Z2659,(R Z4170 u84 84)⟩,⟨⟨(R (R Z992 u28 28) u52 52),Z5738,(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨Z2052,Z7613,Z2052,Z2052⟩,(R u121 Z3058 121),(R Z4627 u109 109)⟩⟩,⟨⟨⟨Z194,(R Z5071 u84 84),Z194,Z194⟩,⟨Z1370,Z6813,Z1370,Z1370⟩,(R u12 Z2252 12),Z3591⟩,⟨⟨(R u65 Z424 65),Z5263,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1734,Z7011,Z1734,Z1734⟩,(R u110 (R u80 Z2484 80) 110),Z3840⟩,⟨⟨(R u71 Z748 71),(R Z5546 u93 93),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1866,Z7275,Z1866,Z1866⟩,(R (R (R u117 Z2769 117) u118 118) u125 125),Z4332⟩,⟨⟨Z1108,Z5781,Z1108,Z1108⟩,⟨(R u57 Z2086 57),(R Z7742 u28 28),(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R Z4907 u84 84) u93 93)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23010 ok23010)
