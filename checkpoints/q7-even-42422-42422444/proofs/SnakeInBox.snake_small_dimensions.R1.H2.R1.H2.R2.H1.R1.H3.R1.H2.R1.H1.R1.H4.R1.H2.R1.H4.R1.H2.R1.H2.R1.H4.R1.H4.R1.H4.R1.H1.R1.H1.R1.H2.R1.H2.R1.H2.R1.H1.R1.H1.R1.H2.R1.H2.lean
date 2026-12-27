import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s37833 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3522875) (lf 7453340366678639755276) (lf 90117)) (node (lf 15369281699) (lf 1053962168632688730) (lf 15369281699) (lf 15369281699)) (node (lf 125908377247941) (lf 119852807815208) (lf 125908377247941) (lf 125908377247941)) (node (lf 61029808365607) (lf 9150566950839874437184) (lf 61029808365607) (lf 61029808365607))) (node (node (lf 79791760605864921497911300) (lf 3408231) (lf 7674593214670058078230) (lf 79791760605864921497911300)) (node (lf 97318390292645) (lf 954865381221548056) (lf 97318390292645) (lf 97318390292645)) (node (lf 130305886822541) (lf 8412580083304722071596) (lf 130305886822541) (lf 130305886822541)) (node (lf 16175177933) (lf 131955086458966) (lf 16175177933) (lf 16175177933))) (node (node (lf 11879456909) (lf 125353386082328) (lf 882806693040783396) (lf 11879456909)) (node (lf 3959873587) (lf 112162401124406) (lf 3959873587) (lf 3959873587)) (node (lf 14295916741) (lf 8265006136212335362102) (lf 14295916741) (lf 14295916741)) (node (lf 958565) (lf 101165405528090) (lf 958565) (lf 958565))) (node (node (lf 8043618172539944263818) (lf 112162669420602) (lf 7674728336952530599984) (lf 8043618172539944263818)) (node (lf 104466155454618) (lf 136349911810134) (lf 104466155454618) (lf 104466155454618)) (node (lf 53332690034767) (lf 1080966172667084858) (lf 53332690034767) (lf 53332690034767)) (node (lf 3195149) (lf 7305703361494888349704) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1204359) (lf 3342661) (lf 6272631656766815633428) (lf 1204359)) (node (lf 88859811120685952352403462) (lf 1080992562758418538) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 56630151012419) (lf 1053958868151468072) (lf 56630151012419) (lf 56630151012419)) (node (lf 15503777959) (lf 123158993305672) (lf 15503777959) (lf 15503777959))) (node (node (lf 1155085) (lf 3408241) (lf 1071957876451164182) (lf 1155085)) (node (lf 3288719403) (lf 126450682888216) (lf 3288719403) (lf 3288719403)) (node (lf 7449731143) (lf 1008918478260535340) (lf 7449731143) (lf 7449731143)) (node (lf 132507192090855) (lf 1080992567120494698) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 12013707411) (lf 126454307012619) (lf 7305703377987562766374) (lf 12013707411)) (node (lf 101167016476820) (lf 1008908581582143546) (lf 101167016476820) (lf 101167016476820)) (node (lf 65426780905495) (lf 1008918478931623990) (lf 65426780905495) (lf 65426780905495)) (node (lf 206716307161204) (lf 828739306377019400) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 6375596055) (lf 1053947875249963072) (lf 1071964475802632260) (lf 6375596055)) (node (lf 106115691405495) (lf 1080992563899269226) (lf 106115691405495) (lf 106115691405495)) (node (lf 193520556818524) (lf 1008908577555529786) (lf 193520556818524) (lf 193520556818524)) (node (lf 3211543) (lf 8781532959386884407304) (lf 3211543) (lf 3211543)))) (node (node (node (lf 2483134469) (lf 3211601) (lf 7674638249566820237332) (lf 2483134469)) (node (lf 32438747504683) (lf 131951865233432) (lf 32438747504683) (lf 32438747504683)) (node (lf 1477224663142137864) (lf 1080992560946429992) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 16644964580) (lf 131948912230472) (lf 16644964580) (lf 16644964580))) (node (node (lf 253969) (lf 3473785) (lf 828753601236353050) (lf 253969)) (node (lf 16040452267) (lf 1080992560946429976) (lf 16040452267) (lf 16040452267)) (node (lf 12396644407632502259728) (lf 8265123224305089069100) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 62129856716849) (lf 9150621005030519259220) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 14295408773) (lf 128652189450280) (lf 8191246172719034187814) (lf 14295408773)) (node (lf 135802102669479) (lf 13691486280) (lf 135802102669479) (lf 135802102669479)) (node (lf 104576584825608357357961290) (lf 8265123229802647207990) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 1941725) (lf 8781316786604770230280) (lf 1941725) (lf 1941725))) (node (node (lf 15100780689) (lf 136348770959432) (lf 8191246189211708604484) (lf 15100780689)) (node (lf 1441187619047702576) (lf 112162400288808) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 7181475939) (lf 9150666026733141884986) (lf 7181475939) (lf 7181475939)) (node (lf 3227943) (lf 7010429357724455305228) (lf 3227943) (lf 3227943)))) (node (node (node (lf 73735) (lf 3473755) (lf 8781559987581718446100) (lf 73735)) (node (lf 8633913991695749628042) (lf 136347495235608) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 8634058124478159274122) (lf 837764093523214380) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1071986469458690218) (lf 1080990361923141704) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 1302663) (lf 102263909990407) (lf 6272640672762163413028) (lf 1302663)) (node (lf 91882494649641645491191824) (lf 837764099160358956) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 5839167571) (lf 9150666019036560490540) (lf 5839167571) (lf 5839167571)) (node (lf 974947) (lf 9150666044325327929434) (lf 974947) (lf 974947))) (node (node (lf 13745439023113) (lf 1116987274648551468) (lf 7453376411968333201450) (lf 13745439023113)) (node (lf 16711688377) (lf 128656551936106) (lf 16711688377) (lf 16711688377)) (node (lf 6510321755) (lf 864793387868880954) (lf 6510321755) (lf 6510321755)) (node (lf 3260675) (lf 7231862342004387381256) (lf 3260675) (lf 3260675))) (node (node (lf 11476967587) (lf 981901276328181844) (lf 11476967587) (lf 11476967587)) (node (lf 14161584323) (lf 1035930175722176552) (lf 14161584323) (lf 14161584323)) (node (lf 13134604257418382426180) (lf 1117004870659801152) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3391789) (lf 828747003226963980) (lf 3391789) (lf 3391789))))) (node (node (node (node (lf 155659) (lf 3309887) (lf 7453376395475658784780) (lf 155659)) (node (lf 1026915284114751620) (lf 1026943869671735392) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1026937276964839618) (lf 131948912115752) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 65427854647335) (lf 8855446067257749012544) (lf 65427854647335) (lf 65427854647335))) (node (node (lf 79174032212100) (lf 3359083) (lf 7453250300183650320406) (lf 79174032212100)) (node (lf 130303739125925) (lf 1053944574500093976) (lf 130303739125925) (lf 130303739125925)) (node (lf 8707854109071898132620) (lf 112161729347628) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 15906480301) (lf 1035947774753685594) (lf 15906480301) (lf 15906480301))) (node (node (lf 14026940553) (lf 10470121512) (lf 1071957877390688292) (lf 14026940553)) (node (lf 1466515) (lf 1008906382558887990) (lf 1466515) (lf 1466515)) (node (lf 117112149942421) (lf 112162400436278) (lf 117112149942421) (lf 117112149942421)) (node (lf 8121147479) (lf 792724802137096230) (lf 8121147479) (lf 8121147479))) (node (node (lf 10537361549) (lf 1008908580441292858) (lf 7674755358550294872112) (lf 10537361549)) (node (lf 4362575931) (lf 1053962170041974874) (lf 4362575931) (lf 4362575931)) (node (lf 12913153249393756454942) (lf 1008918479200059450) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3326221) (lf 882806691161735176) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1335435) (lf 3260743) (lf 7674584206371291693076) (lf 1335435)) (node (lf 1035923583015338118) (lf 1117024658312331376) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 98531217821735768226848774) (lf 125351037157416) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 135805726941351) (lf 131955086458952) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 1206988890464952330) (lf 3539313) (lf 7453367393773962166294) (lf 1206988890464952330)) (node (lf 3154468903) (lf 116561923440664) (lf 3154468903) (lf 3154468903)) (node (lf 14966989007) (lf 1080976072298594348) (lf 14966989007) (lf 14966989007)) (node (lf 16175194343) (lf 1053958868151484500) (lf 16175194343) (lf 16175194343))) (node (node (lf 14161207443) (lf 100059182333963) (lf 882806693175001126) (lf 14161207443)) (node (lf 34638307680295) (lf 1116994972639232058) (lf 34638307680295) (lf 34638307680295)) (node (lf 16711950549) (lf 1117004869988712502) (lf 16711950549) (lf 16711950549)) (node (lf 2040055) (lf 7453115184498247565320) (lf 2040055) (lf 2040055))) (node (node (lf 1564831) (lf 116557292929096) (lf 1071965575314260038) (lf 1564831)) (node (lf 12953575607) (lf 837764092583575592) (lf 12953575607) (lf 12953575607)) (node (lf 15101321437) (lf 9150566947541339553850) (lf 15101321437) (lf 15101321437)) (node (lf 3326231) (lf 8781541966586139164680) (lf 3326231) (lf 3326231)))) (node (node (node (lf 4630814725) (lf 3391829) (lf 7305766418486741418004) (lf 4630814725)) (node (lf 90068884478223274941366282) (lf 102258474024984) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 12175328519692063694858) (lf 7084369473998944649260) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 109412288176133265261609034) (lf 1035947767908483144) (lf 109412288176133265261609034) (lf 109412288176133265261609034))) (node (node (lf 385031) (lf 3219847) (lf 7010528444612839030810) (lf 385031)) (node (lf 1450033) (lf 100066027552808) (lf 1450033) (lf 1450033)) (node (lf 123709085573325) (lf 9150566939844758159404) (lf 123709085573325) (lf 123709085573325)) (node (lf 16175194349) (lf 1053962166686400598) (lf 16175194349) (lf 16175194349))) (node (node (lf 30238650343447) (lf 837764098019508268) (lf 8191291208715307974694) (lf 30238650343447)) (node (lf 105015642742935) (lf 123155772080200) (lf 105015642742935) (lf 105015642742935)) (node (lf 122610379350171) (lf 9150566945342316298294) (lf 122610379350171) (lf 122610379350171)) (node (lf 16577716415) (lf 828744803935240200) (lf 16577716415) (lf 16577716415))) (node (node (lf 123155906789520) (lf 13691347030) (lf 8191264204709729747014) (lf 123155906789520)) (node (lf 12953575609) (lf 1026920777309929512) (lf 12953575609) (lf 12953575609)) (node (lf 6913024035) (lf 981890277923422272) (lf 6913024035) (lf 6913024035)) (node (lf 3375401) (lf 7674512144379207122956) (lf 3375401) (lf 3375401)))) (node (node (node (lf 1122439) (lf 3342687) (lf 7305604289999667413014) (lf 1122439)) (node (lf 26941055131661) (lf 981879282806915096) (lf 26941055131661) (lf 26941055131661)) (node (lf 114912724082829) (lf 8043618180232095678508) (lf 114912724082829) (lf 114912724082829)) (node (lf 1941613) (lf 1117024657037197384) (lf 1941613) (lf 1941613))) (node (node (lf 1695903) (lf 9060024344) (lf 7305658340891777351716) (lf 1695903)) (node (lf 132504104607919) (lf 954857689472204844) (lf 132504104607919) (lf 132504104607919)) (node (lf 14295916739) (lf 7822257256844736544822) (lf 14295916739) (lf 14295916739)) (node (lf 1007667) (lf 9150639028225121796196) (lf 1007667) (lf 1007667))) (node (node (lf 10404224882845061103626) (lf 100064618414134) (lf 8781559999676346351658) (lf 10404224882845061103626)) (node (lf 34638576050203) (lf 981901277469032532) (lf 34638576050203) (lf 34638576050203)) (node (lf 14832853205) (lf 8265006138411358617658) (lf 14832853205) (lf 14832853205)) (node (lf 3449251) (lf 828753600028393480) (lf 3449251) (lf 3449251))) (node (node (lf 12013854883) (lf 1053958870366240852) (lf 12013854883) (lf 12013854883)) (node (lf 15235342531) (lf 105557948629032) (lf 15235342531) (lf 15235342531)) (node (lf 13134604257418382180388) (lf 8412670166292385923136) (lf 13134604257418382180388) (lf 13134604257418382180388)) (node (lf 3211569) (lf 7453223273088327909388) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 548883) (lf 3440961) (lf 8781559983183671934988) (lf 548883)) (node (lf 30239724216359) (lf 1080989263955099748) (lf 30239724216359) (lf 30239724216359)) (node (lf 1026937276964839556) (lf 119860458373160) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 16040911075) (lf 9150611986836148224064) (lf 16040911075) (lf 16040911075))) (node (node (lf 106507) (lf 3506539) (lf 7453277321781414592534) (lf 106507)) (node (lf 130304007577741) (lf 1008911876090232856) (lf 130304007577741) (lf 130304007577741)) (node (lf 5436465227) (lf 1008900880974020652) (lf 5436465227) (lf 5436465227)) (node (lf 62129856929871) (lf 1026943874033811552) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 1204243) (lf 10470088776) (lf 7674737337554715590692) (lf 1204243)) (node (lf 12550824099) (lf 1080963976596946998) (lf 12550824099) (lf 12550824099)) (node (lf 121510330671253) (lf 1008906378532159542) (lf 121510330671253) (lf 121510330671253)) (node (lf 7986667575) (lf 882802292242808880) (lf 7986667575) (lf 7986667575))) (node (node (lf 14832345229) (lf 1053944576715079738) (lf 891817192172601406) (lf 14832345229)) (node (lf 35738356244535) (lf 1035951070067343456) (lf 35738356244535) (lf 35738356244535)) (node (lf 15101321435) (lf 954865381355978810) (lf 15101321435) (lf 15101321435)) (node (lf 3260687) (lf 999900281473581064) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1597603) (lf 3490121) (lf 7453232284685629177876) (lf 1597603)) (node (lf 26940786663461) (lf 105563585773592) (lf 26940786663461) (lf 26940786663461)) (node (lf 126457193447558) (lf 1053962166686400552) (lf 126457193447558) (lf 126457193447558)) (node (lf 16711999717) (lf 1008922871206674504) (lf 16711999717) (lf 16711999717))) (node (node (lf 95118293049477) (lf 3473779) (lf 7674755344256643710998) (lf 95118293049477)) (node (lf 7449468967) (lf 131955086458904) (lf 7449468967) (lf 7449468967)) (node (lf 16040714443) (lf 8265096202707324796972) (lf 16040714443) (lf 16040714443)) (node (lf 131407411994831) (lf 9150566961834990714964) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 1220629) (lf 9060286504) (lf 999900283486847014) (lf 1220629)) (node (lf 11437512784544503578646) (lf 105563585953856) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 2031828) (lf 8486457137089800208438) (lf 2031828) (lf 2031828)) (node (lf 1007675) (lf 6493920521460625080328) (lf 1007675) (lf 1007675))) (node (node (lf 14966579355) (lf 123154362794056) (lf 1071971072872398928) (lf 14966579355)) (node (lf 12819325103) (lf 954857684640038952) (lf 12819325103) (lf 12819325103)) (node (lf 1843423) (lf 8855446063959214129210) (lf 1843423) (lf 1843423)) (node (lf 3244315) (lf 8191291192222633558024) (lf 3244315) (lf 3244315)))) (node (node (node (lf 13221568645) (lf 3539285) (lf 7674728321559367811092) (lf 13221568645)) (node (lf 102815948431523) (lf 116553870016536) (lf 102815948431523) (lf 102815948431523)) (node (lf 120410282221763) (lf 819749695953223724) (lf 120410282221763) (lf 120410282221763)) (node (lf 131407546245323) (lf 1026943867054456904) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 1187979) (lf 3441021) (lf 936849887898239002) (lf 1187979)) (node (lf 26941055115281) (lf 13691486248) (lf 26941055115281) (lf 26941055115281)) (node (lf 132505178579089) (lf 8855446056262632734764) (lf 132505178579089) (lf 132505178579089)) (node (lf 132507191877809) (lf 1117019159478976598) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 84022336846697872777953286) (lf 94567328825388) (lf 891813892698193962) (lf 84022336846697872777953286)) (node (lf 9076653869361651925158) (lf 131951865233480) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 122610245001371) (lf 8855446061760190873654) (lf 122610245001371) (lf 122610245001371)) (node (lf 16510599358) (lf 7674521149379438624776) (lf 16510599358) (lf 16510599358))) (node (node (lf 123158188490896) (lf 125358016880740) (lf 123158188490896) (lf 123158188490896)) (node (lf 1597507) (lf 1116992771199516712) (lf 1597507) (lf 1597507)) (node (lf 15369789603) (lf 1053947873035092032) (lf 15369789603) (lf 15369789603)) (node (lf 3522857) (lf 6272568601973985820684) (lf 3522857) (lf 3522857)))) (node (node (node (lf 22541666164741) (lf 3514795) (lf 6493992586751244533782) (lf 22541666164741)) (node (lf 33538124898317) (lf 1080958476085461016) (lf 33538124898317) (lf 33538124898317)) (node (lf 121509793849485) (lf 8855274919476792344620) (lf 121509793849485) (lf 121509793849485)) (node (lf 7584194661) (lf 1026937276964044884) (lf 7584194661) (lf 7584194661))) (node (node (lf 1140957193) (lf 9060286488) (lf 7231889378995314442276) (lf 1140957193)) (node (lf 132504104607889) (lf 1026915283510263852) (lf 132504104607889) (lf 132504104607889)) (node (lf 981901281160872082) (lf 8486340043499488362550) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 2023651) (lf 891787501265010696) (lf 2023651) (lf 2023651))) (node (node (lf 120407194837147) (lf 981884783653765174) (lf 909828291610361904) (lf 120407194837147)) (node (lf 94905178124558541550600218) (lf 1053958871507091540) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 15101305037) (lf 112162668871738) (lf 15101305037) (lf 15101305037)) (node (lf 3383707) (lf 7674593206973476683784) (lf 3383707) (lf 3383707))) (node (node (lf 8338730055520019054755) (lf 123154631229526) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1613893) (lf 981890277923356712) (lf 1613893) (lf 1613893)) (node (lf 130307497681061) (lf 9150539929242110165056) (lf 130307497681061) (lf 130307497681061)) (node (lf 3408183) (lf 7453250294686092181516) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 1138821) (lf 3391811) (lf 7674521155976508391444) (lf 1138821)) (node (lf 88858040197222780681601030) (lf 1117019160485757030) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 47834058006599) (lf 131955086458920) (lf 47834058006599) (lf 47834058006599)) (node (lf 16040911047) (lf 9150666030031676768320) (lf 16040911047) (lf 16040911047))) (node (node (lf 1155211) (lf 3285391) (lf 891813891356016662) (lf 1155211)) (node (lf 1062946280693907596) (lf 13690798104) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 5302214727) (lf 1080958476085690412) (lf 5302214727) (lf 5302214727)) (node (lf 110620845065368920025317422) (lf 1053967670821339236) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 3422740499) (lf 10470121558) (lf 6494019617145101828134) (lf 3422740499)) (node (lf 12013838485) (lf 112162669559866) (lf 12013838485) (lf 12013838485)) (node (lf 47834326425623) (lf 1116992771199664182) (lf 47834326425623) (lf 47834326425623)) (node (lf 2023655) (lf 6051162634893771505672) (lf 2023655) (lf 2023655))) (node (node (lf 2080595991) (lf 954868683179196480) (lf 891820490707484740) (lf 2080595991)) (node (lf 96111964126363120197550110) (lf 1080989265364385892) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 14967070879) (lf 8634031091878768312378) (lf 14967070879) (lf 14967070879)) (node (lf 3195157) (lf 7305793433487435923464) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1409359877) (lf 3260747) (lf 7453250299084138692628) (lf 1409359877)) (node (lf 1333091880732508196) (lf 123155772080152) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 40136939708425) (lf 1053965465221333032) (lf 40136939708425) (lf 40136939708425)) (node (lf 136355549855972) (lf 123151745466440) (lf 136355549855972) (lf 136355549855972))) (node (node (lf 7526974222789667537028) (lf 3375481) (lf 6493992588950267789338) (lf 7526974222789667537028)) (node (lf 12819243183) (lf 1053962166686400536) (lf 12819243183) (lf 12819243183)) (node (lf 1712209) (lf 8855392013067104190508) (lf 1712209) (lf 1712209)) (node (lf 16040911055) (lf 8855446078252865290324) (lf 16040911055) (lf 16040911055))) (node (node (lf 14295408787) (lf 123154362794024) (lf 7305793449980110340134) (lf 14295408787)) (node (lf 105015777091751) (lf 1035933477881299008) (lf 105015777091751) (lf 105015777091751)) (node (lf 52233044189259) (lf 981884780365398070) (lf 52233044189259) (lf 52233044189259)) (node (lf 893021) (lf 7305577260705321746440) (lf 893021) (lf 893021))) (node (node (lf 12953313437) (lf 128651921014856) (lf 8191264200311683235902) (lf 12953313437)) (node (lf 7084410014100092207262) (lf 1116987273641295912) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 15101305041) (lf 8634112156672061128762) (lf 15101305041) (lf 15101305041)) (node (lf 3178789) (lf 6124985642184786214924) (lf 3178789) (lf 3178789)))) (node (node (node (lf 11074183301) (lf 3490135) (lf 8191246162823429537812) (lf 11074183301)) (node (lf 6862972516324592599178) (lf 125351036780568) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 129207314768067) (lf 8633895976193365557292) (lf 129207314768067) (lf 129207314768067)) (node (lf 131407411962027) (lf 1053967664244621384) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 1695889) (lf 3383707) (lf 7453376403172240179226) (lf 1695889)) (node (lf 62126769446953) (lf 128653330300968) (lf 62126769446953) (lf 62126769446953)) (node (lf 1080978823360118928) (lf 8855473077860397006892) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 16174948529) (lf 8634103167064992415834) (lf 16174948529) (lf 16174948529))) (node (node (lf 819742003734659206) (lf 1035922479140667403) (lf 1071957877793341482) (lf 819742003734659206)) (node (lf 9076653868811560468630) (lf 119860458913882) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 999920078253801626) (lf 8855473083357955145782) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3187075) (lf 6272631650169745866760) (lf 3187075) (lf 3187075))) (node (node (lf 2886000675) (lf 131955086647408) (lf 2886000675) (lf 2886000675)) (node (lf 5033746499) (lf 102260353220648) (lf 5033746499) (lf 5033746499)) (node (lf 15772442819) (lf 981896881838440512) (lf 15772442819) (lf 15772442819)) (node (lf 3260715) (lf 7453160222693544607756) (lf 3260715) (lf 3260715)))) (node (node (node (lf 40134926016521) (lf 3457381) (lf 7674584207470803320854) (lf 40134926016521)) (node (lf 90673421238059478307651620) (lf 112162400288792) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 114912724033677) (lf 7822284272944942678060) (lf 114912724033677) (lf 114912724033677)) (node (lf 15906726117) (lf 1117009269511618644) (lf 15906726117) (lf 15906726117))) (node (node (lf 5435957257) (lf 116557561364504) (lf 7305703376888051138596) (lf 5435957257)) (node (lf 8855301943827497320592) (lf 1116987276057837612) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 12544308438262509879316) (lf 918839889314185270) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 1859763) (lf 936830094608564244) (lf 1859763) (lf 1859763))) (node (node (lf 120409073901723) (lf 1035927976698888203) (lf 7305766433879904206896) (lf 120409073901723)) (node (lf 105015911276699) (lf 125354795368534) (lf 105015911276699) (lf 105015911276699)) (node (lf 14832738461) (lf 1008908577555415098) (lf 14832738461) (lf 14832738461)) (node (lf 3260681) (lf 7305676339897124077576) (lf 3260681) (lf 3260681))) (node (node (lf 10773096719422698307588) (lf 131950455947350) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 11953940565910847266820) (lf 1116998268757737512) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 15369543845) (lf 8265123235300205346880) (lf 15369543845) (lf 15369543845)) (node (lf 3391803) (lf 891813890684928012) (lf 3391803) (lf 3391803)))))) (node (node (node (node (node (lf 155653) (lf 3211583) (lf 7305793435686459179020) (lf 155653)) (node (lf 11611185285) (lf 1053962168901124186) (lf 11611185285) (lf 11611185285)) (node (lf 117111747289221) (lf 123151745351720) (lf 117111747289221) (lf 117111747289221)) (node (lf 56631493189671) (lf 8412724209487914467392) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 79791760605869319544422404) (lf 3424615) (lf 6494019608349008805910) (lf 79791760605869319544422404)) (node (lf 97318390292621) (lf 981886979388424216) (lf 97318390292621) (lf 97318390292621)) (node (lf 8707854109071898132676) (lf 8633941012189639344172) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16175177901) (lf 136353133035606) (lf 16175177901) (lf 16175177901))) (node (node (lf 14026940557) (lf 128651921014808) (lf 891813892295540772) (lf 14026940557)) (node (lf 1499315) (lf 954863187030343734) (lf 1499315) (lf 1499315)) (node (lf 14295916693) (lf 8412580088802280210486) (lf 14295916693) (lf 14295916693)) (node (lf 958549) (lf 909811794976522266) (lf 958549) (lf 958549))) (node (node (lf 8043618171440365453450) (lf 954865384912748602) (lf 7453376415266868084784) (lf 8043618171440365453450)) (node (lf 104466155389082) (lf 1008926173768187994) (lf 104466155389082) (lf 104466155389082)) (node (lf 53332690001951) (lf 1116994970222919738) (lf 53332690001951) (lf 53332690001951)) (node (lf 3244301) (lf 7453277314084833198088) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1335431) (lf 3162439) (lf 6493992585651732906004) (lf 1335431)) (node (lf 127005875298467) (lf 1117021359509012586) (lf 127005875298467) (lf 127005875298467)) (node (lf 56630687883331) (lf 1080980466318344232) (lf 56630687883331) (lf 56630687883331)) (node (lf 131407143526599) (lf 125358016593992) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 9887652990688889487364) (lf 3441009) (lf 7305766419586253045782) (lf 9887652990688889487364)) (node (lf 3288719399) (lf 128649974579224) (lf 3288719399) (lf 3288719399)) (node (lf 7449862223) (lf 1026932876770050092) (lf 7449862223) (lf 7449862223)) (node (lf 16175194347) (lf 1117021364139524202) (lf 16175194347) (lf 16175194347))) (node (node (lf 14161191059) (lf 128653330571370) (lf 7453277330577507614758) (lf 14161191059)) (node (lf 11946721428) (lf 1026922980091658298) (lf 11946721428) (lf 11946721428)) (node (lf 12618104422856248672326) (lf 1026932877441138742) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 206716307161204) (lf 7010393326728413020168) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 6375858207) (lf 1116998269764829248) (lf 909835988728627270) (lf 6375858207)) (node (lf 12953575611) (lf 1117021360918298730) (lf 12953575611) (lf 12953575611)) (node (lf 1585320401457348688) (lf 8265123232001670463546) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3227927) (lf 7453376393276635529224) (lf 3227927) (lf 3227927)))) (node (node (node (lf 4630618117) (lf 3244369) (lf 891813891221798932) (lf 4630618117)) (node (lf 32438613270563) (lf 136349911810072) (lf 32438613270563) (lf 32438613270563)) (node (lf 1663051) (lf 1117021358502264872) (lf 1663051) (lf 1663051)) (node (lf 1925227) (lf 136347495612488) (lf 1925227) (lf 1925227))) (node (node (lf 385041) (lf 3506553) (lf 7453232287984164061210) (lf 385041)) (node (lf 12819226791) (lf 1117021358502264856) (lf 12819226791) (lf 12819226791)) (node (lf 12396716465226540187664) (lf 8412697176895033917484) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 1657386792662171728) (lf 8855491114249139077204) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 954848892909928580) (lf 131950724382760) (lf 7674755353052736733222) (lf 954848892909928580)) (node (lf 135802102669463) (lf 116558702215240) (lf 135802102669463) (lf 135802102669463)) (node (lf 104576584825608357357961242) (lf 8412697182392592056374) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1933532) (lf 6051207670890045292552) (lf 1933532) (lf 1933532))) (node (node (lf 15101075613) (lf 116561923858516) (lf 8781541999571487998020) (lf 15101075613)) (node (lf 175926223028272) (lf 954863182198259752) (lf 175926223028272) (lf 175926223028272)) (node (lf 6778806339) (lf 112163071524928) (lf 6778806339) (lf 6778806339)) (node (lf 3260711) (lf 7231790286609372577804) (lf 3260711) (lf 3260711)))) (node (node (node (lf 188423) (lf 3490139) (lf 8191291198819703324692) (lf 188423)) (node (lf 1417261) (lf 864785690750451736) (lf 1417261) (lf 1417261)) (node (lf 114912724082885) (lf 918836590108164140) (lf 114912724082885) (lf 114912724082885)) (node (lf 1071986469458493610) (lf 1117019159478976584) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 1433735) (lf 9060401163) (lf 6494001601647080685604) (lf 1433735)) (node (lf 91882494649641645491159056) (lf 864785696924631084) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 6107603027) (lf 7084387493895012302902) (lf 6107603027) (lf 6107603027)) (node (lf 974931) (lf 8634103170363527299168) (lf 974931) (lf 974931))) (node (node (lf 153933305790484) (lf 1116987274916986924) (lf 7674737340853250474026) (lf 153933305790484)) (node (lf 136352328261814) (lf 131955086819440) (lf 136352328261814) (lf 136352328261814)) (node (lf 6241869909) (lf 7822284280641524072506) (lf 6241869909) (lf 6241869909)) (node (lf 3293443) (lf 7453223270889304653832) (lf 3293443) (lf 3293443))) (node (node (lf 12013838499) (lf 1026937272601968724) (lf 12013838499) (lf 12013838499)) (node (lf 15235326147) (lf 1053944574500093992) (lf 15235326147) (lf 15235326147)) (node (lf 13134604257418382426148) (lf 954868679890862144) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3457325) (lf 7453178237092054122508) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 286731) (lf 3350935) (lf 7674737324360576057356) (lf 286731)) (node (lf 1368103) (lf 1035951066443415563) (lf 1368103) (lf 1368103)) (node (lf 954875284410613892) (lf 136347495497768) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 13208400242012121219142) (lf 9150593972437638709312) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 79174032212100) (lf 3391851) (lf 828759098526138390) (lf 79174032212100)) (node (lf 130303739125901) (lf 1116994970222805016) (lf 130303739125901) (lf 130303739125901)) (node (lf 8707854107422429315212) (lf 954857684640268332) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 8855504637150434525356) (lf 1053962173263200346) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 1450129) (lf 94568470110252) (lf 7453340379872779288612) (lf 1450129)) (node (lf 12550856883) (lf 1026920781068402742) (lf 12550856883) (lf 12550856883)) (node (lf 14832804037) (lf 954863182198407222) (lf 14832804037) (lf 14832804037)) (node (lf 8121147447) (lf 101166479269930) (lf 8121147447) (lf 8121147447))) (node (node (lf 14832345243) (lf 1026922978950807610) (lf 8191264192615101841456) (lf 14832345243)) (node (lf 4094124077) (lf 1080983767806247002) (lf 4094124077) (lf 4094124077)) (node (lf 12913153249393488019486) (lf 1026932877709574202) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3162383) (lf 891813890416492552) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1597579) (lf 3293511) (lf 828753600833699860) (lf 1597579)) (node (lf 1035927981061849222) (lf 10469310488) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 98531217821735768159698950) (lf 126450683002920) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 131407143297191) (lf 136353133035592) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 95117487743109) (lf 3359091) (lf 7674728322658879438870) (lf 95117487743109)) (node (lf 4228243499) (lf 119860458373144) (lf 4228243499) (lf 4228243499)) (node (lf 16040730831) (lf 1117004869317623852) (lf 16040730831) (lf 16040730831)) (node (lf 16175194319) (lf 1117009263874195540) (lf 16175194319) (lf 16175194319))) (node (node (lf 12013756563) (lf 100064886702120) (lf 891813892429758502) (lf 12013756563)) (node (lf 30239992635415) (lf 105563585839168) (lf 30239992635415) (lf 30239992635415)) (node (lf 16644833492) (lf 8043735279319965663286) (lf 16644833492) (lf 16644833492)) (node (lf 2039993) (lf 7674476113383164837896) (lf 2039993) (lf 2039993))) (node (node (lf 1826975) (lf 116557561364552) (lf 936859785516154954) (lf 1826975)) (node (lf 12953575599) (lf 864785690750451752) (lf 12953575599) (lf 12953575599)) (node (lf 123710025212113) (lf 8412724206189379584058) (lf 123710025212113) (lf 123710025212113)) (node (lf 3490073) (lf 7674755336560062316552) (lf 3490073) (lf 3490073)))) (node (node (node (lf 9463472261) (lf 3424597) (lf 7453340371076686266388) (lf 9463472261)) (node (lf 90068884532267570048622602) (lf 105557411561496) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 99740291233317385788735498) (lf 819749695013699628) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 109412288176133265261609002) (lf 1053962166686400584) (lf 109412288176133265261609002) (lf 109412288176133265261609002))) (node (node (lf 385055) (lf 3375485) (lf 7453250302382673575962) (lf 385055)) (node (lf 26941189365801) (lf 102265050841128) (lf 26941189365801) (lf 26941189365801)) (node (lf 132506252353743) (lf 8412724198492798189612) (lf 132506252353743) (lf 132506252353743)) (node (lf 132507192107185) (lf 1117012562409111638) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 47830836387863) (lf 94567060275244) (lf 828759099868315690) (lf 47830836387863)) (node (lf 135802505322663) (lf 125354795368520) (lf 135802505322663) (lf 135802505322663)) (node (lf 121510733373595) (lf 8412724203990356328502) (lf 121510733373595) (lf 121510733373595)) (node (lf 16040845503) (lf 7231799291609604079624) (lf 16040845503) (lf 16040845503))) (node (node (lf 123158188507292) (lf 119860458741850) (lf 8191291226307494019142) (lf 123158188507292)) (node (lf 12953575601) (lf 1035927976698888232) (lf 12953575601) (lf 12953575601)) (node (lf 15504023779) (lf 1008911876090298432) (lf 15504023779) (lf 15504023779)) (node (lf 3408169) (lf 8191020978444014092300) (lf 3408169) (lf 3408169)))) (node (node (node (lf 1237127) (lf 3408225) (lf 7453178242589612261398) (lf 1237127)) (node (lf 59926672416811) (lf 1008900880973791256) (lf 59926672416811) (lf 59926672416811)) (node (lf 121509793849541) (lf 8264979109117012951084) (lf 121509793849541) (lf 121509793849541)) (node (lf 7584194667) (lf 116561923457108) (lf 7584194667) (lf 7584194667))) (node (node (lf 1695919) (lf 9328459800) (lf 7453232293481722200100) (lf 1695919)) (node (lf 106114751766673) (lf 94568469676076) (lf 106114751766673) (lf 106114751766673)) (node (lf 14295916691) (lf 837769592020877366) (lf 14295916691) (lf 14295916691)) (node (lf 811091) (lf 9150666049822886068324) (lf 811091) (lf 811091))) (node (node (lf 10404368998033136959498) (lf 112162400985142) (lf 855785096081817648) (lf 10404368998033136959498)) (node (lf 32439015923739) (lf 1008922875233304660) (lf 32439015923739) (lf 32439015923739)) (node (lf 14832853197) (lf 8412580091001303466042) (lf 14832853197) (lf 14832853197)) (node (lf 3482023) (lf 7231871349203642138632) (lf 3482023) (lf 3482023))) (node (node (lf 15235080355) (lf 1117009265149542484) (lf 15235080355) (lf 15235080355)) (node (lf 14161633475) (lf 112163071459368) (lf 14161633475) (lf 14161633475)) (node (lf 15906676963) (lf 8486457142587358347328) (lf 15906676963) (lf 15906676963)) (node (lf 3244337) (lf 828753600296828940) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 548899) (lf 3473729) (lf 7231799298206673846292) (lf 548899)) (node (lf 56628540153895) (lf 1117018061242564708) (lf 56628540153895) (lf 56628540153895)) (node (lf 1630279) (lf 123158993305640) (lf 1630279) (lf 1630279)) (node (lf 15504007367) (lf 9150620994035402981440) (lf 15504007367) (lf 15504007367))) (node (node (lf 221195) (lf 3539307) (lf 7674638250666331865110) (lf 221195)) (node (lf 130303739076749) (lf 1053947873035026456) (lf 130303739076749) (lf 130303739076749)) (node (lf 5436465223) (lf 1026915279751938092) (lf 5436465223) (lf 5436465223)) (node (lf 62129856897071) (lf 1035951073288568928) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 1543675923) (lf 10470121544) (lf 7674755351953225105444) (lf 1543675923)) (node (lf 12550824083) (lf 1116992773615976502) (lf 12550824083) (lf 12550824083)) (node (lf 990909030104334484) (lf 1026920777310076982) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 2040055) (lf 107764488560708) (lf 2040055) (lf 2040055))) (node (node (lf 121506572181645) (lf 1080966174479351866) (lf 909831590682116158) (lf 121506572181645)) (node (lf 35738356244511) (lf 1053965468576858208) (lf 35738356244511) (lf 35738356244511)) (node (lf 15101321423) (lf 8043735281518988918842) (lf 15101321423) (lf 15101321423)) (node (lf 3293455) (lf 1071957875511640072) (lf 3293455) (lf 3293455)))) (node (node (node (lf 7158066364012550996100) (lf 3162443) (lf 7674593213570546450452) (lf 7158066364012550996100)) (node (lf 22542605918217) (lf 10469572632) (lf 22542605918217) (lf 22542605918217)) (node (lf 126457663250566) (lf 1080983764853276712) (lf 126457663250566) (lf 126457663250566)) (node (lf 16712081639) (lf 1026937269984591944) (lf 16712081639) (lf 16712081639))) (node (node (lf 112711552835717) (lf 3506547) (lf 8191264178321450680342) (lf 112711552835717)) (node (lf 7449600047) (lf 136353133035544) (lf 7449600047) (lf 7449600047)) (node (lf 14966972615) (lf 8412670155297269645356) (lf 14966972615) (lf 14966972615)) (node (lf 131407411994799) (lf 8412724220483030745172) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 1243006692703223812) (lf 9328721960) (lf 1071957877524906022) (lf 1243006692703223812)) (node (lf 11437512780695877238806) (lf 981890282352754752) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 2031840) (lf 8634031089679745056822) (lf 2031840) (lf 2031840)) (node (lf 1007725) (lf 828743704423596040) (lf 1007725) (lf 1007725))) (node (node (lf 12819095703) (lf 125353386082376) (lf 7453367415764194721854) (lf 12819095703)) (node (lf 12819325087) (lf 94563771711528) (lf 12819325087) (lf 12819325087)) (node (lf 15101321425) (lf 9150593969139103825978) (lf 15101321425) (lf 15101321425)) (node (lf 3277083) (lf 5534689831825006821388) (lf 3277083) (lf 3277083)))) (node (node (node (lf 10000375941) (lf 3359063) (lf 8781532965983954173972) (lf 10000375941)) (node (lf 129205167038635) (lf 5771690008) (lf 129205167038635) (lf 129205167038635)) (node (lf 129206375243971) (lf 8043600165833586163756) (lf 129206375243971) (lf 129206375243971)) (node (lf 131407546245291) (lf 1035951066443415624) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 1187975) (lf 3473789) (lf 999900282681540634) (lf 1187975)) (node (lf 62125695672361) (lf 116558702215208) (lf 62125695672361) (lf 62125695672361)) (node (lf 132506252353681) (lf 8634103141776224976940) (lf 132506252353681) (lf 132506252353681)) (node (lf 16175177937) (lf 1117024657037197398) (lf 16175177937) (lf 16175177937))) (node (node (lf 84023517438318590189256710) (lf 981879285827190828) (lf 909828291207708714) (lf 84023517438318590189256710)) (node (lf 9076653869361651925142) (lf 136349911810120) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 120410684874907) (lf 8486529194683838267446) (lf 120410684874907) (lf 120410684874907)) (node (lf 15973728446) (lf 6272586614173472079880) (lf 15973728446) (lf 15973728446))) (node (node (lf 1335331) (lf 125358016913508) (lf 1335331) (lf 1335331)) (node (lf 4765294659) (lf 102259413696552) (lf 4765294659) (lf 4765294659)) (node (lf 15772475619) (lf 1080969471201968192) (lf 15772475619) (lf 15772475619)) (node (lf 3162411) (lf 6493929530858903093260) (lf 3162411) (lf 3162411)))) (node (node (node (lf 40133852209157) (lf 3375461) (lf 828752501456273430) (lf 40133852209157)) (node (lf 59926403964941) (lf 1116987273641295896) (lf 59926403964941) (lf 59926403964941)) (node (lf 130305886871693) (lf 9150422824656682041388) (lf 130305886871693) (lf 130305886871693)) (node (lf 7584194605) (lf 1035944476218802260) (lf 7584194605) (lf 7584194605))) (node (node (lf 3288473613) (lf 13691314200) (lf 7453250307880231714852) (lf 3288473613)) (node (lf 864788446912544912) (lf 1035922482765021228) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1744981) (lf 8855274924974350483510) (lf 1744981) (lf 1744981)) (node (lf 2023635) (lf 666609718516678668) (lf 2023635) (lf 2023635))) (node (node (lf 102814874558611) (lf 1008906381418037302) (lf 936849889374634032) (lf 102814874558611)) (node (lf 94905178115550791936065562) (lf 1080980469271363668) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 15101304989) (lf 954865381221662778) (lf 15101304989) (lf 15101304989)) (node (lf 3178761) (lf 6494019600652427411464) (lf 3178761) (lf 3178761))) (node (node (lf 1351717) (lf 125353654517846) (lf 1351717) (lf 1351717)) (node (lf 55531042054213) (lf 1008911876090232872) (lf 55531042054213) (lf 55531042054213)) (node (lf 125909316706469) (lf 981890277923536960) (lf 125909316706469) (lf 125909316706469)) (node (lf 3424567) (lf 828759097855049740) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1204357) (lf 3178821) (lf 7231817312605183361044) (lf 1204357)) (node (lf 88859811084653856798556166) (lf 1117019159478976523) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 56630151028807) (lf 136353133035560) (lf 56630151028807) (lf 56630151028807)) (node (lf 16040911015) (lf 116561923440712) (lf 16040911015) (lf 16040911015))) (node (node (lf 1269899) (lf 3309935) (lf 909828289865531414) (lf 1269899)) (node (lf 1062944631225090188) (lf 5771952152) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 6375989323) (lf 1116987273641525292) (lf 6375989323) (lf 6375989323)) (node (lf 13503521126143666798638) (lf 1080989268585611364) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 5570224147) (lf 119857237549146) (lf 828755801064947750) (lf 5570224147)) (node (lf 12416491669) (lf 954865386053599290) (lf 12416491669) (lf 12416491669)) (node (lf 65427317907527) (lf 954875283403079734) (lf 65427317907527) (lf 65427317907527)) (node (lf 2023607) (lf 6124949611188743929864) (lf 2023607) (lf 2023607))) (node (node (lf 4228112411) (lf 981890280943468608) (lf 909834889216999492) (lf 4228112411)) (node (lf 11732417495893935505438) (lf 1117018062383415396) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 1008928926708908190) (lf 8855392020763685584954) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3227925) (lf 7453367386077380771848) (lf 3227925) (lf 3227925)))) (node (node (node (lf 2483101701) (lf 3293515) (lf 7231916391796985692180) (lf 2483101701)) (node (lf 1333088032240467976) (lf 125354795368472) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 44535120453641) (lf 1080987063388209192) (lf 44535120453641) (lf 44535120453641)) (node (lf 16108011748) (lf 125351037157448) (lf 16108011748) (lf 16108011748))) (node (node (lf 7527046280383705464964) (lf 3408249) (lf 828752501724708890) (lf 7527046280383705464964)) (node (lf 16040468655) (lf 1026943867054456856) (lf 16040468655) (lf 16040468655)) (node (lf 62127843434569) (lf 9150539918246993887276) (lf 62127843434569) (lf 62127843434569)) (node (lf 16040911023) (lf 9150593983432754987092) (lf 16040911023) (lf 16040911023))) (node (node (lf 10537312389) (lf 123154631229480) (lf 7674728331454972461094) (lf 10537312389)) (node (lf 105015777091735) (lf 1053947876390813760) (lf 105015777091735) (lf 105015777091735)) (node (lf 51133398212635) (lf 1035927976699150390) (lf 51133398212635) (lf 51133398212635)) (node (lf 892989) (lf 7453151213295266594824) (lf 892989) (lf 892989))) (node (node (lf 15100797085) (lf 128652189450312) (lf 8781560010671462629438) (lf 15100797085)) (node (lf 1581121) (lf 837769590141796392) (lf 1581121) (lf 1581121)) (node (lf 1843409) (lf 8855473085556978401338) (lf 1843409) (lf 1843409)) (node (lf 3227941) (lf 6272559594774731063308) (lf 3227941) (lf 3227941)))) (node (node (node (lf 13221666949) (lf 3359067) (lf 8781541973183208931348) (lf 13221666949)) (node (lf 8633859947400709554314) (lf 126450682626072) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 8043708269824413548682) (lf 8855256905078282829868) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 131407411765419) (lf 1080989262411497544) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 1302667) (lf 9059893259) (lf 7674755346455666966554) (lf 1302667)) (node (lf 62125695639569) (lf 131951865233448) (lf 62125695639569) (lf 62125695639569)) (node (lf 1080987069898670224) (lf 9150620983040286703660) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 1085498367919390896) (lf 9150621008329054142554) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 86871553228934) (lf 1053936879865249836) (lf 7453340383171314171946) (lf 86871553228934)) (node (lf 12953526455) (lf 123158993797216) (lf 12953526455) (lf 12953526455)) (node (lf 990912328639266970) (lf 9150620988537844842550) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3195139) (lf 6493992579054663139336) (lf 3195139) (lf 3195139))) (node (node (lf 3422871587) (lf 136353133158520) (lf 3422871587) (lf 3422871587)) (node (lf 97322144410151951708749891) (lf 981886979388424232) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 15772442787) (lf 1008918479602712640) (lf 15772442787) (lf 15772442787)) (node (lf 3309867) (lf 7674521151578461880332) (lf 3309867) (lf 3309867)))) (node (node (node (lf 40134926082057) (lf 3506533) (lf 828753600967917590) (lf 40134926082057)) (node (lf 90673421238059478307651596) (lf 1116992771199516696) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 121510062301325) (lf 864785692227010604) (lf 121510062301325) (lf 121510062301325)) (node (lf 15906726093) (lf 119860458373206) (lf 15906726093) (lf 15906726093))) (node (node (lf 5436219409) (lf 9060401176) (lf 7453277329477995986980) (lf 5436219409)) (node (lf 1080969475564880016) (lf 837769596718497846) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 102762974726246480931749908) (lf 7822284278442500816950) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 1728691) (lf 101165137092630) (lf 1728691) (lf 1728691))) (node (node (lf 120409073868947) (lf 1053942377691824182) (lf 7453340386469849055280) (lf 120409073868947)) (node (lf 105015911211163) (lf 126454307012694) (lf 105015911211163) (lf 105015911211163)) (node (lf 8265136760400524181660) (lf 1026922976333332538) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 3293449) (lf 7453250292487068925960) (lf 3293449) (lf 3293449))) (node (node (lf 10773348921001831055364) (lf 131950724382806) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 117111747289283) (lf 13690798120) (lf 117111747289283) (lf 117111747289283)) (node (lf 130307497435301) (lf 8412697187890150195264) (lf 130307497435301) (lf 130307497435301)) (node (lf 3440955) (lf 909828289194442764) (lf 3440955) (lf 3440955)))))) (node (node (node (node (node (lf 286725) (lf 3244351) (lf 7453367388276404027404) (lf 286725)) (node (lf 15369347237) (lf 1080983766396960858) (lf 15369347237) (lf 15369347237)) (node (lf 125907840311429) (lf 125351037042728) (lf 125907840311429) (lf 125907840311429)) (node (lf 65428391780391) (lf 8486511185782886891584) (lf 65428391780391) (lf 65428391780391))) (node (node (lf 79791760605869320014209030) (lf 3457383) (lf 828755799991205910) (lf 79791760605869320014209030)) (node (lf 130304007577771) (lf 1008908577555300376) (lf 130304007577771) (lf 130304007577771)) (node (lf 8117504253868195217548) (lf 8855301941074556616748) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 15906676941) (lf 1008926176989413466) (lf 15906676941) (lf 15906676941))) (node (node (lf 1187977) (lf 131950455947288) (lf 909828290805055524) (lf 1187977)) (node (lf 1532083) (lf 100066027814966) (lf 1532083) (lf 1532083)) (node (lf 121510330785989) (lf 8633941017687197483062) (lf 121510330785989) (lf 121510330785989)) (node (lf 2023543) (lf 909811795379175450) (lf 2023543) (lf 2023543))) (node (node (lf 8043618172539877081226) (lf 102263910219834) (lf 7674737344151785357360) (lf 8043618172539877081226)) (node (lf 102816283967642) (lf 1026940572277702746) (lf 102816283967642) (lf 102816283967642)) (node (lf 52232909938767) (lf 954875283671515194) (lf 52232909938767) (lf 52232909938767)) (node (lf 3260685) (lf 7674638242969750470664) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1597575) (lf 3211591) (lf 7305649324896429572116) (lf 1597575)) (node (lf 127005875364007) (lf 1117021359777448042) (lf 127005875364007) (lf 127005875364007)) (node (lf 98530627489893313900199942) (lf 1117009263874179112) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 131407143526567) (lf 126457528238152) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 1206973497100812292) (lf 3457393) (lf 7453340372176197894166) (lf 1206973497100812292)) (node (lf 4228259887) (lf 131948912115736) (lf 4228259887) (lf 4228259887)) (node (lf 14027448523) (lf 1035940076024807468) (lf 14027448523) (lf 14027448523)) (node (lf 132507192090831) (lf 1117024662674407536) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 10403111059) (lf 131951865454704) (lf 8781442903887011250214) (lf 10403111059)) (node (lf 12349374612) (lf 1053944577855930426) (lf 12349374612) (lf 12349374612)) (node (lf 12618104422856248672278) (lf 1053954475205410870) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 206716307161204) (lf 7231754255613330292744) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 1302683) (lf 13691314248) (lf 936857586492899398) (lf 1302683)) (node (lf 106115691372719) (lf 1117024659453182064) (lf 106115691372719) (lf 106115691372719)) (node (lf 193520556818512) (lf 8634058113476532584506) (lf 193520556818512) (lf 193520556818512)) (node (lf 3277079) (lf 7674737322161552801800) (lf 3277079) (lf 3277079)))) (node (node (node (lf 2483200005) (lf 3293521) (lf 909828289731313684) (lf 2483200005)) (node (lf 58827831877675) (lf 94560953106456) (lf 58827831877675) (lf 58827831877675)) (node (lf 12175256455500754599946) (lf 1117024657037197352) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 61030076604459) (lf 1008926169741606984) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 253963) (lf 3539321) (lf 6494019610548032061466) (lf 253963)) (node (lf 16040452263) (lf 1117024657037197336) (lf 16040452263) (lf 16040452263)) (node (lf 12396716473473078771728) (lf 8634058105779951190060) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 1657386792662171696) (lf 9150639019429028773972) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 1237015) (lf 136348770959400) (lf 8191264187117543702566) (lf 1237015)) (node (lf 105015642841255) (lf 10469687368) (lf 105015642841255) (lf 105015642841255)) (node (lf 104576584816600607743361050) (lf 8634058111277509328950) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 16577847519) (lf 6124994647185017716744) (lf 16577847519) (lf 16577847519))) (node (node (lf 15101075601) (lf 116561923891284) (lf 8191291225207982391364) (lf 15101075601)) (node (lf 175926223011888) (lf 981884780365135912) (lf 175926223011888) (lf 175926223011888)) (node (lf 7181492323) (lf 954868679756546112) (lf 7181492323) (lf 7181492323)) (node (lf 3309863) (lf 7305577262904345001996) (lf 3309863) (lf 3309863)))) (node (node (node (lf 319495) (lf 3277151) (lf 6272586621870053474326) (lf 319495)) (node (lf 26941055131685) (lf 94562832187416) (lf 26941055131685) (lf 26941055131685)) (node (lf 121510062301387) (lf 7822257251347178405932) (lf 121510062301387) (lf 121510062301387)) (node (lf 1062978719843958954) (lf 1080992560946430024) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 1695879) (lf 10470088728) (lf 828753601907441700) (lf 1695879)) (node (lf 106114751783085) (lf 94568469561388) (lf 106114751783085) (lf 106114751783085)) (node (lf 6107619411) (lf 837769591081353270) (lf 6107619411) (lf 6107619411)) (node (lf 1007715) (lf 8855491120846208843872) (lf 1007715) (lf 1007715))) (node (node (lf 1269787) (lf 837769595577647158) (lf 7674755355251759988778) (lf 1269787)) (node (lf 1531963) (lf 136353133330552) (lf 1531963) (lf 1531963)) (node (lf 6510321749) (lf 864793388808405050) (lf 6510321749) (lf 6510321749)) (node (lf 3318163) (lf 7674584199774221926408) (lf 3318163) (lf 3318163))) (node (node (lf 15235063971) (lf 1035944469373550603) (lf 15235063971) (lf 15235063971)) (node (lf 13624729795) (lf 1080966172666970152) (lf 13624729795) (lf 13624729795)) (node (lf 13134604253569890156580) (lf 8043735284817523802176) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3522861) (lf 828752500785184780) (lf 3522861) (lf 3522861))))) (node (node (node (node (lf 548875) (lf 3375425) (lf 7674755338759085572108) (lf 548875)) (node (lf 30239321546787) (lf 1117015862219309152) (lf 30239321546787) (lf 30239321546787)) (node (lf 1026932878448541828) (lf 116561923440680) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 13208400242012121219110) (lf 8634103152771341254720) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 9664798854) (lf 3441003) (lf 7231916392896497319958) (lf 9664798854)) (node (lf 97318390243469) (lf 105557948629016) (lf 97318390243469) (lf 97318390243469)) (node (lf 8707854109071898083468) (lf 94563771940908) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1957999) (lf 1080983771027472474) (lf 1957999) (lf 1957999))) (node (node (lf 1712273) (lf 100066028249142) (lf 7305793448880598712356) (lf 1712273)) (node (lf 12282388643) (lf 1035927980323160118) (lf 12282388643) (lf 12282388643)) (node (lf 14832803989) (lf 100061330079798) (lf 14832803989) (lf 14832803989)) (node (lf 7986798679) (lf 101166881873968) (lf 7986798679) (lf 7986798679))) (node (node (lf 10537312397) (lf 1035930175722176523) (lf 8781560002974881234992) (lf 10537312397)) (node (lf 4362575917) (lf 1117012564825276506) (lf 4362575917) (lf 4362575917)) (node (lf 12913148743045081579550) (lf 1053954475473846330) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3211535) (lf 909828288926007304) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1335443) (lf 3342663) (lf 7231871355800711905300) (lf 1335443)) (node (lf 1035927981531652230) (lf 94568469331992) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 113263053914246) (lf 131948912230440) (lf 113263053914246) (lf 113263053914246)) (node (lf 9076870067985174806694) (lf 116554004594760) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 112710479126669) (lf 3391859) (lf 7453376400973216923670) (lf 112710479126669)) (node (lf 7449468971) (lf 123158993305624) (lf 7449468971) (lf 7449468971)) (node (lf 13893198023) (lf 954857684774584364) (lf 13893198023) (lf 13893198023)) (node (lf 16175194287) (lf 8265123246295321624660) (lf 16175194287) (lf 16175194287))) (node (node (lf 14161240211) (lf 102263909990440) (lf 909828290939273254) (lf 14161240211)) (node (lf 34638307581975) (lf 112163072213056) (lf 34638307581975) (lf 34638307581975)) (node (lf 1835220) (lf 8265096208204882935862) (lf 1835220) (lf 1835220)) (node (lf 1007723) (lf 5534689829625983565832) (lf 1007723) (lf 1007723))) (node (node (lf 10671579287) (lf 9060401224) (lf 999910180299456586) (lf 10671579287)) (node (lf 12953575583) (lf 94562832187432) (lf 12953575583) (lf 12953575583)) (node (lf 15101321437) (lf 8486511182484352008250) (lf 15101321437) (lf 15101321437)) (node (lf 3162395) (lf 8191264170624869285896) (lf 3162395) (lf 3162395)))) (node (node (node (lf 10000343173) (lf 3473749) (lf 7305793440084505690132) (lf 10000343173)) (node (lf 90068884532267569981440010) (lf 4832165912) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 120410416455883) (lf 918834391084875820) (lf 120410416455883) (lf 120410416455883)) (node (lf 109412288176133265261412394) (lf 1080983764853276744) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 647199) (lf 3391869) (lf 7453277323980437848090) (lf 647199)) (node (lf 62125695688745) (lf 105563585773608) (lf 62125695688745) (lf 62125695688745)) (node (lf 132506252353741) (lf 8486511174787770613804) (lf 132506252353741) (lf 132506252353741)) (node (lf 16175194321) (lf 1080987063388209238) (lf 16175194321) (lf 16175194321))) (node (node (lf 47832447000599) (lf 112161729896492) (lf 7453277332776530870314) (lf 47832447000599)) (node (lf 135802505322647) (lf 126454307012680) (lf 135802505322647) (lf 135802505322647)) (node (lf 122610245066955) (lf 8486511180285328752694) (lf 122610245066955) (lf 122610245066955)) (node (lf 16510730462) (lf 7305586267904576503816) (lf 16510730462) (lf 16510730462))) (node (node (lf 1008911880251736208) (lf 119860458774618) (lf 8781587036667273412678) (lf 1008911880251736208)) (node (lf 12953526449) (lf 1053942375476805672) (lf 12953526449) (lf 12953526449)) (node (lf 15772459235) (lf 1026926274868215872) (lf 15772459235) (lf 15772459235)) (node (lf 3424553) (lf 8781316788803793485836) (lf 3424553) (lf 3424553)))) (node (node (node (lf 1368199) (lf 3440993) (lf 6125057705276382412822) (lf 1368199)) (node (lf 33538124898341) (lf 1035922479140667416) (lf 33538124898341) (lf 33538124898341)) (node (lf 130305886871749) (lf 8412553061706957799468) (lf 130305886871749) (lf 130305886871749)) (node (lf 7315742821) (lf 981901280690258004) (lf 7315742821) (lf 7315742821))) (node (node (lf 7600842271574581133446) (lf 94567060045848) (lf 6494019616045590200356) (lf 7600842271574581133446)) (node (lf 132504104607917) (lf 981879287236476972) (lf 132504104607917) (lf 132504104607917)) (node (lf 14698569923) (lf 8264979114614571089974) (lf 14698569923) (lf 14698569923)) (node (lf 679987) (lf 9150666053121420951658) (lf 679987) (lf 679987))) (node (node (lf 85232590957989897410068490) (lf 954863185889493046) (lf 882806693846089776) (lf 85232590957989897410068490)) (node (lf 94905178124558541550665770) (lf 1026937273742819412) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 14832853149) (lf 8633941019886220738618) (lf 14832853149) (lf 14832853149)) (node (lf 3514795) (lf 7305658325498614562824) (lf 3514795) (lf 3514795))) (node (node (lf 12013887651) (lf 119855827861590) (lf 12013887651) (lf 12013887651)) (node (lf 15235375299) (lf 954868679756480552) (lf 15235375299) (lf 15235375299)) (node (lf 15369789637) (lf 8634031095177303195712) (lf 15369789637) (lf 15369789637)) (node (lf 3309873) (lf 7305658327697637818380) (lf 3309873) (lf 3309873))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3522881) (lf 7305586274501646270484) (lf 77978150488493595035746308)) (node (lf 56628540137507) (lf 1053968763756265483) (lf 56628540137507) (lf 56628540137507)) (node (lf 43435608825923) (lf 125358016593960) (lf 43435608825923) (lf 43435608825923)) (node (lf 15504007335) (lf 8855491103254022799424) (lf 15504007335) (lf 15504007335))) (node (node (lf 352267) (lf 3162479) (lf 8781442895090918227990) (lf 352267)) (node (lf 792728653582860428) (lf 1080969471201902616) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 6376005711) (lf 1035922479140896812) (lf 6376005711) (lf 6376005711)) (node (lf 61030076833839) (lf 1053965471798083680) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 1812111379) (lf 13691486347) (lf 8781559996377811468324) (lf 1812111379)) (node (lf 12416606373) (lf 864793393506025530) (lf 12416606373) (lf 12416606373)) (node (lf 52232641470535) (lf 1053942375476953142) (lf 52232641470535) (lf 52232641470535)) (node (lf 16712130791) (lf 5460866824533992112136) (lf 16712130791) (lf 16712130791))) (node (node (lf 990878240020267148) (lf 1116994971498381370) (lf 936853188446388286) (lf 990878240020267148)) (node (lf 34638576148527) (lf 1080987066341130336) (lf 34638576148527) (lf 34638576148527)) (node (lf 15101321375) (lf 8265096210403906191418) (lf 15101321375) (lf 15101321375)) (node (lf 3326223) (lf 7305766411889671651336) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1089541) (lf 3195211) (lf 6494019607249497178132) (lf 1089541)) (node (lf 26940786663433) (lf 13691486232) (lf 26940786663433) (lf 26940786663433)) (node (lf 1035941177349128326) (lf 1026943867054456872) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16712081637) (lf 1053958868151468104) (lf 16712081637) (lf 16712081637))) (node (node (lf 112711552966797) (lf 3539315) (lf 8781559988681230073878) (lf 112711552966797)) (node (lf 11879702699) (lf 1008922871206674456) (lf 11879702699) (lf 11879702699)) (node (lf 16040714439) (lf 8486457131592242069548) (lf 16040714439) (lf 16040714439)) (node (lf 16040943823) (lf 8486511196778003169364) (lf 16040943823) (lf 16040943823))) (node (node (lf 10182981044251920580612) (lf 116557561364520) (lf 7305766428382346068006) (lf 10182981044251920580612)) (node (lf 105015777091763) (lf 1008911880117026880) (lf 105015777091763) (lf 105015777091763)) (node (lf 16644833492) (lf 8855392018564662329398) (lf 16644833492) (lf 16644833492)) (node (lf 1007709) (lf 7010429355525432049672) (lf 1007709) (lf 1007709))) (node (node (lf 14966579351) (lf 125353654517832) (lf 7453376422963449479230) (lf 14966579351)) (node (lf 12819292335) (lf 1008900880973791272) (lf 12819292335) (lf 12819292335)) (node (lf 15101305041) (lf 8634103149472806371386) (lf 15101305041) (lf 15101305041)) (node (lf 3293467) (lf 5682263784414951669772) (lf 3293467) (lf 3293467)))) (node (node (node (lf 11074117765) (lf 3408215) (lf 7453376399873705295892) (lf 11074117765)) (node (lf 129205167055019) (lf 119852807553048) (lf 129205167055019) (lf 129205167055019)) (node (lf 129207314784459) (lf 8264961094718503436332) (lf 129207314784459) (lf 129207314784459)) (node (lf 130307900137643) (lf 1053965465221333064) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 1302673) (lf 3506557) (lf 7453340374375221149722) (lf 1302673)) (node (lf 62126769446957) (lf 10469687336) (lf 62126769446957) (lf 62126769446957)) (node (lf 1080987069898670284) (lf 8855464070661142249516) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 16175177905) (lf 8486511200076538052698) (lf 16175177905) (lf 16175177905))) (node (node (lf 84023517546408279848181766) (lf 981879286095626284) (lf 936849888971980842) (lf 84023517546408279848181766)) (node (lf 9076626847213796245654) (lf 116561924030548) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 999920078253867210) (lf 8634103147273783115830) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 135255903944894) (lf 7305604282303086018568) (lf 135255903944894) (lf 135255903944894))) (node (node (lf 2617548835) (lf 126457528238091) (lf 2617548835) (lf 2617548835)) (node (lf 5033730115) (lf 112162668757032) (lf 5033730115) (lf 5033730115)) (node (lf 15504007363) (lf 1116998268757803072) (lf 15504007363) (lf 15504007363)) (node (lf 3195179) (lf 828744804203675660) (lf 3195179) (lf 3195179)))) (node (node (node (lf 22541666230281) (lf 3391845) (lf 7305649325995941199894) (lf 22541666230281)) (node (lf 33538393350181) (lf 864791188308672536) (lf 33538393350181) (lf 33538393350181)) (node (lf 121510062301381) (lf 864785691287486508) (lf 121510062301381) (lf 121510062301381)) (node (lf 7315693613) (lf 1053958874728317012) (lf 7315693613) (lf 7315693613))) (node (node (lf 5435957261) (lf 13691346968) (lf 828759099465662500) (lf 5435957261)) (node (lf 1080969475564880044) (lf 1053936881274535980) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 51132995625029) (lf 9150422830154240180278) (lf 51132995625029) (lf 51132995625029)) (node (lf 2023603) (lf 666609718919331852) (lf 2023603) (lf 2023603))) (node (node (lf 120407060603027) (lf 1026920779927552054) (lf 999900284157935664) (lf 120407060603027)) (node (lf 94905178124557991190806554) (lf 1117009266290393172) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 14832804045) (lf 102260353335354) (lf 14832804045) (lf 14832804045)) (node (lf 3211529) (lf 828755799051681800) (lf 3211529) (lf 3211529))) (node (node (lf 55528357437477) (lf 126450683002891) (lf 55528357437477) (lf 55528357437477)) (node (lf 11953868501719538221060) (lf 1053947873035026472) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 15906676933) (lf 1008911876090413120) (lf 15906676933) (lf 15906676933)) (node (lf 3522871) (lf 7010555458514021908492) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 1335429) (lf 3195205) (lf 7305604288900155785236) (lf 1335429)) (node (lf 88859811120682653817520134) (lf 1117019160754192486) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 56630687899719) (lf 981901273039798312) (lf 56630687899719) (lf 56630687899719)) (node (lf 16577781959) (lf 13690912840) (lf 16577781959) (lf 16577781959))) (node (node (lf 1400971) (lf 3342703) (lf 936849887629803542) (lf 1400971)) (node (lf 1062946280693858444) (lf 123151745351704) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 7449731147) (lf 954875282731991084) (lf 7449731147) (lf 7449731147)) (node (lf 13503521126143398363182) (lf 1117018065604640868) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 10134659219) (lf 123155772432480) (lf 7453250308979743342630) (lf 10134659219)) (node (lf 12349489316) (lf 102265051070522) (lf 12349489316) (lf 12349489316)) (node (lf 52232641372183) (lf 112162400550966) (lf 52232641372183) (lf 52232641372183)) (node (lf 16577781943) (lf 6272523563778688778248) (lf 16577781943) (lf 16577781943))) (node (node (lf 6375596059) (lf 1008911878976176192) (lf 936856486981271620) (lf 6375596059)) (node (lf 11732417495893667069982) (lf 1080990364876013670) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 1843297) (lf 9150539925943575281722) (lf 1843297) (lf 1843297)) (node (lf 3277077) (lf 7674728314962298044424) (lf 3277077) (lf 3277077)))) (node (node (node (lf 4630585349) (lf 3342667) (lf 7305703368091958116372) (lf 4630585349)) (node (lf 1333091880732491784) (lf 126454307012632) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 44535120437257) (lf 1053967664244621352) (lf 44535120437257) (lf 44535120437257)) (node (lf 16644882660) (lf 126450683002952) (lf 16644882660) (lf 16644882660))) (node (node (lf 7527046286980775231620) (lf 3424633) (lf 7453223280784909303834) (lf 7527046286980775231620)) (node (lf 11745452199) (lf 1053965465221333016) (lf 11745452199) (lf 11745452199)) (node (lf 62128917192777) (lf 981879282807259180) (lf 62128917192777) (lf 62128917192777)) (node (lf 8855513644349823500462) (lf 8634103163766457532500) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 117108525670533) (lf 126450682626059) (lf 7453376409769309945894) (lf 117108525670533)) (node (lf 135802505339063) (lf 1080969474155085888) (lf 135802505339063) (lf 135802505339063)) (node (lf 52232909905995) (lf 1080963973643943990) (lf 52232909905995) (lf 52232909905995)) (node (lf 761917) (lf 7674512142180183867400) (lf 761917) (lf 761917))) (node (node (lf 15101075615) (lf 131950455947336) (lf 7453376426261984362564) (lf 15101075615)) (node (lf 1441187619047702576) (lf 864791188308672552) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1859683) (lf 8855491099955487916090) (lf 1859683) (lf 1859683)) (node (lf 3162407) (lf 6493920523659648335884) (lf 3162407) (lf 3162407)))) (node (node (node (lf 13221798021) (lf 3391835) (lf 7674755343157132083220) (lf 13221798021)) (node (lf 8633913991695816810634) (lf 128649974317080) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 8634004080183119200394) (lf 9150404810258172526636) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 129207851638955) (lf 1117018059967332424) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 1433739) (lf 9060024331) (lf 8191264180520473935898) (lf 1433739)) (node (lf 91880723694654925561987088) (lf 136349911810088) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 1080987069898653840) (lf 8855491092258906521644) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 1007733) (lf 8855491117547673960538) (lf 1007733) (lf 1007733))) (node (node (lf 100066162565254) (lf 1053936880133685292) (lf 7305793452179133595690) (lf 100066162565254)) (node (lf 16711622839) (lf 125358017052772) (lf 16711622839) (lf 16711622839)) (node (lf 999919527894007962) (lf 8855491097756464660534) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3227907) (lf 828752500516749320) (lf 3227907) (lf 3227907))) (node (node (lf 6644097059) (lf 136353133191288) (lf 6644097059) (lf 6644097059)) (node (lf 13356277955) (lf 1008908577555300392) (lf 13356277955) (lf 13356277955)) (node (lf 8634112179769926238370) (lf 1026932878112227392) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3326251) (lf 6051225687487578062860) (lf 3326251) (lf 3326251)))) (node (node (node (lf 79790579942186610048679940) (lf 3539301) (lf 7305658333195195957270) (lf 79790579942186610048679940)) (node (lf 90673421238057828838834188) (lf 102259413696536) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 130306155323533) (lf 8043645201829859950636) (lf 130306155323533) (lf 130306155323533)) (node (lf 15906726061) (lf 123158993305686) (lf 15906726061) (lf 15906726061))) (node (node (lf 9731940489) (lf 123154362794008) (lf 7674638258362913259556) (lf 9731940489)) (node (lf 1080969475564863632) (lf 864791194482769974) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 12544308438262509764628) (lf 864791189785149494) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 135255098540210) (lf 882787998591647766) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 6862900449933387776138) (lf 102263641669690) (lf 7305793455477668479024) (lf 6862900449933387776138)) (node (lf 102816351084699) (lf 128653330301014) (lf 102816351084699) (lf 102816351084699)) (node (lf 1826911) (lf 1035930175722291258) (lf 1826911) (lf 1826911)) (node (lf 3326217) (lf 828759097586614280) (lf 3326217) (lf 3326217))) (node (node (lf 11611185315) (lf 136348502523990) (lf 11611185315) (lf 11611185315)) (node (lf 125907840311491) (lf 116553870278696) (lf 125907840311491) (lf 125907840311491)) (node (lf 1062975421309026468) (lf 8634058116775067467840) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3473723) (lf 936849886958714892) (lf 3473723) (lf 3473723)))))) (node (node (node (node (node (lf 548869) (lf 3277119) (lf 7674728317161321299980) (lf 548869)) (node (lf 15369281669) (lf 1117012563684425818) (lf 15369281669) (lf 15369281669)) (node (lf 125908377182341) (lf 128649974579240) (lf 125908377182341) (lf 125908377182341)) (node (lf 61029808136231) (lf 8634085138372831739968) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 79174032212100) (lf 3539303) (lf 7305676347593705472022) (lf 79174032212100)) (node (lf 95119232770189) (lf 1035930175722176536) (lf 95119232770189) (lf 95119232770189)) (node (lf 8707800064226900869260) (lf 9150449846254446313516) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 15906676909) (lf 1026940575498928218) (lf 15906676909) (lf 15906676909))) (node (node (lf 11879456905) (lf 136348502523928) (lf 936849888569327652) (lf 11879456905)) (node (lf 1466531) (lf 981884784794615862) (lf 1466531) (lf 1466531)) (node (lf 121510330785941) (lf 9150449851752004452406) (lf 121510330785941) (lf 121510330785941)) (node (lf 8121147495) (lf 792724801734443046) (lf 8121147495) (lf 8121147495))) (node (node (lf 10537361557) (lf 981886982677020730) (lf 8191246178216592326704) (lf 10537361557)) (node (lf 855786745484361882) (lf 1035947771532460122) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 105784551419033653416149022) (lf 112162668986426) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3293453) (lf 855785093397463048) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1204363) (lf 3227975) (lf 7453223277486374420500) (lf 1204363)) (node (lf 819750800901554310) (lf 1117024658043895920) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 98531217785703672605851654) (lf 123151745466408) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 135805726941383) (lf 128656551526472) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 9887652990688889487364) (lf 3482023) (lf 7305793441184017317910) (lf 9887652990688889487364)) (node (lf 7449485359) (lf 136347495497752) (lf 7449485359) (lf 7449485359)) (node (lf 14027448519) (lf 1053954474534322220) (lf 14027448519) (lf 14027448519)) (node (lf 132507192090799) (lf 1008922871206690900) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 12013723795) (lf 136349911965816) (lf 855785095410728998) (lf 12013723795)) (node (lf 1499191) (lf 1080966175620202554) (lf 1499191) (lf 1499191)) (node (lf 12618104419007622332438) (lf 1080976072969682998) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 25233924212) (lf 7305541231908302716936) (lf 25233924212) (lf 25233924212))) (node (node (lf 1302679) (lf 13691347016) (lf 999907981276201030) (lf 1302679)) (node (lf 106115691372703) (lf 819749693805658152) (lf 106115691372703) (lf 106115691372703)) (node (lf 193520556802128) (lf 8855419042361449857082) (lf 193520556802128) (lf 193520556802128)) (node (lf 3293463) (lf 8191246156226359771144) (lf 3293463) (lf 3293463)))) (node (node (node (lf 4630683653) (lf 3342673) (lf 936849887495585812) (lf 4630683653)) (node (lf 90067113590792198824411146) (lf 100059182333976) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 12175328513094792527882) (lf 6863008545114027376684) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 58830516477995) (lf 1026940568519524424) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 385035) (lf 3187075) (lf 828755800259641370) (lf 385035)) (node (lf 16040583343) (lf 94568469332008) (lf 16040583343) (lf 16040583343)) (node (lf 101553901350691461298454544) (lf 8855419034664868462636) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 1657386792527724592) (lf 9150666041026793046100) (lf 1657386792527724592) (lf 1657386792527724592))) (node (node (lf 30238247673875) (lf 819749699509993516) (lf 8781559997477323096102) (lf 30238247673875)) (node (lf 105015642841239) (lf 119857237147720) (lf 105015642841239) (lf 105015642841239)) (node (lf 104576584825607806998102042) (lf 8855419040162426601526) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 16577847487) (lf 6493929528659879837704) (lf 16577847487) (lf 16577847487))) (node (node (lf 105563720745104) (lf 13691314262) (lf 7674755370644922777670) (lf 105563720745104)) (node (lf 106115691389105) (lf 1008906378532012072) (lf 106115691389105) (lf 106115691389105)) (node (lf 6913024067) (lf 105558888218688) (lf 6913024067) (lf 6913024067)) (node (lf 3326247) (lf 7453151215494289850380) (lf 3326247) (lf 3326247)))) (node (node (node (lf 581639) (lf 3318163) (lf 828747003898052630) (lf 581639)) (node (lf 33538393350187) (lf 954857684640038936) (lf 33538393350187) (lf 33538393350187)) (node (lf 130306155323595) (lf 837764094462738476) (lf 130306155323595) (lf 130306155323595)) (node (lf 1071985919098699946) (lf 1117021358502264904) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 1433759) (lf 10470121496) (lf 7010510435711887654948) (lf 1433759)) (node (lf 132503030849709) (lf 112161730035756) (lf 132503030849709) (lf 132503030849709)) (node (lf 14698586323) (lf 918836590779252790) (lf 14698586323) (lf 14698586323)) (node (lf 1007699) (lf 8855491123045232099428) (lf 1007699) (lf 1007699))) (node (node (lf 50031738740763) (lf 864791193341919286) (lf 8191264189316566958122) (lf 50031738740763)) (node (lf 34638576115755) (lf 116558702231636) (lf 34638576115755) (lf 34638576115755)) (node (lf 15101305051) (lf 8043645209526441345082) (lf 15101305051) (lf 15101305051)) (node (lf 3350935) (lf 6272640657369000624136) (lf 3350935) (lf 3350935))) (node (node (lf 11476983971) (lf 1053958870097805396) (lf 11476983971) (lf 11476983971)) (node (lf 14161600707) (lf 1116994970222805032) (lf 14161600707) (lf 14161600707)) (node (lf 107598678076771388835266596) (lf 8265096213702441074752) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3178801) (lf 7010501415318493364236) (lf 3178801) (lf 3178801))))) (node (node (node (node (lf 286739) (lf 3408193) (lf 8191264172823892541452) (lf 286739)) (node (lf 56627600613411) (lf 1035953265466703883) (lf 56627600613411) (lf 56627600613411)) (node (lf 1026937276495052932) (lf 13690912808) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 13208400238163494748198) (lf 8855464081656258527296) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 1138699) (lf 3457387) (lf 7305703369191469744150) (lf 1138699)) (node (lf 130304007577765) (lf 954868679756480536) (lf 130304007577765) (lf 130304007577765)) (node (lf 1695823) (lf 981879282807144492) (lf 1695823) (lf 1695823)) (node (lf 62129856929895) (lf 1117012568046501978) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 14027202705) (lf 102265051504698) (lf 7674728330355460833316) (lf 14027202705)) (node (lf 12282388627) (lf 1053942378832674870) (lf 12282388627) (lf 12282388627)) (node (lf 14295802005) (lf 981884780365283382) (lf 14295802005) (lf 14295802005)) (node (lf 7986798647) (lf 101166881923120) (lf 7986798647) (lf 7986798647))) (node (node (lf 14832345237) (lf 1035930178205564986) (lf 882809992917844030) (lf 14832345237)) (node (lf 1564735) (lf 1026943870812586080) (lf 1564735) (lf 1564735)) (node (lf 123710025195727) (lf 1117004870257147962) (lf 123710025195727) (lf 123710025195727)) (node (lf 3244303) (lf 936849886690279432) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1597587) (lf 3457353) (lf 7305658332095684329492) (lf 1597587)) (node (lf 8486322024707295297670) (lf 102265050841112) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1035941177349128326) (lf 1008926169741606952) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16175128805) (lf 981901273039798344) (lf 16175128805) (lf 16175128805))) (node (node (lf 112711552868493) (lf 3424627) (lf 7674737329858134196246) (lf 112711552868493)) (node (lf 4228243495) (lf 125358016593944) (lf 4228243495) (lf 4228243495)) (node (lf 14966972619) (lf 8043735273822407524396) (lf 14966972619) (lf 14966972619)) (node (lf 16040943847) (lf 8634058127770183745620) (lf 16040943847) (lf 16040943847))) (node (node (lf 7748434236364146507923) (lf 105562444922920) (lf 936849888703545382) (lf 7748434236364146507923)) (node (lf 11437512784544503578662) (lf 954868684588482624) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 16644833492) (lf 8412670160794827784246) (lf 16644833492) (lf 16644833492)) (node (lf 1007707) (lf 6124985639985762959368) (lf 1007707) (lf 1007707))) (node (node (lf 12819095707) (lf 119855827861576) (lf 1071967774337515594) (lf 12819095707)) (node (lf 12819325111) (lf 112161729118248) (lf 12819325111) (lf 12819325111)) (node (lf 15101321425) (lf 8634085135074296856634) (lf 15101321425) (lf 15101321425)) (node (lf 3195163) (lf 8781559980984648679432) (lf 3195163) (lf 3195163)))) (node (node (node (lf 11074084997) (lf 3490133) (lf 7453367392674450538516) (lf 11074084997)) (node (lf 129204361732267) (lf 13690535960) (lf 129204361732267) (lf 129204361732267)) (node (lf 129206509478091) (lf 7822239236948668891180) (lf 129206509478091) (lf 129206509478091)) (node (lf 109412288167125515646877738) (lf 1117012562409111624) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 81605370723245044590002182) (lf 3416479) (lf 909828290133966874) (lf 81605370723245044590002182)) (node (lf 35737416605737) (lf 10469572648) (lf 35737416605737) (lf 35737416605737)) (node (lf 123709085556881) (lf 8634085127377715462188) (lf 123709085556881) (lf 123709085556881)) (node (lf 16175194289) (lf 1080990361923141718) (lf 16175194289) (lf 16175194289))) (node (node (lf 47832447049751) (lf 954857688331354156) (lf 882806693443436586) (lf 47832447049751)) (node (lf 7010591510958326464662) (lf 128653330301000) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 122610245066907) (lf 8634085132875273601078) (lf 122610245066907) (lf 122610245066907)) (node (lf 16510730430) (lf 7453160220494521352200) (lf 16510730430) (lf 16510730430))) (node (node (lf 123158188507280) (lf 123158993657952) (lf 8191291228506517274698) (lf 123158188507280)) (node (lf 106115624272048) (lf 1080963973643681832) (lf 106115624272048) (lf 106115624272048)) (node (lf 15369789635) (lf 1035933474257174592) (lf 15369789635) (lf 15369789635)) (node (lf 3457321) (lf 6051207673089068548108) (lf 3457321) (lf 3457321)))) (node (node (node (lf 1630343) (lf 3490145) (lf 6272631657866327261206) (lf 1630343)) (node (lf 24741897609229) (lf 1053936877918584856) (lf 24741897609229) (lf 24741897609229)) (node (lf 112713566560397) (lf 8633913990591875072044) (lf 112713566560397) (lf 112713566560397)) (node (lf 7315742765) (lf 1008922878454530132) (lf 7315742765) (lf 7315742765))) (node (node (lf 1187857) (lf 105562176487448) (lf 7010528450110397169700) (lf 1187857)) (node (lf 132503030833297) (lf 1008900885000749100) (lf 132503030833297) (lf 132503030833297)) (node (lf 14698569875) (lf 8412553067204515938358) (lf 14698569875) (lf 14698569875)) (node (lf 111830139851395718072385586) (lf 891787500862357512) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 102815008792731) (lf 100064886964278) (lf 891813893100847152) (lf 102815008792731)) (node (lf 94905178124558541550665754) (lf 1035944472997576788) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 15101305045) (lf 9150449853951027707962) (lf 15101305045) (lf 15101305045)) (node (lf 3547567) (lf 7453232278088559411208) (lf 3547567) (lf 3547567))) (node (node (lf 15235113123) (lf 119856096297046) (lf 15235113123) (lf 15235113123)) (node (lf 8338874188302428700867) (lf 105558888153128) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15369789605) (lf 8855392024062220468288) (lf 15369789605) (lf 15369789605)) (node (lf 3359031) (lf 7453232280287582666764) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 1106053) (lf 3547567) (lf 7453160227091591118868) (lf 1106053)) (node (lf 56628540203047) (lf 1080990361923141643) (lf 56628540203047) (lf 56628540203047)) (node (lf 56629748359235) (lf 128656551526440) (lf 56629748359235) (lf 56629748359235)) (node (lf 16577847527) (lf 9150639008433912496192) (lf 16577847527) (lf 16577847527))) (node (node (lf 614411) (lf 3260783) (lf 882806692101259286) (lf 614411)) (node (lf 1062946280693907620) (lf 1116998268757737496) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 7449747535) (lf 1053936877918814252) (lf 7449747535) (lf 7449747535)) (node (lf 13503521126143666995246) (lf 1080987069562355808) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 1812127763) (lf 116558702665812) (lf 8191291207615796346916) (lf 1812127763)) (node (lf 12416606357) (lf 102265050955834) (lf 12416606357) (lf 12416606357)) (node (lf 52232641470487) (lf 1080963973643829302) (lf 52232641470487) (lf 52232641470487)) (node (lf 16712130743) (lf 5534653800828964536328) (lf 16712130743) (lf 16712130743))) (node (node (lf 1302559) (lf 105562176553024) (lf 999903583229689918) (lf 1302559)) (node (lf 34638576148511) (lf 1117015863360159840) (lf 34638576148511) (lf 34638576148511)) (node (lf 14967070927) (lf 8412670162993851039802) (lf 14967070927) (lf 14967070927)) (node (lf 3178773) (lf 7453340364479616499720) (lf 3178773) (lf 3178773)))) (node (node (node (lf 872488965) (lf 3244363) (lf 7231889370199221420052) (lf 872488965)) (node (lf 26940786647049) (lf 10469687320) (lf 26940786647049) (lf 26940786647049)) (node (lf 44535120453701) (lf 1035951066443415592) (lf 44535120453701) (lf 44535120453701)) (node (lf 136355549855972) (lf 1080980466318344264) (lf 136355549855972) (lf 136355549855972))) (node (node (lf 6346382602072256233604) (lf 3252619) (lf 6272631660065350516762) (lf 6346382602072256233604)) (node (lf 11879702695) (lf 1053958868151468056) (lf 11879702695) (lf 11879702695)) (node (lf 16040845519) (lf 8634031084182186917932) (lf 16040845519) (lf 16040845519)) (node (lf 16040943791) (lf 8634085149367948017748) (lf 16040943791) (lf 16040943791))) (node (node (lf 10537312403) (lf 9060401192) (lf 7453340380972290916390) (lf 10537312403)) (node (lf 101717107957927) (lf 1026926278626541632) (lf 101717107957927) (lf 101717107957927)) (node (lf 1794139) (lf 9150539923744552026166) (lf 1794139) (lf 1794139)) (node (lf 1007677) (lf 7231790284410349322248) (lf 1007677) (lf 1007677))) (node (node (lf 14966841503) (lf 126452897726536) (lf 7674755366246876266558) (lf 14966841503)) (node (lf 12819292319) (lf 1053936877918584872) (lf 12819292319) (lf 12819292319)) (node (lf 1843421) (lf 8855464078357723643962) (lf 1843421) (lf 1843421)) (node (lf 3326235) (lf 6051198665889813790732) (lf 3326235) (lf 3326235)))) (node (node (node (lf 13221601413) (lf 3424599) (lf 7674737328758622568468) (lf 13221601413)) (node (lf 129205167022243) (lf 123151745089560) (lf 129205167022243) (lf 129205167022243)) (node (lf 129207314800843) (lf 8412535047308448284716) (lf 129207314800843) (lf 129207314800843)) (node (lf 131407411962059) (lf 1035953265466703944) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 1433745) (lf 3539325) (lf 7453367395972985421850) (lf 1433745)) (node (lf 62125695672337) (lf 123155772080168) (lf 62125695672337) (lf 62125695672337)) (node (lf 1008921229322190992) (lf 9150611975841031946284) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 132507057660081) (lf 8634085152666482901082) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 84023517546408279781031942) (lf 1008900883859898412) (lf 999900283755282474) (lf 84023517546408279781031942)) (node (lf 9076653869361651826838) (lf 13691486294) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 999920078253867162) (lf 8855464076158700388406) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3162371) (lf 7453178234893030866952) (lf 3162371) (lf 3162371))) (node (node (lf 2885984291) (lf 128656551796842) (lf 2885984291) (lf 2885984291)) (node (lf 6644342851) (lf 954865381221548072) (lf 6644342851) (lf 6644342851)) (node (lf 15504007331) (lf 954875284074168384) (lf 15504007331) (lf 15504007331)) (node (lf 3244331) (lf 7305586270103599759372) (lf 3244331) (lf 3244331)))) (node (node (node (lf 40133852274697) (lf 3424613) (lf 7453223278585886048278) (lf 40133852274697)) (node (lf 26941055082509) (lf 100060390408216) (lf 26941055082509) (lf 26941055082509)) (node (lf 130306155323589) (lf 918839888643096620) (lf 130306155323589) (lf 130306155323589)) (node (lf 16175177963) (lf 1080980472492589140) (lf 16175177963) (lf 16175177963))) (node (node (lf 3288473609) (lf 116557292929048) (lf 7010555471708161441828) (lf 3288473609)) (node (lf 1080961229026328720) (lf 1080958479038808108) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 12544308438262509879364) (lf 864791188845625398) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 1859795) (lf 936830094205911060) (lf 1859795) (lf 1859795))) (node (node (lf 120409073885339) (lf 1035927978913873974) (lf 1071957878195994672) (lf 120409073885339)) (node (lf 105015911276715) (lf 119857237147734) (lf 105015911276715) (lf 105015911276715)) (node (lf 14832803997) (lf 981886979388538938) (lf 14832803997) (lf 14832803997)) (node (lf 3227913) (lf 7231889363602151653384) (lf 3227913) (lf 3227913))) (node (node (lf 55528357404677) (lf 126453166162006) (lf 55528357404677) (lf 55528357404677)) (node (lf 11953940559313576148996) (lf 1080969471201902632) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 15906676901) (lf 1116998268757917760) (lf 15906676901) (lf 15906676901)) (node (lf 3359035) (lf 7453277316283856453644) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1597573) (lf 3227973) (lf 7453178241490100633620) (lf 1597573)) (node (lf 88859811120685952419553286) (lf 1080992562489983082) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 47834057990211) (lf 1008922871206674472) (lf 47834057990211) (lf 47834057990211)) (node (lf 16577781927) (lf 119860458373192) (lf 16577781927) (lf 16577781927))) (node (node (lf 1663115) (lf 3375473) (lf 999900282413105174) (lf 1663115)) (node (lf 1433647) (lf 125351037042712) (lf 1433647) (lf 1433647)) (node (lf 6375989319) (lf 981896880496263212) (lf 6375989319) (lf 6375989319)) (node (lf 13503516619794991923246) (lf 1117019165116268646) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 10403094675) (lf 125354795688036) (lf 828759099599880230) (lf 10403094675)) (node (lf 12349489300) (lf 981886983817871418) (lf 12349489300) (lf 12349489300)) (node (lf 65427317907479) (lf 981896881167351862) (lf 65427317907479) (lf 65427317907479)) (node (lf 2039929) (lf 6493884492663606050824) (lf 2039929) (lf 2039929))) (node (node (lf 4228112407) (lf 1035933474257109003) (lf 999906881764573252) (lf 4228112407)) (node (lf 11732412989545260630046) (lf 1117019161895043174) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 1585320401457348688) (lf 981886979388653626) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3162391) (lf 8191237149027105013768) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1409392645) (lf 3178833) (lf 7453277320681902964756) (lf 1409392645)) (node (lf 1400875) (lf 128653330300952) (lf 1400875) (lf 1400875)) (node (lf 1477220814650114056) (lf 1080990361923141672) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 16644964582) (lf 128649974693960) (lf 16644964582) (lf 16644964582))) (node (node (lf 139275) (lf 3449251) (lf 6272640667264605274138) (lf 139275)) (node (lf 12819226795) (lf 1080987063388209176) (lf 12819226795) (lf 12819226795)) (node (lf 62127843385361) (lf 1053936877918928940) (lf 62127843385361) (lf 62127843385361)) (node (lf 1974385) (lf 9150611997831264501844) (lf 1974385) (lf 1974385))) (node (node (lf 14295474325) (lf 126453166161960) (lf 7674737338654227218470) (lf 14295474325)) (node (lf 101717107859607) (lf 1116998271174115392) (lf 101717107859607) (lf 101717107859607)) (node (lf 52232909840411) (lf 1116992771199778870) (lf 52232909840411) (lf 52232909840411)) (node (lf 14020074998952721350716) (lf 8191020976244990836744) (lf 14020074998952721350716) (lf 14020074998952721350716))) (node (node (lf 12953297041) (lf 136348502523976) (lf 7674737355146901635140) (lf 12953297041)) (node (lf 175926223028284) (lf 100060390408232) (lf 175926223028284) (lf 175926223028284)) (node (lf 6913040483) (lf 9150639005135377612858) (lf 6913040483) (lf 6913040483)) (node (lf 3211559) (lf 828743704692031500) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1105927) (lf 3440987) (lf 8191264177221939052564) (lf 1105927)) (node (lf 8633913990596238000266) (lf 131948911853592) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 8634058124478226456714) (lf 7084387488397454164012) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 1071986469458690250) (lf 1053968763756265544) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 1695883) (lf 100064618266635) (lf 8781559990880253329434) (lf 1695883)) (node (lf 91882494582086001678942224) (lf 819749700650844204) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 1728595) (lf 9150638997438796218412) (lf 1728595) (lf 1728595)) (node (lf 1007735) (lf 9150639022727563657306) (lf 1007735) (lf 1007735))) (node (node (lf 819742003734659206) (lf 1080958477897957420) (lf 7453367404769078444074) (lf 819742003734659206)) (node (lf 136902151184567) (lf 126457528680550) (lf 136902151184567) (lf 136902151184567)) (node (lf 1810525) (lf 9150666024534118629430) (lf 1810525) (lf 1810525)) (node (lf 3252619) (lf 7010501413119470108680) (lf 3252619) (lf 3252619))) (node (node (lf 11208532131) (lf 116557561380948) (lf 11208532131) (lf 11208532131)) (node (lf 13624713411) (lf 1026922976333217832) (lf 13624713411) (lf 13624713411)) (node (lf 1876069) (lf 1053954475876499520) (lf 1876069) (lf 1876069)) (node (lf 3375405) (lf 6493947545257412608012) (lf 3375405) (lf 3375405)))) (node (node (node (lf 79791760533807327459983364) (lf 3359079) (lf 7453232285785140805654) (lf 79791760533807327459983364)) (node (lf 90673421238059478307602444) (lf 112162668757016) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 121509793800333) (lf 8265006130714777223212) (lf 121509793800333) (lf 121509793800333)) (node (lf 16175177957) (lf 126457528238166) (lf 16175177957) (lf 16175177957))) (node (node (lf 1187981) (lf 123154631229464) (lf 855785095276511268) (lf 1187981)) (node (lf 1466419) (lf 100066027700278) (lf 1466419) (lf 1466419)) (node (lf 14832804051) (lf 8043645207327418089526) (lf 14832804051) (lf 14832804051)) (node (lf 991349) (lf 765696606900404250) (lf 991349) (lf 991349))) (node (node (lf 8043492070650799079562) (lf 102263910105146) (lf 7453367408067613327408) (lf 8043492070650799079562)) (node (lf 104466155454634) (lf 131951865233494) (lf 104466155454634) (lf 104466155454634)) (node (lf 53332690034775) (lf 1053944574500208698) (lf 53332690034775) (lf 53332690034775)) (node (lf 3178765) (lf 7231916385199915925512) (lf 3178765) (lf 3178765))) (node (node (lf 125905692565667) (lf 1035947767908483083) (lf 125905692565667) (lf 125905692565667)) (node (lf 125908377182403) (lf 5771952168) (lf 125908377182403) (lf 125908377182403)) (node (lf 1892455) (lf 8855419045659984740416) (lf 1892455) (lf 1892455)) (node (lf 3506491) (lf 999900281742016524) (lf 3506491) (lf 3506491)))))))
set_option maxRecDepth 524288 in
private def p37833 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x112a9afd2f710851d7e030875ea6bb1e2c067535ba52e086a9a8d351019d22b646788ad0ddd4d6636c82faa6af0184119803b00f94d561b48398a6a74bdc3f5442d87ba10b2952c06125a2219c3e28219001e001495252d180c21dec3d392d0a5874b0c10f53518f22201e44c8806a69f1b6417b534d84c60bca9a5c117033202541b4832d02d24cbc96387b0a557005406792ab0eb54d2608e831ea68f219c3ed534580d606d40ad481f916e207a9a1c6cf241d4d0608e9306905b202c416533f878e4cf636782faa677202499cc8670f694b6e96d80cea66f1e34067533586d24ab606792ad02d11e663cc8132a573077c95c533380c203c4051807f26634bdc3c1532f822e0542123c369048d4cb62b084e50afe150a943c06d250d4cae04a8246a6530e3416783c4a64f0b3c1698e148ff3233c3fc532591321f62991c35b06a54c86423880b0f114c7e051931d8fb6219c3c3531b82020a3417953198132040414692e6a62f22f440847658eca211a98ac1f306454c4e15b82268e471c8c988c73f1176233c46647cf914e1f3a392c6ff09c6158c392476d8eda213a943c2b7250d2176467885ca61f0b641de480da58e1f5a3fbc7f711b2203245ec8bf11794c363c980cea48b04c418f4849919e21223e9c7d3248a0b72972c1d925ca4a4a3b8c3bd0ee21fda985c0ff25791e663cc88c90ee94c2625580eca57f03f495f528b81aa036c945530780d606cc19d8158a60b0f24981c105038d4c0606792ab0fa94bfe46387d2a5fb013c90f52fb83b2181c11052f9916e1f0297bc8b70eed4bb6032823525d94bd603180cf258a055a979c8d90fed4bc608692ef8b76073a965c7d525960b7a976c03900f91e064648780a5d74a3c16f51f78dde1cfc8fb88aaa5d31e2c3e980cf02ce093294ec6ef253a21ca973c055016d4b5604a806503b24b54972c24925c71efc970c8c90fa94b0e96187c0a5bf019496a52dd819e029496dc78b118e1dfa95fc099009602da3b3c82d0ecb033c3b387948eb31ef43e287590eca1dcc41592be904f1e3c067475f819e1e2c3c787590ebe1dcc41392bfa57e020296cc8b7104d4b5e3de92d583b2086a6ddc2451b754b4e1ec851d08554b4603e800302a14b3e0279210a59b028c16e8781259723243f44087809a021a964c09f094a03b2960d2c1019d4b1e45b87a2a58b1e8c961c8b70f1d4b063c8923d02a11fb63b287eca57f001c21352bd81320634945479f918e1e7a95dc07d251b033c9468772a5730b0c0368339044d4ade44c87b2a56b0ce418e52a1a5421ef2959c19902a14ac646387bca55f23243d74823918e208a956c7af255723243c6418181360602954c0d505e54a9e08e81588f4b1e9444c87c2a54b054403e92a38f3e4a864638772a53f23243cc529d91b222aa94ac09d252948be04f922ea5371d943e252998096021a445c8cf11154a5e3e280cf0eca1e4a94ac2bf04b94a4e0ec8218a5230b74947c0cf0fce4a36463878aa517014c05b528980da0b0c943c1df044d4a1603682c303be08a2452c6c50ed71dac452520580a248120c2c09b03091fd6354874e8edf1dbc3fa41eb83d207ac37e472589f2213c392876d8eda230a406c80d077d4a0e056848ca5031c1c390526da4da1fda3b4c8bd0ed220441de527b86060c7a2d1c73f0b4649ec466527fa46600ca3b8c771101949f640687ef91b21fba93dc8cf10d51bb63768330a4f315ac3a15277829a0cc293ac213065d22be45786eea4e7134436d484b917e212a938c7130e9d49be09586fc8f571db43d547ff90c621c43ff485b91b2216a936c8d9117149ae377885f117e22ba429c8d910a549a61c083830622096a933d2630df90bc617882e901d949963648742a4c700b401785dca4c307bc160825aa4bf1c4492ec14d0a49496e15f8258a4b30af412d52578aea1a14200848290db19ec2b584550905137645e88bf10d9135626a80d909b9495638184e109ed494e0f181e1070949461c08385249f02740f082bf04b549361d18380a49715c40e581c903520f3a906c3e52419492604f84ad07ca1182923c7bd248b231c3f3524381b203a40e4524180de10b2044c105011148fe414923d91321e92217c42f2477184c30e86fca4730c1418e523781be039401952358e7e21dc45f88d0a467078c0f286fca46301bc256842ca45f12bc230522d8e5614d2915c105034e071a914c4b701d9489e09184f0a44b15c42445223895248860d5859aa43f0414908521d823a050a0e8c5710919072e0e880d50395486e3448742a43316cc90bc4a909b5485617d80e70399484e034810701154846034808aa41f042c1e682faa41b027c256845aa41716e43a145ab8b561d0a2d6c1ab039216b43a15203813e0f7c9015209894e481e03783dd085d481603481090111480e23184a508b5480639f83bd119a233c40751ff840e080401951fd8d1247ee2bc8742a3f3150439f885b23ef236446551f58ca647ce160825ca3e3079c12c51ef8dfe1c8c2f191ed917621d64678874a3d709e48f4c73f0fc6229c46951e78d1247962b88742a3c71bfc3848724a3c304b40bf47278dfe1c9a8efc6ff23bb1c2c39251db89d213ac01951d98ce60b5436351d78e620c041c8838906d947562b0872f0afe13942a051d385aa19cc13c51d1842608e2390c6ff0e41) (ReplayFast.packedGroup 6 0xa943c68fe304d209243eb88b70f824a4c118921f009e42f23c6c32d033e076404a82a506d21e4a3bbc2a5223a430c83f8fef012a066c1b4811704d2092c2c0c7db10ce1ed40b444358d12120a216c19b00ca0cb499744218b66488a067c5810f5e44dc8bd90d522b63e5c8528065054608d4049919303b203dc0cc80cf02c2412c07f92bc819f1eb40cc80f703b2024c11a82a300ca033c08b80f703b2024c11a82a300ca00e49768773118e1d5c3de92e9002a086c24783d1084246d4037842c819f412c21a92d5049217fc3eb87d5116e23243bb878d0fd201f404280cf05be00f420d9338886b0994971442d80ca10b421a87730bfe231c96b442d80fa00f421691b28f5b066407b81d9012608d4151806501fe1eb40b0904b257b063495e931f04c646e412487d511921e343f493a105ba4b948db47ad822e066407b81d901260a8c3d682490fae22dc3bb92ed26ae412c971c31b22151eb607b809304c64c2c82592ed0ee6231c3d6816a8f67024c97147af8b021ebc891911d1ede430c83f809506d2066c08b87b302d14ef618d90eaa7774c7c8a252e7812a0264126824b03ae098c97390ea8f67045c1b48095054a1ec43d988b711321e6c3ec824d04960014131930b2062058409947a3822e066c1b48095054a1e8c0b445858b0a055c3d39351a7720e7a2c2c58526a20e7a3d1c061012a1ec43d988b711321e8c3ec932f04960584131930b20611ebe2c08065055e1ebc196906b21223d3c844809303360da40ec824d0faa1f6c46488670f1a200c3da93bb2166066c07f81ab277a0eec0e393c1812606340b48115202d4ef6157839aa77703dc067848f2742128c85890b50206202636687b98b76136a3d7c2af00ca1ebc7ab90cd219641ac07b8235012a07640cf9293254a1f040b088b7203e1f5c985826304911ebe157809303361ee40cd82af013245348448f7b046a03dc95280ff02c240e40c68053261602e4344931f0f5e20249d8c1cb267716dc3a1531f835616c40e447afa7621d446a286f10cc916069de85810f5e448c88e8f6f21863fbc152809506d203dc01b8269263e092a972c3bb0b76072a3d7c32d277641aa2c0d3bd25ca4ef43d7809303361604891911d1fde0a941b482690f16092a2c0c19b0126019415785811f0645348488ff706d2076408b80f1006e09343eb87d5116e23243ae87c10f1a005411080cf07a210842ff848f2306201603784348b030abc0cd80930b021ee61b481d90f2709343c5c7d51192200c1cf4581855e066c049853721123dec7f8823501ee20140cd82af01ee08d495281612072454c01b80650126459c2c085bb22ca4e843c5831b118e43cc3dc81d504ee07e22c0d1670f260abc032819b01264cec9bb848f0b0212546a7916527864efe08684daa67716142bf80cf1a9e1e2c9e188c71aa21dfc16a80a290130abc0cd80930a6e0eec3c99167100b06ac2d8933b0b351e4e08b82af00ca066c049839d100a202445b88670f461e4c0ab8585019d4ef689b917b21aa456c7cb90010546024c0ec80f7276f00dc134931f04914ce625d91b3236a48248db47afa7821ebc972d0c31eae43347f190cb00ca0abc11a809104d24b923d7d3c1276e024c0cd93bf0336024c15787af229a42441b481d9022e4b8e0b6932504991ebe15787af07764b8c11a93390b624d563958532a677019424784b3096e4b0c8b0860722d14ce65e2855d0ab2139c2db83610a5d4b8e0cd80931ef63d3c1b49355022e4cec0b647af855e066c0499339277a08d4971811702d61ebc464880307394ef67bd83690706338a99cc19b01264ef4971811726723dec7f880f7006e05ac3d688c70efe029299cc2af00ca066c049836926714b8e1578065012642247ec8369252609a4971824aa77b0abc0cd8093046a0b3c7bd8f4f06d2045c9de53c58cfa0a629e1c6a30ea54f069e090c3065a41aa9e0c09303364eec9dfd123223a41fc7f782a506d2045c13493bd82da092c992d3250f654eee04982af065a42447a790891fb203dc1b481d9006e09a498f824c814f219c3c380a6a76f433c8c993ad276e44b29dcc86710114ed6157806503364d549da9292a76f0abc032819b0126454c84d93b306d2045c99cd29302da4ce43e253b58f8222dc40253b3a2e208d47c653b18aba4ebe3798750a75b44b4196909a907b202c41e5213809e484a9d5c8c70f594ea604880f304ee4e9e02080a2a74b026c0d8939aa747077c1045301a60209328f9c09d23e54e8607d8495019d4e7e025921e8f231e44067534b80ca4d2a9cec10f094e03b29cdc10f273312a4076479d91321e729cbc43b272b1b042615393812a4bd29c8c8230ee51d9e03080970ece4da29c7c8a9102e20541e2538da55e20929b6c06126d94e2e06788350f194e261ec9360a5874b0c067538785524a4a9c2c825106b232441a5383813a0ad4076445f813e117a9c0c061019e1e2c4638773010200149ad537f85de03b2962c0cf258a054a230c09f08c14df603682b701d94dee21e84c0a6ef066c0499376a6f30cb49525377822e4dd619692f4a6e7036417d5371806e029a9b7d2f70fad4db611a82e3248e4a4a9b4c49100c20f649b4536b80c24da621d84268f1f1e3c0675367907e130a9b2d2db01451e3e3c792f701011e563ca80cea6c7143c29a53618c8a)) (q (ReplayFast.packedGroup 6 0x1f6c0d380ff22b6066c0498065064e1ebc81c811525aa0754879915326b64d4494c535b80aa069c07f80f726b64c343ca87ed108e4d8497582e304c60eec05d81cf0f8a16742629164a6c317fc35f935d8e5618fa9adc1a726a34ccc1ad81cea66716c42dd9167092a459297dc48f0bfe106c2199160a5cf136c3e284d8a5ab069c3d79039007203dc11a82a300ca08643df929b0ef64c3424780810eb60f4420a92d1a48245823d7c053031a1eba3edd15b03360c9c1a79089254a058481c8053031a1f6c3d747a387324e7c3d1804e9007093497088028f47076404a82a300ca0c9c07f87a31f2e435411a80f7265e1efc94d92f925c21dec124826304ca4c2c885904b00aa045401c87d5017602dc3ad808102c215e485292d5104e06748dc92d126894b561e8848f082a49048da47a383b20a8c19387a3034e4b5411882351ec63d5c02a87af031a033c08a8f3aa5ab1e8c0d380ff03b20a8c99787bf25c20934124836904c6099485e8055017602dc2bc815b25a300b43e047a383b20a8c3d182351eae0da40cd878b8f1609323d1c1d905464cbc3df929b25c20934124836904c63d5c835930b01ee067c9688161203d0d5e08a91d2869f0d3c37a83568733013c19390c3226e447489183690556066c1cc8fef04d21e2c1254399a26e4474891804f064e4e7c7b790c30f4641fc0d3819b06d20e6496a818d20610e6607f82ab038e4b9c1dd87d9100e0e6296ad0c3022a066c155836902d24d443da4585834616123e9c2a10fa54b3604892cca5a702449b252c380ca4d6a94cc065258510be037842ea49703ec9cb476789321d9a90ac2a326d91d660338758a3a70aac0674247812a091a46cc0f926f5235e04b936091ab025c9c448d3855e4dda468c06725f5233e24d92d29197024499948c98af2492a463c10b2429022e037808a917f041c94c48b780de4e72457c49326d5229e0489370913b0aa496a408180c2020203ec06100f9020e030808280ff018403f408580c20212326c72d0c99193e396864e8c971cb432546498e5a19222a3c72f0a8d150639785408bcb1c042f245e78e02179a0b4c09302d10866032821884930254124416b812605aa0b6c09302d9109e0338426814702440514447812e111a212c067084910ae033842a8853019c214421d80ca0872110c0650441086e032821a843f019410f415780c6055a0a9c06302a50556031815482a3018c0a84445812e1112224c0970891029604880a48153024405444fd8e0613f227dc70309f513e638184f8849b0254126444b812e112a1b6c73106d9151639785448a871cbc2a143758e620dd21b9c73106e50dc6398837086df1cc41b744f78e0613da125c0950495226e1c691d28bd31c042f445e18e0217822f1c7010bc5021e0358086913322fc4574883917e220a42bc8bf10ad1fce45f87f28f9b22fc3e64877917e21da44ac8cf11950f6e46783da8fc3233c3f0475d916e1d723ddc8b70f751e6e45b879a90e3231c9ae4757918e1d5a419c8c71129205e4638832902b205c40a4801902e20023f2c8170fc91f4640b87d090df21c4437486390e2218a42cc87110b1213e438884e906321c4418488f914e223a442c8a7110920be453882e90f3229c43c476391b21d8a444c8d9111121fe46c887e9017202c44e4869901621a2423c80b108d2086405882090cf219c44d4865913221923adc8c90eb52076464881c8e7f235c39f48cd91aa1cfa465c8cd0e7d22d6465873e9167234c39f48b191a21cfa377c8b50ddd22ae45986ee903322c4377476391561bba1edc81907b500563b180148ec31d8400a475d8eba00523adc75b00291d5e3ab8014a70f0da40cd82ab07314ce615f86a307460982997c065270d4ace08b806325654c4e0369312a65b1cbc996530583524c12930c09d24c1496604e9258a4b7027492d5219821a486222dc09f08b502f604c80bc8177026405d422780da089a22ec09f08b908be036822e845701b4115422980da08a2116c06d0459098604e826084b3027412c425b813a096a12ec09d04b947c604e91f084bf027412f51f5813a47d20afc06b02bd0236034808c8173026405c40b7813202da0adc06b02b5478604d91e082ff026c0bf417d813605f20c1c09b030510c60378430886701bc219523187ca48c2976c109259d4ba6028921ea5cb0b1c98447d38fa60922044c06b01114b5e137831b21f54a9e01b831b1fd11fa607b8039022a1fa23bbc06b254d056603581a70eee056295ec5d900654a4e08e87aca5170c6c879522381ee1fa63cc92ec8fc7229c3f147db81aa014c04c928b01720c6c3c947d581ee4bb23e2c47d2415013e02781a702bb01ac0ae47c184121ef634287428f5f03fc04c80b9016e479c0e447ad80d6069c0ac47938d120a5a3bbc111019d160613482651fd1033e04a819b06d21602027c0cf009e44dc8bd90d522b6029e9cf9001014e4bf488540a78546024c0ec826904921f6c433878701e64e9a044c04b0111013e02790cd22464534848809303360da415781d9065a1e4a027c2a5273e1ddc02790cb21123fc4049832d014e1e3697e90f2814f03cc03281d5046209dc0208219014e1f12027c2a5012a0764027906b1fb2066c1b480f304d209343ed88670f0e1ed4051800302d116062c0824c809f0cb40ec809500ca) (q (ReplayFast.packedGroup 6 0x16c47d68743092a0a4c98680bb268e19ec3409327049148169cf93b2952706340e347c583520ee4024c3050709011602280490fb6013c54980d7021a03dc0ec82a10f8a4c949028ffaa64b4edc0d480f705420f249a093f90efe4dec0d481d900ca02548068fd90332045c1ed836507720c9c997929b261a403e24a8497264a403a9dbc1d905424ff47fd8269276e4bfc12453fd83520a841e493f9276e3f1c0b093971fb14ede3bf80f726f709a445347c581ee076415087c526f54a9e03e80371ff51f163e281a901ee0a841e493f90ee601f495393b6a7f3076495892ff27c70864126832727bf0d941dc53b781ee1f5403e80371f8d2a4e02280490fb6013c9db8a92a6f73fec134803726f54ede07b81d905424b2c9db8ffb03520764032809507924d040e78fd90b3a06642dd85b1201a403c24a930d0f224a6c4328219029a162a9dbc1d925961f149b0cfe906363fea992c74b20212a4e3ed81d90092013c965804515263fea965c0f70542481604a93b6952706a41e493a68fd314dc0b543db82d24c94126439986ca05a2022c04901ee1f6c0ec8095009e06a407f8399008a4f8c8228161213606a45498347063d011607f81a901ee019415080950792073c0e38573031a01149cb87e900aa0f6a3f4c0ff007205842dd85b1216242cc3a1819d092a4dac8548827087a1bb697b808087b703fc80b85bb20ba1d0c9b0859d033216c482f8743092a1204438904f107e2362022c1a901fe0f240e3818d03b20a84022877325624bfc10c8249064e0994813816102ba41da022c1a901fe0f240e3818d039e16ec07b838f0fd2045401c81610102011421e83db04ca4e5c83b43db83b201941508095113a092496587d725f21d7410c85c7082e1c3c360860b1102221c1ed876f0dd9011602291128fd303dc0ec902720ba099401d889d259602042ff86c1087a10ec830904f20aa12d4903439983520e643f44a93a7be057a3f4c7af0fd241123e2c0f7054209949e3439981fe06a41e481cf038e15cc0c68a93073209943f49026873303dc0ec82a1278e092481387d725ee1f52024c7db0f8a4fe407d80f31e524034902900503b20a8497e85811fd209240248398a7f3076415093f91e5209a412493470f0e4f949ad93fb9f1a0c6c7b153f9820a076415092fd0b0209249a38787242200d402680a31f8e01147f4517ba2f61f5a3e2c04f0f8a03ec9cf8fab1f1a3ebe07f81a907924bba3e9c2c70e991f1607f804f03521f6c9cf87af1e7601147b180550fa6098c05d8f8d01fe06a41e481cf0f8a3eac7d793971e9d3ebe2ce83c90352076403282a1012a06642d88fad092a4c34438929b107e086426283271f5d1f4e02a80ff03520764150809504921f4c96587d707764be40e78219064e3e347d78fab24161f149b0c29301753ebe3608faf058e4d841dc53f78776073a9fac3d3084d4fce05c87c503994fc61b280eb07714fbe23e80baa7db06cc3bb53e59e524f9479d53eb902a1cfa9f4c1a927414f9e0d481c6a7cb00fc05153e3a616063413187d30776071a965c2a125960922022c1d9054209940228248a7c319ec3a14a9395261d0a022c1d90fae1eec02253df824e0c7a9eec68523f54f6e99787a52565011602281f8a7b317e4207485990b222aa9ebc79702654f5619d93d3836605729e8c48f24814f3e2ce8534a79b0d941dd83b8a7971e0c3cd8132a7930f7420753c783ae00ec9bdc24926de01f29adc04103ae4c76051931d04911f6e150804f26b63fbc13480f30fb64dec7b7823721d644b418d83c91fde00dc0d4903101461e0c3bf92c725fe092c1b2939d0772035c9d3c1c72743073c2b98194a73b0c9c19d907f02c24aca9bdd2cd206200fc051877f25fe09240eb92fd21d51f6e7f780f304d206a43ed90eb26f640c401f80a30f064bdc97e8f6f00fa0584896907f272f0cec0ae537ba6f644b29c4c10d03914dee7f793bd0fb709a415080410fb54dde39f8815077d4d6e02781a926b61ebc818912d022a0c9c19d939f20fe3dbc0b0803926e34acc9b6c7a1253e04ca1f1c57103990f861f183e10df94dae02a82931583120405d4a9380aa0a4c56080bb0cf629bc16a8a92a6cb06744384ac180aa0a4c05d86810cf62b02951c07d25464aca9adc04f225a0f249ad5361862a0e129add12d25a31cac1b147998f3201f23edc1d704920e663eb80a78f7607e2027c04f064e0e6405387daa59b04143d1c04d24211e36151823101e6010413b92cc814f0e64053878d046208d487992fd1ef51e360278399014e432c3d18ff122b60c9c3c692d11ef54bee08684d6a51b4a343ea52d1806e03cc96892dda5f61efa968c19b05460c9c10f803701e6024c151806525ba00dc07992d126a31dd497dc78101494b4697d80808f870c6c81c478d8f1a03cc151804103aa09dc10c87bf08331e04051401580ca08643e1929b247a1dec9868157091e020400a841907a24b42053c39905461e8c027832703b2029c7f1826904921f5c97c8219046208d485e92fd1ead45ee97c932e814f0764151917b0fae1f6497c8807043208d49a880a71f2d4d46151836903360e7a8bdc24d04920da413490008f470e6402787a3064e1f6e8bd90cd033645341b482ab03b21e2a3d1d39f0732013c3d190cb0fb63dea96ac1d525151f6e151823501ee) (ReplayFast.packedGroup 6 0x3fec90f801b260d4f8e15481d9012a0194413930d25f24d1c9f151ad833a46b2a18d42d285f4e7c7ec542d83520f2c15c82a903b2066408b83db06ca0ee419392b30f42507617992e104c60922043c04502164cf41548045010e50467ab939f1fc63fdc90990bca6970f348674087a67a0764022941d010e3e5c8e994110006507a043c2a91fee021c909910a810f0aa47fb81d906ae4d2ca1680872426409aa16d21320ed50ae193839ea8530aec179542785761b3c17b522ba4564b34825522b855207641b4824d0fae1f649638807085a509c91583cd27ae4112a13d2cd202d507699e82a903b20114a138f971e520da48e9934b049a04547a787d91e76069c403818d2839509e99e81d9273e40048e9934b022a3f640438fc6a847464c0ec9421a3a6045482254058336066485253bb8fae4b1c216539da6a201fa99ec045223a508415c810b07964cf4022911d280a4eec7f79421273a0f2c0858f6f057203c47fb942321d6063c1799425851e1d0a9cec3cb02160ae49ce933d855a4cf48a3539da1863dbc81880f103520f2c08582b9006e0bcc13180a30f061dfc96392ff04960d941dc939d2259508e08581a90796073415c80f11fee43ac08582f3051e4cea9f3c3cb27cd5086a028f6f27763fbc0788037223a430c89b9411283f1dfc052541d838e4f5e1dd83cd270e0c9c94993aca777011408094051ede447486193bb031a0644818803927ae44dc15c83cb2833506417953d7822a50449eb53bba80a3dbc022912d223a040486183cd118e450c07c93bb27ce44da9ddd31921d6075c04982ab06d2066c12692e12775231e08088c6a83716e4a0cc2910e854eee0808061266e50248a184952775505e0db83b8a82b15d43a15413a8221dcc03e8003000a474aa08c36905564eac97f940b001e0932a07c3cb05724c6aa06c6810e85502e1b4819b02d1502608083cd118f1b6417d88c701d616e48c45405a1860114a02912d259a40c4083911d079a4bf487581d706ae44dc15c940785e60bec341829aa80b22fc022539b857206dc9cd53f38d0247ea914c1b724514fc60a1812106394f6e1e98424917f01a445f45818cfa0a6a022c0450b0245c2972c1b300d64b929adc5ff10094c9601792408b0301142c09152a63b0f8420752d789662012914c2c7245146362598432a29b173433250cda53e04d22c0c0450b02433a81fd35f09813e0e08e815a814f0f74027c4b3248101160278045014e3e0c8914ff784de4d6a7c1d14d03b243341548ff7231a3e0c98e903f25ae4b9a98ec1a9263a0584992531d879206a498e9325a72e424298ec115006e06643958363064e4db40a852e7806e03c498e528d822a00dc0788798a31b0f240d48105260a073c2b992cd0329462e9a8807ca307045409951618d7e18ea3f4c01b243d1f6e9a08fc6815309249a387870151029e3ed82a3008a029c8658fe303b209a40798249268e1e1c3f488a71ead1fa697e935b2179029e3ed82a300ca011402785811fe203cc1e480a71ef608d43f490fb21120cec96850fb879206a4049819902c240e49788ff1006e459494688710ee6020421e843b22be458402d83dd0a1e48b4205840f0d0a48923f4c0a71ef600dc11a80f3054601f43ba929f0fd2422419d93410f5a40e408881328fd300dc03e8773079206a40498065033221c49469165021a4ccc0e740a781e64bf487981d504ee08c402080a3014e1e0a3edd0c30fb64472022c04f273e011489187e91f053fa625392408fd34334049914d055207640d480ff07924f547f49091207e066408b816100721fa4973823321f601549f9819107b645fc1b29189243203ac25384ab23160ee48c1918d0a3a0c9c30381530f4a08823b0c153247a1d82973c09303321fa408b82a903b24f6c19383c903524b9c0c883db27e246268bf9188a5cf03fc0e3518981fe4b9a8bfc6d30e851fa61e480ff03520aa40328099231203e43f4823321f645fc03f877310e24c94249806f230545fe8c480ff087a10ec8bf918326d617e4395863d0c82186436d47e981f20aa4032807d0ee64fe443880e3264901169cf804f008a44747bd87e920723fa60d487ae8fd33fa48b281032196045407b80930546019404c81a927aa42240cc81610faa1dcc9d58871280a45a425191670fd21082a02c48f058e03b4037874b22c2127c8b3528d892e12548b4874b22cd3fa607b90cb01260a8c032809901fe3fa49ea9089033205849464fe99fd2124c0379160a8070a4c3a154018206064c23d80b8a7ff4bcc45a53b3806210329b3c8710f2a1dcc41693b2808b4d9c9cf8045046a16047ab53fda46608229f2c31b20ed4ede3958530a76702049bdc007084901169b3939f009e01147ab81a90f5e407c9cb803920d605840899222a6cf1f6c8615325892a4c940db918aa64f14740ab5325891e125c07682c723193fa624a8fe9036e459a902c87126cd3fa6247849701da0b1c8b44faf90021bba7b1c8670d351f4e3e983b88b031f6c02780451f5e08d411881d90b024b347b1831b27651606150858104924d1c3c3932501f603cc9028f2925da3fa2992d3e5243e4bf401a80a31fd11606134858125fa3ca2902cfab25fa444a7d7c2350462076403282a1012a06a407f920507924e7c0e381cf1ec6064402a93971f5e3d3c7d5819901f6)))) (q (q (ReplayFast.packedGroup 6 0x50f41e68f971e521f0c1b480f5034e3eac0e78383241602245444799826202840c6922b0f323e328c1d33d03b2021c40690059f2e0d5c79d480d81de02323ccc1d925c61f0c9cf90010f323f623e1c1d91f2e3d3c3ccc369085a20341264415a2f60932043d33d008a021c20a87990f86454a3e2c6ab0e991f0e802823321e61f0c3e293d521111f16802823321e60f1c15c931b1fe2432c08a92a725660c9c15c87c4a00b432c8c192a3200a3fc2951d0392682422408b8199078e0ae498d90f300764d5c9518773064e4eac0b4836503520ee28c1c03900fa1dd494f918321951e660439153010e456c99e8415008a1e6411990f3063643cc9508ff1219640e408a92a7085a42240859359a1e64a84982c3cd034e4e9a953c03726d94a8608093048f33456c15790cb079a1e6481c8a4b070629241c8928b03aa4d5c53ad2a104311f6e181831c882b01140438f7b072f041c04640898cfa19dc17e4087a67a01140ec82a9010e022415c83970fb63f8c53a8233217a433c1e38414a0ef043c9ac44159fc600dc085920f05e61b64131841504924dbc03f4a75806e01f43b990cf03b20aa497f824904c60ae41e392a927f11f6e1cb82b90fb608cc85e90cf078e4c6a3edc397219e040415c82a9078e4c6c85e93570fb61dcc0cb93f88fb70ae4154809500ca4f1c9ab82630ee60be443893f90da206dc86e439785720aa40ec8a7503321f6c119839720ee3fec08583cb05e646be13192e6a0ef0f1c53a81990fb608cc1cb81970572042c1798263272e076415492e71fb10e5e83b83968fb746bc3ed8a75032e0ae415483cb254d46be3ed8a75235e0e5a9d0d40f222546be0cb82b905524d5c3b983cb27f11f6e53a8199032e0ae415483c727f21dcc9ab807d006e00e483b87db1fb141de1e382b926364f5483b4a75855207640328a752742042c15c8095235e4c349a3824904c60f2c17951af85720f2c17d86d90d9e46ac24b91aea743042c9d0500fa01e40329d0c3c70572025417982fb04c609249709347266e1e1c45390118db21b3c806849720214e7601b80a4a54f4fe43b992a6a22b01ac0d980ec94eb0ae415483cb035229d43b993f906d708cc1b54a7587960ae49ab836a872f503c882436b82020aa40ec809500ca4c6c17982fb04c61b643678249222650dc88a4089810e4cf415481d9008a022486a939d06d6065c0d1819f21ba41ac08593a10ee64bfc126824907260e5c13190cf079a0bcc53a82bb06861d3a9d0c10b1fc600dc9ab807f217a433c1e6841526b716cc0e7436b810e0224022933d273a0daa20ad0db087610f486c90d70e560f7402e85f9081e1904206850b0daa12221b5d0d506d6433c11990bd1fc600dc15481d9012a019408583cd0636105403f877325fe21c4124826305fa1b6436790db092e437a20ad0cf079a042c7f18037203e105483581a72741105615481d9012a0194196811302a21e843d3923d0eb64a6c3c883d1082a0884247935b21b10dae7f18037055207641b5807d049a1dcc958932f0722433c1e68a4aa73b4354080939d284208cc85e9305219d5086a10877326ae01f485e80392632063480f54218552076495892ff265e0e5c126539da19e04049ce8233260a42f29cec10121aa0aa49bc906b034e4b8c0c6901f007201f43b992b1265e46d6193815c811301140858088a01300dc21e939c811301140448197033606748c991b9079a16c40e74089810e4cf4044823305520764032804520125084885919320020f34a218037012a0454973826305fa0bcc35f86cf0db203ac8dd91b7092e4c34413886725ee1d7434c807f07a2105c8da5421a67a0aa40ec8369049a1f5c963842d0fb2201c0228087011208cc8049421288e50aea159292a88f08cc83b831b21355086a0981a728420f349d0d3a125c7069c971544586ae409aa09c357202d4026804910b23264c1698c8055051a02ec2bc83cd281a0bf2804c2a903b202540328369049a1f5c3ec92e1258e4adc99b842d201201ac2478099034e03b415d93050322502c08a818d091e418424b918920b94c160d39319220a4b8e1e681c6a0130da483b93c12631401601b918a86d70aa404a80650fae4b8497b92f9266e01f404292df091e00f401b841b0bfe401490390088113011499e80870112504c8c99413260a051416487992096292c1b592e2a88319ec332436b855207649e3935704da1dcc95892ff265e4b7c126870f06d60cc49dad27d07791e6608a80390f314c161dd83cd232607649da832725265082946ca5d083f19ec8fd4089a60a0aa4a0292a5065a464c08b841f22160224a209001251a510e18d904aa8834c64146805503220bf4a0680ba883f0aa4952832d03b20254032803b26ae1dcc3cf92b110e21d5c0a992df091e0f4420f91b58bfe20148da408981124c16a0990a481130aa4952832d079a464a043d33d008a021c04493051ead50fe35a874ca60b041c15c93048da3128c24a90df0da2436a982c3cb219e4c1490f943501620bcaa1ec1070f4502260858088a87704541ed4089811250e6a168f4f27aa3e32a1bd2e1092e4cdaa0ed4010e8502a6a0e93368113022415481d901523fdc909910481530ae41e382f304c602a2a1ac3cb05724bf4a03543383660ae41e3833b077150c633b93078d46198a044d4310112) (q (ReplayFast.packedGroup 6 0xbcc17d826325ce4042401cfd91fee4f9236bc2a9285642c424b90b48b730aa40ec8585879a200c8c9436b879a042c985818d00a60a4414680b9282a4fc201ac10b006a161406781a70dae0f2c0e381cf0b720daa36bd4230b0b00d408583cd0dae0f342c287d69edf02640ca458583b2065c0d381ab0b0a04540b091d32149161615481d900ca025482590170b0a417a3ebc10b25dd00d608580350fae0f2c0d481c7039e15cc1b5c195019e0ae404c9115091e164c8d682b906d64f8a067c0cf21351f5e01a9422819f0584822403582160f3401a81a9038e073c2b9819502160f3401a81a9039e0ae40e38573283100d608581d9006a033c8258161260a4292067c10b1f5a4c14a094035879a042c067801b006a015402b87d7236e412c88591b302c208cc21e90a50102069c0af8773064e4ac499747d7855207641b4819b2062093407387d70fb2071c97c92b71f5e05a49e0811502b208cc81340cf879a042c15481d900ca033c98d90312096058485292e303221d0c1488f6f017540c615481d900ca0da40cd80c3049a123c3eb87d925f24adc7d79031034e06ac830d0b1092a42ca818c099038e03b403593c09f5f0584196902704664cba067c10b012a039c15d81c7039e06442ce80cf236e46ec24b85b10e8646e4148819d017621c4240883f11b246ca067c19b0186033c08a905d092e41827d6c11702c2474c8254f578aee1d0a406c08705520764022810b101a3ebc9668f5721ae436415481d900ca02540cb81a9034e06ac7cb8f4f1f5a16161b48117065a16143d94faf821607647d78f57200a0f2c36b4faf8552484c8619213055207640858fae901b01140858087055207640329031259a3d5c7d5880d21ae43660e3818d1e523fdc9fd50d787963e5c401c36910064f5a818c045010e40c47c68045010e40c48678045010e40c408590d7273e508c1e593e8a1af042c9f39422a0630aa48189410a1874e7c85ed0bd1fee3f8a818c3cd0b5a042c15481d900ca0254818880d039e401415c93d51e9e06642d88fad21531254054480d832e06a40d58f97101a3eb2818c10b24263ebe9cf94351f5e3fbe8008ff722153ebe8e99445022a3fdc7e345ad83b23eac86d85ad20b93dbe34082f88b5b042c9cf943506ae46da1f4c3e907ce1bf2043c0871ede020c02285ad01f203c48a18fef1f5e40c483fd30b00a60a44a0e4faf82160584896907f079a231e0d392ee8b5b16b489646d783524bba2d6c0871ede011404190c300c21b5c81885ad1fde0f3408588c7057206a40e781c70ae61d0c7d790eb051e0bca7d7c2b91fee0ab48a38a898d96483a463c5ad1fde44dc9de82ab1fed16b61e6810b261606345498291051a16b40e381cb226e482c8759145032e450c0eb880d892a030a36bc10b00c2430c08a8161225a41fc1e681a7039e16ec2d89143228a067424a834d272e44da1a6c09505564cd2043c045287a021a061c09505560da498040b18ae2120a043c045242643ac81890c303ae041c9cf8357286a44da041c045267a021c07780c3010602c47bd80f901e245947f890cb069a43cc98c805523064a9a1a6c34d046607548ad880d2112454c0d383cd039e16cc90582910dae0be415d8752901b0cb421687a50431105e7d7836c81632034043408988f6064405c4083810e030406180ef267a011404480f901e202c486d8fe30106407c02991832839020e46380990072105c15c83cb035222dc9fc90d90ee6020c21c90d70db211e42dd84d4918f08cc85e92a1219d105e86a841720d6433c0d383cd118d105e1968113265e1e940a840b1810e022407880f9018603bc99e80450162403420b8a8920023fec9a0942d1fb12a260ec8369049a1f5c96392f9085a3f649498327265e08cc9b044179f8e045420b9001069b0f2c05fc2b920ed02c6043808901f203bc99e804501620d3454480be869b08cc985818d051a4414a049112817f02c4043808901f24cf4061804503b24c2c0c68263052209243eb92c725f24cbc1939293017e0d1c9d69192868f0f3419ad20b039502fe8db842d216102c6043808901f24cf402280b1017e08cc15c83cb20ee4e8205fc0f90182030c07780bf208a46ac15c81a9013222dc06183cb27f21dcc01c8083022a1e5c0ec80c101de50b41ed813521360d948d184f3077210e41a683472456466a05fc3cb057206a49fc87970ee64f5405f8039010645ec15c81a9013222dc01c811507960764a1683db026a42b41b284f308720ee4854833d066a48ae02b847907c2102a8bdd3d5285a42c205fd42d202d02c6044933d03b2021c06080c3008a02c411980bf232641141b4943a817f02fc08a84172542442a20bc1d923a502fe95090268163021c04480f9017e030c99e8045245602c482281150072464c0ec806506d209343eb92f725f21d7404192df07a2105c2ff92a32345231e0e7920b05221b5c17e415983b20da40ac824d064e45ea058c0f924560f34077936f0db2231c05882fca6df03bc8c188c7254f06443a152a3894e2012915c1d9236e0d5c82e4089810e022445fc80d1ead0226043933d008a22fc0444a9383522a4a8c1c29127dd2a260c693e6917f03bc45f943901de50d245fc8bf01de50e23ccc89910be1502044d183008a4cf404380c301de1e6404487c3a59a3e32044c0c301de) (ReplayFast.packedGroup 6 0x3f6613e8a0b0b22139c2aa87510e9a0b1c2588fad8d7a19443a145458126025c2a284e513e93eae04980970abe159c2b789ff0fae27927cbc2530cc13dee2af87429e9f1cfc36f872084fb09f44908742931b024c04a838f06e20e8c4c64f05860a0dfa490c9210af22752781c2ed0db509f613e8a1715831a044ea4a9383c2096a13ec66904fa275433d8685142a21945074a898cfa25641c5838d131a267c18283a30e9e194c1bf4865812e0254406427d8d7e09f4432888f13aa25e633486890cf61a144ac8a15141e1cb438088b307160e344c6899f060a0e8c3a8874f06fe0b0425b86bc84fb19a404b8091012a1cf44ea86890cf61a144ac8a15141e170432788930fca09f40fa893c90cb025c04a87050e26286c432866913aa19ec3428a15141e170432788c78e4222f444648bf8e920e02432c9f50e26286c382809310ca27fc99687ff10bd21963a1856d12411ffe45e872086eb024c04b80950e9a1d3c2be8591071e0ea41d189ff13ea25e44c684e506020dd43ff854689a712a426980ec9033025c04a867f0cee283c50a880d8b82193a401c4b10d791f5e27185448f87019441592d92536209c005821a8f17025c24e88708daf026407f80ec8da315ac2ad46cb87ba4902313c60d0c47221440c45ad80ae02e2265c78110491056213939101010f6e0d5810d27310d5e031851d119e48fc0ab43478ba6197a19ac03d0872109c9c8807e8097012c05c428d8d12122a0c0c54f23c10566095830502f9033e083805180a2484205fc19f065a0542054c5f90819021e1048307063d020e07a80430145011633c914c806b05f40c0812d0aa900560228083006a44748a983971ef60f3404380a9002a08cc94540a981f203c48b283351fe1005604383971ef6432c0548ff1006e005484493412526456c19382af063643cc0ea92dd043100561cb8f7b2196021c0548ff1006e0f34085809300ca066408b92d5002a456c15c81a921f6071c158818f22d22a243a14015855e0052054c3cd0216024c985818d15260a34971915b21e64224a0282af03aa00ec08b8015865a0052043c10b072e3dec81c81612112021c1199358810f432c08583cd034e073c2d89167033a16ec8b292e30ae64ccc81c8039032a03e408590cb012601949ea915b0e860abc14888710ee6020421e915f00ae2b0201ac083008a021c01a80ef015201d407c80f1017e05648678159019e41fc7fd433d834e0f2c0e74335a61606341488334819f05640678ffb284602640d382b9079644540e784cb28360be20acc3cd02b23f8c19e901f02c2231c8354159879a0aa40ec8159067a0d1c7ec934125264004193836908290d1e08b85bb039e06a48e99000867b4c2c0c68291068d05660ec88c70b76073c0d48fad202e0d5c85240bfa01a46ac1e680bf2162058482e930b031a0a449d840bfa1b60aa49ea8159236d02a605f80a90f8502fe05490cf015200d40778087008a02fc2dd9423079606a40e740bf806a02a436b80a9273e3e32054c0350182021c15481d9008a22fc05f833d25264d04a1e832701523e5a19ec045079a00d4077808703b202fc0d392e3039e15cc9ea9005273e065205fc33d006a0304077808703b201141e685ad259a3d3c05f83da8b5b0f342dd81cf03520234802433d867a00d404380450f860304077943d079a3d3c7d580f51e522a4c1ed433d806a021c022833d1f1a4e7c36b433d8b5a03d406080ef079a1b4419e80e703520f6c909939f280d0f6e15481d91f2e0da4196878a867b16b407a8627022a0f3406080ef0552076431181c7039e0ae42b985b107b60d941dc833d0e9a1b2ca1a8f288d970f343a186cb05220be236bd1ab01ea3fea368d42f1e9d189e79d939f1f8d188e0ec85ad01ea40149cf8fc706ae4002302c1b302b51806286852c8b73176c95e45898a6e166a2c2c585092a127c8e34585a39e124c8e445278c46189c37e40a986d21e2a01ac80d010e0aa40418045006a149c80f858921b64d2c2c2810b01ce03a40d481a70356435483590dd01521b443dc45898a4e407c154934b0b1243540d485848b134d2c15485890b0b161486745898216039c0d590dd092a02a40d3906a81530aa40ec8065012a067c05445858216071c0c6831b2179149e0858161219e41ac1e681a7039e16742dd85b121b64374293939721a9149e24a8f051e060aa40ec8065012a068c9868791268e219c432824d04920d9c13185272852437a293c1a30d3e181c30086050b12162c27288590a4d00d60228083010e203401a85850b721f5c07390768b0b0aa40ec83cb0b0916e60228083010e203401a810b055207642dc83cb0352071c0c6818f0dae200c7c1909a9fdf177437e4faf8d960be2401c10b079606a40e782b90332045c1ed8ffb0e860d9497385b10772098c38d82f90d961d3236bc03502160f2c0d481c7031a0ae415481d900ca02549a08803033202a40d483cb0572042c0e38035031a0aa40ec82f3235e403a2dcc5b90dae3fbc0cb81a703563ebc8c94fefa32607648e98111022e056c84d46d782160aa40ec8065012a1b5c0738197034e06ac7d791b7215246e27d7c2a903b201941b480c3049a1f644039061065a0e7a36bc10b0552071c0c686d706363fba36bc10b0552076403283690336030c8e9824d022e1f6440386d70576))) (q (ReplayFast.packedGroup 6 0x409c4c24fdd813e02743378675132201144c549358ace24d27b3c49d1ea71a74484c86726191b8e1b090b926221b8c48480db01a20724495c5711229242698883612172098c00c83cd0792487c484892b048a3f7c9cb8fdc925703740148227013a026c83290bf218a43247a9832d1255242600c921f07920f3437180dd0052089c04e8fe71fea438448490ed1ece08dc88c50ed846608c47b950e181ba00a4113809d21c243b48778f59125708d44954ff58e86006401482630bee08227f3c3c9079a098c04c824506d23fd49cb8fe69feb09bc1328ff4a72f027c00c809d005208243e0804513ad3f7e04c809b04de09947ef4fe79fce09a487b5307813e026426684889ebf1c2c504c6ff0e45278e48d8935813e026c2c885588dc7070c068801924220374014822707161cc404c809b260e15e40ca9397079a0f24098813f0e8619a434289350dc625cc49d8f5f141124d606e8029044e24d44b689e31ebf07d47af46e38aca1bfc46688b1109e1b8a983c38b0e621bfc04c809b12d6273c8ee88bd21ce22c42af8565032a04fc4e250e7813e02743378675260d3d7e04e8fdd21de0da48738f5f046a43da877d0ef20de0cb4870539989f2138c4b85391813e026c2b49398a4ef1c4493b50b9924e4e4485c53a189c613e285cc099013606540e190b7827e14ba7eec099013a026c7ee90b704d242e29ccc4e70ab54e5e04c809b063606529c8c57913b94dfe2be8542a6df184437e46c391661dac3614eff8e62027404d83731dfe4ffa9b0c67d0e854d663418298a69719bc12283730c961ff644787fc914b22944595341840a0a6a950c73107164a82983c9d7008a274a510c09f013a4c1a4afc95f144219cc4ae495f8cd619bc4af533d8b82178a999c73125414c6e3fc87f092f71dbc4624975813e0274337867512ea25ea98bc4db091125d602289748edb1db427c5311804e036c0af53058ed622ca980c4e310cb219445852ef9ff613da973c6a30db54b8e43a88950dca178a96ec2bd03ce08a296ac10b258a077c15b82090c5e0bda962c2b724554af602b80baa54319bc12288b525e60db2945c1ed03de1bf291fc09505424c32915c1df0451474e24c83d908564e1422551cf80ca07543ab51c9893a0f64303842aa377181c21451b9812e126c43841f9846607540fc51b7835e0dec0be51b38c86096a8d7c10b235b06a407651a38ae211b43a1519b8216464e0d580eca30712d4219517b8db2129c26c5169856a0a048b3c1e104b145960d490d4a2bf0f341e49178a2b700bc85491db028545363389030a28f17048f751458bd2450e8f68720a26f0e341df511d80ba4c724e8c9a507e62742889c6ff2217477c1c69310a1f70e3416a9200a1e71b14875c76b1181437e333867b08b5437608680ff1f91436e29f8444a1b3202c3ee50d78332045c0b450d585720ee2867c86f1199432e322869aa187027415f80eca17b1afc34e50b58226045c7da50b380c64b12858c05d006542a62ea90a58e3a1bf2844c2eb0d1202bc14c506b8542075c1328248a0c31b04171505f835a04940af5005895a4012825c1af06f60afc1dc504586f6496a17ec291020202ea17ac2fd01ae0bd281cc18f0e850e861d0830b06fd40c62df85e2a04f138427c501f90fe21ca80bc56f0e85404608f817ca01f0d741a9500d8cee1d0a802c3e51009104643b888c8813102400f8410a0031be42fe4ffb909e23327fbc5610b413f8e0bb80489fb3212443a85e10dd613da7d5c4e70a252b06102832295130c141914a179166223c3274a1586060c82507c4010bf9282e129838493cb173432f49d58ada267e0bb855692b313743904921909e230c3904865909613e23f1c8bb0e411b8e45e84f90dc61c8209ec13d0a2519362e885cf0065151e27b83f1091a12e42d3454589ce15521bac5670e8509f649087430a8e1cec2a28861111e217c45e827d141e219450a8fd9151109f62a3873b0c9a1514430888f10be22f413e8a0b012e025433c8687142a2564327838d0dc2267c4f283748a8f24842a38a170a8a218444789d5142a19ac4328a0f0e861a1c3f189588c9b151c50b854510c2223c346864d142a27564ea827d141624f62b893e08fc7151443087e30122025413d82d31279193604b80950cd619322a3c27d14161514430888f0a8e47944ea4a1b85ce4dfa3ebc5630fad27fe35686ab12f127d635680ec931b4c5c1df4979838206ec07645458a8a09f45058fab15821d0a40cc13f0645151e33488188a8b09f450585471f5615144bc93e113a9151e04980970afa16444ff89f509ca151a4bcca1513aa1ce439e89790e0a1c4c7f18a1a92f3285450b8097012a1d443a6838f0d1a19344498815100226344cf83c105aa486c4ac454584fa282c7d5854513fe25e44ea4ff18cf21d0a7ecc70513cb1c4c3908a1a92f309f450585911fee25e42aa8fd913ca1d327ecc27d141616444bc855508aa11347fb86bd058e1d444f2c7050e263fc450d497984fa282c2c886f30ea21d34163897908aa113435e497984fa282c2c886f30ea21d34163868d09be3fdc7ec89e5012e02549f08a150d7a1934255888d111e212c27b83f112f2120a7fbc6690e853f6613e8a0b0b22285c27385551fb21c143898a1b13aa11547f8866b14293fc622a8a151fc7231c43287bd141d) (q (ReplayFast.packedGroup 6 0xa4113892d11ce0844109898f242218bc4c5820903ea3d747f280f120e6026c85d809f220a263c35f88e1011e06643548f672211239e4a4809f0132006404e802922363fac134826f223e439436a86d9041217e424389808b3f00544a489650dc60064014896f0a7a167c4c788e70b3e263c4a480df01ba034404f809d132624b417b88f505a6084c89180452232264435e8645224923d64c58993129203740688019005224b417b820905a607d410990e291cf18d44c58209125a07d410990e48b3f26244a480df01ba034400c80290c6618c4496897f13260bdc26d898b04120b4c0fa84bd21f914f60e1890e802b245400a81c30a7a242c37181c3262224642cf8923048a0274473814d2109167e48c809f0056006404e8045123e14a448b88e71226103c0a683f3212d14f600a859f0386249a00ac59f002a14f44ee85750132026c7ef89268a7b167c00a89630716283448a83010e621b8c4f587030aca23d44a2891d145219cc4a88a251452283406f80d109b6027429e84bd1381255638785c523ed254604f809d0cf619942de85d323ee1c3c50e491d8b3e005447a89150dc6027c04c8681123a12242bc8926923b1a0448e47f58e321fd24a6c70520c9251604f809b09be138c3688a06923b258c06e809f013a00a43668663144a0914113809d128a24743178a1d128f084c88d491d928a27044f589630056006404e80291426103c4aa48f58b3e00544ee453d848a4552139c1f50bd1005637188f5002a09cc29e873112a227c44ef838b12ae19a48fd90e6923704c427c453d81be036c04c809d01364e444a8859b1ffe434c8ab836904d2465c1e5917484e723d448c401591ea027c04d857d002a15642b589c8802b23d448c86e312de2454988891b0abe15dc2bc853d123a257c00a89cd129a0c0404f809d048a454c122838b0a7e3bfa00ac0dd013e026404e8029013625744f48a03002a1c0c29f8272923b246c3718019005218d4104818f064914f648d85790e8223d44b78915013e027404d8643008a198c33280150c222544873853c923723d4389857d122a027c04c809d013606543a18669123624ac48e80450e9a1abc29ec3010e6225444f789f713e60e2c29e85390e1e16fc38091f692571b243a6491d8e86037c06e891d0d7a1d3248ec0df01a2027c04c86310d16136c4a3850f0909246e3a1896f01be037404f809d0136005432187130e9a1b2435e8ff50c62251c34548f5923623d42be89731fea24ac48e4973813e026c2b68558923b273c2bf89cc91eb246c37189152622037c06d891d0b363fd44b988f5125715e44a3491da72214b248dc0df01b624ac2cd89150dc64c444ba891d0afe246a4bac8e712e7053484f49718d9a136a4b7c0dd12db00a4113492b8dc6027c04d939121c2156c37d8947129a251c4e2894721ce0e2c398891d0aca24aa4a3c0df01a2027c04c802b0032251c2078485091625ae36984da928f037c068809f01321a1431a931692571c0c7fd9245204d245639886e3013e026c4a3838b12ea24544b9892b12e24e444b687030aca2334427896f12d6409c2be81310aba278e37d831e92d71cc44ba838b12af1594381894e92ab08241f981f521e124ae04c809b121a3f9c495494fa19e1682495c90d128e25b44b9896b0e0615844ba838b0e62026404d819502624c0248ac1c31219167e864859f121923e62b889548b3f253c2cf90c911f224aa139c30107161cc48638fe120ce09cc39f880106de0cb411390c091f34e4448e891b202e1c2c371891511f20e2c37f8731013e027404d867b1246091439090c722a622ec29d88949257253c2cf90c91256247448b89570ac6278a4abc8f90e160e2c4ab50ef8d1a1d4a510c677144124ae2cf90c912562472864cff5219143b642784f6a193070c4f048ab909e22aa4f0c71f0a5d274e33f87428b3f253c86489d30b3d23e604f809d11f1274e9c8838b0dfe1cc404f809d1fea246c2b091dd1176225447cc66f0cea248c022891e8b3f432437f809f0136167c4e9855f0aca158447c89e123ba15642ad88b913be15f426f885324bd274e1c586ff0e62027c04c89d310de169c25c91df1176225433490e70af212222cfc9170aca274c427886f0b3e159404f80990136169c2d084b90afa156448d84e309ee0fc424289148b3f245c2b289d310de213c2cf90e18ad624522cfc741122e15942ce809f0132246c2bd84e309ee0fc424384b90b3e15fc48c50c987161bfc3988975121a3fd44b68565119a213c43785650b4215f4864896b8af225aa864c565013e026404d81950ab204c49cc50c5912a22ec39350bf8ba61abc33350b98d1a41961c7874e93a70e2c37f8731118623348ef89748dc70d8485c86e313a6253e4a7890a92af1cc450449558d024c1a4a7c9470e16070c7fa8957129e159439088bb1186212443785a10afa41942b2809f0132026c0ca855912a941962bc894c92ab04c49d0895493a70f344e949d781320274343934093a7026404e8299052a19a4344867d0d0e07cc4e9870b12d5274e39088bb10ea275c99e89d2930b026404e82ed26b11b8e1b090b90dc6259448781c31312477c7fa88bb130a260a7fac09901363f9e2bb8fdf827e06524c2c8490e16026404d8985130e1c9409881950af226024c2c5650132026c2b681950262) (ReplayFast.packedGroup 6 0xb427cdc49300d2017ca028f77012a0aa4438877f28121904168c6c9232e1b547d08f9b05a23dfaa04c0d300d2005c34286870bee02ec7b08f2504de028aa02c0e300464ffc12d86770cf219029ffc6870d0619029fdc50f21754fbe34293ee93d705dc4f553f993a2270a9f7c6810c813b3e38d8ecea7434704034806f234216c47d351cb8ac64e828e0d1a123964702888c31b2221472e21c843d0b7601bc2d891caa38324e48d085b1004a005c8e0843b27d247162dd91c4a38301bc012801723824fa628793e7881e102c3428830a7cb13649ecc6850c8141660128017081e1ef42054f3f8d061d0a49cd0591e7e01bc0348f3927b224e282ccf3f00de16c482c533f80de01a479c90d300da40bc0128017081a17e49cc9024a0c745fc26c4f3f9e7e10e49ec906308ca10e421d933f20a124e647e807b12714cfe012801700464cfc81493b10bf20824285921b08194cfe0369033046624e2831cf3f087616c42dd90629e7f01a479f8f358b6246820eec06900da3cbc07180d305620abc1518f411e6a4cfc79841db83ba076c3b153e38e421d8c45c53d98b3a46829ebc8670d394f562e0866d0bc54de639389069063008400b91fb0285182641888c28c07046c3a141478c8218fc2e585fc8237038c06986d50c821a1c17b41198546017c99b930d13ee1d6c94d86090c06046408d82190ec6051c45c8721120d44ee07280d3209d401e07080d300da44ec50e81c9079a06341dd91810f1a401a829c5350a1a45fa827d17f09b540ee41a87bea06f16fc2f0502d855e4de280dd4150a693f9626b896b1ecd25be90d820888cb039406984d709b61b644b8806d278e40b4829903b01ee08d44b78465209d25be036902d0c0e0ac4250806b2026039406984d709b61afc4b580e301c2017c0108023012e0f644b786430c8a40dc12d826325d61d0c7f281990af205fc80d446588ca45fa9e3c47522fd4f068d293bd887246729d8c025002e4f62514ca251451280e037806d22561b6450153ad89021d0a4ecc7430d0a19fc4ec4a1f8bea1d0a508c743081a19a43408a1f144e28442e089490e4d4e9e46e8870a73308cc474539788aa197a9acc689016a12329a0c5ff0c7d4c5e1e481cea6231d0c983c025002e1a0433f840ca6034e2c22251dd8a0214aa8d0cd3d0a65465e0728025224945d61ec8444a2af038401091fb02fd454e2b48742a24b1a0433b845ca247142c3a15119a18e3e2a884c87510a944160a6821320f543f62b285a0882b004c0028414943f1a0433d8a1ea1e300f403f83f7103a1dd2139c67504e5439e21e90a6a1c71a0447950e180d23e22869c06f21a610ec21e904ca1a701bc0348f39086e3cda69ec52d0e5634f2867c245210943260a68f48828f05240a392aaa18f10ec21e91988997132c05250bb804a005c2fa840ea0cb1a1c3a14217a6ae1dcc10b88709fff1c5c1ae8a06866b0f4c19a4ffb80de01b40348f6d21d208dc8904ff38aea4f827f3c2210f4a055a7f2c0e501a6135c4b592789fc3058484e4fdf8a1a1d0a4b5c0e501a625aa7eec0d301ca136c26b86d9119245fa7b3c4750e853c2e1c792709e030a041794eff8ada1d0a767c06d00d60ebc18583589a7b03840698025002e07242bb813f0e860c9418f85f70df6021c2898689081928a603680691ed2447c11b90e4944b08d411990f4943b038406981ce942708d44744a0d8d0e0814800831c940f01b4035830306a9280e03780691f1608d48b7497181ca034c4b849fb80da01ac1d4834e93ef0a8c96147598eb2086a4f9d27d077d27c637b86fb03e127be13089eb86160e020d6c1ad02b527a60ea89df8562086a4e7c4c10ddb1bb442149cd903e20da4e4c4b510092716310922a938303a406c81ce932b11bc4c9c3df08b5263e38d874e93170a9c07988269313153c0c2497583d6089a4b7c4470d32219c41d49098a7e05b21cfc1a305660e7a44ec199022e055a3eec06303424c3216dc3ed0df90b5e154822085a3019c30380970c8a076416892c3043622743e382d710161a62168c2d104921f74970880b266e0b6c34c42d185a60b44484869892cb263439349638962195c1f6845c92bb1c1c3848ecf0e1634f44b183b5076e25942c989fb13f225724b2c9fb13f21c143a686b912f22dfa4b1c7090e0a1c1c76789fb13f21d443a785950b261aec4aec95d01d92186447886092bf056c1ac495d83822dfa4abc1c501d925460368229005203b24a4c8bb10ea17824a2c6a9125b1c643a6492787e6248e2e085e0923f1c6c1d48750923b0fcc7ec491788aa122a48ac30902720c8a487c68f0b8a1922485c689016a0a6247ac675071a07d4167827e91cf177c31d48e182620c922cfd1a11f2610e48d4453d9ed244a421c912a84e309c400a423990fa1f4411c4271930a275c31d4211a23644b43229132811f21dc4514015802a167c4ca808f0dc6259438593110a7a0e3c39082110e161bfc4a48fdd013a026c45d88b90fde09c444a872f0dd21cb47858efb1e020cbc15481d90332045c3d942719326252406e80d10132027449682f705a63fcc138914a8a7b005404789930dc625944a4931101ba034401488e112590846108853d13112386169822705ee422c88f832d22d508462b2856113064e444c3408f8dc600544a489652622037406880990032))))) (q (q (q (ReplayFast.packedGroup 6 0x45fa0eec11b015201bc03481dd1f163e2421b8f8e83bb4d54020c11b015224e407180e100de01ac034805f004616740ee883108ea01047cc8f4d1e7216ec3a181a11f4a1ebc24a8f270122010c07a898b1f020a8c26292d30d82098c1348fa91ef2194c12d404188ea03840358069093e106c79b8f4b034216ec3a18f9d0f5e1cac79280f51f3650140208f771ec20b442fb8640883716ec21b849f08ea167407180e100d2017c20d8465034214743a187af1e56262c7c2858b126d262e36a920e926f024415180f30f2920c608d80a900de01a47c58f89086e16ec7c744758042005c2da856f0ae6050c20d446580d601a47a584371ea1106e03490d31e79077608d80a900de01b40348f6d1ed23dac21b8f710b6a1cac23a411b80de01b40ee8465087a046c895902f083644fa23ac98b0e85046e08d8475241611d408d80e501a6135c07091fb039111d608d8465087a0774037847520ad16162b9853488eb1d0c2db94188237119421e81dd00de11d4418811b03aa1614888483180de415c2c2c72b131511d6232843d015201bc49b93c08237119421e81dd127215f4072806f00d60094395811b131642bc8c281a101ee08d423a883111ba19042ff89f70d0a19e424d845d0b09262e07280d30da64f924b5c277014524de2dd896a88eb038c069806f002e008c36986770d021a0c364919708e920c607280e301a601bc0128017004618dc34286790d0e136422e86bd08eb096c05d91c7239a458c23a900a88cb0774054893900de01ac8cc904d214e068423291bf01f2125439593550b6e1d0c4c5806f00da44e408d917d046a0a8c49b88312682086a4c5c06f00da44e40ea831b221924de037806d22720a8c02f92f92536209c91f809122ba400c145930a906301bc036913901c6034c00b80230daa19dc34086830d92465c8be825b0176470c8de915d2006076423ac6452595119603780a903ba4664826841b8b7611d20fdc8c10e4d0776054806f087607740fd85bb278107ee20d807b087610e449c80a900d607ec49b90aa83f707740fd84cd0ae21cac9ec874283bb10ec21c80a9106211940ee847581ca034c23a84da906301bc7ee93c0883724e40548439087607ec20d87658a3a23ea23ac72b20a51196232905088370394069806b212e42ac80987b90e56133429a850d227507ee21d8439015224e407280d300d607ec20d872b0a62143423a88fb0a3a1d9223ac0a9087210ec0fd841b0e5614c428680e501a601ac23a8765a0c642aa23ac07b126e24e220dc43b01520394069806f278216ec26b41fba0a216ec23241dda00e0c6c88740a9802e00940548119881a17d4891840a815320c40ee81fb00d202a42dd8f3c815311d43958939015207740fd87650a3a06842b8849f00da180c20d898b08f211bc8198ef91dee410482e809707b204624c5c5bb1f91106e24f85710eca068439586030b76106c82047658ae201ac821901883f7077403480a907e224e403581fb0a3a3cb4232901883f7077449c80a9093e11d41f8806b03f6119480c81a10eca3f2410ac47f27590466151823501ee017c001882700e64b6408c842b001e085497a476587e21194395841b2082046c3a1850b2459106e078803700da40cc02f8017004608d4151841b25a640a413184bf8bf208220fdc069093e01ac79e8f2d1422118c23c81a11e763c5407280d309b601a40368f2f00be25c436c8f411e62472496c898a83bb24e4054849f08ea01ac034843b1e5a14740fd840103ba167491641dd80d228440ee806b1e5a068402f84bf098a03d478a847f13b113163b284c4897f12fc4fc4a118122025c78a846f1e7527e603481dd00d63cb40d0805f0b0f162c3ca41fb815210ec23a80690e5624e40358f2d0a3a009400b840f0b0e142c98889f8815311d41f8893900de009400b89ed20b2415c39580a90b3a12f4916850b13b22842054c06f00d23ce481e872b00d640540d0849501f201b4817805f0152455c41387950f76211c0fd84c50b0f1afc32041fb8bbe17e4812803b046607540fd40a98a6e01bc0348f39207a1cac03590150342125407c857d00be4074413879525f221a42c385310a6615bc2808555234601bc0348f3900d64054036902f004a005c99f80a900f6053481281d504314076069806f002e024404b80931f8a415480e818908de02e281ec06d00de40bc15182af056240f4824905b078e1b3c7d0515781ca01bc04880971f8a265482a5059804a005c9f44fe5848a475a4f6c9ed0b6a410a4f6c0e501a63f9223ac9ed08ea410ea07874293db01bc03489ed0a1e3ccc821843b208d27b623a90588b1721a42c5447580de142c4f6847527ce410a4f6c0690a164f9c79944758e82009400b850b081615ac8ab846b08ea24e4035843b213a46ac868851d0a7e27b2a0cc0e101a6063c0e4400381ee08d4151887121661dcc001807c926f147449b541383b24b0aa08c2a925bd503e07280d308ee4c1c26c50e9944e0b544d14feda81203dc037806d21d23fb401d8277114e4cc403e5409859208d47fd53e7804a005c9f353fb8ae2102a20dc2a303aa09dc96980a308361e0c9d0d2f90435470611889f6927346842dd89389063143c4184939a38224e40348025002e4e8479a8fb1086e4fa47cf4fa181c6034c17d4831a7f620c2168c2a900d2) (ReplayFast.packedGroup 6 0x18dc07d82a3033e0cb404b8f190bfe08c494c439f81120e7c2da47bba60e17d432041f9811207e428585b58e864c1c2fa859f8e5619020fcd0bb004a02842cf801703f2102a2cfd0bb004a005c20584b9244a48b22c4c5af0b11148e2a8817e8a3f4cac9a3923e8a2f0c9c825443f8b6a136a1f1c4f10df905a686687a081130104044806900be01ac0b48f49087210ec84b89ed1fc105a6020808902c205a4034805f21c210dc7c785bb1fb90e76294864082d301044708017004a17e420693b10a16008c4b7408980d202240358f4900be1d9404480691e6a3e420a8c39f0e850226044807911d1022602f843b008201bc0368017004602240a893c1225e4d5c3ea910722e64ec42fc850b284a08220a8c0410112017c21c80e501c6034c036815122524d5c3ea910122da4d3c36c828f2416136a0a8c0410072022403e8025002e503c0a88a290bf23d9c2064151a81e039406986d91ece1362044c08902a205a40128017023211b40fcc46b0e8505a6020805f087601ac84e811300da44bc3ba929f0ee600e48d5809707b2473c0b4910682a327b4044413589ae4f1c26d40a9834214740a9408980be10ec21c919d0b76017c21c806d225210ec8ce877b0fda1dcc41992b101ca038c069806f00d2008c26d89710d7e1b642cf916d0942181c153823505be4b7c34c82632366453a02fc04101ca034c037806d00d602a40a8912b2132058402f90c7234a16ec26b84db12e21afc50186d9235245bc15380f70faa1dec3f682e307760f8c8bf405f808201ac03781512132044c054816100da44ac01c8089234a03e402f87730f2e04d202fc15101520104035806f2132058408980390112469407c91a10b62469c0d0849503f216dc02f916f0796147c3a1405f80de01b4895805f046a0a8c9d34135826a4d5c27993b1220507e6035806f213201b4895805f069e4644157832d11be4b02044c06f01ca034c2dd808909b63fe450180f1231505a621f93b0811303940698017011246220a8c523008202a428b803900de04c403588e5073a05440b08077211e41d446d90a303f23f5c47181690312045483441f980d601bc036816120fa00e413b896b0f061eec0fc416980d601bc036907d0546077485780d300be005c471818902d241a43da92b70126066c3f687910976124416f90ad04c611bc05d48e381c2034c00b81c9017211d62db93ac82d301ac037806d20fa0a8c07280e300be008c0c490690126066ca05816b02d2421c29b8365132a096485682630516124494883bb08e9236e035806f00da41f4472907503aa0a8c01280170792238c19382190f7e1e044b58fd708ea17d42c5c4810819054605480410a2e01bc29188e5073a00e4098806b0b1603e403e87730f3e236c509908f022602fc8af9179143a238c2d88327230e06840a848db80de239428b8039026201b4035907d2242044c46d48e58e56009400b93b10bf2142c206940d0c81236e035806f00da41f407c88db00be0e7403e87730f3e239489a82a5033e21c424888f31fda11bc89e48e580d601bc036907d0792238c50e83270b6205440d0914091c7038c070860987922a241dc458b815201bc0ee851700da44fc50991848a471cac29985b70e8602a402081dd0b16058429181c311c9148e054804103ba16dc395858b02c2241c0898039026223bc39388b90c12214c47b81350a261e5c26f88fb0f3e1c2429181a102a220c619392d08c13438c48287271176231443a88150c1223b43d7c2d5071a0f12304c6690d0e19f448089271205162e037806b21ce42ba2c3d1fb09ad145e28b80e31315147e07180d3004a005c98382f90d121a1c2064517879a11d21f1c0e101a615e41f14475a676287221fc4f30269106e2bb853487af15ac244439da81201bc7fd823321f102a6037806900823e2c054806f00d201ac7a6811307ae28741dd806900de01ac7a683c91f2a067c0368f6d079a3e04151832d02ae1e9c9dc839c87af01a4037806b1e9a044c1eb80e30b3a15cc2dd85b11f4a3e9c471843f08363e0221fc06900de01ac7a681a1092a01b47b6805f054603ec2c3441b93161d0a1ebc06d00de01a47b6806b1e9a0384069931f038e07247d383cd079216ec0d08f811f2a3e9415180fb065a125447192f4873f009400b856f27f502a6034806f03ba3e948d0804100d63d340898f8b015205340a585b70b623e9c395874327fe1254036806f00d23db407180d308360e7c15182af05623e048af8faf1f510e7e21f806d00de01a47b680e300be008c3c88827256e201c97c83d71ef2096412d83650caa194c7d18fa912120e7c7aa837b1f2910fe071806f00d2008c04a80971ef23e8c32a825a8837038c069806f00d2005c07a80fb1e4e3e0405d8681079a0be21ebc1d9055208842ff863f05a319fc31e40a980d201bc0ee8fa5234201ac7a68f8b0b6e16c47d381a10a3e145c24a80a90a524eda054c9070e86236c054806900de3e94020806b1e9a044c0368f6d1de23bbc7c580e300be011c390898b11723e040ed82a301f6209c960875d06560f5c3b141dd8b76468208dc6f70a2502a63908609087d0106020935501ca010406981dd09b6046c054893900de01b4035806900be005c7998f8b1ed23d247c4849f034214741e989710db2167c7be8607085620b449b8f212802)) (q (ReplayFast.packedGroup 6 0x1c5c185837f070216d40b7817312bd416640883c4a0af0c2c1d78380a0ab0c2c1d7837ea0a71a343624ea18aca158475747c18e321f0242fd0531d41215e42f885724bd414e3398ca69fb7215c42f4f279e4e3f6a773cee70ce619c46694ee79dce19d466e505180a602da827c4e50a81413638e90498bae1bf2821cb970ac22e32820c5b506fd40f61c28381057e096a819c681282940be1f88512a05315a4273805d00b2144a812ceb31962241c60f4d2b9a5615846964caf995e1584658501d89ca32b2781c6831e0540665b4856116d51da63b48720a02b19b48a18922a0270fcc805c92321da21ea804c4e309c23b2a803c70f24d5400e2bc92829ff7158c7434ff9844e18b27f6c3f31c4d3de67bc845e9daf158c2b28ed69707158c2b28b829fc301742074fdd83ea47ba391c38d0e453a161c688cc93bf158c2b28e84933f03fc05b49958e8226544cf84b113bd3f6e1d1896e9faf05e41d993af0aad3ec62df870723dd3ebe45d92809f531c741aa4fa7902a4ca22a9c5530df93e9638192ee9f470e3c1bf4f9f8e261d324c5c56d13150b6e1f582da9f3719b47cd4f7981d603647bc4f9d9d3219d46534f9b8cde328a7ccc4df09f13de61798f7896b72d542b28b5a9f2b015405c4f9185920a5a7bcc4a509621b6a7bbc4ef02f6155a7b8c6f524993db61d7871b0ea10f961f284ad08b925be4b78750936301044d84f6b8e5a17043368f67a46a178a7b2c7150c59256623084a5091916864ac85a0827b15d4201813c9ec301044df49978082265a4dcc04113713d5638487229ea319c486245478a8e1c9a406c66d1019284e25c8a129e9b0fb42304f45875e3d122a3c5791176230c424886f0a8d3d2e50d86da9e8f1cb42e2870727c53d1638d87549e871c642e5862c921f12c4160890e9e831c64316490f84c200c423048c78e0e231c4874f2787463c9a79ec10f05f53cee91386fc924303ec90244fd924213f279ccdb1229a36b279bc41d0c153cd61f992549e6749043164f31931a477a208c4110bc53cbe3358eea9e5b0ad417d4f2b808224424d4c0411351285e3808a169e53079c15e82609e4f1d4c3a887190eb13c963898750839b06940e64a178e5a19b42e08a169e473bb43388ee8939f03e44e7434d83360d32061c19b01853c861c5934a9e3703ec830435783420d5a78bc49724951d9e07c87669df303dc90a41dd8cfa077219ec10b067924260ce8908924f19b449349178ad6245a77bc4a123753bc607a80a49ddf043c8bd4a29857246ba50ec0f52011091e155824691af127446b48d589322352468c2ad11a1233e03388ce919700dc46549c78ada271a470c05d11c11d9624887648a4706c42914a138af24d62508c2bb2685280e0d3815a835b04940d6490f8cd6243a4fec565204d229e07888a693cb19e44f248e5836223920b4c61502d106060d8818093f3196493049ed857a47c24c4c65508e60a2c4c489ed0175267e22f845d00620fac4cf825e93db007400f825b01d611724efc7410e9a1d4c379837b0aad27663038414938f05dc2ac49958e82262e0bb85570df60e124c4c0d701b2096c018845c92e312dc16080ec92df1bd41bf496b83be089a13dd1e904f524e61d4898e926f2284362490783ea19d48184905856e08b2481c1df0455240686f866091fb1b1c875872691f71bec1aa48f7860a0e023acc4b10582196c35e4415882a1d6216bc1d905ad23ce2b18b5891df23bc47986711d3123ce75088ef8cd619b474d4107820e0bea476c38505024942474c3f317f5023e04786c491cb04b44c448e383aa0abc10c404b81fa012a470c2810bf2237e0f0820891b7139c2ab482f836240423e0c6fd07c21eee2eb80328f1b0f747f4476587aa1112301c619139116d60f392588b4b0414046458b8cf61764229865e88cb042c0e381cf05e60bec220c5731e7d0776129829682d31bc437b81eb02a30adc11441198126045c0cc92aa81130f4c249804301064b4c3c1814b25b21092034c5bf0e4222ec43a88ad0e66178202fc60713bd010603580690082022402f806d004a005c0a881191e8a077450e816907760f347a3922d11ca142c7a187430f1a17d42c58f16823303940698025002e110426b811902d1110607280d30b4a413c2d2844108c9169607080d30af20722232c0e501a6413c21d806b00da05a48408fdb11ca2874395860320f20eec3c6909288834eb40b441518b760104044805f02d21cac3dd805f008205440b4c06b08ca10e421d90aa8083017c0b48441087210ec8d085b10082471226ec5750a250106020844102c21d9402f444180be05a404493550e5601a4298856f0b7616c426e843708823e7a26ec5b100d23ec4220c51d138e4fbc3a141f98d0a47920b4c0890e5607e402f804103ba2394220803902c216940b484dd26f116960b0806d0b6223ec28e91492732445a220c08903ba1cac0fc83f100be01a4220882f118216942d88fb10a3a1c9c4fe45a583ba23940348f6500da3dc43958025002e14d450e850b0e86180c1dd85f51f0a1e3420684811e5511b62b184e309ed05a608988fd0a6a1694279816901510e7e0ea91c083f3017c249843b011207e41cf80e101a6009400b8a1d039204641e483cd00da01a400b80230af21d0c983848108da1a143448f1b1e3e3c8c79487c10e56) (q (ReplayFast.packedGroup 6 0x794389871912be13ec5118961144e3f5c50c44fb89f605bc0b287190e26453c8fd866927e643344a98cbb19be338466d85c10d1e402c3eb83f10886133c1d8837f047e0b048e38753260e22424a9c4fb02ca1c6438991fb0cd24fcc397870112a60dfc11f899b1dda3864742838d10c622cc2a1888f0afa43bc8e3499b8e5e1c044cd838d1dcd257e27184e51d55254e38c871323f619a49f9838f12a513ee38c8713229e47ec33493f30e5e43342b99251070240f41c28323071e0ec41d98023047e04c4264818d12a632ec66f84e309f5254e3809137133638620f2d14f23f619a49f9872f132a423c866870122f241844a992cb071e07944d1896121d20e3499641e5a29e4334847899522f2418496583b12082257c37e816f1402424c0f28187064528061f083ed099d266e70b8fd71c25257e09d926a92a747ec33493f3231249a4011825b06fe0e3c0209141129643ec4cb4411932a453c84790cd238a45e4208906107464b2a208c995238a4fcc4af87011ed6008c0718a0112a6266c502825b0e5a10428e2c7130e3241e476f92ef19923b6c7ebc68f04cd3dae8a790cd211e2654380895f27e63f5c83092691c02471476f8eb119923b2c74284e1109e13e4098832303e63daa934c16f132a43348a79189030e0c8c9198209003e017426790af08c141860b786f309e200941f083eb099e0ec4830837e899f15cc26481890909132626784c901d93f5e1c09179071e1c4c700907924d126568a790cd0ae605dc2c88381207a3f5c4e387430762008c4ca81c11fb603b29aac6ff1ea9453e182914e9a83158c6a047bb8baa1eea826d04d00654d3e0bb8380a6971c2c7ee534387f6144a930c05d081a00c41044fdd8b8219b47ee50eba62a178a60ec5651839257e4af93f321d545ee02e8512a29f498409f832324a205bc0bb914f22f54d068208362a67f19b48a34d398e121c2c69c517ba08204fc18f917b06c5453e8a783a303c20dfa8e2ce01071a332250bc7e1101d09ee33a866d19bd07de1c68a170cea170438088b51112192c24e88b110ee249c44a88a105aa471413d86c703ee03d4778932109811da63858768a65b1c0490051c5a38a226a98ac87903f54c469f98dde9a8f351c9f98d1ea60f218c9bf42678cea1c041338895116a3dac45088890d8a09948e352ef9dc24fcc747426d9c324fcc6f0426784ce228443a888b267a09b48e351eda3da1c9a28fc2a10a3d4b7e07d86c1054e4baa965c9f90e9d4aae11f8278a3db47b499e529f8e424a0e45d91cf90ea212499e91cf09f149ae1b1831ea26f0e349f59136a4d3332487d8ee0a4c345ec297525986c648e227dc4fb09f20fc44268485111e110c4065255829a2182926c3f31c5121864308542a4970fcc71051d986ba4762916c07b0479023e33682d9011e4cf2912c87d10ea205445083bd242b3c2c362508f805a423a8f8cf25232e166a8f4c5bf1159476609f831ea39f04c498a441186fe0e3c87d427583e60c72133c5c10d8a099c13a8411238d3b9e44a880f07893356773866b0cde19b466a51cd8aca32ba8e3c5c10c9547168e0933ca3871cb491a8922a3831f9443e427b871a0b5413d51bf8aca158471751bda71e1b1a8ddc38d05aa47648b683bca2f70c14296813f22f546ce397872d1db946be16a90fb112a0e3c450905324e1469e16c8cdca3471714387868f2343084c3065197a4e212dc7924fdb8b2e11342ac48619fb614923ebc7d710c219228c8c03109e146261d8927105823c1227dd18909f542ae0bb90aaa3171c041c68f6b03ea30327cec3e108193e6e7cd8f9c90af139442b5189909a21e449148578afe215c99651878e023daa8bdc72b063d45e681e9251070a00c49459227064545be2be85249d0b1cb43378e84a18b1bfc862516d8ed6204a8b1c0e909ad457e1c78f04a29f0e8c782914f04b54576346857d1f3d453e07582c1229d455e25b859aa29f166c3a951498e321d3a785c68d1e15450e1c7823f1e09450602089bc9f4f0e347d3873ea27f0b4c362513d83e608f247ec2d311f944ee1c68a08914b0b54452513986ba49ea89ac13b040e0c8a890cdf3071a32f288bc38f1e49444688180570329443e272857f24bd44362be8649220f1a347cf489f85aa1b122dac3af0b6921fe43f889ea1db0b541698bf2a0c70e8c831481b895e11723abc75710360fda4efc9df21d90f1616a83c4a207065407f80baa2030074018840aa1f32254397872d1d1543b673785611cd942962e590a4a1d73a2c3378c9e935f01044d750e78e5e1cb475750e38e161c1c69850e185a609e286fc2cf0779434e2b285631bf123c602088f0a19b026c014903ca007043480150bb82b60d3a857c4af09623e7a856c5c50d1e192a855d07d03520e02853c3810706027418950a3813602741c15093862600cc847c1732079410682b817320ae41040b7815aa10f03642cd431386220c4c0194f6f81363dba840c5d103e133f6385870919f9418e1c18381013a1bd48314f719ee2416a83ec19501fe073a83cc72f0e5a3b7a83ac72f0e5a35127a7c8c51e9d25664ac848aa0d30ad412d5063874649a41c1906185821d3a820c30b075e1c6c8208358a0bb03ac2cd49f986fe27e437e505b87461d4242fc85f0cde19ac654495f92be3b743378cc692bf19ac3398cc48b6b) (ReplayFast.packedGroup 6 0xad412c4d4581aa458a69cc0e72551347e06c82f299ff010c7784cdf83c2097a66ec305063d336e0d78184998f0f7c0194cbf983e084c75a41538226054a64fc2bf04c1314e322824898a30fac22d460586aa18141a84bf1871a437a5e2c2c304512aae228848295533e148c08439230925762b684ef02ea257440d855a92bb15b44ae855708ba05d491b4a8fa3fe2864547430d8e3a0c3437e4a8f826e0c7a444c8890c9528961ee8a18935326a47ae8a2521c929be1aa8a2782521bf2511c137006528661838309006527fe1ff89fe861b0c3450c49cb8dfe3d1a4d4c9cb135128661878032940b12a426b4931808224c2500c2c50451000e032800293ff04fc4e849e7835641f24edc32506460c0c1b149d1922a0c8c1838032939708dc1188f6893870e441c48f30935f04fc19249a9a23e28947be49a38e2e2652090c12102461bf24ccd08b065a447a4cac30f06a1257e2bc828c92bb15b42aa40c383b2030a4a5c4ef0aad1ffe15d82fa8ed312f470f472389da1172382cdc719ee0534546464f8082252a27cc23f09f119260bb855a89f3110c32743c587ba10c20fbc5c10c91058e8a781c302c507961d1837e82c7058c182813f063e453c294934082c7058c0e1914e82c70c140b181e5132a453c2b990410e864fcc33481f7078a13e47458ca70ac61cbc380870489f315cc3a1866927e61c0439684f90ac6138c3828c4d2506477a382c38d221622c43ff87091a3913e69f986bf193e351c3858fdd18210f169f990411cea4fcc64e8d1b0e163f7460641f7a7e6377c9f98c7727e6410467c870b1fba2faa0b1ccd503ca453c2b9899512be058c82081f709f21cf42b18edd1a8a33146fe91df118a20541e244f983ee41040b187010e0a13e48d98d5d2216337227cd0410e3e1c8c66284f918b11c8e38082d5071a1c8c83a8f508e470e34391470583ee41040b1871f1bfa341427cc4e30e161c8445d884909f204c419184f789ee49420fbd041229e058c0fb85630e0a1da44ae8cc71fba30ca3b4c5630e3e1da4629870b228e07cc3d5c36306391da62b187691a723f745e2476985aa1cf4391d1df117a4162382c56318fa33fc3858fdd17e107de820816303ee1c1462984e3253e1c2462847058e5a1c2c94f8a0909c6138489041f78e5a41040b18701229e07dc4ae8723229e25740b18dff09c64a7a0fbc72d0b3a1c141c681f705aa08fc7d1932c8e0b13ec67e929e89f7138c2708df282c71c0487381631d8637b465b82d5196e37b438f90411a66442c3b4838f09ee0e02267c7011ea1058e8208163099e453c27d895d1fba308a27dc73d09f61c143908fdd118a20541e28bec89f7410427d91788ed31cf43b444fb8e3e13da0b1d0410b82313c38591df14ce47bc46181f30f560c8c0988c4f195a05340b144cfa1ce1c0427d8fd7099e1c1438c8a09071a37aa27dcdef221634d2267d14f219a423c8bc906125960ec41c786fd02de439c38082670d1a1d342c98f4d1332133c27d83f121c640524ccd0fb1331079618281e4933716444ea49618d1e3cda4afc68b0e85023e0fa808e92b7470413f4953a29e218e2b987428b6b20d44204329a19a453c0bb903d0382008c076844d0b1e271a0f2c99503ca0ca42da88619d1e158c73c45b582de26548a7908f219a16d40af81c3229e1c4c2b987430d1616d439c88610ac639d464e8d1b138639ac388889109ca15f45548c0d029a07d42929109267921868a785730e861a2c20485b51cda254c6ec8d1f1cf6327c5558c11029a0b3c36a908c865307948a7886103861cd439c873d0e02256c2b1895f19763b146f885c110c61c1438d871927e634dc76083291d8d256e4ca87011c023b7c7588cc91d96170427088630e0a1c6c38c92ef1a923b6c194c2d50d1e1b1445088a3115222b444188150c1a0ca41de4863932a410427b917890c326548a7908f219a1c4c8bc906110c226bc2b189a890c31c4c9344543a53a45320b7c3b302de0e0227bc18724d51046395909684db0ec4356874e83cb453c0e181e51f36453c2b984110e261d0c3458cab0d7e265438990790e321c041368e9f071a22cc43c8907183510460f28961082232ac4b081e508223a8c4b081e50822257c4ca914f219a1c042b98de113b63a143a1917910c61a2c0b285428823453c2b987430d1616d44ca917902ca433427b841110c2256c62c8cbf11221c44537857d24a921862088f9b193a404c64444f7932a45e40b290cd10c213dc27184e51d5113de8a785730e861a2c2da872f1f36266c7f68fa509ee0e344268bf510f209ca4cdcea913ce34cc44887110afa495455b486190c2138c2728e6a90c3453c2b987430d1626548bc81650b6a1cbc7cd90cd0e0221844cd838d1d0a3e9443189d10a87150c2be889093373e6c8098dc290c321842be89c3112121862a188631d0a33ec6f1871110c20534547496183ca26547478995193e26544e5914f0ae61d0c34590cd112215f44ca896113363b242708eae933726546ec918b09c239ea4b0c5b51f36265438089610e6e1b7c396907521f23b2455c885524b925867cd899512c237f47578fed071a3e924b0c9951bb20e347cd899523163e944a9c3f31c3d22464ff874c8823138c80e41e583ca104227dd14f09f61f5e2c9897889f71d3435c897883cb453c0e193f30e5e)))) (q (q (ReplayFast.packedGroup 6 0x65c0ae5463a0be3ed2a30c74b1f994dbe30383d3094210aa30bc61726dd517e34381468d5703b435587c509521b6a6d2c72d1b49517618e927b1fa701640a14fcf9f9e09bc1328fd29f9f3f3c13490709b4b1cbc3988da4a8b70a943c746ed81f21bb48e254598b261f12251c4a310e141868e2864520c22102a2bc32711a1515699084c2a8a74b74962829aa1970ab4865545180221092a27c385035e0dfaa26c10308f62812569c56515a5512e095817c821304243d1544987122c5aa23c38d15c94cce1c4830107224ccaa22c2452295510e1c5824505aa1dc2776c6851dd949b68ef926d23ad50f633f90169ddb15d42008eeca71b0d6c1d48352a04709bc134902291133a1412288890fbd43ee33990fa9eb709143b84f1fa5e6475a78cc0df01b64e44294859a941f283c7ad8f1904ca3c7a7adc26904de3d6a7b9c0dd01b600541dc4f598a1e103a024c09d0136012278ec8cf271a2422507cf1d1eb209dc7b9411b8aea100408d8a0ea0931c64824543b9642159458d528f805e13b4368928f0aa950e65ba8565172d50de2b28b6ca86b2c7c2b08b20a85f027404f804483bb094c0ee942d8536040405c41ff8ba207fc507542ba472337402c9408a8531544910421d83aa08cc10e51458ce24512443c76f110d50963b9807ca84711e42d6542181f24072a0ec1e1222d470e33691c2a837057c016822e9e3703ec78d54198e3a0d62a07c67d0ba61982a04c25304ae08228d0c70f23413d761b08f5ca80b06ac0d28f709ebb0e8c8cb8f251eba49c24fcc37d030227e27c8c3890722475c1de823f1f214fee1c8901b8e620e249004abf85864a2411381e906392af60fa93d492eb0b0c4ba4abb8c36184451cc35106aa06cc537815a91ff23fc51c91fb155929ae0f99238905f1b44417855491ff2ab43448a6b0cf62af49fd8abf11fe406c55d8a5703ea0b4c9ea887d0fca3a14542914f14713a161c58e84a17342e41de54018dfa18b41a2c1eb06894ffe1288384a76700749d9434585860d1411353fb8c6614ca9f7d2310c594c560fa931527a923fe80d8abb11fe26c433486750cda19c45358aad157a2afc2e986af0d42438c4a287f5089e06dc8618a1b24e54fae989928727d30c1c18e501b8c624fa480d8aaca7d31a145564f4d896e3d329f3c6af1f3d271e22a89c6a7cb12dc2578346a11f084c84753638e564d8a9a0d341046e4d4a9f1c5670ae605fa4e6c3d5088e27341fb45538aa60e12291c67d04a60e0c1bf86f90256148c3324e6d8ba639b29ecc11f0246155a9e3c5770a2502c626680b08d431a841a349d9894227629e0c0f101014ede35e84b70ea14ec61608260a0f31c3c1099078a75f129c2194771a3ae0e443b853ad9e8e1d421d2c1b5074a263a9d3c01f242126ee32289ba92db25b4076534180764d029ccc22d04520d040f55395a51609624c9c4af13254e3e0f3937f8c3608a29bcd28b24b54d4e9a982dca6b31c7c32053578c2a1bf29a0c23700f94cf61ec8499084d4cb601b807ea64f19cc3388c92a6132824983c70b0e123432977c01b25dd0dbe180836ea51f06c40be41b5836a057278dc2a7251e3c6a977c02f08194b7e24b827725bd4b8e04a82a104ca4a42965c10901194b0633e8862a553079c15e8226a53f069c83e529da7464a0e181835b00b20c7a934c00d00264b0a874c67921d14976251869ea4ab1a0c14b51ef88aa1b428ecc5670b22155a8e3c2c504593fde2bf8ff6a38b124426151c1827e49ea8d9c4af08b5462e18191d88c47188c30546a58d4a198222cc4590aa946161ad927aa3030d6c3ed511780ba331a4a7c895129e203c2be9117077d45e68f281c8a2c706940be515b8d021a2417a514781f64e523c7c0610f1d44de0f5822aa2431884903510b813a0af4076510989320f6421241ef84ba09640f7865ea1f3068499350e98b9a1982871c6a30cc1236e2b488daa1bf03dc04050cd8ba63e5a45fc6f50de605dc45f89d4a15715b485550939e7e453a847c301065d16862b285a0a11b0bfc3b1476d8eda1c8283cc30107220cba83ac6fd0a060c8a830c835088d3e5e33e8f9693f70d6c4fd462b8c56280278dc2a71e3539b633b8e6c92bf02d44af41f78cda07da324c56d0c913f6e2b58fdaa03319b48e34b8397064062487c65b121d248e3368922941f1a1450749178cf6245a4a5c56d1295416608e8a02a08300c48ad408980c6022210bc065042d2556396895480d31c04034448780c64b02242c4870e82121280ec43d007a01fa809c70125c50bae17582e501d9402e389874d058e3c927ebc66910c53e8e2d78f9e9f0f1c6435d874e9f0b0b64900440b80b6102a7b5c10d261127d60f985e887830e3416a83c08d571aac4fa4f5d879e3d3615d919a9e8f0eb41d580ec9e6f3a8c3358ea49de319844f6862c9ddb026404f848a9dcf026c04f855a9dbb14fc8ba4edb87220ef26ecc6f30dea04ba6ebcdd71bb118a631486fc9d97386c2b28e2093ff101c4ff4ec1834a0612758c30f03093abe89382331f0d3aae14d829d05ce0982547c207151d3a2e18190a89bc71a9c6f186da9d0b091413c4dd78ac6375a73dc3ff09d2144a736c6a10cc139ae06880db039d331e04f8cc69bff31e42b28c7e9be715946eb494b82ea252a6f5c2b504b9347e0758d1e9bc70ad415d86609a8f) (q (ReplayFast.packedGroup 6 0x1d761c082608b0343642c0462b88960d94a504629805a08a22c0c02d044d031e063829f005a089c06386291f9a0acc2c04629818e0a7c016937e8c4b189431440c78042009c7dc82af05463f047de80c7145103263658fc4818f3ee41588fcd09623f1c25a8fc507b212dc7e582a91f760a8c7de82af1f820324063829f022200b435a825b04c20a041b2837b1f6e3ed40ea89090f621d7401d862aa98b1d1c32c86fca97b1d34378865ea95f3e7c1b154a58346519419d8fc0a92f00c421854958c8a3eea44ec2b10a3a181c44e5463892e128424e8fc91f8a3f1c04f88b6a8af125c1598826a8a33f049d3c19f1f66066ca3153818022056a86fc23521bd1d7e3af81a31f82522415c801108c91d7e21d92050942019c15680950f2221c43ca923d0ee620b49c0875f0c0e3ee496289051f6e0c9c01d8081295e3ecc28e945121f11d7e04a82ad09424e040339205261a4a6c3ca882d087600443af94bd1f6652bc7dc945702b94e060339205261a4a6c3ca882d087600442ff88af297a004c7d9815d064e0884a4a4c538c8a1a7a508c2ad18a520262ff88091f720adc48282fb05ee514c343863906be3efa404c6071f9a28447df41558e963f0203cd29b05ad004603c801110123f240aa8fc501d210f42cf401190123f2400884911f8e0554877d2311f89167e3658fc2802320247e492050b3e00447dc81970b4a06940d48f151f6a3f0404982af270208d47df90ef1f7a28447e6520581f218aa2cfc5ff0b3e3c540aa8fc501d203549d388048b3f17fc0aa8fc510123f240088fb900ca065c0749497100a40141e883dd1f8e3f0c04b803d104e481440f86bf07ee3efc2ef859ea92f00447dc82af292d0556a528154a98710dc9ed407980f23c52a52c8091f92124c0088fb90b4a06940d581a91e2a3ed47e58fc101f21474469549783523f02404c0e901aa43bc4048fcca8f30e243b85407a516098285ac0f70c57169478a4581a8ee3f020f4c6210451004600890ef1f990046a6281df03ce3eec0f48011034a06a47da83871f820da42c08fbb1f6e3ef414a8265175100460088fb301aa039c3158f152422007486c82268c5700447d980e721de3f347df94c3067e25aa008c0e7280e0c9c03c8f15002243bc03d8fcd298606940d581df245642d47e5862b0bfe3f1487c851d093e1ea44168428a80f03540738227003a077c9088f1521de530c7e6407981aa0232008c19701ce3c54008922b25ba08b47db94c31f760c9c11b94971f9a02541568fbd1f6601e483b8fc9294a03e40d290b5090d00460088155834e3eca008c61b1f9a18847e284a11e2a055400881ab1f95055678a80d501ce089c95481df1f6e08dc7de940700f33c547df8237079a3ef2008cfc50a3a3f342ff8197064e05543d4882d297a10ac03c800d0022121c15982ad28f23f02a62c0e726fd530e7db82370b023ef2a60c4331f8952fe250849d1f8a48c47e350ef835206ac87754bd8a3a10a22c0c0e901aa039c367861b284e1af496e8580a97700347dd842b0bfe4b72a5cd2a9012a3eeaa5bc28105ed52d61938226a967484478a54b182163ef2a3cd4791f7552be15b92c5045a525c7db54ad89220f542235467803a08a27a9c5ff1ea63f2415e8fbb056e3ef41628fcd00c60a7c07580d7247e0aac43392d90d3a1a7c35f86451f8e18847e2842b07a6491ea3384d89ea70af47dd8095056e3ef41628fcd00c60a7c07d84970d823d4a007c19f00c60cb47f3882725ea4be400782209fcf00240058fe684631b0407d829f05860afc7dc8fbb28de51c47db9411248e08c244ec2210f4a2272490c6c1124152ae7d9834986923f02a54c51d294f1d2c7e54a27824e289aa52c49109264f367e390051f894d06150826526824f3499554a38a3a521aa50c64304c1527e35f82f4a93b10ec2d78fc8855702541558826a93743742498491092e3f147e38fcd293318648025497846652567df833f1f7142c61f090b0a9273efc19f8fb2a92304949a2548d8d825182a31c1ad1f694e3e14f82a105460a9c7dd8fb9271e3f32a0dc54b00ce3ef407d8237007602043b992b128363ee415181d528d608647e68327096e12c47e58fc72372516e0d0819d28c63ecaa0dc54b1f7a03ec11b803b01021dec3f687731046123ca4685ff291e3f3425b84b11f963f1c04b91090a3a3ecca0d81ad06923ed47e0819b28b5523e7de823701f60a9c36092dd05be09947dd548da6d23f1c25888331f99522e08290dd1e2a152c11b803b290152261e38fbea90f057c7d9520fa41e3efaa42c1a908c9520e1e68fbea90303e4040454b887610dc78a92e91f85117e16084b10cb61d6422e845f0062152c79f825a8463099411882dea8ff51bc7dc81df01f6219c2508067106617fc96e922b1f760b0c91f8fc1033e3ecc11590d9867e3efa419c43b10650926156824921b21a62a3ec2b505e61beca3dc281064551e6954947786723efaa3ac3d500a23f0a34bc37701b20afc14088ed05f2190c35a86bf0d2e3f32a09c095282551ce8258fb4a8e308c411a8fb71e2a4bb6a3792ed1f9151bea35946da5fa3c52a35c0fb056208d4a34c43b13b1519e2318fc2a5d70a8c03292c3261a4bac0e981d910ce098c7dd8699208a496c3218377207920ce2499467106620fc8a35467854e1b04249869ca8cb) (ReplayFast.packedGroup 6 0x52ca032c0c300ea3f341628fb900ca04947da82c71f820b047dd836903b20aec7de90b5074a03ac04980c7022200bc3df92f925c24abc413824d02da12643218580870f01d47e68129024e185a03ac3a5018604947da80930252049c06384d11f7a0adc31580751f7e0e1c91d8fc4870f3ee4032801109424cdc9028fc9079a4bc203ac62b0f7e030c2688fbd056e3ee403281251f6a0ae47e082b51f760da40ec8127070e0e9404980c7245e4cdc32c8fc50c0e017c1cb8f1500ea2a1a32cc0c301d600bc402462b824a3ed406184d11f7a0ae47e082b51f760da415b8fb903b20e9407580c7022200bc97092af049a05b432186450b0314dc2308fc689a313447dc802d024e04a47df833f0456187c9ab44d18186035c00d84d1046a51c478a808b1f89149e85a8607073e4bb47db44d1805e436485a83a5024a3ed404980c7018603ac017801124823f1430391b525310e9606180eb01ae04947da8129024e00bc0108027002206740cd8fcb1f8248a42d28a2905863f3478a8fbd1f7210bc7e2946b1f920e9497840c38252049c01785270c56030c7e684d1004e0084008852701da16047dc80c70cb11d76321869e8cb303bc2d290dd0abb152c4ec8f148187134401380210022149c07680ef01863f042c08fb900ca04947da80930252049c0638111005e00b43a3874b0dfa3f2c0ce855d1f8e126c8dc853f0f224c343ca87e7256e4a6c41e890906ca19641308fbb28264cbc2ff83270d7a0ee435f83bb05e20b8c7de46598c86174ca5044d18a4e04a4093802f09a218ae2178fc489a3009c010852701863f042c08fb909a23f34a388a291f7913460178125024e04a429380270042004407685811f72185c26880ef01863f040328fb50126031c3a386fd0e963f2c0ce8795107a3b747e3855d8cae4f32293c0c31f8216047dc8065024a3ed40498127018e123c3ae862b0a4e15747e292d728e23ef47df83852865157629385811f721d743158fbb03b2123c06c80c31f8201940928fb50126031c08884b3095a12d47e58fc71f9a067429f86450f2a1ecc41e836511ae51d478a82351f7e50cc7de45278b023ee43ae862b1f7604947da81290cb23f1425984ad096a3f2c2ae8fc71f9a067429f86450a4e30c232cc8af1f9216047dc875d0c563eec2478065024a3ed404980c70cb24b5e7e684b709623f2c7e3819d0a7e0f64980465983b2123c0928fb5018e006c02f86070f8e504c416819d0cb23f2c1ec89ef895e3f1a457c75d0c563eec24780d901863f042c08fb9024a3ed40638027094e4b942548fc51f9a3f2c303819d28251d760618fc1002248147e4875d1e2a03dc7de83cb25e11d7690292cb1f9118ae0618fc10c563efc19d94648c57123c06c80c31f8216047dc8065024a3ed40498127018e006c3c8930d104e1e5495b929b10ce4b6441e83431f9a18ac25684a51f8a3f2430386590026017ca388fbd0eba190c34c86bf29120bea3aec02d28f6096a32cc0d9115e52ca315c1251f6a024c063848f0b023ee40328791256e1e5441e83431f9a209c96c80d90222006c0168fc70a4e09841b289091f9612cc2548fc51f92181c9b494b28a4f3f1c2478093018e01943ca883d0c86149c29f8fcb09663f141ec84468a4f123c2244343891e044401684b5096e12c47e28fcb1f8e14fc48483d90c55030e2c08fb900ca04947da8093024e031c088802d071e066c1a187d90a4e4adc061848f096a12dc25887951f8a3f2c7e3883d0a7e24241ec836913de112a061c3430252049c30b802f06864b5c3ec81251f6a16047dc8065024e04a40138021002203b4268838f022200b4061875d069a3eea061c0650c861d1437e865901854b5e1a187d9024a3ed404980c7033616047dc8065005e049c09480270042004407684d10f2a20f429392b7071e04440168fcb25ae3f1c29f890906d23eec3ae86432943112c1ec8896a5af3ed496b93cd88c211742b58556a5af0194321865b0187030c7dd44d189a23f2c24f889793923f12268c9c91f8a124c7e484d109323f1a268c89709a21a8c40d452786861f640928fb5033616047dc8065012604a409380c70f224b5c24984911f8a3f1c2939004a5af0d0c0928fb50336024c06385811f7201943ec8791004e0084008848f24bb437407648978d7a20e632b87450df91f660108027002203bc90280ed09563f221a1c1251f6a066c1c785811f72049c06381110042009c01680111f9a0d0c077920501da3f2425384a9094a3f147e58fc70c0e14fc3ec88971072497446a89ef8c861d747dd47d9a40a3f242548fcb094a3f1c29f92b702d50d0e7e687d9024a3ed404980c7033616047dc8065245e4c34433929b005e0d0c7e589ef0c0e10c47e249ef871e16047dc8127024a031c016801124ba190c3ae8fbb236a0b5a1a1d22f005e4b5c7e28fbf036a16047dc860700ca04947da8093018e066c986929b071e04a4093801b005a0c9c1a182d704424a6437e8fbb03aa51c44f78fb71f7a1734a049168a45f128424e93cc8fb31c647e681251f6a066c1c785811f7201940498129024e031c088802f005a1bf42e9875d1f7607641b487d9049a19147e394a10f224adc0b68537245e1d52a50c02f21b3125c2508fc91fd23f123ecc093018e04443ec92e1256e4cdc0b684a1093a14dc7e292491f8d))) (q (ReplayFast.packedGroup 6 0x30e0838fb901863ef485a832700ca3ecc0d0821d1f8a1474016822b1ea6089a083c0651f66041c196842f1f81041e0838fbd043a3f141a18fcd0c0e0e1c0328fb303421474063811106ae3f9c97a442f820e3ef41a1857d064e3efc1e394ae870f08747e280651f66044415a82b91f763f04196838721f10d0e0838fbd00ca3ecc0d0821d1f8a147402f8fb5018e044400882bb0fb204bc97a8327065a3f041e5810b077205cc0e3412f80be3ed4017802d012a025c7dd812f1f8d041e00d810702a3487c78a40758c0e51c403a4107a16a01947d981a1043a3f1428e805f1f6a031c017802d046a01d43038fcd020e025404b8fbb1f8e0b04097c4b10cb609840bd8460820f01947d980c703423efc10e8fc50a3a044497a8327065a3f041e492d080eb1f0c934842a80bf01d402f8fcd0042009c00882bb0fb2041c08580ec820f017c7e680651f660664049821d1f8a018c063848f096212dc25587951f8e3f2c7e4882d020d01d602f8fcd00ca3ecc0cc8093043a3f1403180c71f7a42d40978795105a01d425884b709563f1c7e58fc9020f0f6428e854b084901d67de90b500ca3ecc0cc80c70126018c097879510d24cdc97081511f72041c7df832d1f820c9c03a805f1f9a1d2c7e583431f7605447dc81d9043a3f140328fb30a3a0664063802f0022163429b853f1f8e1184321824d06ca0f241dc4343843a3f140328fb300be3f347de810702a23ee41968fc10e963f2c28e90b50332031c0498063025e1e54434802f0b1a14dc29f8fc70cb61182097c0651f6605447dc8107065a3f0402f8fcd043a3f1424f94a6820f3ef403a821d1f8a00840138011020e3ef40978fc1216a017c7e680651f660664049821d1f8a031c08894a925e904be03a90b500be3f340a88fb900ca3ecc0cc8093043a3f1403180c7005a0044097933711a610bc31592af106a14747dd83651f960d0c13086430cb63f1c1ec844b0a6e137e2d8859a825f08747e28021004e0044083c48f0926497203ad0b500be3f340a88fb900ca3ecc0cc821d1f8a031c088802f01d60b1c1608fc11f760da403a842f02da126429b8fc70d6e118202fc1511f7201947d98199012608747e280c70c0e128402f81071f7a42d429384df1e2a0cb44578fc0820f017c075821d1f8a05447dc80651f6606640888011056a0ae47dd8fc103b20da4196889d11a2137c7e587bf240a4abc7e4858902d9017e10e8fc502a23ee430380651f6604440108027002204bc02f80ef240a42d41ab80ed1f923ef419684a9094a3f047df8fcb1f8e0f1c9ef8f1c80bf08747e284a102a23ee430380651f6606640498063018e4c343ca929b105a137c0838fbd28e2149c02f8f1500260014215814d2575041e0328fb302a23ee426f8fbf065a3f0410e8fc509420664063809300c61e54416930d10ce4cdc957812f0c0e04440178011078e0ee41b2869d0d3e05b435f86430a6e041c78a82fb1e7a03647e4846126d23f1a26fc21d1f8a12840328fb30332031c04980630f2a20b4986929b02a23ee43038111090e4a641109471002607547de84271f6e01ec0edd2131e2904be10e8fc5094205447dc860700ca05947d981990126018c06381111de63bd4193830f025e137c1ab930d0f2a121c97a9299253620b429094710442004c0ea81db084e1f249164357843a3f140328fb302220084013801101de48140768fc9095212947e583571f8d054601686970c5242d40a88fbc8c531d7431482bd05863eec2178fc08c531a5c31447b5895216bc2cd475d843a3f140108027002212842498fcd1f920b147b54697805a1a5c1619477044d1a5e03281651bb200b434b9205216a3f247de9313056e41dc18783cd06a51a5e0328fb30bfe3f0430d8fcd00c608747e284a10332031c049930d10ce10bc7dd862b06ca1d74794462b80ca3ecc04981990222031c03192ac885f01947d98093033204440638063266908760328fb3005e08740d081991f963ed4259812b025a10ba10ec0651f66087444b8fb91f7e0cb47e087e91e2a1ed431585ff064e018c063802f003600840138011115e1fac7de88b7078e3f241dc92050e320c4c34b82331f6e184c30c86fd1f9a04b47da8093261a219c34f864311d91a5e017802700ca3ecc10e832d1f82031c31585ff0f6a1fa478a88af064e00447df87eb1f7a0f1c1dc88b71f92481403194131f76412c7da809325864c340ea88671f6e1a5c92047eb805e180c06390b50f6a18ac2ff87e91e2a08d4a098fbb00ca3ecc10e832d1f820c9c7e688d725d61fac04983bb28e5235e7e6802f0d823fa47e447eba16a4bac171800b27421faa457c2b9057e3ef47dd90b5046a504a44bc6210c551ed601793d08f673f048618fba8f4b01947d98021004e00449cd810f1f824df41968fb88cb34814261462b805e10c210ec02f08624c942598fcb00ca3ecc24781a1094e3f2490280c7095a3f1c04b8063261a4a6c06c801b0bfe484478a8fbf0c421cac7dc85330a620b5c10f821d0b6e13ac7dd82351f6e144c4708fbc89a313440404581846a437c268c00504310e1e3d282d681870adc01694b480eb1ed49dc93470f624be40ec832d048e0864167938680cb00bc03a8fcd070e225c06180751f9a0b147dc806505823eec00d80d705763ef41d2932f064e00440ae43a5846a) (q (ReplayFast.packedGroup 6 0x40142598fc71f96025ca448fc103461e443ca880710160e6c34d90cb06ca190c6f58fba845f17fc117942705ee0ae4938863e845f0b9411788091f8908be2ff863f002208842599107096a3f32110c06f01da00ac40240218bfe004415b895100423f1440486d50442514c68f4221a58a46044824021856e008210ec1eb0451083ea4994a2841b099416f41db892610dc9fa41579f8a3ee40ed81571f6d076e1518067240a123c06c800d002251bc7e684b1096e3f1c7e5809707b2152c0e6930d10e2209c94d877325b21094a51832709a24b3c78a41cd834201947d94157859203ac00885a528363c520aacfcd09623f1c25b8fcb0a960f6404b81d300ce4814247800d00223bcc77a820b03be079c7db8fbb054209940aa930d104e147c9a392d920d6109421386472946146c28a851d0c4e3ecc1b3834882ab516c0a8c1a1034652aa097c5cd0bf9043e0ad8fb2818f0b1430d89508187043436684ab0f7101e61ee860280e3043c3a1868905ed0196006938080bf1884010d4970451004e0c28fb4801f0cdc7df400d805e08747e2805f1f6a04ac096800d091e128424f84991f9a3f2c7e3855110721182006c021004e00440068fcb00e2003c7e684b701da437410e8fc50a96003c7e6800d1f9601e42d28f1500ca3ecc0638063002601c4061812f02aa4d9a03cc00f1f9a08bc7dc800d1f96008401385a51e9a3c5411a8fbc801f0544038800d1f96008402f8fb500f23ef49d28fc9002601947d9822f1f72030c063821d1f8a181c0078fc1004e16948cd83cb0216152c78a84af1a3e0bec77b82331f8e1afc4158fb710ce0a04a4a869882a301c40068fcb0042017c7da80791f7a4e947e4821d1f8a08bc7dc80c3018e16942ae4079843a3f141178fb9001a3f2c0388021004e16941ed8f1528d63f22038c013045e3ee410e8fc500ca3ecc063807100f205447e68607001e3f0415c82bf1f7a3eeca38823128223f243e3882d23924dbc7e392031f8501e60758013045e3ee40068fcb043a3f140328fb30222030490290b51f923ef43d282bb056a055c7e68fbb0f4e181c03c4151802608bc7dc80651f66031c08882c705823f047dd819f065a4e4a038c013045e3ee40068fcb00be3ed40328fb3018e04442a88fc7012e01c40a88fcd058e3f040cf937482a301c402f8fb5001a3f2c2a88fc70a6e004c1178fb9043a3f140328fb3018e181c00791d31f82191415f8fba80e303ac009800d1f9601947d981110182481485a8fc91f7a1e9415d82b502ae3f347dd87a1106a0d0a009c22f1f7200347e5821d1f8a00440099205216a030c7e48fbd01d616bc3d282bb056a166c7e68fbb0c0e0b5c81d8342802708747e280651f6608bc7dc800d1f96017c7da8021004e004c0cf8fc10b4a16c43a58f151f9a01c41ed8fc928d63ef48cd83cb138101c62d880d701d648841d581750399004e1178fb9043a3f140098fc100e20ae415f82c71f7a3eec7e6809503b2181ca3889f680e301c409783571f9901c60328fb3045e3ee40388fbf064e004c7e0821d1f8a00347e5805f1f6a018c06380110f2a4cdc40592e103b6083c10681511f7a1d2c1e38fcd20960ee47dd836526561a74131949e82a30e7c11a8150841f08bc7dc805f1f6a01947d98063018e00b4a0992c31f7607541bd904520963edc8b4826307764a447de41db8c0e5182038c0131f8200347e581db28c1004e10e8fc500ca3ecc1178fb900c6031c088832d0696076c7e6812f104e4cdc24392f725f2004c20e842300e2238c2688151a8da3eda038c22f1f7201947d980630222006c107875b00e20542009c0651f66031c088848700c6209c97c92d9045e3ee410e8fc52532088400981d5084e3edc03d946c83b70d2c1178fb9001a3f2c02f8fb5043a3f140328fb300c6031c010860706ae209c94c92d925f251c41108fbd002607549d284271f6e3f2421d81da86af08747e2822f1f72181c346800d1f96017c7da802f012a025c13e8fbb1f8e12bc2a884610cba3d021a5c22f1f7200347e5805f1f6a08747e2802f01d60d2c04a80971f763f1c160855108c23f3432e86071e8209f21a5c34b1f7a035c1178fb900ca3ecc03180c70036209c97c83571f9a0b047dd83a5265d0d5e10e8fc5018e181ca38821e869708bc7dc821d1f8a01947d98063018e0aec15a8fcd1f76181c04a929705ad08be0068fcb00ca3ecc03180c7002208bc07582bd05860adc1628fbb1f823ef47e68095033e42d43ca883d09be0d0e02f8fb5043a3f1429b855111aa3f1a0aac19f02a908be02f8fb5025a00bc00d8021004e00b411382290c2a0c32083c4af2851030e0108027002203bc90280ed09523f22006c02d020e3ee406182c3296a041c7dc80c3058601947d981a1043a3f1428e805f1f6a04b409580c7022200b487c87a9105a0d0c97a8095012e00347dd8fc708560dec2ff8f29045e19741a586fc868700b41ab40c3820e3ee40168fc101860d0c85a8fbd056e0d5e1ab85ff04510d0e7e08343043a3f1408880651f66030c87c87a9105a4b1c0838fb90342147402f8fb50256018c063802d25ea0aac0068fbb08560af42ff822f0e360d4a1a1c21d1f8a04440328fb3018643e43d4882d258e041c7dc81a10a3a018c063834325ea0aaca5d434380be3ed409690b51f7a0adc9cc85ff06ad) (ReplayFast.packedGroup 6 0x76404a84930b4a3c5421d800f054608d485a8061001a0044438882726ce1dcc97c808504320534087407180423ee40ec80950926169478a800f054608d485a8061001a00449d3882725f20d5c10c405f833e05a2010c00f216a169478a805f053e0b1415e82c31f9a3eec7e080711f92125c36080811f8a10ec0108fb728fe031c2ff869c818f003c02f82c500e20b247df872b0c7a18fc33f86da810301c47e4805f057a3eec1628fcd01d6003c85a85a51e2a44843108fc3200a08c47e34021812a018401d823704ca075c04087730ef64bfc3f6906b2656008416e83930d2221c2038cfbf0e5616ec299405f80da003c85a85a51e2a0184008805f1f924b247e38097018e3f14038849907b208dc0618fb71f7e3f3491592b912d60cfc19b8341054e17fc30a8fc11f661bf40cf882725b2109c46784391f963f0ca4e872b23b9031e02f8fc900da004425380ed00561884951407180be3f240368011088601c47e584a9221603b47dd80c31f9a191406384a90b4a3c5426d949d1265031e06186d30cc62502038c05f1f92003c006801101863f3403882a707b2126404b90b50b4a3c54030800d0022209c96c80c7119e083c21540c7854e42d404b85a51e2a01843ca883d0f161f9c00882a725e20eec171868f088d01c60a881a1290d017e007805f1f8a01c42ff861b1f9a16944198f1480e3017c7e2800f0592169478a801124563edc01d8237051a1dec3f6948f045205544a8402185420832007cfbd001e00847dc82b700bd00860388fc91f7a003c03780110442008424b84911f9a3f1c15d809f01d900861198221018e3eec15480950b4a3c547df80711f9248147de800f00de00840308011104e4be416b832704923f3415d822f01da1b8c1e390a284933ef401080c71f760aa40388fc9240a169478a80610466025441392f905ae0c9c110800f00de003400882491f8e027c07682b905570d2c7e042499f7a00840638fbb055201c47e492050b4a3c540308233012a1e544058c52846708840638fbb03b23efc7de800f00de008400880cd28a20ae41e380ed045e0bec179809f1f9a1afc1318fc70c8a0922110c0c71f76076415485a51e2a3efc0388fc9240a3ef4007802100c203ac24784b3095a12d47e58fc71f9a0884a5281a11f65088632280950f2a4c3440593470d32284435f826305ed031e2d28f15018e3efc1198fb71f7a0f3416f40c780e23f249028fbd001e01bc01080111f7e08849c180c7091e12cc25684b51f6e3f2c7e38fcd03aa025c4f482b125360ab496142219f7e01c47e492051f7a003c03780210b4a3c5403080111f760254154941125f24a6c155822101da123c259930d1f960ab6a5287dd1f6508867dd809f127e08847e342ab9f76025490285a51e2a018415d82b91f9a3f04a2894568443184c30c86671f9a19144a040c780e23f247de800f00de169478a801127060ba447084ad0d7e3f0c7e3803d087a1bb2038cfbd0db2003c25380c31f9a004403793831f760ab421f8eef00421d0c23384771f8e3f0c24e864507aa111c41d88670d3d003e0108fc5001e031c06186d91f9a136421f822100e212842d28f15056a3eec3a1846708ee3f1c7e186450872111c9c2842684430f641e992471f8d031e0078fc50042169478a80111f92481421d849305563f1c9b492d91086031c7dd809d27064df47dc822106921afc261422180d63ecc2d28f1505ca1d9c157822085cb067c11040c79f8a00842d28f151f920aac7e3936910564a6c17280c71f720aa416b82f10ece05a619394651f65031e172823f1f8a00842d28f151f920aac7e39369104a20d4007801100da05a415b896d018e4df433383a11f9a026c156864511aa3ed43b3816713210b9611f82ab1f8e3f142d28f151f9210ec007801105ca3ee40b480c726fa199c4dd8fcc85cb00842d28f1526d2209497081d905521d9c1178fcd28a2284415c934c85573f147e484930b4a3c54902800f00c20034008809f26fa3ee4172948306923eec17d822f05723f347e0945105564be44688357864e0d2e1969486869300447d0938285e3124c2d28f15240a01847df83c71f82514419682ab25f20b5a174c2b5296d0b960078011013e4df47dc8fc91f8a00842d28f150d9e3f34158834904663edc7df82e505da0bc41e38023002e01ac7e082091f660cb4317835b12ed0b963678fcd1f921b543a185a51e2a0ac41a482331f6e0b7c7dd875f1f9600442d481ce85bf0ad4780400f9f8a00842d28f1501d6123c172874105d2520c117907705f63f347e486bf05be3ee40b494530686187c1a58fc7095e3f2c3af8fbb28fa003c37e434b8b4a3c5421d920526d24b6442184c285bf098c24785a51e2a0ac41a482331f6e0a047dd875f03b20b7a1a4c5a51e2a4814a344343a5524a1c14d42e9a906347a172c0eb0e861b5490742df84923f2c32289ee851b10eca40422187963f02010c0211f7217fc110822f1f9a181c7e2900505be3f2436c8eef2412129c17a843f05190b7e110801105be0ad423242dfa40a08841178fcd00423ee43038fc50bfe40147e385a51e2a3eec11883c51f8508c6322849d007a10f41ea89cd20c2177c8b0422f8d9e1ffa110c0211f7217fc11786bf0d9e1b6417482ed1f9a3f2415886071f8a481400894630776169478a80610442)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4a6c4168081012a025c7dd941d1f8d02062d28f15001e01947d990dd00fa3f0c0778061104e1f740878fcb014e3f1421d937b05190016004800f0b4a3c5486e80730ee601f47e1805d000a00047df83c910620862002c5a51e2a01f47e1800f01a6034400681d3000a00cc14683dd1f8901ce00085a51e2a01947d980031f7e0f24004800f01de018400692b1001621c40a4819904324cbc7da81d31f7646dc822818b05121d0a005c0950126002c7dd8fb50a2e0862001c00100060f247df400380be3ef4004800100ca3ecc00785a51e2a008400181a11f964374039877d108e02047e2946b28c1020600780651f6643740d08fcb00020204a4686588103003c0328fb321ba06847e585a51e2a10f40538fc280e7003c0328fb321ba06847e580ef0b4a3c5480e80851f86152c0538fc48007017c7de800900ca3ecc00780ef01b2169478a806110e2209c95d80030ee64be40028085043610742ff94c0804301947d9800f01de169478a8095012603147dd8fb50a2e4a92004c00f0b4a3c5411a94b08003003ca5880010b4a3c540048237046a053c7db81df1f71002600780ef0b4a3c5403080651f663f040cf8009104e4be4438877301b2031c7e180811f720cb481692990b0203342ff8073051a0082040c00100ca3ecc7e0819f0b4a3c54030800f01de00244388773018e3f0c06b896b01023eda004c0011f8201947d9800f01ae034c0068095012e002c7dd8fc700123edc0f091171f86053c0638773256205444b58fb882a30cb410c414f801e035c2d28f15046a089c7dc40c7801e169478a807d21b9002600080651f663f042d28f15046e00247dc832d12510026a5c80019f8200047dc80c7029e3f0c00680951f76079c04b8fc7001e034c88b8fb701263ed4004832700ca3ecc06c805f1f7a02043b9879f0d963f1487c8fcb0b62041a040c00f01b202020a7c00f2962031c04a8fbb001e43740a8882303ce003c06b92dd03d2053a0a8c5a51e2a10f441f92dd0c36451c7e640c780ca3ecc0cf800f01de035c2d28f1500c221c4413877325b2033402f80c71f7a3f0c03e82371f6e2714915814f9f8a17fc0ed40cda1ba003a063c0651f66067c2d28f1500c2003c07788710ee6036406980d1001a017c7de8fbf066e0d0403a8fb70103522c8908fc480eb077c858405f8216003a010d2071f89000619380651f663f040cf800f01de03642d28f1521ba042c7de823500423f0c3658fc50876031c000800b14ea437a010c03d00fa10f43c7877300164ac410c40138bf218ea007c05f1f8a01d400784b3039a3f2a007c07500263f2402f8fc500de00847dc800f0b4a3c5400880651f66067c0cc81a11f823ed47e590c3013648a47dd8fcd0d8202040a48ef90b624fda040c05f1f8a169478a800f00423ee411a807500ca3ecc0cf8fc1002201bc8618fbb01021dcc958932f029e294a040c0131f92017c7e285a51e2a003c0108fb9046a01f42cf407580263f2403a805f1f8a01bc00780211f720a8c2d28f15046a42d4006801101023eec0668fc3007a10f403e878f0ee6025c00592b11f8e0864256832721860aaa066c05f1f8a0f7402f8fc52482004c7e4807500be3f142d28f15001e00847dc8235216a12d42568fcd1f8e1b0404b84310bfe05449758fc08103004c7e4807500be3f1400780211f720a8c2d28f15046a42d40308095282648fc41385ff10ce4bdc03e8fc307ba40144e48fc71f9a1914360869a80fb00f421e94808027030c02f8fc5094e01bc2d28f15001e00847dc8235216a00440aa80cd21863eec00985ff24123f0c01e8081106e4bdc97c807d02924cba040c05f1f8a129c00985ff100a0f440408fc71f9a00440378155019a430c7dd864500ea111a009c0811f8e3f3402f8fc5094e00440378155019a430c7dd864500423ee40ec8075001e0a8c2d28f15046a0034a0887bf25c220d41268365089214dc0b3801282ab02047e3809700be3f14253807500de003c0108fb90546169478a8235216a00440aa941302a21eca0aac05f1f8a17fc9d7415180ea003c0108fb90546169478a8235216a00340088357253103367e081a31f9646343fa92188103017c8774075a97e3f3402f8fc500e318648c1405f801a004402f80cd00e9017e006801102aa0c9ca43815102aa017c7e085a51e2a003c0108fb9046a0a8c0388fc9010242d420a801103423f2c7df949d262d0526193800d00220524a43410f801a00440a5810e82ab00847dc80711f9202042d28f15001e08d4151821f0f8e202c0a880c31f9a0034008815b1f6606847e590bd24310546006801100eb056c03a40818c0e020203ac0711f9201d4040c0c31f9901d604085ff0b4a3c5400780211f723ecc0388fc9054608d485a801113b2128403a8041282614747dd8fcb0b5e12a490b90c30fe902067d9800f00423ee415185a51e2a08d485a806101023f3430384a100ea09f4961929910e200140a69424810301c40618fc880e3104c00780211f720a8c2d28f15046a42d4008946b02ae10ec2498fcd00e23eec04e82c101da01ac7d9808111ba031e0308871104e1e3c9b3877325f20014042814d043102060cf80c71f8101c60108fb90b4a3c54007823528d63f34209815700e23f041638081018e3ecc88a809b1f6a0674a5340c78342529a040c0211f72) (ReplayFast.packedGroup 6 0x43443bc83cf097d1de6089937082b305140ac831e885b3ff42169154897f4c0c0b5442d84d203cc823803f213a044c12bc0a30f061e6c09992fd02d5057e0a28055133d05163f581448257512c09580e10ad61e2c50c40fd81fa4b3a0a2c145208e3e3c01c832524f6337484e816b0226095c0af813321a21e5c3ce879f27561de425f912f085a1f548ca916522e512fe94492a9232a502c8aa4257a08e00e408981330f361e0c0c48ffd01e202920afc31f06120c9437d927b208e070c0dc815f213a044c12b90d103123ff401f81330f361e0c3f58f8f01e2028c13184bf278e14b23f5d2fd0649095e192825725fa3e3a12bd04702260c9493d803902661e5c3ce879f27561de412b9195085a502c89792a922a9095e1e591730faa4a248974145a4f6051412b44bf83c6017425f47e9812a0a844134393923e0ea41ad839284f709ec66b866f1dd11f9e38d85910ea11f761a0862c8827104c1df47d987224ed483c47d38e02470a3e4c3910fee0dba3e3c6af068d1f0e07a87c2858706a416e42b784524b7415b829482cf059c16186068f8b01742fc93c88f87124496947bf85f60a521b7c39106dd1ee6a25926702f91ede597856516691ece6ab866d1ab91e9e0d782dc8f4b4bbc289479592c615523c8c6f50df6501a0c1c3570ab504ae09581828f1f19cc44f44cb8ba6132a28bc10d0a2d162620f85888f17114494747858e364e323bdc66f1d091da60248f5c8ecf06ac9ad475f892e451a32cc02d0cb1058e2ef81628ebb12648ba475b8926530a3abc68924f11bbe2ba934281631a0405846ed81e24cb236ac2ed24a91b3e01b93c08d4319dc87145458ad2151213ec18d04f91a7e33b86a08d3b040ca11469b8056410234cc7031ea9022621b8088861f0c3c53746978d063aaa133c72d04cd1a4637f8f4e8cb71c54799411980c60462034c70700d1196600d895c8c9719cc47e46478ad62aaa31bc6771bc518ae2ce91cc8c53129c23b4489a4621e34244462780b249fa30fc05707be11bc20646098582196c54946078de623ea2edd11923491726161822c8b5715d490d45a18ada424a2cfc6831ead16361c885208b1347f48a745818b7e17243ab455d8cea28222a5c5970f89149e38485a0896b12d47814521860249da28fc70310c9146e87987208a2f12ac004451589ce40a49fe45118b223e7a284c67321c1137e43a88490bc61ce481344d98b3213642ac8555035e1bcc3aa44d181da165c35a84d109b31d04a5e44d18ab2155401a86f30dee416c7a287552096199a265c6af068e199c33e89ec896f1c6c30244b58b561d0ca26829c895b1c043818e32893f08144ed448788aa20bc277814300b6014c48b44778b764bea233c05b1eb10d2e1a58fcf1fa1119608581ce88970d4c224d3451e4908761a983550586087221fc55f281910be1ae87da884b141c3a1412f8cf21bec27484eb23fe04bc284832288471a14a0a41d58752075220ac3930ea1104e93e832e880719e409743db8e620c0445643d18926130a02fc05f0dee47ba1e3d24d1ced0e962df870d0ddd0e860859178873f186c8e3439b8e32164c35c874c87270f3c7a6874e870f0e1c571838915c10e1e1c6838b16290d9e0378a2486af05f40c181b10aa90ba61748c14869702847e7906f04ee420a1a4c0f5006e132c9b4434187d2490219fc01d005a050a19bc2c3282d0bce09d81370f750bc602d931c85d323a460642e58d4624e2171c7190ea10b763e9875085af126c86d424780b201540ca41d983b24eec12342bd848a0312158c8b10dca1782157d08f110e4682156c64b0ffa0db2155c3031d164132154c64d040a022a151c11f02fd09f607f826580a602e212bc31f213a093618487ac818f08143a080c720020c8a124c7691d1908ce33d9396846300c412c825f0582162a117c7190e2618f2110c4552861087e016801b0411086e4ad85e2843319f4129829a842f4f8c3a1420f8d0247920e6c13b039908361d1919683d31a8c3a741e7880613720ebd28323010756181918106b646141e7835100b24b520e6c2031511068e16a83c122da1b120c5c09f095e464a0b5d09d208e05847c7416986163ac20b3c6f30df60d4a0abca010cc10556122841d22a105460738228829f0bb41e741498ba6043e2e68636819b06b41a9407580da01d2064c2a92825031e1ff84070a222742062c66b2159022e34385fc810b1a34874408187e227d203ec01b026e440a039c0330bb6095c02f4065828240a4544405f88aa5102026c20302820c8a010c03323b60fec9e3401181a6400c08691170911003e241848b020602da006c6730d1e1714444400b892a068c4384009858e46b2003c04d0115001624a80f50a7e05ac3db92b7107a1e1422280070149000e15b9287230a0bca000c001001e042c9c78fbc8003003ca4d80031f72000400780d700223efc19c92b90c11000e0008fbf0792169478a801100063edc0ea800f01de035c0008009000a1dcc9588219064e002c97f805f1f7a4d047dd821b00ca3ecc010904b042e06647da400b80063edc0ea8009000a1dcc95882191f7e000400780ef0b4a3c54030814910e20f24005400580063edc2d28f150076002400780d921ba01f414680c91f85000e004800f01a6169478a800d00064374039877300fa3f0c00287c725f2)) (q (ReplayFast.packedGroup 6 0x22ba124c2d90a350526397872d1c960524726867704aa1da45a38f57049249c429542498e5e092440881e51b921cdc44f42498e5e0524726825511aa1ba436f88bd0fe61c8472792710c660e3c1d78c011c9249d468741498e5e07946e4825502923e7c124872f0e5a392c46a82c905aa323c33e82531f2e1d0c12586630bb211c48d942498e5e235412a814924e20e3c35f87691c8a07946e487330e6e0ef4409876b0d8e09242c48b4682931afc12a872f03ca37243968e4b11aa1b7c7278721118a20540a48f970f5e323a12ac72f03ca37243968e4b11aa1a3435786a31c92393412a8e4f11d20ebc47042558e5e1cb412a8e4a91d31cbc3968e4b0d4639343578e490d1a07946e488d511da23a40b78b4691db1da48f848e98e5e235418588e084ab1a3435182551c99238e35b874e8ed3238c3b448d191a21eba471c72f0e5a392c33d8e1e91c3343c60087978e661b9416c879723411da63978863168d117e2ec91b284ab1b7c39781e51b921ccc28d82d91801079600b88d50e5a1cbc1d190a308be1da42c885950b26392c0f2874f0d6e255a0f2c01708be1da42c8872f0e5a392c2c9859511aa0e8c85186f503ca09544ab4769802e23543b4853291bb005c3b4445f91aa1cbc22f817903862d1a22fc8d507463c942994179a0b61bcc1d182e30ea625bc7b8817b02f2159c2aa82171e4e1a0422f48d58e621cb46bf872f1aee235446bc67b24f123563988d708d23205434848d385aa0ef4468c8130ed61e3a467c6770db522de8fe8c60915f005c4c589d504a20d0a44fc38f077d2276357892c83a31a040e848978b22372a444c72f23f1221e0d28187038d21fe1e5948490d3005c09d8a2290cf042c796406d944e056a020c5d30cfa199c4f68f64802f005c03685291a79005e2968041002e070c48848258b8a25821fac3d307e9193e36f86e70ed901be270851e80db24c47b08041104a25a4385806f0c9e26c479585730e8601b433e86890d0e26e49fc90151365193e9e7806f808201bc036864e80df0104037864fa82a2692037c0410d122692036c669008220944b4870b00de01b43278867137a477c16988c10a36221434686410cf226e48d18f43136d219e020867f0cee26cc9a589b890cb13841ed432b86560c8a41ec13f10321bec9e348399e7e0822419d00d229d20964fd8016804b0c140f24017802e1cac7b080170e560094412838f06c601044cb896507123b3c4be482f8ad23eaa012c0170e5618f4417801712621cac0208997137e1c9c4628815004a4ca43274025802e1cac33f849f0e861434012482fa6ba005a29ac5f70e851466347878e865b124c4e740258082009429a432b8df6144a072c7070cd61a3c28d40e3816a1a2414e40e1818201fa069c38f0d1a4522035c38906dd008e182934e802f005c01183f10a623cac034c13f13c64f1a012c20f1349008e41780170a6223c40208023136625a403589ad029a425c20089a4804701044b480171ec2265c01285df0046119c0208cdd138625f2011c041135a005c7b0804112d21c2c036912900d6425c196918f0e4222e4195806f23323c4c37f851d0a32467c3b180690e961d242de862d136d005e7ff80e301a6005c31982fb132e01ac4788041126245044b489ad05b20534845401781ca34f407080d3002e1b2443181c6802f18d438980e301c2005c011874d24e216a41dc8f3f041248e2072c71301ca1d342d88d3c81cb18ec07180e50d7a34f433c933a906304c48e5482f8e36281a415d2452395171e33691ce8b03171c2c0482580da01ac1b1830328310df637e837d2729202e2cb88da90133d1c20a480780ba021a402c38b15c91ffe72c92a119251ff632f866505824e523fbc2bf0f211f560da93d31e491eb691889e48f3b04b4881479790fe1b123bcc391211e25ec9404699875e07a22c7c64522e1154624b8f1a8a9b1f943bd41698aa205a2263c6fd097f15342578c5082d305a41bf818489431914a56449d8e021c0c75f447f8922130499080a288af0b6416a8ac6885b476c28943eba1064254322909086f31bf41a1c4ef09da00ca17ccd5f1c320e446e042a187d63a2a149cb5516ca2d5c4798698850f125c36084c68503042c1e582f884af11fc2d6424d81d2116a125c2532789089e4f6929506a1076604e897082db024c9b2416b835e0de4a25415f88ae13420acc4e709de050a0a2c497124104ae811800081fb159c2c7855881e749ec04ac24d063d000e18f830924f61eb40a28cdd208e427403181130006026407f80f322e649ec192831f00aa057c7ca86f903c60c241318287052604ac8aa90d1012a0a840cc80fd1f1e05ac07b815903b20da4897806d1206089c2ff82c5236219840b69337094212748d29231235505b697092af049605b432285372356492488b91a5233a128419a4159807246549449223225d03ce001814526320c9205fc74f1e9a1d42001c325208e3ff401f909d0226000c13180bf22e603cc12b40bf828a3374001831f0612458c868927b04c642741478281068610b48aa912f097e07648ca4003a08e3ff401f909d022633740ac91730216000c897842d097e46549b680be897f06a41e582b907720c0c38d8354885b484c0b54159a08e3ff401f909d028a3374164842d03c227b48b3925b225e039c8ca832d02b2) (q (ReplayFast.packedGroup 6 0x7d4167854d8a9a21f232bcdc31ae2342432b86dd8c66389234fc4b30681195e1c4830112a9194e38986a303d23e7c0db8313057e0ee400b8713134e1a8c33b8f9f03d206dc18982bf065e134c2cd80d90d5645a421745e7871201cc4588877206216e60f9842e89a7005ca2c84d31e950cbe15f81ef065e4de225ac3010e1e22643cc888d2219117e0fa8c00878f04c493d4313a862117c35042e5808212b40398e1f1c5635c470d8e230ac6138c1898dc30b420b9435489450fea0f1c49c857d071e389c68485c10e161e641d9c5c100e61d8c43988990ff615249ea864503e60db41c58c890d060bb425a42e58b42138c7118e2b1c4a16fc38382e51c4e15243468939076634222d0c9a706020e4c684454980e622643b1888d10e640649ea823f048a07cc36a8c8885cb38ac71287071c4616fc27182e51a120f6c7d743139c3e158c7118d711c560e2431e83c71c4e19b418987091c390f1e3fa86a90e32174c1e3869e882719dc2e9869f27ca483422d80311ff10f1e906832f2801010602088ef078e387c6b88e270826370c5a08523838614b222cc017037e2022209ce1b1c4612b42098e1b0712158c8e18459249601cc4a74459934e2d042d88148882701cc1c485631c5222cc3b58e250d1e0fa61f486c4878f010447784ad1c3e38ac6b88e271c360f1c71143e985b22fea1e3c0730ac6138c86285c1134e0e246e183931a121c2c1ed87e28727005c38d839287670c044e54149802e1c64496839b0ea20b1c4bc404182921bcc37b86fb0c820cbc31d93e70d5e1f1c265804107d212cc32d402d805a4642197c6f318a212fca1f414982921d041d9863b0ba61f1c906832e876705243a083b30e32174c35787c70e9e4834a0043b38292157c25680731c3e38ac6b88e291c36388c71284e30e0e19c42df8a090e0e157c1c48dc325021db445d813107b646146844149895a01cc0a48443241a190438990af08b60fb437e82ff065e387c6b88e291c36388c71284e30ac619c42df936119120e2c1a28dc30e8619447cf89390afa34248038540868b22948ae8888865f1c4c37e86af1eca0d14938431380e628220a4c4ad029242fc9b08e1f1ae238a470d8c891c463894339856307160c4c7118673095a01cc4598879120e0ba2189c07308da21344258879206e35f464a838b1161082e1c5838918e905260a4820b24e2194c3a1420b8292079403993611c3e38ac6b88e1b1912388c71287070ac60e2c2ae41e58e321abc3a74149857e1d0c33e93950e2614c2039c8d5029207943898313041601cc9388f250b22168478288f70a923cfc4fc40738e5a0c4c03988d50292082c2d08b4e80e71cb418988d5075e34541d9820b00e638d40a485910ace3ddc0ad8e3f1546274ca06814d1cb210247f68efc841701cc0f2814904163c942c8852c862723540f2814906261a8c7cf8635060a40342a483850e5650aa189c31303ca1c4c0a488d5060a082c9a7838106fe49c429189f8862707941058f2483cb1cb40f2807302920c4c1978e5f0e321aa412a852a865f0c4c39681e51cce01cc71a8149065e39644e9856d169d0cbe39683c71fda4fcc5a7431380e6052418985910a550c4e197871906250cbe0f2872d1cce01cc71a81491cbe4a04461886f065e15f42c890fd1ca90cbe039820b0a56052446a85670ea21d4c37986f50aaa1d641bf41e580e60794295431384161d42164c0170686116401942b18ace164437b86f10aaa195c12a41e58292159c2c888d5201a1d0c1058f050ca61d4a039c1490826005c0a484e70ad20cbc289939111aa1cb403981e51cf60c4c1588e670e2617b437e42b18e5a052419788d50dbe1c8415888bf169d07963968e590e5a05242738569065e144c1f881e511aa1b7c39986e5060a2a240f985e710f223043908e670a5242ac0e54073829215a47f888d50292139c9c88569065e144c03983df0a8a16442998713059101ce00b840d23de05ec039441380ca23521e3c7330dca252494042b18ad24e442738017117621d445e851307e2235439a872d0e661b7439b82b11cb239ec20385ed06261bf2197c32f0a5204fc0f281ca865f052427388d5065e14cc4cd83c70e5a2d3a1e3c1490ad21d0c2c8900d0ca2082c3a9432f82920cbc2a243b1802e16e2197c5910a650b2618283e0841707941d8820b1baa1cac1d881e511aa0ebc67b830507660c7c3bb8a8d1df605346e3420b8e3e07941d888d5075e33dc164838f0dd21b7c5f4872111721fbc197820b0426104c6e743b185922354182814907621c7c1e387690d5e174c12a86fd09ce14aa3b4c3b10e3e18fa1e3c3b10e3e1c6431f43b1859223541d883af03ca0f1c37887190e261d1c1168e631a3239a46058f9704260b6417a8f08878f0b2446a83af071e1ba436f8737078e34647348c0b05b20ef440887f3065e082c1098e6308271abc2e98f410f5a19021e3c2c911aa0c140a481e511ae1da460484130d5e174c31890cd0dfa396c17a8c9909ce0f1c16784091e21104e60488d5075e345c1c786e90dbe1cdc730821308251da60a482c911ae2a640a488d70ed21cdc1c782d9077a20443f988d5075e1ba468492771c391da60a488d717f50b2646a83af071e079439686e90e6e374468a8e651c7e301c16c83bd10221fcc93b8aa284ab16443a6424b839a) (ReplayFast.packedGroup 6 0x19bc7d38c048443005c3898591126a22420afc0170d021a8c51084550442057c0f784d9049e286c93984d083df1a043518455044208cc0f786f10ed30afc0f4475987161d0c3418c8a8d431f1c2e993ee8caf15b4806465387122caa0afc01701d60364074815e8b4f19d46444543802e1c6c44843e99b86389c12291d71a110ac6351859104aa0ac49e186f30e361a8482591d885cb010429883e905ca14b449a80fc899315945a442e585ca14b2226c5bf0e1a150a172c65305ca2d4429880410e2611341f442e58a62010425a83e909921d5c1728b2b0e2616443a8838f0a221a344698ae48993010429883e90ca61c4c226c5910a22402c00b8591129624d42d380170b221d4449a83b724f60c0c26482f1096e186c22646538a62010432b865316a1195e298804107d2195c25a42ad848a0ab232bc7130b221d441c785110d1a0b943298b2b11a61d5c5724653802e16448058713126a0d742d343e98a5a194c1f44035806a1562329c1c316810fa6714853100820fa47658591201624d43898b410b260b742c8894b201624d4431835d0606194c34587db096e4f9c9154653802e1cac93d87db027607f431d83430555164e00b859287d3386c25a8e2300820fa42c8857d095a01cc338858b112a21ac87e8e2087d3370c25a85311c463e7c34684ad0b1601cc338889511420fa22f3c5c107b511362b5886d0d7a11347ed8485031200d22c5c3891b85153600b871907364eb225ac0410b1612d4020854d12fe35c429680fd802e15ac38985911e4a07141d693ad215e03f40e180348a9b35ec6c084b5008235c42968d610ce216442888f250d1a0e3c58b91fd0a99169e16e859381d225e225ac041096a162e6b8868124f115061818340896b360c6b98d7b008215046b884b519ca247c2be85911af2149c6ba44b58eae235c63084b51afd15066b08d7b1b0219c46c18d73008212b40398d710a8233942c58d790aca164ca248f508b2735e42b28d610ce201cc3938f511176230c1c68fd910de31841f88a130b4d162e38d859104aa1d443ab868d071e15360d18c608a831c2c39088c5102a1d5c3d78c6080830104296445f8e260b0c79244178dea1be418381e924b61a821f5c5c51155075613093b1057e1d3a020c1d5041e01021a2c6750cda325a117c4cd0d021a8c2c586db068a164c920863d045e0db62e98ef0868b1a8c9e1874d0e364592140c563168d075602084ad0a620d140ea8d731c66005c32b89ab1c5e1c4c1b08393082a342c1c783010ca6322c1408e31237e4a8471a841f16850a0618080730ae24f847168e3509ca105a0eac34503aa148c5a841d5895a010429883450eb20a04993871303aa00541f5801706c21c4c0ea8015082a0e3c2a085e7191e343c180854d048a0db43fd887708be4f522f3c0170a820d8438981d5002a10541c7807309c6158c2918aff060222cc45a851f0bce21e497981310cf60db418f8325047e1be40f98661229a1abc5a644178e22170412284168bcf0c040398ae50bce2d3a2a0c52310090fae00b83610e2610540ea8e471a26158c5a58301071e15e49f087fe850335ec58b8d77002e25fc3898361082a15e49f092951afe005c53e897f0e260d8420a83ab03aa158c2718c6104ce1a347cf857d036a2f4c0fa82d327aa21cc43d887d10b6213c3e88541239608f4221828102c20faa3acc0410d12479429643458a620d1471b8dc51c6619c40208d730cae38bc256865319160b543ac8c8b0cae15847188b4310c619ec71a82450ee2342c181835d24f61f6c09b813b274612da3acc7691b890d162988041095a0d143ac476980e646ba269c67b0f8d0d161728769068a391c7268dc9191e0b542698d0f1eb61536725867b23f62d1a269c2d506060d745a391fb063a19ec0f98e4b078f15349ea434585ca158c3b683451ba6326433a83c71a2e4ccc732867b23f62d421e3c35d0ac6138c03983c70a3d0f0618080730b8209141b987fb11321c446e343458782158c27184d305ca01cc33888b525e60c045728b2b114a0d142f391d70d1a110c5a7823f0cf6198a269c3c10602158c27182e500e647ec33d84d318ea179c6e844d38ac619c4039830109c60e4487d8073192e17048fb871119190f06039856305ca19c4466884f09c61ccc2b182e50ce201cc44a880f19ee134c452868d24e20e3c1e0476d8ac60b940398e5b1b9a324c99391ae8ed3098c2a491fd16962d4434487430abe47f417286710ed201cc5958acf07223e123b4c4e30d121d0c2af826305ca01cc466884f0e66134a3accd7b1aee36046b086710ac601cc36e8759235e31823acd1fd162d1cce48d91388dbb51241c688b68caf0e2c6458653a3fa2d0a2f3c5c10ce2099c95091f70d1a25322d0c71b03a9152664791fd168d134e62591fd15fd12d69a58bd288b31a2405a829a85cb082c34482e487670b64602435f80e64312172c38923f62caa020c017095a010417287130bce11647138e1f134e35c470d8e2307660d7c68443b38ac6138c36e85a10cda170403984b50e1e152434692711f3e0e3c1d9435f86be0ea420a44b58b8a12d222cc7130d4619dc51081e91f3e0eb41d58313065e4d8478184d30af612a41b084588bcf0b9402084ad1c3e35c470d8e231b86138c2b186531c4e19b432b86dd0cda158c2f346e5920e)))) (q (q (ReplayFast.packedGroup 6 0x41741dc44e98a260cac27584e9040607f401943e9a892194c6b043c980420104320852903950e0e38c86af0ea9083635e81b981b203a40e3413d87d2388a010c021027a0e8c02087c7041a49c47928529037e06e491081d902ee0e0a09ec041027e04f2137cfd520e609bc842413d808200843e38713027a0f2205fc3cb017d04f61b089e302790f26020813f008200843e3861f09ce140429481b923e20f24034461fa78e4bbc29485771ede06fc30f81950d861c4c760859706c21cca361c7131f3e1b0c85786b50d721f24931926e8c3f06e40df87430c3e4dac0c4855b23e20f2419247c98f921d423f2ccdb030a1f8e2ca87508fbb070c29947d79d8206523e4c54519b51f1e29981c3004300843208041027e0ca23ddc5290081162e09f8cdc811f0ed47c34021811e1c4c0208577027e462c294845f13ce239409e858b1b8605943dd87c1004104f67fa813f23fa04f437793fd0a911f063e48d08804304fc0b28ff51aea29f467288571ae235dc09e86ef02ea008491985488f7735e454e8d111c721ee61c8836f263614822c5c20b23fa162c6b847ad872227cc29047998cfa1f1a1ebc4b907ad134e22a84d28eef0914a3c46dd835a4a7a105c20b1ac20e3463041a3827e068a047c08f0a65164e37b86fb0fb9092613b8bac811f023c2d88041027e1d4437a871b24d5023e1c785b1011e36046e98e691c820e244c691e283471bec935408f871e01042bb87430cd23fd409f808f04921c6c1da83030e9a276c34681f30766164c34583c307361b740d18dd51f62373a0d1c9650346326a36ec20b0dba35822c9cff5027e15dc8fe820303fa3e7400b43b38d6a0f0a124c0411fea04fc1b1831f0dea1d343a382c70b260b72047cdcd1c7635ec02085770e8619a472e87091cb6478c4628815011e0e3c1c88d13131e30143468248811f0e241d983bc8083010404788dd0a611db619f83228eb305fc151821f151105e62c881788d572d344838ae4885b166c06c8d1f0d55023e047852c802f005c21641d9802e0762399c01710110de600b83788687005c1a14627802e189a05fc017017d04be00b812e8a2f005c28b4415802e1052063c017018d0aa600b82a88317005c0c54723802e1eea179c01705e50aae00b82aa8daf005c8584009802e0022010c01700411aae00b86aa861b005c186464d802e1932361c01727590bae00b82ea8d37005c7a64657802e331a303c017151d169e00b88908b47005c50c454b802e27fa2a4c01713a113be00b90a689b3005c3e044c9802e1a6a25ac017233512b600b90c28823005c36b43c3802e25e2140c01723fd03b600b80ec8067005c0194233802e476a07ec20f1681023e0478041041e03f45a081ef8ae61104806816281fb2d2c04793f31c45023e04780fd168601042c48e1a81fb023c07e8b4282df0c1438983af201d03f60478e330ae601041198e1a811f023c595808f01fa01042c48dc281fb023c59580411b9a15cc1198dc2819b168c8ae86c2811f03345a880cd011e05bc1408671099214c402084ad00e603f417281ee81fb19c41318757159e152416c80fd239604c4194c72b19b903f642688510ed6205407e4281819a2d2a047c0cd16a214c40668b4b0e2612b40b785712436479433d84b506520a045728b4f04aa1a340478ace865319c403981ef912a203c3d78ae482df2d04066c0cd0a5903f690a83c2819b01042988329019a15cc1198e28819b14c406680410ae60ca4119886301fa1a2c00b8041231201243eb80171f3e1ad44bc40fd808201242b98233039a05bc07e81ee82df005c020918900921f5c25680730082218c334857304663c941c78e1d09c23e947c282e8819b01042b98329046638a40208713060a0334020838d0ae60ca41198c8900820c140b7815d0ae60ca41198d09002e01048c480490fae010418292c10ae608cc43186691f3e1a3470e8a990e7a1024270814d08223fb417485c705b224da194ce5b09b20104182816f2312218c33484ad09de3c941c7854b0ac6391c71189c70eae0ca22a5c0730766480226cc38d09b2324a066c3af06ba033482b44ef802e26d43eb44d990c61a2471144d18e56426a25ad21b05c912361b18cdc87d319c471442e5a88e2caa119d21b083e058a0f7c5631c3d057e384913a81fb1644457404180820fa40f7804105ca14c40af852d126a144435187130a96164407e8751128a08cc110415f82be07bc5a1415f8082057c1f4c5670a59057e02082e50a6207bc0af852d002e1c4c2a585910ea2402c4a2823323b2088427684ef0d02133422f8a0303521b5c395848d0c0e519c2074233835e05f427787b8844316448ec87230ab1057e11084b503de0b9402085310562057c31982331e7e169a119c4c90ca612b40398f3f09b108865a581ef85ca010429884b5095a07bc71985230ada3cfc64586750eb201cc6e2822127e63b2c39f87e5201a38d45fe81f5059e1dea0f7c52305ca14c4020856d096a12b4110823303de4fcc11084d10ada3cfc1a2820b1912159403988b1116a212c9798e1d0aca138439983e883df12b402084b505ca14c4110856d046613442b28f3f041601cc0f786330b4e136664488b110ee389448382e9206d13462b68f3f1b96324432b8e5518061b943198e5284673cfc0398dcd1ca2324c2b2900d1cb2) (q (ReplayFast.packedGroup 6 0xc74192813b0b451ffe43485a3063d1fee3fd838d0712311a3fdcce3071631223f1c7e318ae19b462c47e38cde19d46aa47c1860a48e4549837e8f770c7418f821f1fa51db6183876c8f2b1e545698c1e8de31c243858d3a8d5b159c35644af895e0a5a356c6f10d591ee610082328f4b16440b587508f330ffc18382b082e31f940b8859105b91e562b28ad68ee30e2c563470587120e3463646c3848a49b2359c0170be715bc29944c98be61322358c59104aa159c1a188030aa91ab637b85910f2a0952315c62b195e158c66046ab85360a5c08082648ca743a4022861f8d6a116a155c71b075e415496e82aa8abb04840a141f1867207c22adc71b018a1d3c16283588a870ed4356898e8a7719cc65243e987d23a4a29cce770aca3a5a292c0e701aa0bda275cc3b0aca308a0abd2dd02ad132628086fc895f3e5414c445f8e360edc3f1442d871a2bc2212cc81071635aa1f4c5651ce50f26018801f04110f0646d84af0701075e8c081d704110e8e18193228703139c2b481838306047c2ad4371a53a0dbe185835486bf08cc37e43478aca304a1a2c4250df90cee28186fc865f014c34b4313803e1322185c30306764d240ad42b182820ac2172c5630aca368a158c13900650aae1858381035a0d62117c3af13d507be2b28e7083630d0c15541a3823a0d520b7d437171d03f608f814280e71ac435980ec80834fbc1a3402593522efa010c021008240cc5a08073004201042bb859f201a009407e914e804b00840208073004a4fcc1b0813f00d2140430f415f9eda0ebc0b7949111ed01ce020802100e6009429481ef20662d02039c04100420094389807302be139c15881a30a2a0d741818a150c6604e40ad821c82bf0094020802100e60b9418981a3231618cc0af8b2b162e2b3c5728b4f0dca2d320afc7130d4619dc51081e91f3e0edc1da842c80e70c4c0d180250e260084020807309ce0ac428a815d0c6644dc0af8dcf17d233dc3828c75042607d4836415f80820084012871300e6068c18982e5056214540d8815f065e1a048fd822e865f0084012871305ca010403982b103460c4c28a81b102be08bc0d88569027e41f40b287c0836305746b08ce517a6318453e8d7503ea0b3c0a6846520e101ce020802505ca0c4c0d1802102be01cc1178577027e117c27589e7036247c2039c70100e635846bc8ce517a631846bb867503ea0b3c2b0873f24021f441c791d10fea35f2189c1a3008200840af80251b9a35ec6498c050626344c8c58b4a86270b3c1c883bd0ee2204411f82450fe6396483c8e6d1cad0b963dd8024834701040d180208563166479281af11b508be3298b2a8417166c16e41a38b3e3cfc2ba8b4082ff15bc79f41798ad2156a07ed0330ade05e48069063280a070c8f0817f05461e92012c533004a03f401040258386068c0128aa683df167c0f741a3834614ca0f7c5771065068e0d18021008200942b7900d15462a6c3848f3f14ca3f7452641a3804a2a7a0afc20b0b3e0fa2012c0250a6504f629d880c804b00942af80211e7e04f45a98b4b168a2b948f188bb0ff2222c0af8aff201a2d3c9a58ace82bf00842af8f3f0e36057c1d7905520ae3db44fc898e82bf1c6c5728b4b0e7a008458b822f169e091480c880d0d1a263c12a838f168e14ec1b8413d8042157c79f80410e7a04fc806820f1c46058c0af81a3027a144c888816503de326c6c183131c8507be39e91df11761fe46b8830106de0dcc63a82451ba1057e7fa835e827b083c68440258a66057c19380410ade00840398f3f004a2d4c5a582e515ca4c1c2ae4025804201042b78f3f064e04fc80681a3004a083c9e38345222205940f7832704160cbc09e82b100490cbe03993091c850ac615883138f721c04180859d1ba217041e082451e4213941b9868d1b921fec44b87f30ea60e3c29042b180e64d5464d422f8d4619dc158822f03d21d341978312804b00842208fd70049057e01080410ade3cfc039815f16a62d2c5a282e515ca1c242ae415f804201042b78f3f1fea40341078f9b004a07bc105815f06bf16c42a1415f80e64c2468c413d80e6360c9aa8d74804b01cc6e68e5d1c76057c649402180420f24012835f027a157c193871311ba0d843ea8b41162e486c9f08015082a4a545198b4515ca2d3c199c14d219d04f63618701004a0f241b0835f008214a446e813d0e2600844898b4914662d1458b841506020e3c1998b4707462b949508b4111ae2d3a1d1c75716810cce388870100e615fc272925f10aa217444a83db23aa20142e085bf08862d3c3cc8b4c84a7247c78c8392804b00845a88533004a0f24129835f064e4c1c2af8743004228cc5a291e3029a22e43f7885307462d1c0bc8591162e14841c782e306650e8e48984e51682149433d857d0a722d3c0e288c70a9a2d321afc3c90042244c1c98afe84a700845a94025804a00845a840c5a76e1d3a012c13d00422d4c1af80210d86244c5a983c907262bfc3858721117621d444587ff0746009411f80c50e321d3c34686af20322d3a062c23f169a03145a782530d562b3a3ffc02100822c5c40285ab16810cce180802116a61c2c5a68acf04260ccc0a68b44827b0104334941502791f269128abc8f8f29ac8f647558e321c8c37e46c380422d2a329caff14661eb45a244eb836e) (ReplayFast.packedGroup 6 0xcbe22c832e910b11640e8871f06c6226438f88849133081424f88c7141922164eb8205093e219e50687998f320c7241ec31d00b6168c1ff93f0900f1a1c43186c30a5d1e46361853088b31e4438f853081c7038c43384588f23074438f83630d851c160da908a8d8701a47fa83ff0c0d13d656586c3158d0cbe0588b3c83a31c7c32080b18e3e0d8c05881d10f221cb4382870b0e421c7c197880711822214572862f09e9201e3968705158d1e4605881d10e161c84460888516562b343c8862f16711e462e282130c1e107459840fd90e60c1491c8cdd01fa40f2382c38d0cde3d7c34bc55f13a503f610380fc865f275c102849f141a48e418e8799065d14861ff85a289eb2bcc57585c50426107430743a18e3e14ca0e8c0b10cfe1c7c4e98863083506be2bc89d2816302c40e884f5035e1c2c39088c5102a14841d08b368a4306bc38f83632472337459b80591e62237c8af44f583a202c427a8f3f0ae22d72197c9db0eda0cbc9f844f58162074459b871f06c6270c591868319ba3f7c29744cda5124aa478244258ace3cfa0e8c71f01621cb41b181d105de1094266820f1b161b0c65144cd81721c2c38f87211176212492c830519ba254c1079251026219a40bb8705222632cc8e58cc2884b1c2c39088c5102a453c21283a190b631b49948bde85df11042cf89e083a302c447940b9935e04fc403806881631c2c396871f06c619b427a80b905de477c80a933f11760fc40f9888b24720e1c7af81d10a421a5c34084cd0162110c0fb868d0db634e41d0469795a207d45734521938650ea0e8c71f06c61c2c80a83f10d2e00840e884f501721c7c1b1870b05de4cfc0f9923923be22e43f7852116311a5e396866d05de13d405c871f06c61c2c99f81f324720e1c7af8e6b138650d434b878503ce1eaa34bcbd503ea318a177c0b909ea1c2c39088bb10ea0bbc9ea41d183a21334058939f2462176c21b84391f1d0bbe57181f5159902e627a870b0e3e0d8c39088bb10ea4f540f989db063a48e4183869700a64fc417780b90aea3cfa177c68301ae0bbc3c8829689eb1c2c38f83631212405499f83f103e601a43d5925905fe24148ef88b90fde22ec3fc870b267e19b4396883d1ebe13d444c8fe503ea2f5a484c70b0e42241445d887527aa4fcc5f581f518ed241638f870b0e4222ec43a93d503e61eac4ed9259060e1a5c0c98f3e911b2c043ab888c91fb13e467c48fb8e161c844628815229e235447e885b11f523f64e18dbc91f71ebc63748f3a7e6377242dc39112c913f61928a0d02620fc427e47f787122bea045c9150552022c37c804c83cf1bec0f347ad926a216a143c3890f59092e4b9824a81f703ec14347798e0e1de22a5c54b0f711e9637a87a48f733fd43dc478b8ce240da0e8c4cd03a11e162b5878a8ecf0c0c3c24659821a1d9a2a3c02f0cb1127637f849c86ef0ddc3fb42af8aca151a056c70f055d00460568010890f15ac243421b8cea086a478c565141123b6181945c91d318bca2f4145854e0512044c0f501110e9638083a4800b067400241dd8cfa0772097d42f025d031e4eb80c68553275c15448258e1a2092303c60710091ece3d986710cd63552472c38f229113e622c84f912bd231e02d93f0812b4a4c04a486590ca31e41c58d6290cb0e341c48c648b8f17042e3454b9fea152a41ec8c70e4222e43f788bb0ff60e1c39e87370dfe405499f85c107e207cc41e88e510ca0e2c6b185c71ac9219637f889918f6219462f48e5870e231c80a83f1267e07cc41e85c10e4222e43f788bb0ff61cf439b86ff071a0e2444c8c670b8f138484685c691c32354641838b1ad923561c6838918dd234e59d838d15e9231e384870b19fa0e2467548af915e2cb245bc6f30b2522be1c48b18890748c4241464fa18a193c87343c1870211740749011078121f643e90c48f4b1bec3d291d886bf1c641af48ab8d721cca040c08100d113d637f85c1202a13d43b1489f9aa2159469a435f8e460d7a2f4c1f3063640bc2f4488d9606158c58346ef8df61bbc0f343db89ca0f6a444c8c5102a23043b582d521721e3a378cd2f0aca352a27dcccb0aca32ca1b9ced71119079e18382b103ce168a09ec71911121bfc3858721117622e43f78853027a158c27d86f106e631f465e858d14d11bc67648ab90b1a37f227dcd9f1506261c270889e86e71fe47f284fb0bce37ea09ec70b0e4222e442987ef1176222c3fc889911561bc409e8ded156e1634754413d86023f941228373027a3792455cd911b262a044c184e5113f05348b78148913331e46328cad0b1a299a44bcd930ac23652448cd2b0aca3502446cea11d6d22262c882c385861d4243ec7310e5a2c9243dc7310e5a3632290c6c307222bac2908a2c8ee31dc4565479d8e821bf4090879c89fb1cf427e48779f321bf2212d14f084921ce100876c868f0d1c606486d8ac63a323dcc13f107a4f1c10387b890b716440a4485796222e8457b8b3d1fca2c9a42ac4a9095624b20c0c1810df91cd65d887af17d90a4e39a873d052521465b9856517292136398872d17c51c167fd8e70884b1c14212484b9c0615946f44833885a2822378cd2f1d7a32cc7f28de8885b1c1c37841ef83de3a420d7c42d166d05ae0b581af20220c7a404c8091a4120366a785651a6520262b28d1a900b))) (q (ReplayFast.packedGroup 6 0x1c4420a8301071e0cc43f881d1173207e45b14733848a32ea392c56317191c1642a93be8dd7431c21b8f8887d727f427087030e220c041f540ad8b8a1a3c05646e783fa0c7234bc31d063e016490e464b8e965002323c5f90f31191659d80bf1745181e02d8467005e050a27ec5e10c8102fe5d080bf09fa389ca0a8685004102fe05f8b93017e0d8425e8ad9147e01ec92185a5277e3e3a2f0ca0d0a1e022a27ec0bf0a5913d65068205093f231c19244618e0622cc43c83f30bc21bac7d2445da1424274360908a817f14a422e846106c2046c4738e9910e608ac38988dd04e216dc2d280bf0e8617dc4d48ad888c307e431d445d96c214a408d81fe880301ec86441ff8ae20d8438a921b0736237400a81c50e65046e1b0918506061c5c476833f024604741d183550dfa18545e2410390da39da00bc017023502de74485611d25005e77684010aea1a1473d895900aa005c0ff80b701b2040c230925682fb117c38d8567093e164412a803509621174110802f02f9127e1d787e688b31c6c12a430da1521c8c1864457989e159462a43ed8fee2bf21d0c72d21890cbe5b8856517250c4673a85651d290bbe9cf8f68855f1ce414941718dea0c240b842a38a8e0d0c32488bf06f20fb401942759cf60cac203854884973e347c986451ee9033e9cf80cf0539085e2b18b3283a317043968875115a4f5417f827482c7164449640c7880220ba045c0c713ae08140458ac11cf6101c2d1413d8622094407ec385289e0a8a069c1e7063d02c68a78d94810302c40408bcd1a0a1c9c462881501a64ca462c40d38162020458780b1010247f469240818e161c84462881501621c7c1b1808101a6234c09e8163071e0e4459281d101fa02c43858721118a205404080d311a604f40b1838f0e3e0d8c0e883a1247233743e088f70272039c2fb821683a31c7c1b1923919ba3c140d7c05911bd058e1de8ad9059e2bd2069c0b1010204f406989c31649034e040870b01621c7c1b18cdd0262034c5b88b610e4a1d5c5c440d38e3e0d8c66e9239040a034c9ac413d810202c459d40d38d063f7a040c0b10102034c09e81630e161c8446288152652270c637416391aa216c5f1413d8e3e0d8c06980e5027a02043858721118a2054058914f060a48e42668cdd24a20744098905f02ee0bd40b1838d035e0cbc1678998835f30843928c3082c732dc3928cc4827b034c040870b0e42231440a88bb01621c7c1b180e504960abc0d78cd511f6058c177832f072236d4637887503ea241c809813d1b710cbe5f891a707790bbe5db8c4117c60b5476d416382c60c1491c8cdd24a204c40bb87251db106be38f836301621c2c39088bb118a205404080d327e6092c3f08f9b05de30f466982cf17e20e3c1c881af1b690bbe0b18c17194e36341c88bf0855f3af46108cb702c62fc41c88d98849723541c6816319a5034e040870b0e42231440a88bb0ff202c438f836301a61a1c4eb8205141a181c91c8f9107fa3632069c2ef26b1020638580b10e3e0d8c5fa89a10102320c06980e51bda4c4417a8e150c960b4c33984b91e1e43142b18dfd1bbe4d64303868507fa191a0e8c67f10c5039636180b881a72384182923919ba4944098813f02ee37b43928dfc810302c44d0871f06c6034c0728081141a181c1fe8dde810338543858721117621d47068671010237b46ef8689016a07444318e0683a323c437382ae81cb1c2c058871f06c6039470686c3040a13f46f640e58e7a1cec058870b0e4222ec43a871f06c602046f6891d1ba1034e0589310810302044d740b183a21c9c46288150162039456493290162034c0728ade83a3092c072c0d301621c7c1b1832f0f2203920d7d2391e0a07cc95540e581ca4d640e8866f0fc606bc62641d18e5a074439680b908ae0e3498a90c50de2083c6914457a7e63132072c72d174e0e3433790c501ca157c4e98727117621d405c8bc91786249c5df432f81a602c438f8363177a312498a87911a05074633f89530ff61a5c86240e58e4e231440a88c10ed62f3c5d382d50f1e14641de868d11ca2f2a069c71f06c607440698205093e28344eb883c81a70cbc0e880b10e3e0d8c07287b31592115c06940e58e3e0d8c05881d1065e115c39680e5111a43143368b0a88af1cec3fb87c71615039634181d1202e072a069c727118a2054460876b16220b6407286c5077a034c586432f83a2092e0588afc83a31c7c1b1880703a202c49ac871f06c61a0c431859f049619b49f98d2284971c9c461886f11762124396832f0de234bc6a590c521fa0e242be8cef049633744188d42865f1c9c45d888b10ea1cb42e090eb124607cc1f8923909f22024862838919cd0746058871f06c6259c0e88d03141a181c1fe8cf883a31704336872721d622ec0f988751116248c1f888fc816302c422c81d1110a28c4520866b0e161c84462881511821dac22b8a2b145a03943628bf101a628f20e8c45903a202c438f832f0f9e221429882f50cd61c2c39088c5102a23043b5871f06c60e842b784f505b21b14346863f0e0a23945f8470595d624b40a6870489eb13d429a92388f9f11640e887cf0741215e2d8892c8f9f07e4596432f87420cbc22c80b1110a0744385872111821f3c45d87f90e3e0d8c44c8b5115ee215c03d82cf227a48e244cc1f91831) (q (ReplayFast.packedGroup 6 0x2400c8529004a4a7414a863c802b012400a4155801200642b78535073900660048155064a143c0aa801900120c94299850d0c6618d48bf82e901a600820aac1550a6505fe3698d4506e1055600c8633004a18d41e484310032009431a81550012008431a814f01a50556004924320664bea0a7c05d0a1e021a012c009004a0eac0a7852909f9053e01283ab00310096004814f02fe00920a7c1fd004a0bb4341814f03520ccc92181c90822043414c93390db5009601282050c7501ce2d18154804b080c0fe800900e600944c28683029e08cc80b81a90d060ccc92181c90822043414c86db06ee185a00cc5330e3e0062138c4bd1561046e4f18512817f405c299407385da0096102935900330eec01286448013002405f867704e1002629880090eda460405f8361063a48e4192849f0e5214b437d86f927e2100c00c801f0c7616dc0e281bd26c201cc1e6811b24620f3c6a38666879b3d94a009313079d0326895843b225d0026064800885d748c430c89e480130f342f782070012337420082eb0c7d100646e8008879b002446e864087470b0412c40958cc2198c04f83b0801314c400485f704e1002604a8361079e02fc31d852d0b6e07149b08008812b02fc1e6810b22d21004320809507451006102840087470f2c085852d0e5216dc1d1874326c24a1c33c94270c76174c7b292310ccd1006a1390e887f7016c2ae43ad81a62d021d5c6d5029e0ddc18e43a78c5e460a1b8d20b271102fe05f85310a5a1ca42d8892b04e1092e02c92330dfa189c2e78208846b0dc411a824a86e3452c2c7917681930d8429840bf819202fc298436fa50e4a241e7435b805e007c0a1435782620c5c43b433b8c3a0d02199c0d701ce0722175c7190ab90ab6024830506f1025604a83030d2d0a56181871d06a20e9c181871d06dd046e4ba839b0cb5002638a811b0f761bec37c830506324a2438a8087002a007c14a80090cb50a56455892d09665002138d33b0a5909be7bf84371f01099e02d805d0649097e1ad80490dc502f62b78534804b032401280bc84a70e6c92040bd817a18fc3208533045a172c2b787430bee0cac18b871920e908b62b78a1e817b14cc2b787430c8207e483285f7063a1f6c91c8325060e025412f8141017a3a0c5598cab1a52053413740d38bb61bac9de8f8e815b143c1fd80d280ef0d6c2a48a890dc5009629480770a520d8446e82530042099c04a8631071e0eac116827124861af4056825304ce0e3c46e8361004218c404a83ab045a09c4156873b1f3e0f2c9219219244211748a9814d0bee0092138ce61154a345c7209105181105e6182816b99ba12ec19d411ba3020c0c1d3837080ef0d8446e8253023609c4382863104ce0eb40b58abf00ee05e41ab833312321ae4389836111560bac84480ff052a07f410182330c2e0c6400184bd1cf90d5e58e8b7915d607fc56a426786c23c941e7810b263d01de1b082710c621c141ab873b0236094c04a88dd07560eb40b58abf02f21a343a588db04ce01dc199d3b106ee1b9a03bc3610e0a094c03b814d121a1ae4129871306c222ac175908908220a540fe82030466185c18c8003097a3482133d29500ee05341338b0b15be07fc564426799de311ca1a826682f33e7c0bc8f19097509c61ab83610e76046c12980950e26237413882e90c7610542f083ab02d64a541998b7b0d1e1e442eb4333a52a0ccc3478825083a13444408f8b029a222c03d8ba7057a2eea199c401161a0ccc579440199e210045f0435786c21cec08d88dd09ea1c1447f84bd1f1e000c28181390a1a143c8ce8439234a48c430986190c420d5c93883ad02f113d608d836104a61c4c46e827105d210541d58a3709ea19ac3c8d2430d7919ae8d4841d1479175e8ac8aeb048a2c72268d09920ce428420e86bd0e9642bc40584ab213e134484e853f097a3b522eac6f907dd13d63478a3c82372dfc1b0873b04a6290408d84f5029a2c4227ac3610e0a094c04a871311ba3d2484e807b0876250c84c84150976186431083ad02d605e208dc36104a6025438988dd04e20ba431d84150bc24a5408d41798e263e7c7a092310966164c0bc859a89771be42ea85d702ab0ac418f411b82aa05348429099083a046a0aaccf31ab2055462d42e9a31a460c7cf411b9b763362064c52d023614c203bc5ff1e924214833909d213e01dc03d84bb0876067406490990c4241ea0ffc2d303a307d41e3411b83a20d8408d809511ba1c4c0ff802110e613d4318822b002a10541c782ad05d202b65ff8d751a1a02b471e42e995fe053483d8b4d04262b3a156caa114ee29340568a7c83ff0d8438988dd03a2046c04a873b05d228dc15681ff16ad0ab6138863b082a21cc27a81f9071e08ac68e866b17b21dc418082ac8cd701ec7b482131cfd0ab63358c2b055a2eca174c3610e76237408d87910f3218c40ff82e9029a2c023ccc63b10e613d412f879915922b7c03d8f75048a2bea3ccc14d210a3d2403d8acb048a2b1a3c8c71306c2237408d87910f3218c40ff8aae8f3309c431d841510e613d40fc838f0456097c53f8a790f320914515894714791e6652280ad14d91e462ef863b03fe28d2174c409212e3d2403d82e8855b171434782ac8e774b343f541d196e62dfc381836102361c4c46e84e114822c444928b27029a) (ReplayFast.packedGroup 6 0x37c465d8ec7052a0cca1d2c76f074910561ad833f082913fe11688b310f213fa1f1c3e30bf914d65ba8b8113fa2e5a27fcb9f20622e6a268c4d90ed207a2224c4d109fe2cfa0b8c573063e05c4881428da7da047422441e98d460a340f4444d86021132291c4b10e990f0639787311acd0e06332865f0d6e459a16dc3c105b60e02290c71b015a0d4a28fc4bb1e3e22d222ec6ad126a0de217cc2ed26ee117417c450b836a0b72282c7031cf113fe5898b81050e2ca2161c5b1058513f62ca83b889eb1cc43968dbe89b347cc94a874e818b0ee406244d195162b145398a7b152e510c56144bb87122ca224fc25924b6238a22ec73f26ee20543d78c7307223172126c7530063496c15f83b90062093210cc6731d4907760ee80530431116e33e82750cca198400f861e851b505c3a6401980322a6201dc03b0519114e095902087c70f841f1443b8df61bd43fe83df0f4a116c4c980e905b90a4e3a291b30cbd02de8628b5d16c20a4c05b41838246159c0c144398e3612dc9318a38882b177479d440d876200cc16d865f0cca1adc12c43ad8e4e1bfc1d64407926a1ac210bc2170e4d10062df860c85271c1c99f4217870e0eb410b840111122dcc2b18b8a82ab1c9c1c3871f0dfe055414983ad917a22c43978731037e359c4448c6887571f9c22f859108b2159c1da880300690d9e3578719113a0cdc3a7426b9706101c1c38415075a1c8450488bb118a0eac3fc8367102a09ac2064415870e43141b3841484d70e448eb83bd04d62bc202fc06b00be475a20acc6d0ce636da206cc570ce6355a203c72f0e622c7a200cae90ac62bb21ffc5651b550fbe6d885651b350f366b485651ac50eb6383870b1aa61b7c383870b099e3562164c5910ace092c16443ab875619cc33a8e0e875732143388c8080bf08fc0b2805e8747039c12d944e873b0e344524377a0362ca21b8c50f0c0d0d2e1a58161141d0cce16a9478828f051c670867119ad0bb619982ec83074f6440d818286df101c29043678ce219d457b43618fae02ec06a818486670e2c1c68d6e86573b1c0378ed2862f3b1c2b18ee085db31cc1c48c86852b3b143998d9c84631bec2ea417f8bb208c40bf41938536064c3a14275a85a0a5a138c72516e9085e10b8b2e84bf19eca2083a30cbd092e2b38f7683af0c142d1823103ad08d63808f668467402428f422d8e5e1cc46d441d78df205fc2d141bf8e5e1cc46d3417f88a651020aac1550ce619c465141559d3619d465441478ce619d477540bf900a07f410187fe817308d410840ada68a1d4203bc43d087645f2012c02f081d0056004807706c200542918ff5015a01a200ac0090386002403b8361002a14b42bb813f00d226bc361858b0a024bbc9d98729004a1d0c0df936b0fae15142bb8361027e0c7c3a1806904ce3fd41b386f90d8626bc05c863b051e192c1e74015801201dc1b080150cfe1b0c431852c802b02fc0048077002a4fcc2044015828e0d847fa89af015a00520a3c5770af2102205fc00900ee0d84034852280ef1f7400440159e7e4982004c01504be0d8400480770636051c05f414fa06610320a3c2010bf2081c35940bf802a01dc18a80bf04be0d840048147029e3cfc00480bf00ee051c8199260829f017431e85750a0a4bbc26c41478012005403b831b06c218f405f81470a261bcc29987430d921fd4a2c92b90b25051e00a800906c217ca03bc0770012005405f83610a66143c280822d06461bd437c81d7028e516436541478d9218f4a0087f480ef02fc0a380310012005400e807706c20c1c0a7817f0c79053e33f85d10bf9051e00a83610a6600541b0800904be02fc0a3863d122a05520a3c67f0bfa1be42e7814e817f005405f801506c200240a3801d0c7e00c403b830702ff140c8244147801200540bf814683af448c004417f84be0d8432084070bf20ffc158807682ab15bc0aa832a829f0ac419141478012053c48a801504be0d84320863f028e1d0413a815582820c5c1af414f802a02fe1b080090c8202f429940158e760052012c267013e0f7c039401984e22ab200ac0190012009419280150a1a403200ac02500320c9400480150c8250bc3238402802b00241928141063a0c1c37c86f50df648e48c0814f0a52143c286840326c21d0c31d801500e602fc91886190cce0ccc12c40bf8df21bec1f786511ec900960128009003219dc80b85330012006401290330cee405c0bf8635017e0f2433b91532066403439484ff0a1a337418f86f90c6e1ff49ca86a508b502fe3518f02804b009400c8009017e17e4320863b02aa04be2859360817f002400c812f0c8219e405f41c5a5520e7c874412f80320024012812f02aa18ec33c87430ade490c2198ff309aa0eb20aac36f0ba618c429483c924861abc32d412f804a006433e82050c8218ec2e9871506de046e3578040804b002400c80250606190431f812f2149009618191850e2e143428186fd24664d842e681d68033002400c811b0ade1d0c2d88025063a1bd449540258236460400c80090b62009400a81c50a52153431f414fa7d625d41e740c981923da208dc02502aa002400c856f0236274c0a7411b82aa006401280090ade046c18c813904660054125943d0041092e2dd85030a5215bc4e9824b0c7a187406942338012055400c856f13a6))))) (q (q (q (ReplayFast.packedGroup 6 0x1061b1800913b6081c0b84033801201a40198585201900ce019800900d20104297406986c6039409780688083002443186790c7100c633b92e6802f4a2c0ea4009802e00c400489450fea1aa479f81b7008200541dc40418d06035c17382bf095e0a6423d86da801301042958009006216ac5b240ab8e321a1c102906511d244040ea829b04ea02ac12b4041801208640184009802e00c40048041028e1d5c477823503d206fc580870b16ba075c1268b5509c22d5a0ebcb5b1b0e361439088b911761cdc37f85c71b1906fe5ad81bf074234920dfc70b10f628220a3c017001208d40f4804103ae06fc5848b07160a051c58141bf9b4a1bfc38587211172214c0df830103ce1d8c2e08b93147e2df48878b888083005c38c8041006100260048081038b1abc11881c51e8508d60188017002a08d2126c6ff0e161c845b085e71175079e0f38b6709ca2da211ac317010107a601881e90a6501062e9867d0d5e1984954804083d3405c33e81e884630bac3204031806214c2063c4f521f62cfa019c7190ba61abc1b3864105d618b2018c0150a6600c400b8719128a15bc3fa81b707720ae407580d7066e3dcc31786a9018e0d8c2c9808d15ba26a41e4821f2466189c8bd803280630054018422d83ea08d2018c031018e11220bfcc871c2e0b4ca2240c783d200c600a80170e3200c42688e6c8063005c35787190c8219e44f2923106d9005e00a80170062031c0bf852a8433479c5b2417fa3ce0a4a063c015002e031c79f85690432022c0bf8b9a845708ac48193e8843300c40f4c0150101031e00b86390117275c045820500120d8c4334031802e00c433e858f018e18fa0f3c4e309c22dda0ebcb6d170a2e3c0a38b78818f031c01880171e7e1a8c2bd863d040a27942358402837f2c6c58f8b21163a051e2bf8526818f24f45b280c7127a00c42168147037e2c0418087310e4222ec0eb872111761bfc5ac8b5f09c647a20ebc3010e621bfc5b48b6704622dba0dfc93d16b9051e49e8b18818f005c49e82050b9a116c1278015018e1bd40f4863e818f08143d54031802e19f48a9803080e7013418e81fd00e500c600b80c70cfa405c0a3822d00622e6c2d58d8f172e2c4c3808e8f06022e045cf8a4309ca16fc42c910e82ff2ca4589822d06022e3456e8b3f17022e7c27283a520f1051e00b8147002a19f480b817f16120fb4583872f0ac220cc3388b1120662c020bfc17f085a06fc39088bb0dfe075c398830103ce158410c8b31167208c627291e884331cc41c48779099e2e748198b5e83cf2ccc3bc8b8683af06fc58f842d0e4222e44298b1d221e28ba0dfc42d0dfe1c8445d88b90fde2c840df81d71c0a37d42df83da83af41e45c841bf9bf241e476a417f9596270c5664147802e031c33e90170b562c2c39388b910a63a447438b79221e28ea063c20500120d8c29d831c806300c469f870d1ab500c638787111da1005e00a824d002e00c4063814701021bec59f817f0ad61e1477381e70a1105fe0408b9b0e0209ec1c3904315f213fc0fa8adc828f00c410780170c71031e0188017049a0c1c37c86f5082e05fc12f809f08aa113c0f3849f1202127434680c7170609ac1168147089a2e941ce8af8818f24f4018c017037e020474e8de118362be41e082cf03ea0f1c6c74017802a093401882190632081c0fc81d70a56031c00b41d7a85e075a10cc68506120c1c37c86f50df617f420283fd0cae168c91b863f0136036c47c86d1041500c61268031070206fc04082190a5619fc18486f522a627747bc828106de08c41d3918d0e9906fe0df824c870300c412681bf0702147c040843b0262173c1f5443b86c60c921c0c0810df2086433f85fd13ba0dba10cc081183608641e041bf882e18fa018c24d061210ec18c80310102277414085310ade39ea018c43b049a0c540f987a50df2105c33c8381202e1d0c2af81bf0abe13f42a6842d05ea0e1c01844fd885a0bd41c3803109f910ee12682930df219e421d84028a7750bc1b78402843308642ea43eb810213d47058d071c2637dc6b78df107d6385a284c5cf0a3d0f060408ba2849b14cc31e8015049906fe57c8c1b043216546f0403180621c8445c87ef037e14ec50485d1078106fe6428c7119b241e462d4031870e00c4874868d0a12282428d81be8a1314ec5b140318e4222ec42e87e1088608fc48780310a121d4c2be8e8d209e3a02126c1f9049a0a4e0408b64849b19e41ba86790b9a15d42c5831d00b20e0480b835b0aba194c149890f049917668a9852e8baf40cc29745d59d4a3a7c65582d30d1e1b1445088a31116220c15e91a319e9174616c8f0e8a7714ec3398c4d18c61de463b44fd89fa30622e7c5cf15f1147e040884d18862fe45dc94390cde147a2cac2cf0b29173e1678b2916261ddc5d1451f988630945e88be7048a1c0c28f444d845a38047088bf9190e341c7098df71ade3864272870103ea11322cacb7516522c4c38193fa8a370b4c28d458f86ea14ba10cc2191955162e18f8575802a0d8a2a6c77110661cbc3988bda89fb19cc5d744bb8e6a308a199c4bb167d0c5e357940f113a452412784fc84430e6c38c822084df0a5418b85631a9236a41998e00844316442b382210f4e0b8a03bcaa900ee09ba2a4cf230cda3cba199ccc928863b7a14acd9d1a6e) (ReplayFast.packedGroup 6 0x3c087809523ca19a43428f8306b20e3c04c8591006a110c22c868d070e00cc5d18b9b03ee224c40a83bf167d00ce1c3872712ca22ec4458b37166207dc3848c8300662e8204cc49d042e09c4063409586b6121c913813c80df00248c0810f001e07741ad81310e360c0c037809502021f6c24e8339013223bc0568b5b115e21f427a88cd109e14d2056c17d2292489c31240998ba6132c2638382812b0774297800906061c6c087806f13da025400781dd06b605f49138625256a452204ac5d3017a1bf2037c0092302043c00781dd02621c6c181811b013201bc5ad810111de02b41c788af10fa306c27a8de106560b6404a40ad8e360d6408e80ac82031a1c055c5cb07f617f2037c00906061c6c00781dd0132046c8c0810f0262117c0be80ab1f060d641c7810111de0abc6d2815506662e946f08e8305b201bc612410191de12741578da502aa0ddc6f040998012046c8c08099001e0774080411b80124604087800f03ba0cfc38d8303030607a4297838706b605f491390a5023507a605e813c8307096492d81e8821f077400780090e360c0c08780590636050c34b8123043904863448120821f0024087800f03ba060c297871b06060eac8f286850829060e08781dd0cf604868f2852e821f003c0ee833f021e048411482b701ae0992090c009021e003c0ee83030242060c2974207993e09840f4c20706b1060e19f871b02fa075420a86870d55048600491810132003c080c35b060619f438d852f08be1d0c1ba8f830b52489c1ac874d298a01a414b81010535043e0078009230207740f4810f10be0e1c1ad81310a5e060c107410f80121c6c00781e9021e04820f4c639001e07741ad814300b607a442f800923020e1c098852f02fa083a063cba5018e2be2107cda5055e193c1198e788133027404c80d101ba1efa103c0e71f0507a6a1782810805079e014802b0bb907760048303001e140c31f90a50c810716013802b09e106e635489450d3e3d02007c00f0a6502f644e84bf217d00ce28d8bf4801f003c05e86410b622512007c00f0bee00ca05bc387016d02f6299800f017a14c20b3c6f7060628e40b38228817b02f431e411b82fa046a05bc0b71d3a32ac74f8ea3183637843728d8e816f2b9c6d28f9b016e2b440fa8b5c83030ed41ac417b9b4a23bc157849d02aa0ccc7b38b9a82ab22bc862411b8e363e6c6d282af093a05545cd8ba315ba48d455e8ae68117035484340658e3602b41ac404d8ba606041c1400f801246144ed4009802a002418280490116003c3d581770ada22fc1c29253048e0de41a1899b0c9219742c482a2801f046c2978065011615a479f821903fa003c004836319ba013431c411b8012012403282190406022c0fe8343001e0c14212859104961d5431c40fd8f260a6c05782fa80cb003c00483050236019400780090116496428a8719206618e204ac49d24023782032c009060a003c08d80090116003c10c83c9012a0c14032851511be0dfc3a491530a8a1a2c0dc9124812b003c0458009060a03f4505867d02f6235c0e28203012907160ee8a8881fb0024182800f01fa046e1b187ba81fb03f433b80090116003c10c84cd060a139c09e863881fb00240078219099a03f431e86a30e321a8207ec00f0012086426686390e32174c08d409580120c14024940907620dfc33280950e8e154a007c08b00120c140248219040a081c07e925102f60a040e2856b0d0a11441fe800e838b0a4c07ec0090432081c100808b00920b2433c85d8811703f404590b703cd06be20f914e827b174c357923b1e8103f6004830501161eac2b980fd0882403427b40fd8c82022c0f3813f0a5e0024182808b0f5617dc43140e5871a09e450b8bf081170394045820f0bad022e00481e701ca022c07e8689027a4794026852e8117022c31c40fd8116002418281e701fa06bc0f481e124b106be00483632855022e0f38009060a18fc38c808b03890396004830503ce03f40d78219051201640728719027a01342ae86110a5e1d0c2d4892c809b0c14024804d02720d7a045c687040a172c045812107c5079e2468008835f0394004830503ce03f40e281af0433496400441c5801218bc0e2925883cf039438c80091512086431787f5128a1aa413681e70826493a10cc1c50c8107a618281e9207907160048719060a172c10086fd038a40f41d191e083d30e8c3ac41e7860a0e14a27875883af14149bb40e580120d8c31f80e52472081431e40e580120c141b1923919ba03f402c88df0cfe14cc019d0170a61002600480330eae03920dfd2331fdd05d6123910280fb15b40ba807c80d31adc35a80ec801300540df8009006603942b68f3f00d214ba0dfc0e503ae00cc0df8015044106fe0df8009006615b40728f3f0c71075e00480330cfa3bfa0dfc00901ca1a1c10288630a9614ba0bfc565193905c633c8efe81cb0054004836301ca14c20a3d3f30c7100ce00a8032825f152c36187b9062a1322019c00906c600cc29880418b3e0392019c00900d214bc0048033010218fc020814700d21c641b1886323ce13648ad8171025e38620b8c08104de15246d2849d05f1051e004806903f214ba097cd6f02fe2fe2020c641001201a42978009006602040348f371b4a15cc8328295008204c41768861046501a61b186c30c81)) (q (ReplayFast.packedGroup 6 0x7f43ed4147828e307c2b18c2e828f158460e41419c1215946f7413d97da15945f940fd81fa2bba095c303005a04ac190821f025b1814942922b06a6039c0ad402d86061f6c93d813b005904ae19f812982522f140d1860482530d4c1a881511f050006000812b04ee40d201ac0350247268c85d41218e2e046e37b86fb1471043e3388460820748c4244848a820305fc65040fd8aca2ba2071cfa9023a181205ed0d30179031e6f685651c0d02f66f285611bcd02de0c58522816b165c35c892c816719d411640af8e361a62032c1b300c902b60af8008812b2374004408fa3120022037c71d1575019618593d280ab0ae443f404d81ea11fa01ac1a7069d00ce6d1846d1b2900ae38f8008802f29745228a5b14be0af452440118ace155a007ceaf21fd00260048303001e005c01580110092415c82a817300660734128835f0a5d00ce1d781e5229d00460158009001e00cc2bc80111cd6486c2d04011801e00cc9f9801700121c6c1c980350022038c09b830303fa21a436b82a112bd0046019800f006a02d43448009072615e4015871b13b606540fe81a5039e035c008810b025a242c20f9406806b002400783030e3600d4037804c806b00ac00790b700120e4c00780330af200ac38d830313b61b7401a821f0fae02b402a83b727460d62019c02b001e00cc7fa852e806700ac297803300ca080c1028009001e1c6c181813f0aee3e74274403380560024007871b060600cc297806f903204bc28a403380120c0c38d800f00660136015852e806704fc2bb8819025e087c019402b802e0024007808f073600ac02483c28057002438d8303009a479c032820303fa117400780650ae6005c1cd8009011e0c0c1e1802700563fd47b7831b09e212dc312885680cb003c0048303103214c2026c035002e0e6c004808f08be003c026821f00ca1eb40c240658ae6091c0e08209005203b2026c009001e218c00b8303063a0c8c09b813b009a24d4391806e809b0024007845f0606206438d80170736023c0e080ed038a1bf43088856806b003c004871b025e14c200bc009001e0c0c00b83af20ae41540b992dd00c900b609b804c802f00b400b8147001d00b600b93dd001d005e00b8009001e1c6c18180af0a8648ac016813706361812016c009001e005c01680af016600d404a821f0b3e14ba04ac009001e005c01680af0166106c01a8009001e005c01680af01661c6c79f80948167150c915871b060615cc22089d30792087c0df80b3063610e2059c5731ede05d4019854f0b4d02be01a8638815b061483e4095812a00ca01ac0090e36003c01a812f0a5d00d600b8201040a003c004871b060644d42b9886308be17c437e879d006a0c6c7c18166806b00cc7b78034805b00241558017001e0024016863c812b1454297403382ea1f5c02a8360805b00b438d8303226a081410086790b9a50bc2d0803306f2055c37e802f026e04a41ac812d093e0edc83e85790ca500b638d830310c624f433e8679043e00b409d831b009b4e8c302402d8ae61c6c7b781750fca116435b83b2802f0024155800f00120c0c19188190e36013404a80ad1e7e1a0c0c9856d03aa00b400b40ad815a18e204ac00f009a19f44318094815b0134007800906060c8c09d8137063a0aa4343886326c502ae6688565197102665da85651761013602680958012003c18188190a5d013600780090606206438d8573009a02548068099126a079c0e286fc8133003c004871b012a150ca2c83c2812b013431c406f8e3611643f3837923ea07c2026c0090e36003c431867909b2460433f93dd0cd2117c1818323027604dc18e881902b6156c1c783b5067242042038da500de193402682ed10c2075c6f0404d8e4e22ec4248095009a1cf41ab8864812b231440a88bb109204c425d91cb182101be0e285eb0df9013639388c5102a0eb46eb930f020500ce33c8032806b19341bc4033a85e1032007c0090e360c0c007803300920aac1d7905720aa0c4c0d68359044a088c158804d04b600d48f380ac806b002438d800f0066012418182ab06260ebc82b81ad06b2088c158852e8067003c004871b060600cc0378059063600d40a1855d0d2e048c1aa8615043900d618d80590a861c6c18181392066181429080352456077c1db82db128a0c4c91b859b0ade18bc41c406f8a6200cc819800900660c0c03787f5256a0024019806f0fea0edc181800f0e36050409c918103721c8c06881c680df003c004871b0066150c03782290a0607aa037c0090e36003c0198303006a04e4032809900de0b6c8c08095016d02660a08f3f0d0609d4283928b193d025600483030e36050409c918113a6141c37e8e6b0c9901be01982d1202d00d60a08139144219dc1d883448067003c004871b06060774087803300b20c6c0a1855d0d2e048c2de85d30b961d9c9fe812103e614bc0be817a8067043c0ee800f00121c6c181918100de00cc11280351e52025434480fc812b07742978033021e002404a861b08b10256007800900de0c0c38d81dd021e00d404a8cd5006646041ad92270c4a45241c78098812b1a14055403586b6174c2438f3a806701bc0049181021e003c0ee833f0e360c0c04a820700661a243c9829b016602bc0a182fb023a0602019c1dd0a5e002422f806f0ae21c6c0ee91810606) (q (ReplayFast.packedGroup 6 0xdc085911f014204348978495003e03bc26089cf108226a43c088a704c609a402f40a1a2660284086912f003e03bc07d88410f0204149ce8f6880773da44d4803b21c90286085911e813306b486040819ed200dc030911f012204348978495003e03bc06b804d0982273c1318269107e26a488d816d0016459c860837b224d007e04080710102036400f80992252481c30e874c81330434897843d020a3da200fc10d225e020406c80a72252490421e801f243e3da2040c10d225e0324895843700fb4ba4894406b80e244ca02fc609223500b62ef8020804700dc07780a4801b00340358015004603f405e807d02810036040805f005a0914035800d28f20b3c27580230d02017c040800d005a0914a3c82cf01fa3bfc0a3402d80d600b401180fd06e601f405c408180d603f402f8263005a453c011821d07de01f63408efe80d703f402f8263005a453c0068327002a020401187390e7a01ac1e6810101320b540b793dd0f9202aa035c015005a008c02f80fd00d601f49ee813d03fe212a035c00d005a0c04011805f01fa1ce439e82d5072251e41de8245048609044078811102621d43f087f90f9a1fcc3b593dd00d605f410481f511ea09cc11e91bb0bc61e3c02180f9092e1b842e18119066100b6011841f01f90036011805f04c603f40168891035e02d40a88165113e0b540c180a10de207d40e8800d101a134c07240a181fa4f74011400d80be05440168165113e0b5407e802304c622440d780b50e721cf48a685bf001a21d410d880d1142028433d845507ae1b1a0b2c0fd27e6008a0a8c02d002a07da072c02d1a6215946a640c78e2e0c0c1ae8227229501f600a80c6805b008c07e93dd0e36017c13180fd00120d7401640238012017c00a822d068e0b3c4ef80fd0e7a01f40f981f503de10bc4048023077a203c3fc8171041d01f602f8015045a0d1c16789df04c603f439c807d229e0c442a38229048a1dec3ef92f3041e202438b80e5071e0d74181844a80fb017c00a822d068e0b3c4ef826301fa157c39c873d00fa39ac0a8880900460ef4072880f047e1f843fc827f01423f8c11487d900d60fa40b28e6d032a0bd410b81cd0449085e87b831b22d5054638b835d06061f6c93d805902a1083e00a822d00be098c07e914f06223f9411442099dc6159475e417d98721594610416f97ba15945eb410181fa017c131914f1b3215946d740b99d86159477240b599d2159467640ab87fe365a02fc01500bd02666ce85651b65017e00480b91bfe08c422b82190156026439e80fd044204040d7816f07224c3c40787f900be083c16c87d9042e02d4035816510261dac43a9479047e1ce473593dd09f64f5436281f30d1a079c0be813b05e60824228865a8463088407e87171cd610bc89c830306ba04ec09b8151825a0d74181830d02a206c205cc221043203f48fe80b883ef33ec2b28d0083072f0c2b28bc68173157c39c873d0a720d1c9b09065062207bc2e0822d05b202e4404922503ed02e629c8347045a0b642af80fd20ca07bc9b083110b821c4c39c873d064e39ac91285e303e6008c98788111026220c3b591a30d8a0fa434680b503ce3e7c938813b05e61664118817d039a060c7b284ad24221cac1f280b8846305dc18293ff0559008e07e838f0722008c114422d9be6376a114cd890aca3612112c1b9039d088607e89df23fa18aa10cc55f1e7e086210ec2e5112d086607e93f30201085e66685651969083e6678565196d05be632856518d503f65ad855f01fa1ef40b740fd8f2a2e0c5ad80090eae03f40fa820f10a20b4c39c873d1ef619ec19783c727aa50ec91280950f6d083e21f8b5a84131b444f88342840f19cc87d914323d508162bb813f09d1080e30d82c5245507f6280840e80030d2c000845283e304fc8c586ef02720c7a007c009001e033e1ae8138801f008400480151b8e2ffc0f88e3d0c6a390416c81fd1a1a0554109911f05ea1a1c1028a0d2472033c6ba81830722003a0fec02103e2038c00441f78b72178a0f8c0090c6200820f5cecd05b2309a0f4c635001106ce38981b503663c920f3c0090e560c920f2c35d142907768a7825c80630024018867f10c63d5c296403191be07740f280d71526042c01841e580b200540f082df0652096466f86a7119d077646f801503ba07940dd92f083cb01640f0832904b2337c07586770b0d077646f80592272035c5499167027250aa0ebc66d0e021f4c8c388b307e207cc44784f883ab07142da8764839b035c06a83b8836706cc28541c5892223620dfc43707a1068e40b876482eb500c0ba41938326068c53141b9835206ac79241a385b20b3c538419385a60b3c54a4185829a35420c1d0d50572035417d4181851e0bd2008c5b122c60042072c2cf01c905fe1cf817da4e20cdc7cf417b81d64dca0b9cbb3174e2eac1438ba882cf1194073c0e702cd009600d802482cf042c17d415f93824efa0abca451496234452f41558b92471c9384139802a4b42095cbbd029a2fba08dc6f3023504a652f8a4505aa292a071c717060649ec09482010fb5037e1818717025649ec09c812d0fb503765e28a0124e101de241807681b719cc982913e80531c7407140278a524e44014830301be037406d80270e2e18142cd937f1f3d0546111812082570c0c095927b0252) (ReplayFast.packedGroup 6 0x40ac0b0907b034e01aa005c21504f900160059129000a03a4365805d00a241ec00281ab226212e489580c90a3a003a028c00b00f90016005912900a2017483d80631fd603d400992e91ed20584815805b00aa449c03881c708ca221c0c785b121821d0c8988117092a00141a6912d22360f7c32a82b5050a13bc12e4071801644a4028805d20f64ba47b481612056143c02d80710b6e070c3a1814327e217ec147821e80e3014402e907b0026002c89492e91ed205848158055224e067c0318feb01ea07240c390392182045c0389131092a00141a6912d2236195415a828503b901c607a80910026029c8958493069a446c0ec913305664b6c9ce405d80a2002c8948013034e41640ae815b035a017429885330ade1c6c4ca83cb032a071a02ec1a702b600bc00d815d0e52048c187833d0bda14a420740518026002c89480510972020c83d81a700ba0324035c3dd010210c40ae811b247501767f58013001644a40288f69006e447c02e90e513524ea4998948080bb0234038800b225201ac896809f07be01742fc80bf010d01ae7f58013001644a40288f69006e447c07a8491273a01ac3c186bf0d824b6489985f900f218ec89585ff26d102360418089a0b241ea041c0710026002c89480511ed205848158187218206642878feb1ed200dc25c80892256032404184930d7e01aa044cf6900c2447c04880790f8a44cc87289a925bd020e7b48feb097244ac064808308ce18ec1ef85ff069244b2041d11f1fd617e42fa90e513520a7412440718026002c89480511ed2447c7f580830d8244cc03c912b011241ec0b0902b06e217e4038408980260222041c013001644a40288f69010626a42fc83712056058483d8089834e00540e3408380264c7c8988495001644a40288f6900c2447c7f580f5012212e404180c900f244cc15380890b3a13140ce81a1011502260e481cb032e0eec2a84083806e03d4a40877d108e130a035c0f528aa0292005c013001610f4021c08d1ed1002e7f583f109720134021800b00aa01aa005c0891ed203d4005826301061e2442388d90986167435f801502cd022e04c907a8017015489380891ed2018407a8091002633fc3bf8789102e211c26186bf05ee149414f82b5057621c4005911b2266067c0cd9131094241ec860912d024a05a482f406ba24e026c04e809f2146430488d848506d22602021c04d1ed23fac88f806b103e01347b4911f1fd6010c035c783106e210c45393a90ebe098c13490e52266446c0f086090582096c89686432959010e88f8f6900c2010c04892d925ee1b3c4d48237011640ac02c80a1015644ac82c806120f602d40a2806a816b052c00740aba0560f4c249842707ea1d6c1fb870d09e616fc0a1905909be061c83d8881218206640a28400814340ac030802f0222047408f907b218206640a291330c0644ac1e98493084e0fd43ad83f70e1a160420084df1101022e098816101e641ea044c497092a44cc34d913080bf4e7c7f5404d8026023200fc6f90dea143c1fd401380be44c400980d901aa035c208810b1fd6447c045902b003e1ec4044826304d2013488d90c1033a07b412c81150731022600f878301aa035c06c84111fd604147b4803701de028a00fc08b2056035406b80d908223fac0828f690026007c97b86ed02c20222045c0130632035406b80d908223fac0828f69006e042c88f801f01de26a487286cf04ee10643ba4089a0f602060938a0280db00ac530405f80261be437a80d5020a3da402f9129010201b483d81610b6240ac287852c8103034406c80d7096a447c06a84111fd604147b4801f0dda1dd43c0801301ae232c9d4826304d2439488d81e3060a096202fc0d901ae03542088feb020a3da4086912f143a017c86080d501ae03642088feb021a44bc04881051ed2018406884b5223e004c37c86f5003e01b483d8161033240ac0a291330e96449c152808104ee0c648724081821a44bc00f809100c2051489980130dea035437c806d20f600dc04487c322565264896405f81aa035c06c84111fd6043489780d1096a447c0828f69009a229c3bf88170b62022c083853700bd013600986f90dea1bec06b826304d2013202fc765225901361be911a802704140094023805a0fda009c0ff1fd60434897804d2256004c00f80d901ae03447b484b500e2008c02f9128804707cc06880d901ae12d488f810d225e124c01b801f01de0f4c01187830f124b6440f88470eb6076c1fb875f09861c34200901f229901c688f90e500764cc49d4405f8bf20082026c01301b20cec8c6401381b20134009912b00e210cc45b923a802744c402f912d01aa035c06c810d225e10447f581051ed2042c88f84950026098c13b826921ca446c3048a932266190c15386c11e2e3d8c422401381aa035c06c810d225e10447f581051ed200dc030810b223e125400f80ef114e1e0c3c492d925ee211c367803b09861afc16692d30b061d6c21491290bfe004a02fc10d225e042c88f80d501ae03642088feb020a3da424a801f07b2017c45387830efe4b6440b91090afe111202fc10d225e007c07780d704c609dc13490e522362a4c3218447106e205c97b883f0d9e0b4c261404d821a44bc8988495003e03fc7f5810502163da488f803700be44b4040804d0596273a02fc1051ed2)))) (q (q (ReplayFast.packedGroup 6 0xb4878400f805e44a40268f690046002c8968005094e12cc8979131087a508401a800f0ee615fc0d1402f8062008c03c83dd248212cc0174031806200dc01140318f1a008e011800701e5008e026907b2256002c8968007205600147b480390062008c0239108804700c4011800720563da401c907b0226002c896912b07b212640338097000a03240619133007e44c40d080a90ec21e843d481d3106a20b4223842b0c86084434a90b301ee03c488f8feb050641a2018c0231ed241ec005912d2256126428e9131007a032420e921908421afc29b80c300621d7489993d7107500f62d881ab000e40ac01c800b225a44ac1ec8499000a00f489780f900fe1dcc3be8823102e211c99e875d088e012c261403da256002c89680050842010c29b84790eba3fac41b92f70dd9008e003902b1ed200e483d8113001644b489583d909320014894853d007a44c42d88051225e108429b875d106e207c01140518356002c8968499000a508407c87730efa0cd440b8847295a1d948e2804b8d1e14dc8ab91328087004c0214047905220b491e877d01c2054a021c5b3140900c636c86cd006100fe25485af002604d201dc6330a55002e0058feb007612942348476807744bc01d9231225500ee002803b225200fc7b494210efa211c3b9882325ee03e4030801303b6010c83d81ad034e05748608093008e06740cd9131224e0ed40c54047892600ec894809f0026209c14f80ed096244cc34981be8087124c0258005007644a401f8f6928421dcc3cf92f701f2018400980a9226216c4083818b21820a7c0498199104d00fe02f800b807600fc965800b246214f2005c007007640ac01f92cb1ed244a4023800a807b02a428e87a9105a4f6a01dc03d1fd600fc252803a807f001c8158043007d002e002800a807f44bc07a8007205600fc00280511ed24f2c9ce4051a5d244bc8948cff0f061e6c0028007205600fc099804b800e40ac021c113022a022a01ec01308de16b404f83df017e4af201dc46308ed00de01b83dd04a60f1201bd1290b3a44bc0098043000a00ec01ad42126be071200dc14300b248e2003c007007a00d400d912900b6143c1ee93c9081615c434281028037001c00d803d00261e8c7b48037092200ea01ac007002600d413285712436414201ec013000e1e8c7b4859d000a44ac01e912f0192124c07c80372252012c260884325ee1bb423a8fea809700dc89480f9006a001c2ce8005002616b47f5903f0dd900f62dd8006806f001c2ce800528424d7c46c4035806a06347f54035a59a001c0c381bb0386430404485bb1ed203c40308091225e00dc01a8493092244ac01dd231225900de7b4803701e2507a01ac199000a1e7c9d588712566435c14f8395064e0d941dc9126806344cc153911e80171bb40789350800f14b4005912f0a1e44a400384f3000a004c3d18f69007a50843ba881d005a0fe2003c013086e10f489580071ed1002e009800b09ae2814255802f9f3e14ca005c4f3000a04242878f69225200f4005912b0a7a0fd4410877d0dda01fc7f580f720fe447a005c4a720664efa002c005225e16ec0298005225e16ec0058feb009a3da401b80f1002600bc26d84d501d6123c25384a5095644ac89680a507b21dfc40b84470c8608448fe81dc805f002c7f5804d1ed200dc07880610122001489786bf01861b64899911f054e00bc051877f0f0e1fb417083bb25e219640cb84a3226100be131826904ee446c01890e480170014897802f08fa4a9c005402f805e002c0c88005225e45fc26a402f800a006e2dd912e801700148978013001616ec0e4400ba73e3da40308005225e1a748948197034a06ac0d481a7218244c4893907b01260584815907f04fa447c23480f7054a44b41ea849b27160b5a002c00505de002c0178013003616dc0e4401b805e00140d481a700aa41ec0e58161079e0dac815400b805e001401a805500963da400d8013005e00d402a81c700a2030406583bb000a012c005912b04c61d0ca018291223e26a49a9803a80ab00149cf81a720f600147b48161205609f48f3930a80a300d40178005037a012c7b4805100374c2c4cf902b003605840ad907a80a30014017804b1ed203e41dd800b2256124c03394030e864394145829100a9012e025921b257d00d6002939f002600bc0e481a720f600147b48161205609f490d930a805f002c895849300ce0014009818d0312064481590c1005e3da40b0907b034e01440e7805d00ae01940ae811b006a144c297405d8026069c0e7819d033644c489383a90369015e1dd8f6901f21d0c02b801326d6120487292bd05fa0a2c02ad11f13524b8c88d4051800a00bc7b480f9031243040c8800b2256124c03380130b6244c43a1819d00a244a402b936b09020bf405d803b223e0a2c97b87e922350146002818921820634815802f1ed216c4898859d0072002c25c80c922560cb4028912d0a7e0752028c00503221d0c0178f6901f20634815818921820454005912b0926019c239898902ea446c4d4834d00aa449a017d39f0009002e002939f000a12e40098f69001600bc815827d26161a2402884710e85014e00a81ca80a34c2c029818d04fa10d428688c926324fc2017cf69001644a40b0907b034e0204501802f02ba046c21e8431214a0082005c0050016) (q (ReplayFast.packedGroup 6 0x17dc30087428057002438980ad0a5a006e0248305027205aa003c52d00362f1c0158c37127600243898c27027200b40bc8006805b0a1c000401b805630dc1dd8011005e002405680070c621cc41c48c35005a006c018d18b039500ae00485ff00562f1c1ae80e3006500ae01580070062162460940318776072a015c00107120e441df88110fe61634613401180121cac008401d8e26082a00bcc0f17aa0a1c5e040118e760042009c00903660a3466e4011802201049f980090c6a102431982e9002d004600486350e2600540088013006a00aa008c0110972002400e80d3001218cc174402b8586014a00fc30305e244740f240178012004425c80d30039004600880090d9a3e7c93881b7002a4bc2008c009002218cc00e80170e76034a00bc2e90011004e182923904ce0f840094011801218d438980030a1e102417893f3003d0036693814d1d010016067800480030054515802b14c200442178a47001a00e40178001149e005c52c867100621c04525803714ba1cb42e081d70e7e29148a788011fca292201bca2b083e293a008c00d149e005c52c8a2b006207cc8c3928c801b000452b8a2b149e15e400b8a59007200bc33888eb001a158409f8a550dde0c8c18f84e70bd2033c43c81fb14c1000601c802f002e29640088a510ce2000452a8563006e00b2008ca2b149e15e401c802f002e2964475813f0dde0c8c529802d002a169418f81f3019e29843849145267e0fc452e82050cf6004417a920b00ed00e651593f3149d00de00b8a590e0200c40008a550e5e23344278f3514a500c60188a45071a0e2c01b4031806228aa01bca49012a292a018d1fd149d005e52781f9149e28ac9468a4f145647f4522803100721afc01b8a510e06003403686430e5a453c524838b1166223c3188016806300c403640398ce6293c8fe8a44806f108c52740358c6600ce1ae80de806318d4017cadb005e00545fb8a5f00622f3c616828717ca162460c4031985a2b6c0178c3b0056311438b835d0606250c8c587db24f6308c0068131027604dc8138605025a21240ef886b03623fdc619402f95b60004619872f0046250c0dd81c1005a00242948c2d184616c427287031f3e05243468069187e3104386841d0b8a188c30582ff11022124415402d80422b3c9ee8bfa8047033c004401d8c6a008200dc00d021e003a008c1930251002e1158022800f002c016801b000e35e46d88bdd002231ac169802f1b5a2a1403d823d0f961f443f088a9003a226c28c878f047e02146d7402f8c62001a00dc1f3000e00540158bdd1b6618d4217801a805b18d4003401d802a35a2003cdab17ba0054004801d000e006a00ec01506ba00748e081ca803b0d746bc8bdd1b56003c1f98a8500f600747c492fd259a079200ec35d0e2e0c0c133931c800f2f74676802b1b6618cc6d6870f042616fc00388810c1e35e420e8da0800f00ac6d98633000d006e0048db11ad20b6409c8a8519da36846bc814d00f606cc7a48397211500466c491fd1641002e0158db2800f35e400381f518d636b443a8d89001636c43c583f30b56003a005cd8910921d5c819800f07e600ca003cced1b5a16fc00388751e7217946c483f32066003a003c2130f9608ec03d8a848003002400381630d761644171839b0e3224d429481b901da002c28b81050f4a0d04000863100420044303835d01a50046003871902c60e6c2c88529126a1aec0dc80ed05c6145c00587a5000218c40108341020a0d740f2911d01a500060038567002a16444a28163113a14a449a839b0d7606e4076810b0e32002c1718517082204143d2834100361f5409c868d0d7618c430d8617004213b406981fd08123f8400e921b13522b1c0ab825b0001001e49a85910ace00b400881c1030e47642ac86f3000e02dc0054011805a0044004801b8ace16449ec80150e2614a40dc82dd0272006a008c5670b2200b49ec8f6d0022056402c842f001100b600491390ace00b400492650a2100b631d81e9002a16442b3802d0ab215540d286f30ea20b740038255209605dc022820c805b16440168f9f001100b60f4856709623eb42c8900b0011008e10980048027053c7f0400f801e32c45b591fd1cdd003e00780151bcd003e00480131d72307c167800f1a5a098c31a86331d663ad465f81f504724092009c013183e1ba40078d2d071a008c938838f1d4e4c3c40887f324ee2ad2011c72d1d6e1a3435787971d69004e16a86730d7e003c1c683bb04c6003460f82f50026480478580da802734b43808eb30c6232fc0aa8f06801f008c6ca800f0e5e3ab41178b6a801f008c6ca8009001e3ae4006835d0025003e0118d95001e02bc75b4023871a00340118eb90ce600bc0168eba805f008c75c82d50ce61cc41c683bb04c600341ae82f51e1a43ec44a838f1142414c4c740238e62002460f838d001a18d43198eb31d6a16fc059400f8012003c0118c1f0c6a18cc75986e51d69003e011800d1d7200bc0078eba805f19bc1c6802d8d221eba011c64304c602c45b5401385aa0e341dd826324720bd40f98f0d040d003e75c82d5048a0d9432183bb04c60bd4063400b8786001e2c88255058e1d42002c005225e008c007924107ce10cc0178007002616ec31484db09ba00ea002c00b225a00bc89483d5009a3da400280f9087a) (ReplayFast.packedGroup 4 0xe2406691bd0abe0b540b9921b002d0076095892f213a13540f88acc801f00b4004871300a604bc296400b80120d74018852d001200cc181835d2316009c014800906060d74389803300de49c41db8027231600747cf800700420f2410f8515009e12dc03a87b501a5001e97e92cd1429001600880090e26001c0058005002a0d74704899d1c062a445f98033004201ec007918b003a0bd463f90ed03ea3df497e90f4803b0c0c93d831300e5003e1ae800f003e1f6c1f992fd1f11001600a8009003a05540038004803b00243958007003a00545f98011006a001c00a8bf311fe002c010807b1a02004c97e8f49029a37d200ec009002a008c0bf84cd247100165f98d011c0a084c002400b801218c401b80090e56001c00a8bf31a02002c7024007800e002400e803786ba00c63ed802b80120d7431883030e2608042f780dd147100760048031077600ac00380110e2606e40e581cf1382035c06286791dfe0072018c0090c62001e004872b0056001c1dd8011001200c43ed817f006b079c9668167135100a650a83130052088c1584031800e00b447f8009004201ec01583bb00224bf4296803103663d2401a8f7d05b206140f54035802200240bd80e70302454c00e403180120eec018402d802218ea015c0110056008c66e92390c76))) (q (ReplayFast.packedGroup 3 0x400492cd0e2614a4008835b0aba050c2f780250c76008400186111f46034a006d2390017000400480150e260b0a002c009000200543898cdd0585000e30c804f1f3d0006004872b0a5a000400480150022072c7fa813f03e2135400c8002800300040058009001e16943188021002a004c002801100f63d2429681b925e2072c7c78ff503e212f400640018a5a0014004800f0c620084008802f097a0004005801500261c4c00d801d00460534614801717b1008e00487130016003c00d86311792005c5dd401d82be427200bc011005e19c4380800500020024005800f002a18c40098021097a1c4c00d801d0e62) (q (ReplayFast.packedGroup 1 0xc0c2948713005600cc010801f0736150406985af1f3e080c09086168007000c0058049011e0034000801110c617dc31d839b0785000e002800d00b2) (ReplayFast.packedGroup 0 0x2406780030fb600040048003000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37833 : (runProg 6 (evenMask 217) (s37833,get4 s37833 0) p37833).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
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
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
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
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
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
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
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
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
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
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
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
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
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
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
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
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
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
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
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
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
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
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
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
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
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
  have Z2934 := (m.upC 56 0 [57, 60] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3918 := (m.poolC true [28] [2, 4] 0 1 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4522 := (m.poolC true [37, 44] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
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
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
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
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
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
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6001 := (m.poolC false [3, 34] [57] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 34] [60] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6149 := (m.poolC false [9, 39] [57] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 39] [60] 0 0 (by decide))
  have Z6195 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6203 := (m.poolC false [10, 33] [60] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6255 := (m.poolC false [12, 27] [60] 0 0 (by decide))
  have Z6269 := (m.poolC false [12, 36] [57] 0 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6405 := (m.poolC false [18, 23] [57] 0 0 (by decide))
  have Z6407 := (m.poolC false [18, 23] [60] 0 0 (by decide))
  have Z6455 := (m.poolC false [20, 27] [60] 0 0 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6503 := (m.poolC false [23, 33] [60] 0 0 (by decide))
  have Z6539 := (m.poolC false [27, 33] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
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
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  intro h14 h28 h38 h52 h64 h76 h80 h84 h90 h94 h100 h107 h108 h116 h127 h128
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
  have u26 := (R u90 Z1288 90)
  have u44 := (R u108 Z2242 108)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s37833 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3596,Z7003,(R u1 Z4 1)⟩,⟨(R u90 Z899 90),Z4634,(R u90 Z899 90),(R u90 Z899 90)⟩,⟨Z1755,(R (R Z5130 u84 84) u100 100),Z1755,Z1755⟩,⟨Z2626,Z5630,Z2626,Z2626⟩⟩,⟨⟨Z164,Z3786,Z7222,Z164⟩,⟨Z1103,(R Z4816 u76 76),Z1103,Z1103⟩,⟨Z1969,Z5241,Z1969,Z1969⟩,⟨(R u126 Z2812 126),(R (R Z5722 u38 38) u107 107),(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4026 u76 76),(R Z7523 u28 28),(R u71 Z363 71)⟩,⟨(R u57 Z1248 57),(R (R Z4955 u14 14) u38 38),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u108 Z2164 108),Z5436,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z6255 u28 28),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z649,(R Z4380 u38 38),Z7707,Z649⟩,⟨(R (R Z1496 u94 94) u125 125),(R (R Z5027 u14 14) u107 107),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨Z2403,(R Z5529 u100 100),Z2403,Z2403⟩,⟨Z3373,Z6832,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3641,Z7083,(R u65 Z25 65)⟩,⟨Z943,Z4712,Z943,Z943⟩,⟨Z1777,(R Z5153 u84 84),Z1777,Z1777⟩,⟨(R u116 Z2649 116),(R (R Z5656 u38 38) u100 100),(R u116 Z2649 116),(R u116 Z2649 116)⟩⟩,⟨⟨Z247,Z3827,(R Z7256 u28 28),Z247⟩,⟨(R u7 Z1132 7),(R (R Z4844 u76 76) u100 100),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1996 7),(R Z5261 u38 38),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2852,(R Z5747 u38 38),Z2852,Z2852⟩⟩,⟨⟨(R u65 Z421 65),(R Z4103 u14 14),Z7581,(R u65 Z421 65)⟩,⟨(R (R u90 Z1338 90) u122 122),(R Z4972 u14 14),(R (R u90 Z1338 90) u122 122),(R (R u90 Z1338 90) u122 122)⟩,⟨Z2209,(R Z5457 u38 38),Z2209,Z2209⟩,⟨(R (R (R Z3092 u44 44) u52 52) u64 64),(R Z6721 u28 28),(R (R (R Z3092 u44 44) u52 52) u64 64),(R (R (R Z3092 u44 44) u52 52) u64 64)⟩⟩,⟨⟨(R u7 Z723 7),Z4456,(R Z7747 u28 28),(R u7 Z723 7)⟩,⟨Z1580,(R Z5051 u14 14),Z1580,Z1580⟩,⟨(R (R (R Z2477 u16 16) u44 44) u64 64),(R Z5552 u107 107),(R (R (R Z2477 u16 16) u44 44) u64 64),(R (R (R Z2477 u16 16) u44 44) u64 64)⟩,⟨Z3424,Z6862,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3690,Z7123,(R u1 Z41 1)⟩,⟨Z1025,(R (R Z4748 u14 14) u76 76),Z1025,Z1025⟩,⟨(R (R Z1844 u44 44) u52 52),(R Z5187 u84 84),(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,⟨(R u116 (R (R Z2718 u84 84) u100 100) 116),(R (R Z5677 u100 100) u107 107),(R u116 (R (R Z2718 u84 84) u100 100) 116),(R u116 (R (R Z2718 u84 84) u100 100) 116)⟩⟩,⟨⟨(R u7 Z304 7),Z3862,(R Z7322 u28 28),(R u7 Z304 7)⟩,⟨(R u71 Z1171 71),(R Z4898 u76 76),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2052 u38 38),Z5285,(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨Z2888,Z5781,Z2888,Z2888⟩⟩,⟨⟨(R u90 Z486 90),(R Z4176 u84 84),Z7615,(R u90 Z486 90)⟩,⟨Z1376,(R (R (R Z4991 u14 14) u38 38) u100 100),Z1376,Z1376⟩,⟨Z2316,Z5481,Z2316,Z2316⟩,⟨(R u126 Z3207 126),Z6747,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u80 Z799 80),(R Z4508 u100 100),Z7800,(R u80 Z799 80)⟩,⟨(R (R Z1630 u16 16) u64 64),(R (R Z5091 u38 38) u84 84),(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u57 Z2512 57),Z5584,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3501,Z6892,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3738,Z7162,(R u7 (R u1 Z89 1) 7)⟩,⟨Z1075,(R (R Z4766 u76 76) u84 84),Z1075,Z1075⟩,⟨Z1923,(R Z5223 u100 100),Z1923,Z1923⟩,⟨(R Z2767 u125 125),(R Z5699 u100 100),(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨(R u71 Z327 71),Z3918,Z7489,(R u71 Z327 71)⟩,⟨Z1206,(R Z4923 u14 14),Z1206,Z1206⟩,⟨(R u57 Z2086 57),Z5310,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z2939 57),Z5835,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z548,Z4246,Z7667,Z548⟩,⟨(R u90 Z1433 90),(R (R Z5008 u14 14) u38 38),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R u62 Z2351 62),(R Z5509 u100 100),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3323,Z6798,Z3323,Z3323⟩⟩,⟨⟨(R u65 Z843 65),Z4560,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u65 Z1694 65),(R Z5110 u84 84),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2581 u52 52),(R Z5606 u38 38),(R Z2581 u52 52),(R Z2581 u52 52)⟩,⟨Z3528,(R Z6922 u28 28),Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3611,Z7016,(R u1 Z12 1)⟩,⟨(R Z913 u84 84),Z4652,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R Z1759 u100 100),(R (R Z5135 u84 84) u100 100),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨Z2633,Z5635,Z2633,Z2633⟩⟩,⟨⟨(R (R Z189 u76 76) u100 100),Z3801,Z7232,(R (R Z189 u76 76) u100 100)⟩,⟨Z1109,(R Z4822 u76 76),Z1109,Z1109⟩,⟨Z1974,(R (R Z5247 u38 38) u100 100),Z1974,Z1974⟩,⟨(R u126 Z2818 126),(R Z5727 u38 38),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z4052 u14 14) u84 84),(R Z7530 u28 28),(R u71 Z367 71)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R Z4959 u14 14),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨Z2171,(R (R Z5443 u38 38) u100 100),Z2171,Z2171⟩,⟨(R u57 Z3021 57),Z6407,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u80 Z680 80),Z4396,Z7718,(R u80 Z680 80)⟩,⟨(R u62 Z1504 62),(R Z5032 u14 14),(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨(R Z2425 u63 63),(R Z5535 u38 38),(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨Z3380,(R Z6840 u28 28),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3647,Z7090,(R u65 Z29 65)⟩,⟨(R Z966 u84 84),Z4724,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1790,(R (R Z5159 u84 84) u107 107),Z1790,Z1790⟩,⟨Z2657,(R (R Z5660 u38 38) u100 100),Z2657,Z2657⟩⟩,⟨⟨(R (R Z271 u14 14) u38 38),Z3832,Z7266,(R (R Z271 u14 14) u38 38)⟩,⟨(R u7 Z1141 7),(R (R Z4849 u38 38) u76 76),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2012 71),(R Z5265 u38 38),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u127 Z2856 127),(R Z5757 u107 107),(R u127 Z2856 127),(R u127 Z2856 127)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4131 u84 84),(R Z7589 u28 28),(R u65 Z428 65)⟩,⟨Z1352,(R Z4977 u14 14),Z1352,Z1352⟩,⟨(R u108 Z2280 108),(R Z5462 u38 38),(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨(R u116 (R u108 Z3105 108) 116),Z6725,(R u116 (R u108 Z3105 108) 116),(R u116 (R u108 Z3105 108) 116)⟩⟩,⟨⟨(R u80 (R u71 Z739 71) 80),(R Z4474 u100 100),(R Z7753 u28 28),(R u80 (R u71 Z739 71) 80)⟩,⟨(R u127 Z1586 127),(R Z5059 u84 84),(R u127 Z1586 127),(R u127 Z1586 127)⟩,⟨(R u108 Z2481 108),Z5564,(R u108 Z2481 108),(R u108 Z2481 108)⟩,⟨Z3430,Z6868,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3708,Z7138,(R u1 Z45 1)⟩,⟨Z1046,(R (R Z4754 u76 76) u84 84),Z1046,Z1046⟩,⟨(R Z1895 u38 38),Z5209,(R Z1895 u38 38),(R Z1895 u38 38)⟩,⟨Z2740,(R Z5682 u100 100),Z2740,Z2740⟩⟩,⟨⟨(R u7 Z312 7),Z3868,Z7334,(R u7 Z312 7)⟩,⟨Z1182,(R (R Z4906 u14 14) u84 84),Z1182,Z1182⟩,⟨Z2058,Z5290,Z2058,Z2058⟩,⟨(R u116 Z2905 116),(R Z5792 u107 107),(R u116 Z2905 116),(R u116 Z2905 116)⟩⟩,⟨⟨Z499,Z4200,Z7624,Z499⟩,⟨Z1384,(R (R Z4995 u14 14) u100 100),Z1384,Z1384⟩,⟨Z2325,Z5486,Z2325,Z2325⟩,⟨(R u127 Z3256 127),(R Z6754 u28 28),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u80 (R Z806 u76 76) 80),(R (R Z4520 u38 38) u107 107),Z7820,(R u80 (R Z806 u76 76) 80)⟩,⟨(R u80 Z1638 80),(R Z5096 u84 84),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u57 Z2522 57),(R Z5590 u100 100),(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3508,Z6896,Z3508,Z3508⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3757,Z7181,(R u71 (R u65 Z115 65) 71)⟩,⟨Z1079,(R Z4776 u76 76),Z1079,Z1079⟩,⟨Z1954,Z5227,Z1954,Z1954⟩,⟨Z2772,(R Z5705 u100 100),Z2772,Z2772⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z3978 u76 76) u84 84),Z7494,(R u71 Z331 71)⟩,⟨Z1217,(R Z4927 u14 14),Z1217,Z1217⟩,⟨(R u121 Z2117 121),Z5421,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z2944 57),Z5858,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R Z620 u14 14),(R Z4322 u100 100),Z7677,(R Z620 u14 14)⟩,⟨Z1461,(R Z5013 u14 14),Z1461,Z1461⟩,⟨(R u126 Z2380 126),Z5514,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3333,(R Z6808 u28 28),Z3333,Z3333⟩⟩,⟨⟨(R u65 Z851 65),Z4576,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u65 Z1701 65),(R (R Z5115 u84 84) u100 100),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2586 u52 52),Z5611,(R Z2586 u52 52),(R Z2586 u52 52)⟩,⟨Z3546,Z6953,Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3616,Z7026,(R u1 Z16 1)⟩,⟨Z922,Z4682,Z922,Z922⟩,⟨(R Z1764 u100 100),(R (R Z5140 u38 38) u84 84),(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R u116 Z2640 116),Z5641,(R u116 Z2640 116),(R u116 Z2640 116)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3808,Z7242,(R u7 (R u1 Z195 1) 7)⟩,⟨Z1118,(R Z4831 u76 76),Z1118,Z1118⟩,⟨(R u7 Z1981 7),(R Z5251 u100 100),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2828,(R Z5732 u38 38),Z2828,Z2828⟩⟩,⟨⟨Z387,(R (R Z4074 u14 14) u100 100),Z7547,Z387⟩,⟨(R u121 Z1279 121),(R Z4963 u14 14),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2180,(R Z5447 u100 100),Z2180,Z2180⟩,⟨(R u57 Z3034 57),Z6503,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u80 Z693 80),Z4408,(R Z7734 u28 28),(R u80 Z693 80)⟩,⟨Z1554,(R Z5037 u14 14),Z1554,Z1554⟩,⟨(R u127 Z2430 127),(R Z5542 u107 107),(R u127 Z2430 127),(R u127 Z2430 127)⟩,⟨Z3386,(R Z6845 u28 28),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3658,Z7101,(R u65 Z33 65)⟩,⟨Z971,(R (R Z4738 u14 14) u76 76),Z971,Z971⟩,⟨(R (R Z1815 u100 100) u107 107),(R Z5168 u84 84),(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨(R u116 Z2694 116),(R Z5665 u100 100),(R u116 Z2694 116),(R u116 Z2694 116)⟩⟩,⟨⟨Z290,Z3839,Z7278,Z290⟩,⟨(R u7 Z1148 7),(R (R Z4856 u38 38) u76 76),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u71 Z2019 71),Z5270,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2863,Z5766,Z2863,Z2863⟩⟩,⟨⟨Z440,(R (R Z4142 u84 84) u100 100),(R Z7594 u28 28),Z440⟩,⟨(R Z1364 u28 28),(R (R Z4982 u14 14) u107 107),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u108 (R (R (R Z2292 u76 76) u100 100) u107 107) 108),Z5468,(R u108 (R (R (R Z2292 u76 76) u100 100) u107 107) 108),(R u108 (R (R (R Z2292 u76 76) u100 100) u107 107) 108)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z6737,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u71 Z746 71),(R Z4486 u100 100),(R Z7762 u28 28),(R u71 Z746 71)⟩,⟨(R u127 Z1594 127),(R Z5063 u84 84),(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨(R u108 (R u80 Z2487 80) 108),Z5569,(R u108 (R u80 Z2487 80) 108),(R u108 (R u80 Z2487 80) 108)⟩,⟨Z3445,Z6875,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3715,Z7147,(R u65 Z65 65)⟩,⟨Z1054,(R (R Z4758 u76 76) u84 84),Z1054,Z1054⟩,⟨Z1902,(R Z5213 u107 107),Z1902,Z1902⟩,⟨Z2748,(R Z5687 u100 100),Z2748,Z2748⟩⟩,⟨⟨(R u71 Z318 71),Z3876,(R Z7357 u28 28),(R u71 Z318 71)⟩,⟨Z1194,(R (R (R Z4910 u14 14) u38 38) u84 84),Z1194,Z1194⟩,⟨Z2072,Z5295,Z2072,Z2072⟩,⟨Z2914,(R Z5809 u107 107),Z2914,Z2914⟩⟩,⟨⟨Z514,(R Z4220 u107 107),(R Z7645 u28 28),Z514⟩,⟨Z1389,(R (R Z4999 u14 14) u100 100),Z1389,Z1389⟩,⟨Z2336,Z5491,Z2336,Z2336⟩,⟨(R (R u127 (R Z3260 u125 125) 127) u128 128),Z6759,(R (R u127 (R Z3260 u125 125) 127) u128 128),(R (R u127 (R Z3260 u125 125) 127) u128 128)⟩⟩,⟨⟨(R u80 (R Z810 u76 76) 80),(R Z4530 u38 38),(R u80 (R Z810 u76 76) 80),(R u80 (R Z810 u76 76) 80)⟩,⟨Z1659,(R Z5100 u84 84),Z1659,Z1659⟩,⟨(R u121 Z2542 121),(R Z5594 u100 100),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3515,Z6905,Z3515,Z3515⟩⟩⟩,⟨⟨⟨Z155,Z3763,Z7204,Z155⟩,⟨Z1084,(R Z4781 u76 76),Z1084,Z1084⟩,⟨Z1959,Z5232,Z1959,Z1959⟩,⟨(R u62 Z2783 62),(R Z5711 u38 38),(R u62 Z2783 62),(R u62 Z2783 62)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4002 u76 76) u100 100),Z7504,(R u7 Z335 7)⟩,⟨Z1228,(R Z4931 u14 14),Z1228,Z1228⟩,⟨(R Z2131 u107 107),Z5426,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R u121 Z2955 121),Z6003,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z629,Z4340,(R Z7691 u28 28),Z629⟩,⟨Z1471,(R Z5017 u14 14),Z1471,Z1471⟩,⟨(R u126 Z2388 126),(R (R Z5521 u38 38) u100 100),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3341,Z6813,Z3341,Z3341⟩⟩,⟨⟨Z859,(R Z4596 u107 107),Z859,Z859⟩,⟨Z1712,(R Z5119 u84 84),Z1712,Z1712⟩,⟨Z2593,Z5615,Z2593,Z2593⟩,⟨Z3574,Z6976,Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3623,Z7048,(R u65 Z20 65)⟩,⟨Z938,Z4702,Z938,Z938⟩,⟨Z1770,(R (R Z5145 u38 38) u84 84),Z1770,Z1770⟩,⟨(R u116 Z2645 116),Z5650,(R u116 Z2645 116),(R u116 Z2645 116)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3823,(R Z7250 u28 28),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1126 u94 94),(R (R (R Z4838 u38 38) u76 76) u100 100),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u7 Z1990 7),(R Z5255 u100 100),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2848,(R Z5739 u38 38),Z2848,Z2848⟩⟩,⟨⟨(R u1 Z401 1),(R (R Z4088 u14 14) u107 107),Z7567,(R u1 Z401 1)⟩,⟨(R u90 Z1322 90),(R (R Z4968 u14 14) u38 38),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨Z2204,(R Z5452 u100 100),Z2204,Z2204⟩,⟨(R u127 (R u121 Z3055 121) 127),Z6717,(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩⟩,⟨⟨(R u7 Z716 7),Z4430,(R Z7741 u28 28),(R u7 Z716 7)⟩,⟨Z1574,(R Z5044 u14 14),Z1574,Z1574⟩,⟨(R u127 Z2443 127),Z5547,(R u127 Z2443 127),(R u127 Z2443 127)⟩,⟨Z3413,Z6856,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3666,Z7112,(R u1 Z37 1)⟩,⟨(R (R Z992 u28 28) u52 52),(R (R Z4744 u14 14) u76 76),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨Z1822,(R Z5174 u84 84),Z1822,Z1822⟩,⟨(R u116 (R Z2714 u84 84) 116),(R (R Z5673 u100 100) u107 107),(R u116 (R Z2714 u84 84) 116),(R u116 (R Z2714 u84 84) 116)⟩⟩,⟨⟨Z295,Z3858,Z7309,Z295⟩,⟨(R u71 Z1163 71),(R Z4879 u76 76),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2030,Z5274,Z2030,Z2030⟩,⟨(R u127 Z2868 127),Z5771,(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨(R u90 Z476 90),(R Z4162 u84 84),Z7605,(R u90 Z476 90)⟩,⟨Z1372,(R Z4986 u14 14),Z1372,Z1372⟩,⟨Z2297,(R Z5473 u107 107),Z2297,Z2297⟩,⟨(R u62 Z3191 62),Z6741,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u80 Z787 80),(R Z4498 u100 100),Z7784,(R u80 Z787 80)⟩,⟨Z1600,(R Z5071 u84 84),Z1600,Z1600⟩,⟨(R u80 Z2495 80),Z5577,(R u80 Z2495 80),(R u80 Z2495 80)⟩,⟨Z3488,Z6888,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3722,Z7155,(R u65 Z69 65)⟩,⟨Z1070,(R (R Z4762 u76 76) u84 84),Z1070,Z1070⟩,⟨Z1914,Z5218,Z1914,Z1914⟩,⟨Z2758,(R Z5694 u100 100),Z2758,Z2758⟩⟩,⟨⟨(R u71 Z322 71),Z3881,Z7377,(R u71 Z322 71)⟩,⟨Z1200,(R (R Z4917 u14 14) u84 84),Z1200,Z1200⟩,⟨(R Z2079 u100 100),Z5304,(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨(R u116 Z2923 116),Z5824,(R u116 Z2923 116),(R u116 Z2923 116)⟩⟩,⟨⟨(R Z540 u76 76),Z4235,(R Z7651 u28 28),(R Z540 u76 76)⟩,⟨Z1393,(R (R Z5004 u14 14) u38 38),Z1393,Z1393⟩,⟨(R Z2345 u125 125),Z5500,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3318,Z6794,Z3318,Z3318⟩⟩,⟨⟨(R u1 Z823 1),(R Z4542 u38 38),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u1 Z1672 1),(R (R Z5106 u84 84) u107 107),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 Z2550 121),(R Z5600 u38 38),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3522,Z6911,Z3522,Z3522⟩⟩⟩,⟨⟨⟨Z160,Z3780,Z7210,Z160⟩,⟨Z1098,(R (R Z4802 u38 38) u76 76),Z1098,Z1098⟩,⟨Z1963,Z5237,Z1963,Z1963⟩,⟨(R u126 Z2803 126),(R Z5715 u38 38),(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4012 u76 76),Z7515,(R u7 Z341 7)⟩,⟨Z1232,(R Z4935 u14 14),Z1232,Z1232⟩,⟨(R Z2159 u44 44),(R Z5432 u38 38),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u121 Z2962 121),Z6151,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z641,Z4351,Z7698,Z641⟩,⟨Z1485,(R (R Z5023 u14 14) u107 107),Z1485,Z1485⟩,⟨(R u126 Z2394 126),(R Z5525 u100 100),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3355,Z6822,Z3355,Z3355⟩⟩,⟨⟨(R Z885 u26 26),(R Z4610 u107 107),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨(R Z1738 u38 38),(R Z5125 u84 84),(R Z1738 u38 38),(R Z1738 u38 38)⟩,⟨(R u116 Z2602 116),Z5625,(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z3591,(R Z6994 u28 28),Z3591,Z3591⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3608,Z7009,(R u1 Z5 1)⟩,⟨(R u90 Z907 90),Z4636,(R u90 Z907 90),(R u90 Z907 90)⟩,⟨Z1756,(R (R Z5131 u84 84) u100 100),Z1756,Z1756⟩,⟨Z2629,Z5632,Z2629,Z2629⟩⟩,⟨⟨Z165,Z3787,Z7227,Z165⟩,⟨Z1105,(R Z4818 u76 76),Z1105,Z1105⟩,⟨Z1971,Z5243,Z1971,Z1971⟩,⟨(R u126 Z2813 126),(R (R Z5723 u38 38) u107 107),(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4034 u76 76),(R Z7524 u28 28),(R u71 Z364 71)⟩,⟨(R u121 (R u90 Z1265 90) 121),(R Z4956 u14 14),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨(R u108 Z2166 108),Z5437,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6269,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z650,Z4384,Z7712,Z650⟩,⟨(R (R Z1497 u94 94) u125 125),(R Z5029 u14 14),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨Z2408,(R Z5530 u100 100),Z2408,Z2408⟩,⟨Z3375,Z6833,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3642,Z7084,(R u65 Z26 65)⟩,⟨Z958,Z4714,Z958,Z958⟩,⟨Z1779,(R Z5154 u84 84),Z1779,Z1779⟩,⟨Z2651,(R (R Z5657 u38 38) u100 100),Z2651,Z2651⟩⟩,⟨⟨(R Z268 u14 14),Z3828,Z7258,(R Z268 u14 14)⟩,⟨(R u7 Z1135 7),(R (R Z4845 u76 76) u100 100),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1997 7),(R Z5262 u38 38),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u127 Z2853 127),(R Z5748 u38 38),(R u127 Z2853 127),(R u127 Z2853 127)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4108 u14 14),Z7582,(R u65 Z422 65)⟩,⟨(R (R (R u90 Z1339 90) u94 94) u122 122),(R Z4973 u14 14),(R (R (R u90 Z1339 90) u94 94) u122 122),(R (R (R u90 Z1339 90) u94 94) u122 122)⟩,⟨(R Z2210 u44 44),(R Z5458 u38 38),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),Z6722,(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u7 Z725 7),Z4462,(R Z7748 u28 28),(R u7 Z725 7)⟩,⟨(R u127 Z1583 127),(R Z5052 u14 14),(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨(R (R Z2478 u16 16) u64 64),Z5559,(R (R Z2478 u16 16) u64 64),(R (R Z2478 u16 16) u64 64)⟩,⟨Z3425,Z6863,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3691,(R Z7130 u28 28),(R u1 Z42 1)⟩,⟨Z1028,(R (R Z4749 u14 14) u76 76),Z1028,Z1028⟩,⟨Z1871,(R Z5188 u84 84),Z1871,Z1871⟩,⟨Z2719,(R (R Z5678 u100 100) u107 107),Z2719,Z2719⟩⟩,⟨⟨(R u7 Z305 7),Z3863,Z7326,(R u7 Z305 7)⟩,⟨(R u71 Z1172 71),(R Z4899 u76 76),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2053 u38 38),Z5286,(R Z2053 u38 38),(R Z2053 u38 38)⟩,⟨(R (R Z2899 u52 52) u64 64),Z5783,(R (R Z2899 u52 52) u64 64),(R (R Z2899 u52 52) u64 64)⟩⟩,⟨⟨(R Z488 u76 76),(R Z4180 u84 84),Z7618,(R Z488 u76 76)⟩,⟨Z1377,(R (R Z4992 u14 14) u100 100),Z1377,Z1377⟩,⟨Z2318,Z5482,Z2318,Z2318⟩,⟨(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128),Z6750,(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128),(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128)⟩⟩,⟨⟨(R u80 Z800 80),(R Z4514 u38 38),Z7802,(R u80 Z800 80)⟩,⟨(R (R (R Z1631 u16 16) u28 28) u64 64),(R Z5092 u84 84),(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R (R Z1631 u16 16) u28 28) u64 64)⟩,⟨(R u57 Z2515 57),(R (R Z5587 u38 38) u100 100),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3503,Z6893,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3739,Z7164,(R u7 (R u1 Z99 1) 7)⟩,⟨Z1076,(R Z4771 u76 76),Z1076,Z1076⟩,⟨Z1951,(R Z5224 u38 38),Z1951,Z1951⟩,⟨(R Z2769 u125 125),(R Z5700 u100 100),(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨(R u71 Z328 71),(R Z3939 u107 107),Z7490,(R u71 Z328 71)⟩,⟨Z1207,(R Z4924 u14 14),Z1207,Z1207⟩,⟨(R u57 Z2089 57),Z5418,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z2940 57),Z5839,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R (R (R Z569 u16 16) u28 28) u44 44),Z4248,Z7668,(R (R (R Z569 u16 16) u28 28) u44 44)⟩,⟨(R (R Z1445 u76 76) u84 84),(R (R Z5009 u14 14) u38 38),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u62 Z2354 62),Z5511,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3325,Z6800,Z3325,Z3325⟩⟩,⟨⟨(R u65 Z845 65),Z4568,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u65 Z1695 65),(R Z5111 u84 84),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2582 u52 52),(R Z5608 u107 107),(R Z2582 u52 52),(R Z2582 u52 52)⟩,⟨Z3531,Z6926,Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3613,Z7017,(R u1 Z13 1)⟩,⟨Z917,Z4655,Z917,Z917⟩,⟨(R Z1760 u100 100),(R (R Z5136 u84 84) u100 100),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R Z2634 u52 52),Z5636,(R Z2634 u52 52),(R Z2634 u52 52)⟩⟩,⟨⟨(R (R Z190 u84 84) u100 100),Z3803,(R Z7238 u28 28),(R (R Z190 u84 84) u100 100)⟩,⟨Z1112,(R Z4824 u76 76),Z1112,Z1112⟩,⟨Z1975,(R Z5248 u100 100),Z1975,Z1975⟩,⟨Z2821,(R Z5728 u38 38),Z2821,Z2821⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),(R Z4056 u14 14),Z7533,(R u80 (R u71 Z368 71) 80)⟩,⟨(R u121 Z1274 121),(R Z4960 u14 14),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u108 Z2173 108),(R Z5444 u100 100),(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R u57 Z3022 57),(R Z6455 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u80 Z682 80),Z4400,Z7720,(R u80 Z682 80)⟩,⟨(R u62 Z1509 62),(R Z5033 u14 14),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R Z2426 u63 63),(R Z5536 u38 38),(R Z2426 u63 63),(R Z2426 u63 63)⟩,⟨Z3382,(R Z6841 u28 28),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3649,(R Z7097 u28 28),(R u65 Z30 65)⟩,⟨(R Z967 u84 84),(R (R (R Z4733 u14 14) u76 76) u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1791,(R (R Z5160 u84 84) u107 107),Z1791,Z1791⟩,⟨Z2658,(R (R Z5661 u38 38) u100 100),Z2658,Z2658⟩⟩,⟨⟨Z285,Z3833,Z7267,Z285⟩,⟨(R u7 Z1143 7),(R (R Z4851 u38 38) u76 76),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u71 Z2013 71),(R Z5266 u38 38),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u127 Z2859 127),(R Z5759 u107 107),(R u127 Z2859 127),(R u127 Z2859 127)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4132 u84 84),(R Z7590 u28 28),(R u65 Z430 65)⟩,⟨Z1355,(R (R Z4979 u14 14) u100 100),Z1355,Z1355⟩,⟨(R u108 (R (R Z2289 u100 100) u107 107) 108),Z5465,(R u108 (R (R Z2289 u100 100) u107 107) 108),(R u108 (R (R Z2289 u100 100) u107 107) 108)⟩,⟨(R u116 (R u108 Z3117 108) 116),Z6726,(R u116 (R u108 Z3117 108) 116),(R u116 (R u108 Z3117 108) 116)⟩⟩,⟨⟨(R u80 (R u71 Z740 71) 80),(R Z4476 u100 100),(R Z7754 u28 28),(R u80 (R u71 Z740 71) 80)⟩,⟨(R u127 Z1588 127),(R Z5060 u84 84),(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨Z2482,Z5566,Z2482,Z2482⟩,⟨Z3437,Z6869,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3710,Z7139,(R u65 Z62 65)⟩,⟨Z1047,(R (R Z4755 u76 76) u84 84),Z1047,Z1047⟩,⟨Z1897,(R Z5210 u100 100),Z1897,Z1897⟩,⟨Z2741,(R Z5683 u100 100),Z2741,Z2741⟩⟩,⟨⟨(R u7 Z314 7),Z3873,Z7337,(R u7 Z314 7)⟩,⟨Z1183,(R (R Z4907 u14 14) u84 84),Z1183,Z1183⟩,⟨Z2064,Z5292,Z2064,Z2064⟩,⟨Z2908,(R Z5794 u107 107),Z2908,Z2908⟩⟩,⟨⟨Z500,(R Z4206 u100 100),(R Z7633 u28 28),Z500⟩,⟨Z1385,(R (R Z4996 u14 14) u100 100),Z1385,Z1385⟩,⟨Z2330,Z5488,Z2330,Z2330⟩,⟨(R u127 Z3257 127),Z6756,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u80 (R Z807 u76 76) 80),(R Z4522 u38 38),Z7824,(R u80 (R Z807 u76 76) 80)⟩,⟨(R u80 Z1640 80),(R Z5097 u84 84),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u121 Z2535 121),(R Z5591 u100 100),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3509,Z6898,Z3509,Z3509⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3759,Z7182,(R u71 (R u65 Z125 65) 71)⟩,⟨Z1080,(R Z4777 u76 76),Z1080,Z1080⟩,⟨Z1955,Z5228,Z1955,Z1955⟩,⟨(R u62 Z2774 62),(R (R Z5708 u38 38) u107 107),(R u62 Z2774 62),(R u62 Z2774 62)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z3980 u76 76) u84 84),Z7495,(R u71 Z332 71)⟩,⟨Z1222,(R (R Z4928 u14 14) u107 107),Z1222,Z1222⟩,⟨(R u121 Z2119 121),(R Z5422 u107 107),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z2945 57),Z5860,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R Z621 u14 14),(R Z4328 u38 38),(R Z7688 u28 28),(R Z621 u14 14)⟩,⟨Z1464,(R Z5014 u14 14),Z1464,Z1464⟩,⟨(R u126 Z2382 126),Z5515,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3335,Z6810,Z3335,Z3335⟩⟩,⟨⟨(R u65 Z853 65),Z4584,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u65 Z1703 65),(R (R Z5116 u38 38) u84 84),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u116 Z2587 116),Z5612,(R u116 Z2587 116),(R u116 Z2587 116)⟩,⟨Z3547,(R Z6961 u28 28),Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3617,Z7045,(R u1 Z17 1)⟩,⟨Z926,Z4688,Z926,Z926⟩,⟨Z1765,(R (R Z5141 u38 38) u84 84),Z1765,Z1765⟩,⟨(R u116 Z2642 116),Z5645,(R u116 Z2642 116),(R u116 Z2642 116)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3809,Z7243,(R u7 (R u1 Z205 1) 7)⟩,⟨Z1121,(R Z4834 u76 76),Z1121,Z1121⟩,⟨(R u7 Z1984 7),(R Z5252 u100 100),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2832,(R Z5733 u38 38),Z2832,Z2832⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4076 u14 14) u100 100),Z7552,(R u1 Z389 1)⟩,⟨(R u121 Z1280 121),(R Z4964 u14 14),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2187 u122 122),(R Z5448 u100 100),(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R u127 (R u121 Z3045 121) 127),(R Z6539 u28 28),(R u127 (R u121 Z3045 121) 127),(R u127 (R u121 Z3045 121) 127)⟩⟩,⟨⟨Z696,Z4412,(R Z7735 u28 28),Z696⟩,⟨Z1556,(R Z5038 u14 14),Z1556,Z1556⟩,⟨(R u127 Z2435 127),Z5543,(R u127 Z2435 127),(R u127 Z2435 127)⟩,⟨Z3388,(R Z6847 u28 28),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3661,Z7102,(R u65 Z34 65)⟩,⟨Z973,(R (R (R Z4739 u14 14) u76 76) u100 100),Z973,Z973⟩,⟨(R (R Z1816 u100 100) u107 107),(R Z5169 u84 84),(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,⟨(R u116 Z2697 116),(R Z5666 u100 100),(R u116 Z2697 116),(R u116 Z2697 116)⟩⟩,⟨⟨Z292,Z3840,Z7280,Z292⟩,⟨(R u7 Z1149 7),(R (R Z4857 u38 38) u76 76),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u71 Z2021 71),Z5271,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z2864,Z5768,Z2864,Z2864⟩⟩,⟨⟨(R (R Z461 u14 14) u26 26),(R (R Z4144 u84 84) u100 100),(R Z7596 u28 28),(R (R Z461 u14 14) u26 26)⟩,⟨(R Z1365 u28 28),(R Z4983 u14 14),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u108 (R (R (R Z2293 u76 76) u100 100) u107 107) 108),Z5469,(R u108 (R (R (R Z2293 u76 76) u100 100) u107 107) 108),(R u108 (R (R (R Z2293 u76 76) u100 100) u107 107) 108)⟩,⟨(R u62 Z3181 62),(R Z6738 u28 28),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u71 Z748 71),(R Z4490 u100 100),Z7770,(R u71 Z748 71)⟩,⟨(R u127 Z1595 127),(R (R Z5064 u84 84) u107 107),(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨(R u80 Z2489 80),Z5570,(R u80 Z2489 80),(R u80 Z2489 80)⟩,⟨Z3446,Z6884,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3716,Z7151,(R u65 Z66 65)⟩,⟨Z1058,(R (R (R Z4759 u76 76) u84 84) u107 107),Z1058,Z1058⟩,⟨Z1903,Z5214,Z1903,Z1903⟩,⟨Z2749,(R Z5688 u100 100),Z2749,Z2749⟩⟩,⟨⟨(R u71 Z319 71),Z3877,(R Z7359 u28 28),(R u71 Z319 71)⟩,⟨Z1195,(R (R Z4911 u14 14) u84 84),Z1195,Z1195⟩,⟨Z2076,Z5299,Z2076,Z2076⟩,⟨(R u116 Z2916 116),(R Z5814 u107 107),(R u116 Z2916 116),(R u116 Z2916 116)⟩⟩,⟨⟨Z515,Z4222,(R Z7646 u28 28),Z515⟩,⟨Z1390,(R (R Z5000 u14 14) u100 100),Z1390,Z1390⟩,⟨Z2339,Z5494,Z2339,Z2339⟩,⟨(R (R u127 (R Z3261 u125 125) 127) u128 128),Z6767,(R (R u127 (R Z3261 u125 125) 127) u128 128),(R (R u127 (R Z3261 u125 125) 127) u128 128)⟩⟩,⟨⟨Z811,(R Z4532 u38 38),Z811,Z811⟩,⟨(R u1 Z1663 1),(R (R Z5103 u84 84) u100 100),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 Z2544 121),(R Z5595 u100 100),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3517,Z6906,Z3517,Z3517⟩⟩⟩,⟨⟨⟨Z156,Z3775,(R Z7205 u28 28),Z156⟩,⟨Z1086,(R Z4782 u76 76),Z1086,Z1086⟩,⟨Z1960,Z5233,Z1960,Z1960⟩,⟨(R u62 Z2787 62),(R Z5712 u38 38),(R u62 Z2787 62),(R u62 Z2787 62)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4006 u38 38) u76 76),Z7506,(R u7 Z337 7)⟩,⟨(R Z1229 u84 84),(R Z4932 u14 14),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2136,Z5428,Z2136,Z2136⟩,⟨(R u121 Z2956 121),Z6029,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z631,Z4344,(R Z7692 u28 28),Z631⟩,⟨Z1472,(R Z5018 u14 14),Z1472,Z1472⟩,⟨(R u126 Z2390 126),(R Z5522 u100 100),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3351,Z6818,Z3351,Z3351⟩⟩,⟨⟨Z864,(R Z4600 u107 107),Z864,Z864⟩,⟨Z1726,(R Z5120 u84 84),Z1726,Z1726⟩,⟨Z2596,(R Z5617 u107 107),Z2596,Z2596⟩,⟨Z3575,(R Z6982 u28 28),Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3632,Z7060,(R u65 Z21 65)⟩,⟨Z940,Z4703,Z940,Z940⟩,⟨Z1771,(R (R Z5146 u38 38) u84 84),Z1771,Z1771⟩,⟨(R u116 Z2646 116),(R (R Z5653 u38 38) u100 100),(R u116 Z2646 116),(R u116 Z2646 116)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3824,(R Z7251 u28 28),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1127 u94 94),(R (R (R Z4840 u76 76) u100 100) u107 107),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u7 Z1992 7),(R Z5256 u100 100),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R Z2849 u63 63),(R Z5740 u38 38),(R Z2849 u63 63),(R Z2849 u63 63)⟩⟩,⟨⟨(R u1 Z402 1),(R Z4092 u14 14),(R Z7568 u28 28),(R u1 Z402 1)⟩,⟨(R u90 Z1328 90),(R Z4969 u14 14),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨Z2206,(R Z5454 u38 38),Z2206,Z2206⟩,⟨(R u127 (R u121 Z3057 121) 127),Z6718,(R u127 (R u121 Z3057 121) 127),(R u127 (R u121 Z3057 121) 127)⟩⟩,⟨⟨(R u7 Z719 7),Z4438,(R Z7742 u28 28),(R u7 Z719 7)⟩,⟨(R Z1577 u63 63),(R Z5045 u14 14),(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨(R Z2449 u107 107),Z5548,(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3415,Z6857,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3668,Z7120,(R u1 Z38 1)⟩,⟨(R (R Z994 u28 28) u52 52),(R (R Z4745 u14 14) u76 76),(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨Z1825,(R Z5175 u84 84),Z1825,Z1825⟩,⟨(R u116 (R (R Z2715 u84 84) u100 100) 116),(R (R Z5674 u100 100) u107 107),(R u116 (R (R Z2715 u84 84) u100 100) 116),(R u116 (R (R Z2715 u84 84) u100 100) 116)⟩⟩,⟨⟨Z296,Z3859,(R Z7310 u28 28),Z296⟩,⟨(R u71 Z1165 71),(R Z4883 u76 76),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2036,Z5275,Z2036,Z2036⟩,⟨(R u127 Z2869 127),Z5772,(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨(R u90 Z483 90),(R Z4164 u84 84),Z7607,(R u90 Z483 90)⟩,⟨Z1373,(R Z4987 u14 14),Z1373,Z1373⟩,⟨Z2304,(R Z5476 u107 107),Z2304,Z2304⟩,⟨(R u62 Z3192 62),Z6742,(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨(R u80 Z788 80),(R Z4500 u100 100),Z7786,(R u80 Z788 80)⟩,⟨Z1606,(R Z5088 u84 84),Z1606,Z1606⟩,⟨(R u108 (R u80 Z2498 80) 108),Z5578,(R u108 (R u80 Z2498 80) 108),(R u108 (R u80 Z2498 80) 108)⟩,⟨Z3491,Z6889,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3733,Z7157,(R u65 Z70 65)⟩,⟨Z1072,(R (R Z4763 u76 76) u84 84),Z1072,Z1072⟩,⟨Z1919,Z5219,Z1919,Z1919⟩,⟨Z2761,(R Z5695 u100 100),Z2761,Z2761⟩⟩,⟨⟨(R u71 Z324 71),(R Z3895 u76 76),Z7383,(R u71 Z324 71)⟩,⟨Z1201,(R (R Z4918 u14 14) u84 84),Z1201,Z1201⟩,⟨(R Z2081 u100 100),Z5305,(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R Z2928 u128 128),Z5830,(R Z2928 u128 128),(R Z2928 u128 128)⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),Z4238,Z7654,(R (R Z541 u76 76) u107 107)⟩,⟨(R u90 Z1421 90),(R (R Z5005 u14 14) u38 38),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R Z2346 u125 125),Z5501,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3319,Z6795,Z3319,Z3319⟩⟩,⟨⟨(R u1 Z825 1),(R Z4546 u38 38),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1680,(R Z5107 u84 84),Z1680,Z1680⟩,⟨(R u121 Z2551 121),(R Z5601 u38 38),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3524,Z6912,Z3524,Z3524⟩⟩⟩,⟨⟨⟨Z161,Z3782,(R Z7217 u28 28),Z161⟩,⟨Z1100,(R Z4811 u76 76),Z1100,Z1100⟩,⟨Z1965,(R Z5238 u107 107),Z1965,Z1965⟩,⟨(R u126 Z2806 126),(R (R Z5717 u38 38) u107 107),(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4014 u76 76) u107 107),Z7516,(R u7 Z344 7)⟩,⟨(R Z1233 u84 84),(R Z4952 u14 14),(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨Z2161,Z5433,Z2161,Z2161⟩,⟨(R u121 Z2963 121),(R Z6195 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z644,Z4356,Z7699,Z644⟩,⟨Z1487,(R (R Z5024 u14 14) u107 107),Z1487,Z1487⟩,⟨Z2396,(R Z5526 u100 100),Z2396,Z2396⟩,⟨Z3357,Z6823,Z3357,Z3357⟩⟩,⟨⟨(R Z888 u26 26),(R Z4612 u107 107),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z1743,(R (R (R Z5127 u38 38) u84 84) u100 100),Z1743,Z1743⟩,⟨Z2605,Z5626,Z2605,Z2605⟩,⟨Z3593,(R Z6995 u28 28),Z3593,Z3593⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3609,Z7010,(R u1 Z6 1)⟩,⟨(R u90 Z908 90),Z4638,(R u90 Z908 90),(R u90 Z908 90)⟩,⟨Z1757,(R (R Z5132 u84 84) u100 100),Z1757,Z1757⟩,⟨Z2631,Z5633,Z2631,Z2631⟩⟩,⟨⟨Z166,Z3789,(R Z7228 u28 28),Z166⟩,⟨Z1106,(R Z4819 u76 76),Z1106,Z1106⟩,⟨Z1972,Z5244,Z1972,Z1972⟩,⟨(R u126 Z2815 126),(R Z5725 u38 38),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u80 (R u71 Z365 71) 80),(R Z4038 u76 76),(R Z7525 u28 28),(R u80 (R u71 Z365 71) 80)⟩,⟨(R u121 (R u90 Z1268 90) 121),(R (R Z4957 u14 14) u107 107),(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨Z2167,Z5439,Z2167,Z2167⟩,⟨Z3018,Z6271,Z3018,Z3018⟩⟩,⟨⟨Z651,(R Z4388 u107 107),Z7713,Z651⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z5030 u14 14),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨Z2412,(R Z5532 u38 38),Z2412,Z2412⟩,⟨Z3376,Z6834,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3644,Z7088,(R u65 Z27 65)⟩,⟨Z961,Z4716,Z961,Z961⟩,⟨Z1787,(R Z5155 u84 84),Z1787,Z1787⟩,⟨Z2652,(R (R Z5658 u38 38) u100 100),Z2652,Z2652⟩⟩,⟨⟨(R (R Z269 u14 14) u38 38),Z3829,Z7259,(R (R Z269 u14 14) u38 38)⟩,⟨(R u7 Z1137 7),(R (R Z4846 u76 76) u100 100),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u71 Z2007 71),(R Z5263 u38 38),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2854,(R Z5750 u38 38),Z2854,Z2854⟩⟩,⟨⟨(R u65 Z424 65),(R Z4112 u14 14),Z7587,(R u65 Z424 65)⟩,⟨(R (R (R u90 Z1340 90) u94 94) u122 122),(R Z4975 u14 14),(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R (R u90 Z1340 90) u94 94) u122 122)⟩,⟨(R Z2212 u44 44),(R Z5460 u38 38),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R (R (R Z3094 u28 28) u44 44) u64 64),Z6723,(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z3094 u28 28) u44 44) u64 64)⟩⟩,⟨⟨(R u80 (R u71 Z733 71) 80),(R (R Z4470 u38 38) u100 100),(R Z7749 u28 28),(R u80 (R u71 Z733 71) 80)⟩,⟨Z1584,(R Z5054 u14 14),Z1584,Z1584⟩,⟨(R (R (R Z2479 u16 16) u44 44) u64 64),Z5562,(R (R (R Z2479 u16 16) u44 44) u64 64),(R (R (R Z2479 u16 16) u44 44) u64 64)⟩,⟨Z3427,Z6864,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3694,(R Z7131 u28 28),(R u1 Z43 1)⟩,⟨Z1032,(R (R Z4751 u76 76) u84 84),Z1032,Z1032⟩,⟨(R Z1893 u38 38),(R Z5190 u84 84),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2735,(R Z5680 u100 100),Z2735,Z2735⟩⟩,⟨⟨(R u7 Z308 7),Z3864,Z7332,(R u7 Z308 7)⟩,⟨(R u71 Z1174 71),(R Z4901 u76 76),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2054 u38 38),Z5288,(R Z2054 u38 38),(R Z2054 u38 38)⟩,⟨(R (R Z2900 u52 52) u64 64),Z5784,(R (R Z2900 u52 52) u64 64),(R (R Z2900 u52 52) u64 64)⟩⟩,⟨⟨Z493,(R Z4184 u84 84),Z7620,Z493⟩,⟨Z1378,(R (R (R Z4993 u14 14) u100 100) u107 107),Z1378,Z1378⟩,⟨Z2320,Z5484,Z2320,Z2320⟩,⟨(R u127 Z3254 127),Z6751,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u80 Z804 80),(R Z4516 u38 38),Z7809,(R u80 Z804 80)⟩,⟨(R (R (R Z1632 u16 16) u28 28) u64 64),(R Z5094 u84 84),(R (R (R Z1632 u16 16) u28 28) u64 64),(R (R (R Z1632 u16 16) u28 28) u64 64)⟩,⟨(R u57 Z2518 57),(R Z5588 u100 100),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3505,Z6894,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3754,Z7176,(R u7 (R u1 Z100 1) 7)⟩,⟨Z1077,(R (R Z4772 u76 76) u100 100),Z1077,Z1077⟩,⟨Z1952,Z5225,Z1952,Z1952⟩,⟨(R Z2770 u125 125),(R Z5702 u100 100),(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z3974 u14 14) u76 76),(R Z7491 u28 28),(R u71 Z329 71)⟩,⟨Z1210,(R (R Z4925 u14 14) u100 100),Z1210,Z1210⟩,⟨(R u57 Z2095 57),(R Z5419 u100 100),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2942 57),Z5847,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨Z599,Z4316,Z7673,Z599⟩,⟨Z1447,(R (R Z5010 u14 14) u38 38),Z1447,Z1447⟩,⟨(R u62 Z2360 62),(R Z5512 u107 107),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3326,Z6801,Z3326,Z3326⟩⟩,⟨⟨(R u65 Z847 65),Z4571,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u65 Z1698 65),(R Z5112 u84 84),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2584 u52 52),Z5609,(R Z2584 u52 52),(R Z2584 u52 52)⟩,⟨Z3534,(R Z6949 u28 28),Z3534,Z3534⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3614,Z7022,(R u1 Z14 1)⟩,⟨Z919,Z4668,Z919,Z919⟩,⟨(R Z1761 u100 100),(R (R Z5138 u38 38) u84 84),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R Z2635 u52 52),Z5639,(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨(R (R (R Z192 u76 76) u84 84) u100 100),Z3805,Z7240,(R (R (R Z192 u76 76) u84 84) u100 100)⟩,⟨Z1114,(R (R Z4826 u76 76) u100 100),Z1114,Z1114⟩,⟨Z1976,(R (R Z5249 u100 100) u107 107),Z1976,Z1976⟩,⟨Z2825,(R Z5729 u38 38),Z2825,Z2825⟩⟩,⟨⟨(R u80 (R u71 Z369 71) 80),(R Z4064 u14 14),Z7539,(R u80 (R u71 Z369 71) 80)⟩,⟨(R u121 Z1276 121),(R Z4961 u14 14),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u108 Z2175 108),(R (R Z5445 u100 100) u107 107),(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R u57 Z3032 57),(R Z6493 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u80 Z689 80),Z4403,Z7722,(R u80 Z689 80)⟩,⟨(R u62 Z1515 62),(R Z5034 u14 14),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R Z2427 u63 63),(R Z5538 u38 38),(R Z2427 u63 63),(R Z2427 u63 63)⟩,⟨Z3384,(R Z6842 u28 28),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3651,Z7099,(R u65 Z31 65)⟩,⟨(R Z968 u84 84),(R (R Z4734 u14 14) u76 76),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R (R Z1813 u100 100) u107 107),(R (R Z5162 u84 84) u107 107),(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨Z2665,(R (R Z5663 u100 100) u107 107),Z2665,Z2665⟩⟩,⟨⟨Z288,Z3835,Z7272,Z288⟩,⟨(R u7 Z1145 7),(R (R Z4852 u38 38) u76 76),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u71 Z2016 71),(R Z5268 u107 107),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u127 Z2860 127),Z5761,(R u127 Z2860 127),(R u127 Z2860 127)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4136 u84 84),(R Z7591 u28 28),(R u65 Z431 65)⟩,⟨Z1358,(R (R Z4980 u14 14) u38 38),Z1358,Z1358⟩,⟨(R u108 (R (R (R Z2290 u76 76) u100 100) u107 107) 108),Z5466,(R u108 (R (R (R Z2290 u76 76) u100 100) u107 107) 108),(R u108 (R (R (R Z2290 u76 76) u100 100) u107 107) 108)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z6731,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z4478 u100 100) u107 107),(R Z7756 u28 28),(R u71 Z742 71)⟩,⟨(R u127 Z1589 127),(R (R Z5061 u84 84) u100 100),(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨(R u80 Z2484 80),Z5567,(R u80 Z2484 80),(R u80 Z2484 80)⟩,⟨Z3441,Z6871,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3712,Z7145,(R u65 Z63 65)⟩,⟨Z1049,(R (R (R Z4756 u76 76) u84 84) u100 100),Z1049,Z1049⟩,⟨Z1899,(R Z5211 u38 38),Z1899,Z1899⟩,⟨Z2743,(R Z5684 u100 100),Z2743,Z2743⟩⟩,⟨⟨(R u7 Z315 7),Z3874,Z7347,(R u7 Z315 7)⟩,⟨Z1189,(R (R Z4908 u14 14) u84 84),Z1189,Z1189⟩,⟨Z2070,Z5293,Z2070,Z2070⟩,⟨(R u116 Z2910 116),(R Z5799 u107 107),(R u116 Z2910 116),(R u116 Z2910 116)⟩⟩,⟨⟨Z503,(R Z4212 u38 38),Z7637,Z503⟩,⟨Z1386,(R (R Z4997 u14 14) u100 100),Z1386,Z1386⟩,⟨Z2332,Z5489,Z2332,Z2332⟩,⟨(R (R u127 (R Z3258 u125 125) 127) u128 128),Z6757,(R (R u127 (R Z3258 u125 125) 127) u128 128),(R (R u127 (R Z3258 u125 125) 127) u128 128)⟩⟩,⟨⟨(R u80 Z808 80),(R Z4524 u38 38),Z7826,(R u80 Z808 80)⟩,⟨(R u80 Z1649 80),(R Z5098 u84 84),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u121 Z2538 121),(R Z5592 u100 100),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3510,Z6900,Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3760,Z7202,(R u71 (R u65 Z126 65) 71)⟩,⟨Z1081,(R Z4779 u76 76),Z1081,Z1081⟩,⟨Z1956,Z5229,Z1956,Z1956⟩,⟨(R u62 Z2777 62),(R Z5709 u38 38),(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u71 Z333 71),(R Z3982 u76 76),Z7501,(R u71 Z333 71)⟩,⟨Z1223,(R Z4929 u14 14),Z1223,Z1223⟩,⟨(R u121 Z2126 121),Z5424,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z2947 57),Z5869,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z625,Z4332,(R Z7689 u28 28),Z625⟩,⟨Z1469,(R Z5015 u14 14),Z1469,Z1469⟩,⟨(R u126 Z2384 126),Z5517,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3337,Z6811,Z3337,Z3337⟩⟩,⟨⟨(R u65 Z854 65),(R Z4590 u107 107),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u65 Z1704 65),(R Z5117 u84 84),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u116 Z2589 116),Z5613,(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨Z3550,Z6964,Z3550,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3619,Z7046,(R u1 Z18 1)⟩,⟨Z932,Z4695,Z932,Z932⟩,⟨Z1766,(R (R Z5142 u38 38) u84 84),Z1766,Z1766⟩,⟨(R u116 Z2643 116),Z5647,(R u116 Z2643 116),(R u116 Z2643 116)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3818,Z7247,(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1123 u94 94),(R Z4835 u76 76),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u7 Z1986 7),(R Z5253 u100 100),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2838,(R Z5734 u38 38),Z2838,Z2838⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4080 u14 14) u38 38),Z7556,(R u1 Z392 1)⟩,⟨(R u90 Z1316 90),(R Z4966 u14 14),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨Z2200,(R Z5450 u100 100),Z2200,Z2200⟩,⟨(R u121 Z3046 121),Z6713,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R Z703 u94 94),Z4416,(R Z7736 u28 28),(R Z703 u94 94)⟩,⟨Z1564,(R Z5039 u14 14),Z1564,Z1564⟩,⟨(R u127 Z2437 127),Z5544,(R u127 Z2437 127),(R u127 Z2437 127)⟩,⟨Z3390,Z6849,Z3390,Z3390⟩⟩⟩,⟨⟨⟨Z35,Z3663,Z7107,Z35⟩,⟨Z976,(R (R (R Z4740 u14 14) u38 38) u76 76),Z976,Z976⟩,⟨(R Z1817 u107 107),(R Z5172 u84 84),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u116 Z2703 116),(R Z5668 u100 100),(R u116 Z2703 116),(R u116 Z2703 116)⟩⟩,⟨⟨Z293,Z3841,Z7282,Z293⟩,⟨(R u71 Z1158 71),(R Z4861 u76 76),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u71 Z2022 71),Z5272,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u127 Z2865 127),Z5769,(R u127 Z2865 127),(R u127 Z2865 127)⟩⟩,⟨⟨(R Z462 u14 14),(R Z4152 u84 84),Z7598,(R Z462 u14 14)⟩,⟨Z1368,(R Z4984 u14 14),Z1368,Z1368⟩,⟨(R u108 (R (R Z2294 u76 76) u100 100) 108),Z5470,(R u108 (R (R Z2294 u76 76) u100 100) 108),(R u108 (R (R Z2294 u76 76) u100 100) 108)⟩,⟨(R u62 Z3182 62),Z6739,(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨(R u71 Z749 71),(R Z4492 u100 100),Z7776,(R u71 Z749 71)⟩,⟨(R u127 Z1597 127),(R Z5066 u84 84),(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨(R u108 Z2491 108),Z5573,(R u108 Z2491 108),(R u108 Z2491 108)⟩,⟨Z3447,Z6885,Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3718,Z7152,(R u65 Z67 65)⟩,⟨Z1064,(R (R Z4760 u76 76) u84 84),Z1064,Z1064⟩,⟨Z1905,Z5215,Z1905,Z1905⟩,⟨Z2755,(R Z5689 u100 100),Z2755,Z2755⟩⟩,⟨⟨(R u71 Z320 71),Z3878,Z7364,(R u71 Z320 71)⟩,⟨Z1197,(R (R (R Z4912 u14 14) u84 84) u107 107),Z1197,Z1197⟩,⟨(R Z2077 u100 100),Z5300,(R Z2077 u100 100),(R Z2077 u100 100)⟩,⟨(R u116 Z2917 116),Z5818,(R u116 Z2917 116),(R u116 Z2917 116)⟩⟩,⟨⟨Z518,Z4224,(R Z7647 u28 28),Z518⟩,⟨Z1391,(R (R Z5002 u14 14) u38 38),Z1391,Z1391⟩,⟨(R Z2342 u125 125),Z5495,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨(R u127 (R Z3263 u125 125) 127),Z6772,(R u127 (R Z3263 u125 125) 127),(R u127 (R Z3263 u125 125) 127)⟩⟩,⟨⟨(R u1 Z814 1),(R Z4535 u38 38),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u1 Z1666 1),(R (R Z5104 u38 38) u84 84),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 Z2547 121),(R Z5596 u100 100),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3519,(R Z6907 u28 28),Z3519,Z3519⟩⟩⟩,⟨⟨⟨Z158,Z3776,Z7208,Z158⟩,⟨Z1087,(R Z4800 u76 76),Z1087,Z1087⟩,⟨Z1961,(R Z5235 u100 100),Z1961,Z1961⟩,⟨(R u62 Z2790 62),(R Z5713 u38 38),(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4008 u38 38) u76 76),(R Z7512 u28 28),(R u7 Z338 7)⟩,⟨(R Z1230 u84 84),(R Z4933 u14 14),(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨Z2141,Z5429,Z2141,Z2141⟩,⟨(R u121 Z2957 121),Z6031,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z632,Z4348,(R Z7694 u28 28),Z632⟩,⟨Z1473,(R Z5019 u14 14),Z1473,Z1473⟩,⟨(R u126 Z2391 126),(R (R Z5523 u100 100) u107 107),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3352,(R Z6819 u28 28),Z3352,Z3352⟩⟩,⟨⟨Z877,(R Z4603 u107 107),Z877,Z877⟩,⟨(R Z1734 u38 38),(R Z5123 u84 84),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u116 Z2598 116),(R Z5618 u107 107),(R u116 Z2598 116),(R u116 Z2598 116)⟩,⟨Z3579,Z6983,Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3633,Z7061,(R u65 Z22 65)⟩,⟨Z941,Z4704,Z941,Z941⟩,⟨Z1773,(R Z5149 u84 84),Z1773,Z1773⟩,⟨(R u116 Z2647 116),(R (R (R Z5654 u38 38) u100 100) u107 107),(R u116 Z2647 116),(R u116 Z2647 116)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3825,(R Z7252 u28 28),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1128 u94 94),(R (R Z4842 u76 76) u100 100),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u7 Z1993 7),(R Z5258 u38 38),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R Z2850 u63 63),(R Z5741 u38 38),(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4096 u14 14),Z7572,(R u65 Z415 65)⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R Z4970 u14 14) u107 107),(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨Z2207,(R (R Z5455 u38 38) u107 107),Z2207,Z2207⟩,⟨(R u121 Z3059 121),Z6719,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u7 Z720 7),Z4444,(R Z7743 u28 28),(R u7 Z720 7)⟩,⟨(R Z1578 u63 63),(R Z5048 u14 14),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨Z2454,Z5549,Z2454,Z2454⟩,⟨Z3417,Z6858,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3670,Z7121,(R u1 Z39 1)⟩,⟨(R (R Z996 u28 28) u52 52),(R (R Z4746 u14 14) u76 76),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨Z1831,(R Z5179 u84 84),Z1831,Z1831⟩,⟨(R u116 (R (R Z2716 u84 84) u100 100) 116),(R (R Z5675 u100 100) u107 107),(R u116 (R (R Z2716 u84 84) u100 100) 116),(R u116 (R (R Z2716 u84 84) u100 100) 116)⟩⟩,⟨⟨Z298,Z3860,Z7314,Z298⟩,⟨(R u71 Z1167 71),(R Z4885 u76 76),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2047,(R Z5277 u107 107),Z2047,Z2047⟩,⟨Z2874,Z5775,Z2874,Z2874⟩⟩,⟨⟨Z484,(R Z4171 u84 84),Z7612,Z484⟩,⟨Z1374,(R Z4988 u14 14),Z1374,Z1374⟩,⟨Z2306,(R Z5478 u107 107),Z2306,Z2306⟩,⟨(R u62 Z3193 62),Z6743,(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨(R u80 Z794 80),(R Z4502 u100 100),Z7797,(R u80 Z794 80)⟩,⟨(R (R Z1628 u28 28) u64 64),(R Z5089 u84 84),(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨Z2507,Z5581,Z2507,Z2507⟩,⟨Z3498,Z6890,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3735,Z7158,(R u65 Z71 65)⟩,⟨Z1073,(R (R Z4764 u76 76) u84 84),Z1073,Z1073⟩,⟨Z1920,Z5220,Z1920,Z1920⟩,⟨Z2764,(R Z5696 u100 100),Z2764,Z2764⟩⟩,⟨⟨(R u71 Z325 71),(R Z3903 u84 84),Z7385,(R u71 Z325 71)⟩,⟨Z1203,(R (R Z4919 u14 14) u84 84),Z1203,Z1203⟩,⟨(R Z2082 u100 100),Z5307,(R Z2082 u100 100),(R Z2082 u100 100)⟩,⟨(R u57 Z2934 57),Z5832,(R u57 Z2934 57),(R u57 Z2934 57)⟩⟩,⟨⟨(R (R Z544 u76 76) u107 107),Z4240,Z7660,(R (R Z544 u76 76) u107 107)⟩,⟨(R u90 Z1424 90),(R (R Z5006 u14 14) u38 38),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R Z2347 u125 125),Z5503,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3321,(R Z6796 u28 28),Z3321,Z3321⟩⟩,⟨⟨(R u1 Z827 1),(R Z4548 u38 38),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u65 Z1689 65),(R Z5108 u84 84),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2556,(R Z5602 u38 38),Z2556,Z2556⟩,⟨Z3525,Z6918,Z3525,Z3525⟩⟩⟩,⟨⟨⟨Z162,Z3783,Z7220,Z162⟩,⟨Z1101,(R (R Z4814 u76 76) u100 100),Z1101,Z1101⟩,⟨Z1966,Z5239,Z1966,Z1966⟩,⟨(R u126 Z2807 126),(R (R Z5718 u38 38) u107 107),(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4022 u76 76),Z7517,(R u71 Z361 71)⟩,⟨(R Z1234 u84 84),(R Z4953 u14 14),(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨(R Z2162 u44 44),(R Z5434 u107 107),(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z6203,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨Z646,(R Z4374 u100 100),Z7705,Z646⟩,⟨Z1490,(R (R Z5025 u14 14) u107 107),Z1490,Z1490⟩,⟨Z2401,(R Z5527 u100 100),Z2401,Z2401⟩,⟨Z3359,(R Z6829 u28 28),Z3359,Z3359⟩⟩,⟨⟨(R u90 Z895 90),(R Z4614 u107 107),(R u90 Z895 90),(R u90 Z895 90)⟩,⟨Z1744,(R (R Z5128 u84 84) u100 100),Z1744,Z1744⟩,⟨(R Z2611 u122 122),Z5628,(R Z2611 u122 122),(R Z2611 u122 122)⟩,⟨Z3594,(R Z6996 u28 28),Z3594,Z3594⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3610,Z7011,(R u1 Z7 1)⟩,⟨(R u90 Z910 90),Z4644,(R u90 Z910 90),(R u90 Z910 90)⟩,⟨Z1758,(R (R Z5134 u84 84) u100 100),Z1758,Z1758⟩,⟨Z2632,Z5634,Z2632,Z2632⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),Z3792,Z7231,(R (R Z188 u76 76) u84 84)⟩,⟨Z1108,(R Z4821 u76 76),Z1108,Z1108⟩,⟨Z1973,Z5245,Z1973,Z1973⟩,⟨(R u126 Z2816 126),(R Z5726 u38 38),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4042 u76 76),(R Z7526 u28 28),(R u71 Z366 71)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R Z4958 u14 14),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨Z2169,Z5441,Z2169,Z2169⟩,⟨(R u57 Z3020 57),Z6405,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u80 Z679 80),Z4392,Z7715,(R u80 Z679 80)⟩,⟨(R Z1499 u125 125),(R Z5031 u14 14),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2423,(R (R Z5533 u38 38) u107 107),Z2423,Z2423⟩,⟨Z3378,(R Z6839 u28 28),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3645,Z7089,(R u65 Z28 65)⟩,⟨(R Z964 u84 84),Z4722,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1788,(R (R Z5158 u84 84) u107 107),Z1788,Z1788⟩,⟨Z2656,(R (R Z5659 u38 38) u100 100),Z2656,Z2656⟩⟩,⟨⟨(R Z270 u38 38),Z3830,Z7265,(R Z270 u38 38)⟩,⟨(R u7 Z1139 7),(R (R Z4847 u76 76) u100 100),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2010 71),(R Z5264 u38 38),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z2855,(R Z5754 u107 107),Z2855,Z2855⟩⟩,⟨⟨(R u65 Z427 65),(R Z4116 u14 14),(R Z7588 u28 28),(R u65 Z427 65)⟩,⟨Z1341,(R Z4976 u14 14),Z1341,Z1341⟩,⟨(R Z2213 u44 44),(R Z5461 u38 38),(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64),Z6724,(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64)⟩⟩,⟨⟨(R u80 (R u71 Z736 71) 80),(R (R Z4472 u38 38) u100 100),(R Z7751 u28 28),(R u80 (R u71 Z736 71) 80)⟩,⟨Z1585,(R Z5058 u84 84),Z1585,Z1585⟩,⟨(R (R (R Z2480 u16 16) u44 44) u64 64),Z5563,(R (R (R Z2480 u16 16) u44 44) u64 64),(R (R (R Z2480 u16 16) u44 44) u64 64)⟩,⟨Z3428,Z6866,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3696,(R Z7132 u28 28),(R u1 Z44 1)⟩,⟨Z1044,(R (R Z4753 u76 76) u84 84),Z1044,Z1044⟩,⟨(R Z1894 u38 38),Z5208,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2738,(R Z5681 u100 100),Z2738,Z2738⟩⟩,⟨⟨(R u7 Z309 7),Z3866,(R Z7333 u28 28),(R u7 Z309 7)⟩,⟨(R u71 Z1175 71),(R (R Z4904 u14 14) u84 84),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2055,Z5289,Z2055,Z2055⟩,⟨(R (R Z2904 u52 52) u64 64),Z5786,(R (R Z2904 u52 52) u64 64),(R (R Z2904 u52 52) u64 64)⟩⟩,⟨⟨Z496,Z4196,Z7622,Z496⟩,⟨Z1379,(R (R Z4994 u14 14) u100 100),Z1379,Z1379⟩,⟨Z2321,Z5485,Z2321,Z2321⟩,⟨(R u127 Z3255 127),Z6753,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u80 (R Z805 u76 76) 80),(R (R Z4518 u38 38) u107 107),Z7818,(R u80 (R Z805 u76 76) 80)⟩,⟨Z1637,(R Z5095 u84 84),Z1637,Z1637⟩,⟨(R u57 Z2521 57),(R (R Z5589 u100 100) u107 107),(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3506,Z6895,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3756,(R Z7178 u28 28),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1078,(R Z4774 u76 76),Z1078,Z1078⟩,⟨Z1953,(R Z5226 u107 107),Z1953,Z1953⟩,⟨(R Z2771 u125 125),(R Z5703 u100 100),(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z3976 u14 14) u76 76),Z7492,(R u71 Z330 71)⟩,⟨Z1212,(R (R Z4926 u14 14) u38 38),Z1212,Z1212⟩,⟨(R u121 Z2115 121),(R Z5420 u38 38),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u57 Z2943 57),Z5857,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨Z615,Z4320,Z7675,Z615⟩,⟨Z1458,(R (R Z5012 u14 14) u107 107),Z1458,Z1458⟩,⟨(R u126 Z2377 126),Z5513,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3328,Z6806,Z3328,Z3328⟩⟩,⟨⟨(R u65 Z849 65),Z4574,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u65 Z1700 65),(R Z5113 u84 84),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2585,Z5610,Z2585,Z2585⟩,⟨Z3545,Z6950,Z3545,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3615,Z7024,(R u1 Z15 1)⟩,⟨Z921,Z4675,Z921,Z921⟩,⟨(R Z1762 u100 100),(R (R (R Z5139 u38 38) u84 84) u107 107),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R Z2637 u52 52),Z5640,(R Z2637 u52 52),(R Z2637 u52 52)⟩⟩,⟨⟨Z194,Z3806,Z7241,Z194⟩,⟨Z1115,(R Z4828 u76 76),Z1115,Z1115⟩,⟨Z1977,(R Z5250 u100 100),Z1977,Z1977⟩,⟨Z2826,(R Z5730 u38 38),Z2826,Z2826⟩⟩,⟨⟨(R u71 Z370 71),(R Z4068 u14 14),Z7541,(R u71 Z370 71)⟩,⟨(R u121 Z1277 121),(R Z4962 u14 14),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u108 Z2177 108),(R Z5446 u100 100),(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u57 Z3033 57),(R Z6495 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u80 Z691 80),Z4404,(R Z7733 u28 28),(R u80 Z691 80)⟩,⟨Z1553,(R Z5036 u14 14),Z1553,Z1553⟩,⟨Z2429,(R Z5540 u38 38),Z2429,Z2429⟩,⟨Z3385,(R Z6843 u28 28),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3656,Z7100,(R u65 Z32 65)⟩,⟨Z969,(R (R Z4737 u14 14) u76 76),Z969,Z969⟩,⟨(R Z1814 u100 100),(R Z5165 u84 84),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u116 Z2693 116),(R Z5664 u100 100),(R u116 Z2693 116),(R u116 Z2693 116)⟩⟩,⟨⟨Z289,Z3837,Z7273,Z289⟩,⟨(R u7 Z1146 7),(R (R Z4853 u38 38) u76 76),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u71 Z2018 71),Z5269,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u127 Z2862 127),Z5764,(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩,⟨⟨Z436,(R Z4140 u84 84),(R Z7592 u28 28),Z436⟩,⟨(R Z1363 u28 28),(R Z4981 u14 14),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u108 (R (R Z2291 u76 76) u107 107) 108),Z5467,(R u108 (R (R Z2291 u76 76) u107 107) 108),(R u108 (R (R Z2291 u76 76) u107 107) 108)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z6735,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u71 Z745 71),(R Z4482 u100 100),(R Z7758 u28 28),(R u71 Z745 71)⟩,⟨(R u127 Z1592 127),(R (R Z5062 u38 38) u84 84),(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨(R u108 Z2485 108),Z5568,(R u108 Z2485 108),(R u108 Z2485 108)⟩,⟨Z3443,Z6873,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3713,Z7146,(R u65 Z64 65)⟩,⟨Z1053,(R (R (R Z4757 u38 38) u76 76) u84 84),Z1053,Z1053⟩,⟨Z1900,Z5212,Z1900,Z1900⟩,⟨Z2744,(R Z5685 u100 100),Z2744,Z2744⟩⟩,⟨⟨(R u7 Z317 7),Z3875,(R Z7356 u28 28),(R u7 Z317 7)⟩,⟨Z1193,(R (R (R Z4909 u14 14) u84 84) u100 100),Z1193,Z1193⟩,⟨Z2071,Z5294,Z2071,Z2071⟩,⟨(R u116 Z2911 116),(R Z5808 u107 107),(R u116 Z2911 116),(R u116 Z2911 116)⟩⟩,⟨⟨Z512,Z4216,(R Z7644 u28 28),Z512⟩,⟨Z1388,(R (R Z4998 u14 14) u100 100),Z1388,Z1388⟩,⟨Z2334,Z5490,Z2334,Z2334⟩,⟨(R (R u127 (R Z3259 u125 125) 127) u128 128),Z6758,(R (R u127 (R Z3259 u125 125) 127) u128 128),(R (R u127 (R Z3259 u125 125) 127) u128 128)⟩⟩,⟨⟨(R u80 (R Z809 u76 76) 80),(R Z4528 u38 38),Z7834,(R u80 (R Z809 u76 76) 80)⟩,⟨(R (R Z1654 u94 94) u128 128),(R Z5099 u84 84),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R u121 Z2541 121),(R Z5593 u100 100),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3512,Z6903,Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3762,Z7203,(R u71 (R u65 Z127 65) 71)⟩,⟨Z1082,(R Z4780 u76 76),Z1082,Z1082⟩,⟨Z1957,Z5231,Z1957,Z1957⟩,⟨(R u62 Z2781 62),(R Z5710 u38 38),(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨Z334,(R Z3998 u76 76),Z7503,Z334⟩,⟨Z1224,(R Z4930 u14 14),Z1224,Z1224⟩,⟨(R u121 Z2128 121),Z5425,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z2948 57),Z6001,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z628,(R Z4336 u107 107),(R Z7690 u28 28),Z628⟩,⟨Z1470,(R Z5016 u14 14),Z1470,Z1470⟩,⟨(R u126 Z2386 126),Z5519,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3339,Z6812,Z3339,Z3339⟩⟩,⟨⟨(R u65 Z856 65),(R Z4592 u107 107),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1706,(R (R Z5118 u84 84) u107 107),Z1706,Z1706⟩,⟨(R u116 Z2590 116),Z5614,(R u116 Z2590 116),(R u116 Z2590 116)⟩,⟨Z3572,Z6965,Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3620,Z7047,(R u65 Z19 65)⟩,⟨Z935,Z4699,Z935,Z935⟩,⟨Z1768,(R (R Z5144 u38 38) u84 84),Z1768,Z1768⟩,⟨(R u116 Z2644 116),Z5648,(R u116 Z2644 116),(R u116 Z2644 116)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3822,(R Z7249 u28 28),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1124 u94 94),(R Z4836 u76 76),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u7 Z1987 7),(R Z5254 u100 100),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R Z2847 u63 63),(R Z5735 u38 38),(R Z2847 u63 63),(R Z2847 u63 63)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4084 u14 14),Z7558,(R u1 Z398 1)⟩,⟨(R u90 Z1317 90),(R (R Z4967 u14 14) u100 100),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2202,(R Z5451 u100 100),Z2202,Z2202⟩,⟨(R u121 Z3048 121),Z6714,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z705,(R Z4422 u100 100),(R Z7738 u28 28),Z705⟩,⟨Z1565,(R Z5040 u14 14),Z1565,Z1565⟩,⟨(R u127 Z2441 127),Z5545,(R u127 Z2441 127),(R u127 Z2441 127)⟩,⟨Z3412,Z6850,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3665,Z7110,(R u1 Z36 1)⟩,⟨Z982,(R (R (R Z4742 u14 14) u76 76) u107 107),Z982,Z982⟩,⟨Z1819,(R Z5173 u84 84),Z1819,Z1819⟩,⟨(R u116 (R Z2713 u100 100) 116),(R Z5669 u100 100),(R u116 (R Z2713 u100 100) 116),(R u116 (R Z2713 u100 100) 116)⟩⟩,⟨⟨Z294,Z3854,Z7308,Z294⟩,⟨(R u71 Z1161 71),(R Z4864 u76 76),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u71 Z2023 71),Z5273,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u127 Z2866 127),Z5770,(R u127 Z2866 127),(R u127 Z2866 127)⟩⟩,⟨⟨(R u90 Z472 90),(R (R Z4154 u84 84) u107 107),Z7599,(R u90 Z472 90)⟩,⟨Z1369,(R Z4985 u14 14),Z1369,Z1369⟩,⟨Z2295,Z5471,Z2295,Z2295⟩,⟨(R u62 Z3183 62),Z6740,(R u62 Z3183 62),(R u62 Z3183 62)⟩⟩,⟨⟨(R u71 Z751 71),(R Z4494 u100 100),Z7782,(R u71 Z751 71)⟩,⟨(R u127 Z1598 127),(R Z5069 u84 84),(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨(R u108 (R u80 Z2493 80) 108),Z5574,(R u108 (R u80 Z2493 80) 108),(R u108 (R u80 Z2493 80) 108)⟩,⟨Z3449,Z6887,Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3719,Z7153,(R u65 Z68 65)⟩,⟨Z1067,(R (R Z4761 u76 76) u84 84),Z1067,Z1067⟩,⟨Z1911,Z5216,Z1911,Z1911⟩,⟨Z2757,(R Z5693 u100 100),Z2757,Z2757⟩⟩,⟨⟨(R u71 Z321 71),Z3879,Z7371,(R u71 Z321 71)⟩,⟨Z1198,(R (R Z4914 u14 14) u84 84),Z1198,Z1198⟩,⟨(R Z2078 u100 100),Z5301,(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨Z2920,Z5819,Z2920,Z2920⟩⟩,⟨⟨Z519,Z4228,(R Z7649 u28 28),Z519⟩,⟨Z1392,(R (R (R Z5003 u14 14) u38 38) u107 107),Z1392,Z1392⟩,⟨(R Z2344 u125 125),Z5496,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3317,Z6773,Z3317,Z3317⟩⟩,⟨⟨(R u1 Z817 1),(R Z4540 u38 38),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u1 Z1669 1),(R Z5105 u84 84),(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨(R u121 Z2548 121),(R Z5598 u38 38),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3521,Z6910,Z3521,Z3521⟩⟩⟩,⟨⟨⟨Z159,Z3778,Z7209,Z159⟩,⟨Z1088,(R (R Z4801 u76 76) u100 100),Z1088,Z1088⟩,⟨Z1962,(R Z5236 u38 38),Z1962,Z1962⟩,⟨(R u126 Z2800 126),(R Z5714 u38 38),(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4010 u76 76),Z7513,(R u7 Z340 7)⟩,⟨(R Z1231 u84 84),(R Z4934 u14 14),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨(R Z2157 u44 44),(R Z5431 u100 100),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u121 Z2961 121),Z6149,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z635,Z4350,(R Z7696 u28 28),Z635⟩,⟨Z1484,(R (R Z5021 u14 14) u107 107),Z1484,Z1484⟩,⟨(R u126 Z2393 126),(R Z5524 u100 100),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3353,Z6821,Z3353,Z3353⟩⟩,⟨⟨Z883,(R Z4604 u107 107),Z883,Z883⟩,⟨(R Z1735 u38 38),(R Z5124 u84 84),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u116 Z2599 116),(R Z5623 u107 107),(R u116 Z2599 116),(R u116 Z2599 116)⟩,⟨Z3589,Z6986,Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3635,Z7062,(R u65 Z23 65)⟩,⟨Z942,Z4710,Z942,Z942⟩,⟨Z1776,(R Z5150 u84 84),Z1776,Z1776⟩,⟨(R u116 Z2648 116),(R (R Z5655 u38 38) u100 100),(R u116 Z2648 116),(R u116 Z2648 116)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3826,(R Z7254 u28 28),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1129,(R (R Z4843 u76 76) u100 100),Z1129,Z1129⟩,⟨(R u7 Z1995 7),(R Z5260 u38 38),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R Z2851 u63 63),(R Z5745 u38 38),(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4100 u14 14),(R Z7578 u28 28),(R u65 Z418 65)⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),(R Z4971 u14 14),(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨Z2208,(R Z5456 u38 38),Z2208,Z2208⟩,⟨Z3071,Z6720,Z3071,Z3071⟩⟩,⟨⟨(R u7 Z722 7),Z4451,(R Z7745 u28 28),(R u7 Z722 7)⟩,⟨(R Z1579 u63 63),(R Z5049 u14 14),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R (R Z2475 u44 44) u64 64),(R Z5551 u107 107),(R (R Z2475 u44 44) u64 64),(R (R Z2475 u44 44) u64 64)⟩,⟨Z3422,Z6860,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3689,Z7122,(R u1 Z40 1)⟩,⟨Z1023,(R (R Z4747 u14 14) u76 76),Z1023,Z1023⟩,⟨(R (R Z1842 u44 44) u52 52),(R Z5184 u84 84),(R (R Z1842 u44 44) u52 52),(R (R Z1842 u44 44) u52 52)⟩,⟨(R u116 (R (R Z2717 u84 84) u100 100) 116),(R (R Z5676 u100 100) u107 107),(R u116 (R (R Z2717 u84 84) u100 100) 116),(R u116 (R (R Z2717 u84 84) u100 100) 116)⟩⟩,⟨⟨(R u7 Z302 7),Z3861,Z7320,(R u7 Z302 7)⟩,⟨(R u71 Z1169 71),(R Z4886 u76 76),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2049,(R Z5281 u107 107),Z2049,Z2049⟩,⟨Z2878,Z5777,Z2878,Z2878⟩⟩,⟨⟨(R u90 Z485 90),(R Z4172 u84 84),Z7613,(R u90 Z485 90)⟩,⟨Z1375,(R Z4989 u14 14),Z1375,Z1375⟩,⟨Z2310,(R Z5479 u107 107),Z2310,Z2310⟩,⟨(R (R u62 Z3194 62) u64 64),Z6745,(R (R u62 Z3194 62) u64 64),(R (R u62 Z3194 62) u64 64)⟩⟩,⟨⟨(R u80 Z798 80),(R Z4506 u100 100),Z7798,(R u80 Z798 80)⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R Z5090 u84 84) u100 100),(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,⟨(R u57 Z2509 57),Z5582,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3500,(R Z6891 u28 28),Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z88,Z3737,Z7160,Z88⟩,⟨Z1074,(R (R Z4765 u76 76) u84 84),Z1074,Z1074⟩,⟨Z1921,Z5222,Z1921,Z1921⟩,⟨(R Z2766 u125 125),(R Z5698 u100 100),(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨(R u71 Z326 71),Z3915,Z7387,(R u71 Z326 71)⟩,⟨Z1205,(R Z4922 u14 14),Z1205,Z1205⟩,⟨Z2083,Z5308,Z2083,Z2083⟩,⟨(R u57 Z2938 57),Z5833,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R Z545 u107 107),Z4244,Z7661,(R Z545 u107 107)⟩,⟨Z1427,(R (R Z5007 u14 14) u38 38),Z1427,Z1427⟩,⟨Z2348,Z5506,Z2348,Z2348⟩,⟨Z3322,Z6797,Z3322,Z3322⟩⟩,⟨⟨(R u65 Z840 65),(R Z4556 u107 107),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u65 Z1692 65),(R Z5109 u84 84),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2560,(R Z5604 u38 38),Z2560,Z2560⟩,⟨Z3527,Z6921,Z3527,Z3527⟩⟩⟩,⟨⟨⟨Z163,Z3784,Z7221,Z163⟩,⟨Z1102,(R (R Z4815 u38 38) u76 76),Z1102,Z1102⟩,⟨Z1968,Z5240,Z1968,Z1968⟩,⟨(R u126 Z2809 126),(R (R Z5720 u38 38) u107 107),(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),(R Z4024 u76 76),(R Z7522 u28 28),(R u80 (R u71 Z362 71) 80)⟩,⟨Z1235,(R (R Z4954 u14 14) u100 100),Z1235,Z1235⟩,⟨(R u108 Z2163 108),Z5435,(R u108 Z2163 108),(R u108 Z2163 108)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6245,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z647,(R Z4376 u100 100),Z7706,Z647⟩,⟨(R (R Z1495 u94 94) u125 125),(R (R Z5026 u14 14) u107 107),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨Z2402,(R Z5528 u100 100),Z2402,Z2402⟩,⟨Z3372,Z6831,Z3372,Z3372⟩⟩,⟨⟨Z897,Z4631,Z897,Z897⟩,⟨Z1746,(R (R (R Z5129 u84 84) u100 100) u107 107),Z1746,Z1746⟩,⟨Z2613,Z5629,Z2613,Z2613⟩,⟨Z3595,(R Z6998 u28 28),Z3595,Z3595⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37833 ok37833)
