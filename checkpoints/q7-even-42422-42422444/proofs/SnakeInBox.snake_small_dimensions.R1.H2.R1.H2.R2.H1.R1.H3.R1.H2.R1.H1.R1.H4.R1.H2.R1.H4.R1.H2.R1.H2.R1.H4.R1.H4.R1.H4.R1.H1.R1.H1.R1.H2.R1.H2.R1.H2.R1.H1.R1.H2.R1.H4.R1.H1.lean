import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1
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
private def s27971 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1080966174210916410) (lf 155653) (lf 155653)) (node (lf 11879686315) (lf 7084369473998944649260) (lf 11879686315) (lf 11879686315)) (node (lf 132506252353743) (lf 8855491107652069310536) (lf 132506252353743) (lf 132506252353743)) (node (lf 25233924212) (lf 8191210135125922136086) (lf 25233924212) (lf 25233924212))) (node (node (lf 3020038157) (lf 1026943869403299936) (lf 3020038157) (lf 3020038157)) (node (lf 1499191) (lf 8855473077860397006892) (lf 1499191) (lf 1499191)) (node (lf 122610379350171) (lf 8855491123045232099428) (lf 122610379350171) (lf 122610379350171)) (node (lf 3260715) (lf 108862791794726) (lf 3260715) (lf 3260715))) (node (node (lf 14295408773) (lf 1008908577555300376) (lf 14295408773) (lf 14295408773)) (node (lf 35738356162593) (lf 7379562422871689527354) (lf 35738356162593) (lf 35738356162593)) (node (lf 15369789635) (lf 93467615510536) (lf 15369789635) (lf 15369789635)) (lf 3424615)) (node (node (lf 123708011454609) (lf 112162400288808) (lf 123708011454609) (lf 123708011454609)) (node (lf 14027399365) (lf 1008918479602712640) (lf 14027399365) (lf 14027399365)) (node (lf 16175177901) (lf 6272568606372032331796) (lf 16175177901) (lf 16175177901)) (lf 128652189450264))) (node (node (node (lf 1597579) (lf 1116998268757737479) (lf 1597579) (lf 1597579)) (node (lf 11879702695) (lf 8264979109117012951084) (lf 11879702695) (lf 11879702695)) (node (lf 6107603027) (lf 1117018065604640868) (lf 6107603027) (lf 6107603027)) (node (lf 1949886) (lf 7305631313796454940698) (lf 1949886) (lf 1949886))) (node (node (lf 1695883) (lf 1080990363466727526) (lf 1695883) (lf 1695883)) (node (lf 828762948696850582) (lf 7379562420672666271798) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 15101305051) (lf 10738376736) (lf 15101305051) (lf 15101305051)) (node (lf 3375425) (lf 7305766433879904206896) (lf 3375425) (lf 3375425))) (node (node (lf 3959676955) (lf 981894675969933336) (lf 3959676955) (lf 3959676955)) (node (lf 5033730115) (lf 8633977048683239768122) (lf 5033730115) (lf 5033730115)) (node (lf 15906676933) (lf 8191246156226359771144) (lf 15906676933) (lf 15906676933)) (lf 3506545)) (node (node (lf 12013887651) (lf 1053944574500093992) (lf 12013887651) (lf 12013887651)) (node (lf 8634058124478226456714) (lf 8412724209487914467392) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 16040943847) (lf 6272613642368306118676) (lf 16040943847) (lf 16040943847)) (lf 128652189450280))) (node (node (node (lf 13221601413) (lf 1035937874518523976) (lf 13221601413) (lf 13221601413)) (node (lf 35737416572945) (lf 918844286689673260) (lf 35737416572945) (lf 35737416572945)) (node (lf 14295916741) (lf 8634103163766457532500) (lf 14295916741) (lf 14295916741)) (node (lf 3260681) (lf 7305793443383040573466) (lf 3260681) (lf 3260681))) (node (node (lf 5436219409) (lf 123151745089560) (lf 5436219409) (lf 5436219409)) (node (lf 105015911211163) (lf 8855337975369133785142) (lf 105015911211163) (lf 105015911211163)) (node (lf 1843423) (lf 76974940848136) (lf 1843423) (lf 1843423)) (node (lf 3457353) (lf 13289062470) (lf 3457353) (lf 3457353))) (node (node (lf 2214764557) (lf 1026940568519524376) (lf 2214764557) (lf 2214764557)) (node (lf 125907840311491) (lf 9150539925943575281722) (lf 125907840311491) (lf 125907840311491)) (node (lf 1925227) (lf 7231799293808627335180) (lf 1925227) (lf 1925227)) (lf 3375485)) (node (node (lf 127005875298467) (lf 1080973869248479272) (lf 127005875298467) (lf 127005875298467)) (node (lf 8707800064226900869260) (lf 981896882375311432) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 132507057660081) (lf 936849887495585812) (lf 132507057660081) (lf 132507057660081)) (lf 837769595309211702))) (node (node (node (lf 79790579942186610048679940) (lf 981901276059746388) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 3959873587) (lf 8412670155297269645356) (lf 3959873587) (lf 3959873587)) (node (lf 1745097) (lf 8634112174264247173210) (lf 1745097) (lf 1745097)) (node (lf 3408153) (lf 891813892027105312) (lf 3408153) (lf 3408153))) (node (node (lf 5570224147) (lf 837769590141796376) (lf 5570224147) (lf 5570224147)) (node (lf 35738356211743) (lf 8412697182392592056374) (lf 35738356211743) (lf 35738356211743)) (node (lf 15101321437) (lf 5903651732698609958920) (lf 15101321437) (lf 15101321437)) (node (lf 3318163) (lf 114362497499206) (lf 3318163) (lf 3318163))) (node (node (lf 10805829787) (lf 1117024657037197336) (lf 10805829787) (lf 10805829787)) (node (lf 98531217785703672605851654) (lf 8855473085556978401338) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1071986469458493610) (lf 7305631306099873546252) (lf 1071986469458493610) (lf 1071986469458493610)) (lf 94567328481304)) (node (node (lf 102816082665643) (lf 1026940568519524392) (lf 102816082665643) (lf 102816082665643)) (node (lf 14966989007) (lf 8486484168583169130568) (lf 14966989007) (lf 14966989007)) (node (lf 679987) (lf 828750302432985110) (lf 679987) (lf 679987)) (lf 1080963975187660854)))) (node (node (node (node (lf 548899) (lf 900825487650652224) (lf 548899) (lf 548899)) (node (lf 15906250925) (lf 8043600165833586163756) (lf 15906250925) (lf 15906250925)) (node (lf 132506252353741) (lf 1026937276964044884) (lf 132506252353741) (lf 132506252353741)) (node (lf 1007675) (lf 7674737329858134196246) (lf 1007675) (lf 1007675))) (node (node (lf 774698310208405636) (lf 1053965467436007520) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 11437512784544503578646) (lf 9150666019036560490540) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 999920078253867210) (lf 9150639029324633423974) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3522861) (lf 7305703380186586021930) (lf 3522861) (lf 3522861))) (node (node (lf 84022336846697872777953286) (lf 1080966172666970136) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 11806208975238779502624) (lf 8265006138411358617658) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 15504007331) (lf 96766150443016) (lf 15504007331) (lf 15504007331)) (lf 3391851)) (node (node (lf 1008911880453079184) (lf 1026920777309929512) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 1663051) (lf 1117004870659801152) (lf 1663051) (lf 1663051)) (node (lf 8855504637150434525356) (lf 7305586274501646270484) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 100064618266664))) (node (node (node (lf 7158066364012550996100) (lf 112163608911944) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12819226795) (lf 8855274919476792344620) (lf 12819226795) (lf 12819226795)) (node (lf 14295916691) (lf 1117021364139524202) (lf 14295916691) (lf 14295916691)) (node (lf 3162371) (lf 8781370839695903424538) (lf 3162371) (lf 3162371))) (node (node (lf 1433759) (lf 1080992562758418538) (lf 1433759) (lf 1433759)) (node (lf 16711622839) (lf 8412580088802280210486) (lf 16711622839) (lf 16711622839)) (node (lf 15101305037) (lf 101166881873968) (lf 15101305037) (lf 15101305037)) (node (lf 3506497) (lf 7453376415266868084784) (lf 3506497) (lf 3506497))) (node (node (lf 85232590957989897410068490) (lf 1053952271081603096) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 14161584323) (lf 981896881435787322) (lf 14161584323) (lf 14161584323)) (node (lf 13208400242012121219142) (lf 114358336749576) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3473779)) (node (node (lf 1876131) (lf 112163071459368) (lf 1876131) (lf 1876131)) (node (lf 121509793849541) (lf 9150593972437638709312) (lf 121509793849541) (lf 121509793849541)) (node (lf 16040911023) (lf 7231844334202947633172) (lf 16040911023) (lf 16040911023)) (lf 819749699509993516))) (node (node (node (lf 1105927) (lf 1080973869248479243) (lf 1105927) (lf 1105927)) (node (lf 132504104607919) (lf 8412616112101741101100) (lf 132504104607919) (lf 132504104607919)) (node (lf 14295802005) (lf 8855473099850629562452) (lf 14295802005) (lf 14295802005)) (node (lf 3162383) (lf 828753601639006240) (lf 3162383) (lf 3162383))) (node (node (lf 14026940557) (lf 131948911853592) (lf 14026940557) (lf 14026940557)) (node (lf 104466155389082) (lf 1026932877441138742) (lf 104466155389082) (lf 104466155389082)) (node (lf 1827035) (lf 828743704423596040) (lf 1827035) (lf 1827035)) (node (lf 3178833) (lf 7674737351848366751806) (lf 3178833) (lf 3178833))) (node (node (lf 10478164998020239933460) (lf 1035951066443415576) (lf 10478164998020239933460) (lf 10478164998020239933460)) (node (lf 125908377247941) (lf 8634058113476532584506) (lf 125908377247941) (lf 125908377247941)) (node (lf 109412288176133265261609034) (lf 6272586616372495335436) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (lf 3473789)) (node (node (lf 1035927981061849222) (lf 125358016593960) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1695823) (lf 1053954476413370440) (lf 1695823) (lf 1695823)) (node (lf 132507124760752) (lf 108861583835156) (lf 132507124760752) (lf 132507124760752)) (lf 954863185621057590))) (node (node (node (lf 900799099506311300) (lf 1035944471588290644) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1532083) (lf 8412697176895033917484) (lf 1532083) (lf 1532083)) (node (lf 2040009) (lf 9150639022727563657306) (lf 2040009) (lf 2040009)) (node (lf 3277083) (lf 107762877497376) (lf 3277083) (lf 3277083))) (node (node (lf 14161191059) (lf 954863182198259736) (lf 14161191059) (lf 14161191059)) (node (lf 12953575611) (lf 8412724203990356328502) (lf 12953575611) (lf 12953575611)) (node (lf 15101304993) (lf 7305604282303086018568) (lf 15101304993) (lf 15101304993)) (node (lf 3440993) (lf 122059750096976) (lf 3440993) (lf 3440993))) (node (node (lf 10671579287) (lf 900814488306286632) (lf 10671579287) (lf 10671579287)) (node (lf 127007083520195) (lf 9150666026733141884986) (lf 127007083520195) (lf 127007083520195)) (node (lf 7584194667) (lf 93467883945996) (lf 7584194667) (lf 7584194667)) (lf 105562176487448)) (node (node (lf 6862972516324592599178) (lf 1026943867054456872) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 16040714443) (lf 8412724213885960978504) (lf 16040714443) (lf 16040714443)) (node (lf 1728691) (lf 87970996813846) (lf 1728691) (lf 1728691)) (lf 1116992772475125814)))) (node (node (node (node (lf 1204357) (lf 1008911878707740736) (lf 1204357) (lf 1204357)) (node (lf 3288719399) (lf 8633895976193365557292) (lf 3288719399) (lf 3288719399)) (node (lf 132506252353681) (lf 1026940575498928218) (lf 132506252353681) (lf 132506252353681)) (node (lf 893021) (lf 122055857782806) (lf 893021) (lf 893021))) (node (node (lf 81605370723245044590002182) (lf 1117015862219309152) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 105015777091751) (lf 7822257256844736544822) (lf 105015777091751) (lf 105015777091751)) (node (lf 999919527894007962) (lf 101165137092630) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3522871) (lf 12349423658) (lf 3522871) (lf 3522871))) (node (node (lf 819742003734659206) (lf 981890277923356696) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 106115691389089) (lf 8855301948771138011194) (lf 106115691389089) (lf 106115691389089)) (node (lf 1876069) (lf 936849886690279432) (lf 1876069) (lf 1876069)) (lf 3285391)) (node (node (lf 2886000675) (lf 864793387331960872) (lf 2886000675) (lf 2886000675)) (node (lf 120410416455883) (lf 8634031095177303195712) (lf 120410416455883) (lf 120410416455883)) (node (lf 62129856897103) (lf 5903651739295679725588) (lf 62129856897103) (lf 62129856897103)) (lf 109960223064104))) (node (node (node (lf 4630618117) (lf 981894678989979720) (lf 4630618117) (lf 4630618117)) (node (lf 16040583343) (lf 7822284272944942678060) (lf 16040583343) (lf 16040583343)) (node (lf 14698569923) (lf 8855419056655101018196) (lf 14698569923) (lf 14698569923)) (node (lf 3260675) (lf 91269800181786) (lf 3260675) (lf 3260675))) (node (node (lf 1187857) (lf 94560953106456) (lf 1187857) (lf 1187857)) (node (lf 1531963) (lf 9150449851752004452406) (lf 1531963) (lf 1531963)) (node (lf 53332690034767) (lf 11812118576) (lf 53332690034767) (lf 53332690034767)) (node (lf 3227973) (lf 114361021104176) (lf 3227973) (lf 3227973))) (node (node (lf 981886983952621706) (lf 125358016593944) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 15235342531) (lf 1080976073238118458) (lf 15235342531) (lf 15235342531)) (node (lf 131407143526599) (lf 6124985642184786214924) (lf 131407143526599) (lf 131407143526599)) (lf 3408249)) (node (node (lf 125355869618308) (lf 1080969471201902632) (lf 125355869618308) (lf 125355869618308)) (node (lf 130306155323589) (lf 9150611986836148224064) (lf 130306155323589) (lf 130306155323589)) (node (lf 62129856716849) (lf 6272640663966070390804) (lf 62129856716849) (lf 62129856716849)) (lf 112161729896492))) (node (node (node (lf 581639) (lf 116561923891284) (lf 581639) (lf 581639)) (node (lf 132504104607889) (lf 9150485875051465343020) (lf 132504104607889) (lf 132504104607889)) (node (lf 1728663) (lf 9150666041026793046100) (lf 1728663) (lf 1728663)) (node (lf 3326223) (lf 6494019613846566944800) (lf 3326223) (lf 3326223))) (node (node (lf 11879587985) (lf 864785690750451736) (lf 11879587985) (lf 11879587985)) (node (lf 499771) (lf 1117004869988712502) (lf 499771) (lf 499771)) (node (lf 1843297) (lf 81372987424776) (lf 1843297) (lf 1843297)) (node (lf 3473749) (lf 111063828348996) (lf 3473749) (lf 3473749))) (node (node (lf 2214846487) (lf 1035953265466703896) (lf 2214846487) (lf 2214846487)) (node (lf 8412670172896167502018) (lf 8486511182484352008250) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 131407546245323) (lf 7305604284502109274124) (lf 131407546245323) (lf 131407546245323)) (lf 9059893259)) (node (node (lf 162730472685576) (lf 136353133035560) (lf 162730472685576) (lf 162730472685576)) (node (lf 7449747535) (lf 8265096218100487585864) (lf 7449747535) (lf 7449747535)) (node (lf 974947) (lf 6272586621870053474326) (lf 974947) (lf 974947)) (lf 1008906381149601846))) (node (node (node (lf 221195) (lf 1117009265149542484) (lf 221195) (lf 221195)) (node (lf 12282388643) (lf 8412724198492798189612) (lf 12282388643) (lf 12282388643)) (node (lf 16711950537) (lf 9150612004428334268512) (lf 16711950537) (lf 16711950537)) (node (lf 3490077) (lf 122056528871456) (lf 3490077) (lf 3490077))) (node (node (lf 14161240211) (lf 1053942375476805656) (lf 14161240211) (lf 14161240211)) (node (lf 12953575583) (lf 8634103147273783115830) (lf 12953575583) (lf 12953575583)) (node (lf 1859683) (lf 7305631303900850290696) (lf 1859683) (lf 1859683)) (lf 3375461)) (node (node (lf 14966841503) (lf 1008900880973791272) (lf 14966841503) (lf 14966841503)) (node (lf 8486430125394151096454) (lf 8265042170506912530496) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7584194605) (lf 7674728317161321299980) (lf 7584194605) (lf 7584194605)) (lf 116557292929048)) (node (node (lf 8633913991695749628042) (lf 1117015860944044072) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1712209) (lf 9150593976835685220424) (lf 1712209) (lf 1712209)) (node (lf 958549) (lf 7674593214670058078230) (lf 958549) (lf 958549)) (lf 954865384644313146)))) (node (node (node (node (lf 1335431) (lf 1053947873035026443) (lf 1335431) (lf 1335431)) (node (lf 4228243499) (lf 7379535393577343860780) (lf 4228243499) (lf 4228243499)) (node (lf 8855446076609906966672) (lf 1117015866581385312) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 1941725) (lf 6493974574551758274586) (lf 1941725) (lf 1941725))) (node (node (lf 1433745) (lf 1080989263955099748) (lf 1433745) (lf 1433745)) (node (lf 105015642841239) (lf 8486340043499488362550) (lf 105015642841239) (lf 105015642841239)) (node (lf 761947) (lf 792721503199559712) (lf 761947) (lf 761947)) (node (lf 3473723) (lf 855785096081817648) (lf 3473723) (lf 3473723))) (node (node (lf 18143619751945) (lf 1080969471201902616) (lf 18143619751945) (lf 18143619751945)) (node (lf 106115624272032) (lf 8043681238323460374586) (lf 106115624272032) (lf 106115624272032)) (node (lf 1603345245797105732) (lf 104462731952136) (lf 1603345245797105732) (lf 1603345245797105732)) (lf 3408241)) (node (node (lf 1859747) (lf 981886979388424232) (lf 1859747) (lf 1859747)) (node (lf 129207314784459) (lf 8412697187890150195264) (lf 129207314784459) (lf 129207314784459)) (node (lf 16175194347) (lf 7010456383720266088468) (lf 16175194347) (lf 16175194347)) (lf 119855827861544))) (node (node (node (lf 1122437) (lf 1026930672914726919) (lf 1122437) (lf 1122437)) (node (lf 35737416605737) (lf 8486367059599694495788) (lf 35737416605737) (lf 35737416605737)) (node (lf 12544308438262509879364) (lf 8634085149367948017748) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 3514795) (lf 828759098794573850) (lf 3514795) (lf 3514795))) (node (node (lf 5435957261) (lf 109955994943512) (lf 5435957261) (lf 5435957261)) (node (lf 94905178124558541550665754) (lf 8265042165009354391606) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 15101321435) (lf 5682227753418909384712) (lf 15101321435) (lf 15101321435)) (node (lf 3260743) (lf 936856486981271620) (lf 3260743) (lf 3260743))) (node (node (lf 2214813709) (lf 1008922871206674456) (lf 2214813709) (lf 2214813709)) (node (lf 55531042054213) (lf 8412670162993851039802) (lf 55531042054213) (lf 55531042054213)) (node (lf 130857387704486) (lf 7305577262904345001996) (lf 130857387704486) (lf 130857387704486)) (lf 3506553)) (node (node (lf 56628540153895) (lf 981894675969933352) (lf 56628540153895) (lf 56628540153895)) (node (lf 121509793800333) (lf 8855491103254022799424) (lf 121509793800333) (lf 121509793800333)) (node (lf 1657386792527724592) (lf 7010528441314304147476) (lf 1657386792527724592) (lf 1657386792527724592)) (lf 1008900883859898412))) (node (node (node (lf 1630343) (lf 125358016913508) (lf 1630343) (lf 1630343)) (node (lf 8855301943827497320592) (lf 1080976072298594348) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 14967005383) (lf 8486529214475047567450) (lf 14967005383) (lf 14967005383)) (node (lf 3227927) (lf 96767761055776) (lf 3227927) (lf 3227927))) (node (node (lf 1204243) (lf 1026915279751708696) (lf 1204243) (lf 1204243)) (node (lf 1564735) (lf 8486457137089800208438) (lf 1564735) (lf 1564735)) (node (lf 1585320401457348640) (lf 7231799291609604079624) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 3391835) (lf 130855037943876) (lf 3391835) (lf 3391835))) (node (node (lf 6375596059) (lf 1053968763756265496) (lf 6375596059) (lf 6375596059)) (node (lf 8412670172895966150788) (lf 8634103149472806371386) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 131407411765419) (lf 6272613637970259607564) (lf 131407411765419) (lf 131407411765419)) (lf 123154362793995)) (node (node (lf 58827831861283) (lf 1053958868151468072) (lf 58827831861283) (lf 58827831861283)) (node (lf 6375989319) (lf 8855392028460266979400) (lf 6375989319) (lf 6375989319)) (node (lf 1007699) (lf 8191048005539336503318) (lf 1007699) (lf 1007699)) (lf 1035927979182309430))) (node (node (node (lf 1269899) (lf 1080983766396960858) (lf 1269899) (lf 1269899)) (node (lf 1515699) (lf 8486529189186280128556) (lf 1515699) (lf 1515699)) (node (lf 104576584825608357357961290) (lf 9150639026026098540640) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3457321) (lf 104464745218086) (lf 3457321) (lf 3457321))) (node (node (lf 5704458261) (lf 900822184887795736) (lf 5704458261) (lf 5704458261)) (node (lf 12819292335) (lf 9150620988537844842550) (lf 12819292335) (lf 12819292335)) (node (lf 6913024067) (lf 8191102041038283653128) (lf 6913024067) (lf 6913024067)) (lf 3506533)) (node (node (lf 6509830169) (lf 1080958476085461032) (lf 6509830169) (lf 6509830169)) (node (lf 44535120453641) (lf 8855337980866691924032) (lf 44535120453641) (lf 44535120453641)) (node (lf 15906726093) (lf 114358605185036) (lf 15906726093) (lf 15906726093)) (lf 123154631229464)) (node (node (lf 33538124898317) (lf 1080992560946429992) (lf 33538124898317) (lf 33538124898317)) (node (lf 114912858317001) (lf 9150611991234194735176) (lf 114912858317001) (lf 114912858317001)) (node (lf 2039929) (lf 96767089967126) (lf 2039929) (lf 2039929)) (lf 1008908580441292858))))) (node (node (node (node (node (lf 286725) (lf 1080966174479351866) (lf 286725) (lf 286725)) (node (lf 11611234445) (lf 7379517379178834346028) (lf 11611234445) (lf 11611234445)) (node (lf 123709085556937) (lf 9150639012831959007304) (lf 123709085556937) (lf 123709085556937)) (node (lf 2039992) (lf 7305793441184017317910) (lf 2039992) (lf 2039992))) (node (node (lf 3020005381) (lf 1026943869671735392) (lf 3020005381) (lf 3020005381)) (node (lf 34638307581975) (lf 9150620983040286703660) (lf 34638307581975) (lf 34638307581975)) (node (lf 122610245066955) (lf 9150639028225121796196) (lf 122610245066955) (lf 122610245066955)) (node (lf 3309867) (lf 8191291208715307974694) (lf 3309867) (lf 3309867))) (node (node (lf 116558232961156) (lf 1026922976333217816) (lf 116558232961156) (lf 116558232961156)) (node (lf 11806208975238779502624) (lf 918839889582620730) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 15369789603) (lf 828759097586614280) (lf 15369789603) (lf 15369789603)) (lf 3457383)) (node (node (lf 105563922088080) (lf 954863182198259752) (lf 105563922088080) (lf 105563922088080)) (node (lf 13490495625) (lf 1026932878112227392) (lf 13490495625) (lf 13490495625)) (node (lf 15906676941) (lf 6493929535256949604372) (lf 15906676941) (lf 15906676941)) (lf 131950455947288))) (node (node (node (lf 1335443) (lf 1116998269764829248) (lf 1335443) (lf 1335443)) (node (lf 12819243183) (lf 8412553061706957799468) (lf 12819243183) (lf 12819243183)) (node (lf 1745107) (lf 1080990368097239142) (lf 1745107) (lf 1745107)) (node (lf 1818814) (lf 7674566195271317061658) (lf 1818814) (lf 1818814))) (node (node (lf 1302663) (lf 1080990363735162982) (lf 1302663) (lf 1302663)) (node (lf 855785096552431766) (lf 918839889314185270) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 14832853205) (lf 10738425888) (lf 14832853205) (lf 14832853205)) (node (lf 3408193) (lf 104465416306736) (lf 3408193) (lf 3408193))) (node (node (lf 6107389979) (lf 1008916274136809496) (lf 6107389979) (lf 6107389979)) (node (lf 5570617411) (lf 8855337977568157040698) (lf 5570617411) (lf 5570617411)) (node (lf 129757741859012) (lf 108860778528776) (lf 129757741859012) (lf 129757741859012)) (lf 3359091)) (node (node (lf 15235113123) (lf 1080966172666970152) (lf 15235113123) (lf 15235113123)) (node (lf 8634058124478159274122) (lf 8486511185782886891584) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16040943823) (lf 6493974571253223391252) (lf 16040943823) (lf 16040943823)) (lf 131950724382760))) (node (node (node (lf 1220741) (lf 1053952273028038728) (lf 1220741) (lf 1220741)) (node (lf 62126769446953) (lf 7822320301741961707564) (lf 62126769446953) (lf 62126769446953)) (node (lf 121510330785989) (lf 8855464092651374805076) (lf 121510330785989) (lf 121510330785989)) (node (lf 3293449) (lf 7674728324857902694426) (lf 3293449) (lf 3293449))) (node (node (lf 9731940489) (lf 125351036780568) (lf 9731940489) (lf 9731940489)) (node (lf 102816351084699) (lf 9150485880549023481910) (lf 102816351084699) (lf 102816351084699)) (node (lf 15101321423) (lf 5682263782215928414216) (lf 15101321423) (lf 15101321423)) (node (lf 3195211) (lf 13557497930) (lf 3195211) (lf 3195211))) (node (node (lf 6241394709) (lf 1053962166686400536) (lf 6241394709) (lf 6241394709)) (node (lf 125908377182403) (lf 8265123232001670463546) (lf 125908377182403) (lf 125908377182403)) (node (lf 59930565173323) (lf 7674521151578461880332) (lf 59930565173323) (lf 59930565173323)) (lf 3391869)) (node (node (lf 127005875364007) (lf 1117002666804314152) (lf 127005875364007) (lf 127005875364007)) (node (lf 8707854109071898132620) (lf 1008918480139583560) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 132507124990160) (lf 12349243412) (lf 132507124990160) (lf 132507124990160)) (lf 837769595577647158))) (node (node (node (lf 79791760533807327459983364) (lf 981901276328181844) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 3959840803) (lf 8634031084182186917932) (lf 3959840803) (lf 3959840803)) (node (lf 2040021) (lf 8855473103149164445786) (lf 2040021) (lf 2040021)) (node (lf 3424537) (lf 12349341728) (lf 3424537) (lf 3424537))) (node (node (lf 10134659219) (lf 864791188308672536) (lf 10134659219) (lf 10134659219)) (node (lf 34638576148527) (lf 8634058111277509328950) (lf 34638576148527) (lf 34638576148527)) (node (lf 15101321425) (lf 6272586614173472079880) (lf 15101321425) (lf 15101321425)) (node (lf 3342687) (lf 8781587036667273412678) (lf 3342687) (lf 3342687))) (node (node (lf 10805829783) (lf 819749693805658152) (lf 10805829783) (lf 10805829783)) (node (lf 12027736542807803314182) (lf 9150620990736868098106) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1062978719843958954) (lf 91268860657676) (lf 1062978719843958954) (lf 1062978719843958954)) (lf 100064618266648)) (node (node (lf 102815948431523) (lf 1053962166686400552) (lf 102815948431523) (lf 102815948431523)) (node (lf 16040730831) (lf 8634058121173113978952) (lf 16040730831) (lf 16040730831)) (node (lf 111830139851395718072385586) (lf 7231844335302459260950) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 1080963973643681803)))) (node (node (node (node (lf 77978150488493595035746308) (lf 900825487919087680) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15906218125) (lf 8264961094718503436332) (lf 15906218125) (lf 15906218125)) (node (lf 123709085556881) (lf 1035944476218802260) (lf 123709085556881) (lf 123709085556881)) (node (lf 1007725) (lf 8191246163922941165590) (lf 1007725) (lf 1007725))) (node (node (lf 918813498284261508) (lf 1080987064931844192) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 11437512780695877238806) (lf 7084387493895012302902) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 999920078253867162) (lf 9150666050922397696102) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3359031) (lf 909828291207708714) (lf 3359031) (lf 3359031))) (node (node (lf 10256524826167014998022) (lf 1116994970222805016) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 1441187619047604256) (lf 8412580091001303466042) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 15772442819) (lf 855785093397463048) (lf 15772442819) (lf 15772442819)) (lf 3441003)) (node (node (lf 1008911880453079184) (lf 1035927976698888232) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 58829979639883) (lf 8043735284817523802176) (lf 58829979639883) (lf 58829979639883)) (node (lf 1957999) (lf 7674521155976508391444) (lf 1957999) (lf 1957999)) (lf 100064886702120))) (node (node (node (lf 872488965) (lf 112163608944712) (lf 872488965) (lf 872488965)) (node (lf 16040452267) (lf 9150422824656682041388) (lf 16040452267) (lf 16040452267)) (node (lf 1794259) (lf 1117024662674407536) (lf 1794259) (lf 1794259)) (node (lf 3187075) (lf 6272640667264605274138) (lf 3187075) (lf 3187075))) (node (node (lf 1695903) (lf 1117021359777448042) (lf 1695903) (lf 1695903)) (node (lf 136902151184567) (lf 8486367065097252634678) (lf 136902151184567) (lf 136902151184567)) (node (lf 14832804045) (lf 101166881923120) (lf 14832804045) (lf 14832804045)) (node (lf 3522881) (lf 7674737344151785357360) (lf 3522881) (lf 3522881))) (node (node (lf 120409073868947) (lf 1080973869248479256) (lf 120409073868947) (lf 120409073868947)) (node (lf 15235326147) (lf 1026932877709574202) (lf 15235326147) (lf 15235326147)) (node (lf 13208400242012121219110) (lf 122054918258696) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3539315)) (node (node (lf 1417349) (lf 1008911876090232872) (lf 1417349) (lf 1417349)) (node (lf 130305886871749) (lf 8486529200181396406336) (lf 130305886871749) (lf 130305886871749)) (node (lf 8855513644349823500462) (lf 7305631310497920057364) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 837764098019508268))) (node (node (node (lf 73735) (lf 1080973871060746312) (lf 73735) (lf 73735)) (node (lf 106114751766673) (lf 8486403088396713525292) (lf 106114751766673) (lf 106114751766673)) (node (lf 990909030104334484) (lf 9150621005030519259220) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 3211535) (lf 7305658338692754096160) (lf 3211535) (lf 3211535))) (node (node (lf 10805715081) (lf 136347495235608) (lf 10805715081) (lf 10805715081)) (node (lf 102816283967642) (lf 1035940076695896118) (lf 102816283967642) (lf 102816283967642)) (node (lf 14967070927) (lf 7305577260705321746440) (lf 14967070927) (lf 14967070927)) (node (lf 3375445) (lf 108864402407486) (lf 3375445) (lf 3375445))) (node (node (lf 10478164998020239933452) (lf 1053965465221333016) (lf 10478164998020239933452) (lf 10478164998020239933452)) (node (lf 117111747289221) (lf 8855419042361449857082) (lf 117111747289221) (lf 117111747289221)) (node (lf 109412288176133265261609002) (lf 828747003226963980) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (lf 3506557)) (node (node (lf 1035927981531652230) (lf 126457528238120) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 5436465227) (lf 1080976074177642568) (lf 5436465227) (lf 5436465227)) (node (lf 132506990543024) (lf 114359142055956) (lf 132506990543024) (lf 132506990543024)) (lf 954863185889493046))) (node (node (node (lf 109960357789828) (lf 1053958870366240852) (lf 109960357789828) (lf 109960357789828)) (node (lf 1466531) (lf 8634058105779951190060) (lf 1466531) (lf 1466531)) (node (lf 15101239497) (lf 9150666044325327929434) (lf 15101239497) (lf 15101239497)) (node (lf 3375389) (lf 108862389141536) (lf 3375389) (lf 3375389))) (node (node (lf 10403111059) (lf 981884780365135896) (lf 10403111059) (lf 10403111059)) (node (lf 106115691372703) (lf 8855446061760190873654) (lf 106115691372703) (lf 106115691372703)) (node (lf 123709890896033) (lf 84671522357256) (lf 123709890896033) (lf 123709890896033)) (lf 3490145)) (node (node (lf 12819095707) (lf 112161729118248) (lf 12819095707) (lf 12819095707)) (node (lf 15503794375) (lf 918844288031850560) (lf 15503794375) (lf 15503794375)) (node (lf 7315742821) (lf 828759097855049740) (lf 7315742821) (lf 7315742821)) (lf 105562444922904)) (node (node (lf 8633859947400709554314) (lf 1035951066443415592) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 14966972615) (lf 8486511190180933402696) (lf 14966972615) (lf 14966972615)) (node (lf 15168323762) (lf 828753600967917590) (lf 15168323762) (lf 15168323762)) (lf 900822189115768890)))) (node (node (node (node (lf 1335429) (lf 1026926274868150283) (lf 1335429) (lf 1335429)) (node (lf 4228259887) (lf 8855256905078282829868) (lf 4228259887) (lf 4228259887)) (node (lf 8855446076609906966728) (lf 1035947774753685594) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 892989) (lf 130851950936086) (lf 892989) (lf 892989))) (node (node (lf 1187979) (lf 1035953267949748324) (lf 1187979) (lf 1187979)) (node (lf 105015777091735) (lf 8043618185729653817398) (lf 105015777091735) (lf 105015777091735)) (node (lf 1810525) (lf 747682208390889498) (lf 1810525) (lf 1810525)) (node (lf 3359035) (lf 107763548586026) (lf 3359035) (lf 3359035))) (node (node (lf 18143619768341) (lf 1008911876090232856) (lf 18143619768341) (lf 18143619768341)) (node (lf 106115691323553) (lf 9150449853951027707962) (lf 106115691323553) (lf 106115691323553)) (node (lf 59930162520133) (lf 999900281473581064) (lf 59930162520133) (lf 59930162520133)) (lf 3309935)) (node (node (lf 1368227) (lf 900822184887795752) (lf 1368227) (lf 1368227)) (node (lf 129206509478091) (lf 8855392024062220468288) (lf 129206509478091) (lf 129206509478091)) (node (lf 13503521126143398363182) (lf 6125012668180596998164) (lf 13503521126143398363182) (lf 13503521126143398363182)) (lf 109960491499560))) (node (node (node (lf 4630683653) (lf 981894679258415176) (lf 4630683653) (lf 4630683653)) (node (lf 1450033) (lf 8043645201829859950636) (lf 1450033) (lf 1450033)) (node (lf 14698569875) (lf 9150566961834990714964) (lf 14698569875) (lf 14698569875)) (node (lf 3318163) (lf 6494019610548032061466) (lf 3318163) (lf 3318163))) (node (node (lf 1140957193) (lf 100059182333976) (lf 1140957193) (lf 1140957193)) (node (lf 34638576050203) (lf 918844287360761910) (lf 34638576050203) (lf 34638576050203)) (node (lf 53332690034719) (lf 1507445) (lf 53332690034719) (lf 53332690034719)) (node (lf 3293509) (lf 130853695766576) (lf 3293509) (lf 3293509))) (node (node (lf 981886983751221386) (lf 128656551526424) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 14161633475) (lf 1117004870257147962) (lf 14161633475) (lf 14161633475)) (node (lf 131407143526567) (lf 6272559594774731063308) (lf 131407143526567) (lf 131407143526567)) (lf 3424633)) (node (node (lf 1368103) (lf 1116998268757737512) (lf 1368103) (lf 1368103)) (node (lf 114912724033677) (lf 8634112159970596012096) (lf 114912724033677) (lf 114912724033677)) (node (lf 62129722499121) (lf 7674593213570546450452) (lf 62129722499121) (lf 62129722499121)) (lf 954857688331354156))) (node (node (node (lf 1122439) (lf 119860458774618) (lf 1122439) (lf 1122439)) (node (lf 864788446912544912) (lf 1026932876770050092) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1827015) (lf 8412724223781565628506) (lf 1827015) (lf 1827015)) (node (lf 3195157) (lf 828755800662294560) (lf 3195157) (lf 3195157))) (node (node (lf 14027071633) (lf 900814488306286616) (lf 14027071633) (lf 14027071633)) (node (lf 4362575917) (lf 8043735279319965663286) (lf 4362575917) (lf 4362575917)) (node (lf 53332689952801) (lf 5903633718300100444168) (lf 53332689952801) (lf 53332689952801)) (node (lf 3490133) (lf 114362363281476) (lf 3490133) (lf 3490133))) (node (node (lf 6375612447) (lf 1053967664244621336) (lf 6375612447) (lf 6375612447)) (node (lf 7822338331541218279556) (lf 8634085135074296856634) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 131407546245291) (lf 7453178237092054122508) (lf 131407546245291) (lf 131407546245291)) (lf 100064886702087)) (node (node (lf 162730942472200) (lf 981901273039798312) (lf 162730942472200) (lf 162730942472200)) (node (lf 5302214727) (lf 8412670170690432434248) (lf 5302214727) (lf 5302214727)) (node (lf 974931) (lf 828747003898052630) (lf 974931) (lf 974931)) (lf 1008906381418037302))) (node (node (node (lf 352267) (lf 1008926172358901850) (lf 352267) (lf 352267)) (node (lf 12282388627) (lf 8634085127377715462188) (lf 12282388627) (lf 12282388627)) (node (lf 136354475966664) (lf 8855473106447699329120) (lf 136354475966664) (lf 136354475966664)) (node (lf 3522845) (lf 828759099599880230) (lf 3522845) (lf 3522845))) (node (node (lf 7748434236364146507923) (lf 1080963973643681816) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12819325111) (lf 8855464076158700388406) (lf 12819325111) (lf 12819325111)) (node (lf 6913040483) (lf 87970057289736) (lf 6913040483) (lf 6913040483)) (lf 3391845)) (node (node (lf 1318945) (lf 1026915279751708712) (lf 1318945) (lf 1318945)) (node (lf 1646665) (lf 8412616123096857378880) (lf 1646665) (lf 1646665)) (node (lf 7315693613) (lf 107761535320076) (lf 7315693613) (lf 7315693613)) (lf 119855827861528)) (node (node (lf 1417261) (lf 1035953265466703912) (lf 1417261) (lf 1417261)) (node (lf 62128917192777) (lf 8486529204579442917448) (lf 62128917192777) (lf 62128917192777)) (node (lf 8121147495) (lf 8191102048734865047574) (lf 8121147495) (lf 8121147495)) (lf 954865384912748602)))) (node (node (node (node (lf 1597575) (lf 1053947875249963072) (lf 1597575) (lf 1597575)) (node (lf 4228243495) (lf 918836590108164140) (lf 4228243495) (lf 4228243495)) (node (lf 8855446076609906933904) (lf 1035953272311824484) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 1933532) (lf 828750302701420570) (lf 1933532) (lf 1933532))) (node (node (lf 1695889) (lf 1080989264223535204) (lf 1695889) (lf 1695889)) (node (lf 100617327796375) (lf 8633913996089433210934) (lf 100617327796375) (lf 100617327796375)) (node (lf 6510321749) (lf 792721503602212896) (lf 6510321749) (lf 6510321749)) (node (lf 3506491) (lf 882806693846089776) (lf 3506491) (lf 3506491))) (node (node (lf 1261025489527685140) (lf 1116998268757737496) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 106115624206496) (lf 8265042167208377647162) (lf 106115624206496) (lf 106115624206496)) (node (lf 1603345246266892356) (lf 8191237149027105013768) (lf 1603345246266892356) (lf 1603345246266892356)) (lf 3441009)) (node (node (lf 11476983971) (lf 1008908577555300392) (lf 11476983971) (lf 11476983971)) (node (lf 129207314768067) (lf 8634058116775067467840) (lf 129207314768067) (lf 129207314768067)) (node (lf 16175194343) (lf 7231817312605183361044) (lf 16175194343) (lf 16175194343)) (lf 123154362794024))) (node (node (node (lf 13221568645) (lf 1026930675263766600) (lf 13221568645) (lf 13221568645)) (node (lf 62125695672361) (lf 8633941012189639344172) (lf 62125695672361) (lf 62125695672361)) (node (lf 12544308438262509879316) (lf 8855446078252865290324) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 3547567) (lf 96767358402586) (lf 3547567) (lf 3547567))) (node (node (lf 2214731785) (lf 13690535960) (lf 2214731785) (lf 2214731785)) (node (lf 94905178124558541550600218) (lf 8412616117599299239990) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 123710025195727) (lf 5903588682303826657288) (lf 123710025195727) (lf 123710025195727)) (node (lf 3293511) (lf 13154844740) (lf 3293511) (lf 3293511))) (node (node (lf 6241394715) (lf 1026937269984591896) (lf 6241394715) (lf 6241394715)) (node (lf 11953940559313576148996) (lf 8486457139288823463994) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 127008761233574) (lf 81373255860236) (lf 127008761233574) (lf 127008761233574)) (lf 3539321)) (node (node (lf 88858040197222780681601030) (lf 1008916274136809512) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 130305886822541) (lf 9150639008433912496192) (lf 130305886822541) (lf 130305886822541)) (node (lf 132507192107217) (lf 828759098391920660) (lf 132507192107217) (lf 132507192107217)) (lf 1053936880133685292))) (node (node (node (lf 1122313) (lf 128656551796842) (lf 1122313) (lf 1122313)) (node (lf 1080969475564880016) (lf 1117004869317623852) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 14967005335) (lf 8634103167064992415834) (lf 14967005335) (lf 14967005335)) (node (lf 3277079) (lf 8781442900588476366880) (lf 3277079) (lf 3277079))) (node (node (lf 1543675923) (lf 1053936877918584856) (lf 1543675923) (lf 1543675923)) (node (lf 35738356244535) (lf 8634031089679745056822) (lf 35738356244535) (lf 35738356244535)) (node (lf 12986944728738600452128) (lf 7305586267904576503816) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3440987) (lf 7674755370644922777670) (lf 3440987) (lf 3440987))) (node (node (lf 4228112407) (lf 1117019159478976536) (lf 4228112407) (lf 4228112407)) (node (lf 8412670172896167501956) (lf 8855464078357723643962) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 129207851638955) (lf 828750301761896460) (lf 129207851638955) (lf 129207851638955)) (lf 136348502523915)) (node (node (lf 90067113590792198824411146) (lf 1080980466318344232) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 7449731143) (lf 9150539933640156676168) (lf 7449731143) (lf 7449731143)) (node (lf 1007667) (lf 84672461881366) (lf 1007667) (lf 1007667)) (lf 1053942377423388726))) (node (node (node (lf 1400971) (lf 1080983766665396314) (lf 1400971) (lf 1400971)) (node (lf 1466517) (lf 8634103141776224976940) (lf 1466517) (lf 1466517)) (node (lf 104576584825608357357961242) (lf 9150666047623862812768) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3522857) (lf 8191237165519779430438) (lf 3522857) (lf 3522857))) (node (node (lf 5704425477) (lf 112162668757016) (lf 5704425477) (lf 5704425477)) (node (lf 12819292319) (lf 8855491097756464660534) (lf 12819292319) (lf 12819292319)) (node (lf 6913024035) (lf 91268592222216) (lf 6913024035) (lf 6913024035)) (lf 3539301)) (node (node (lf 6510092321) (lf 1116987273641295912) (lf 6510092321) (lf 6510092321)) (node (lf 44535120437257) (lf 9150485886046581620800) (lf 44535120437257) (lf 44535120437257)) (node (lf 15906726061) (lf 5682272796012252938260) (lf 15906726061) (lf 15906726061)) (lf 125353386082328)) (node (node (lf 59926403964941) (lf 1117021358502264872) (lf 59926403964941) (lf 59926403964941)) (node (lf 123709085573325) (lf 8634112164368642523208) (lf 123709085573325) (lf 123709085573325)) (node (lf 206716307161204) (lf 855785094336987158) (lf 206716307161204) (lf 206716307161204)) (lf 1026922978950807610))))) (node (node (node (node (node (lf 548869) (lf 1116994971229945914) (lf 548869) (lf 548869)) (node (lf 15906218155) (lf 918834391084875820) (lf 15906218155) (lf 15906218155)) (node (lf 132505178579145) (lf 9150666034429723279432) (lf 132505178579145) (lf 132505178579145)) (node (lf 1007723) (lf 7674728322658879438870) (lf 1007723) (lf 1007723))) (node (node (lf 9887652990688889487364) (lf 1035951068658057312) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 11437260579116744491030) (lf 8855491092258906521644) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 122610245066907) (lf 9150666049822886068324) (lf 122610245066907) (lf 122610245066907)) (node (lf 3391789) (lf 114360350015526) (lf 3391789) (lf 3391789))) (node (node (lf 1237015) (lf 1035930175722176536) (lf 1237015) (lf 1237015)) (node (lf 1441187619047702576) (lf 7822284280641524072506) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 15772475619) (lf 7231916385199915925512) (lf 15772475619) (lf 15772475619)) (lf 3539303)) (node (node (lf 123156108132496) (lf 981884780365135912) (lf 123156108132496) (lf 123156108132496)) (node (lf 14027399305) (lf 1053954475876499520) (lf 14027399305) (lf 14027399305)) (node (lf 15906676909) (lf 828744804740546580) (lf 15906676909) (lf 15906676909)) (lf 136348502523928))) (node (node (node (lf 1597587) (lf 1116998268757737483) (lf 1597587) (lf 1597587)) (node (lf 16040468655) (lf 8486340038001930223660) (lf 16040468655) (lf 16040468655)) (node (lf 14698586323) (lf 1117019165116268646) (lf 14698586323) (lf 14698586323)) (node (lf 15973728446) (lf 8191075029336124031002) (lf 15973728446) (lf 15973728446))) (node (node (lf 1433735) (lf 1117019160754192486) (lf 1433735) (lf 1433735)) (node (lf 855784546461073558) (lf 7822284278442500816950) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 14832853197) (lf 792724801734443046) (lf 14832853197) (lf 14832853197)) (node (lf 3440961) (lf 7305793455477668479024) (lf 3440961) (lf 3440961))) (node (node (lf 50031738740763) (lf 1026930672914726936) (lf 50031738740763) (lf 50031738740763)) (node (lf 6644392003) (lf 9150485882748046737466) (lf 6644392003) (lf 6644392003)) (node (lf 1892455) (lf 111059801817096) (lf 1892455) (lf 1892455)) (lf 3391859)) (node (node (lf 1417379) (lf 1116994970222805032) (lf 1417379) (lf 1417379)) (node (lf 121510062301387) (lf 8634085138372831739968) (lf 121510062301387) (lf 121510062301387)) (node (lf 16040943791) (lf 828750302298767380) (lf 16040943791) (lf 16040943791)) (lf 136348502523944))) (node (node (node (lf 13221666949) (lf 1080973869248479239) (lf 13221666949) (lf 13221666949)) (node (lf 106114751783085) (lf 8043681230626878980140) (lf 106114751783085) (lf 106114751783085)) (node (lf 14832804037) (lf 9150611997831264501844) (lf 14832804037) (lf 14832804037)) (node (lf 3178765) (lf 7674737332057157451802) (lf 3178765) (lf 3178765))) (node (node (lf 10805715085) (lf 126450682626072) (lf 10805715085) (lf 10805715085)) (node (lf 104466155454634) (lf 954875283403079734) (lf 104466155454634) (lf 104466155454634)) (node (lf 15101321375) (lf 5903624711100845686792) (lf 15101321375) (lf 15101321375)) (node (lf 3244363) (lf 13960151120) (lf 3244363) (lf 3244363))) (node (node (lf 6241394701) (lf 1080983764853276696) (lf 6241394701) (lf 6241394701)) (node (lf 125907840344261) (lf 8412697184591615311930) (lf 125907840344261) (lf 125907840344261)) (node (lf 59930565173291) (lf 82472767504396) (lf 59930565173291) (lf 59930565173291)) (lf 3416479)) (node (node (lf 819750800901554310) (lf 116561923440680) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 8707854107422429315212) (lf 1026932878649098312) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 132507124990128) (lf 107762072190996) (lf 132507124990128) (lf 132507124990128)) (lf 900819990092513334))) (node (node (node (lf 79791760605864921497911300) (lf 1008922874092453972) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 3959840787) (lf 8855392013067104190508) (lf 3959840787) (lf 3959840787)) (node (lf 1843401) (lf 9150621008329054142554) (lf 1843401) (lf 1843401)) (node (lf 3490073) (lf 104464342564896) (lf 3490073) (lf 3490073))) (node (node (lf 10403094675) (lf 900819985864507416) (lf 10403094675) (lf 10403094675)) (node (lf 106115691405487) (lf 8855419040162426601526) (lf 106115691405487) (lf 106115691405487)) (node (lf 15101321377) (lf 828747002958528520) (lf 15101321377) (lf 15101321377)) (node (lf 3375457) (lf 122059079008326) (lf 3375457) (lf 3375457))) (node (node (lf 12819112095) (lf 837764092583575592) (lf 12819112095) (lf 12819112095)) (node (lf 12027736546106405347334) (lf 8855491099955487916090) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 1071985919098699946) (lf 7010528436916257636364) (lf 1071985919098699946) (lf 1071985919098699946)) (lf 100064886702104)) (node (node (lf 129204227498147) (lf 1080983764853276712) (lf 129204227498147) (lf 129204227498147)) (node (lf 13893198023) (lf 8855419050058031251528) (lf 13893198023) (lf 13893198023)) (node (lf 1859795) (lf 7305631311597431685142) (lf 1859795) (lf 1859795)) (lf 1080963975456096310)))) (node (node (node (node (lf 1106053) (lf 954868683179196480) (lf 1106053) (lf 1106053)) (node (lf 1062946280693907596) (lf 8412535047308448284716) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 132505178579089) (lf 1080980472492589140) (lf 132505178579089) (lf 132505178579089)) (node (lf 1007709) (lf 108861718052886) (lf 1007709) (lf 1007709))) (node (node (lf 7527046280383705464964) (lf 1080987063388209163) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 11437512784544503480342) (lf 7379535399074901999670) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 999920078253801626) (lf 9150666053121420951658) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3408183) (lf 936849888971980842) (lf 3408183) (lf 3408183))) (node (node (lf 10256632915856606773254) (lf 900825483422728216) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1441187618913386528) (lf 8486367067296275890234) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 15772442787) (lf 882806691161735176) (lf 15772442787) (lf 15772442787)) (lf 3457387)) (node (node (lf 123158188531856) (lf 1080963973643681832) (lf 123158188531856) (lf 123158188531856)) (node (lf 58829979607107) (lf 8265096213702441074752) (lf 58829979607107) (lf 58829979607107)) (node (lf 62129856929895) (lf 8191029990041315360788) (lf 62129856929895) (lf 62129856929895)) (lf 102263909990440))) (node (node (node (lf 1409359877) (lf 954873081225707592) (lf 1409359877) (lf 1409359877)) (node (lf 12819226791) (lf 7379562415175108132908) (lf 12819226791) (lf 12819226791)) (node (lf 1728707) (lf 8265123246295321624660) (lf 1728707) (lf 1728707)) (node (lf 3195139) (lf 6494001596149522546714) (lf 3195139) (lf 3195139))) (node (node (lf 1695919) (lf 1117024658043895920) (lf 1695919) (lf 1695919)) (node (lf 16711688377) (lf 8633941017687197483062) (lf 16711688377) (lf 16711688377)) (node (lf 1008927827197329612) (lf 855780694075883568) (lf 1008927827197329612) (lf 1008927827197329612)) (node (lf 3547567) (lf 108863462883376) (lf 3547567) (lf 3547567))) (node (node (lf 837756402512576650) (lf 1117002666804314136) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 13624729795) (lf 1035940076964331578) (lf 13624729795) (lf 13624729795)) (node (lf 13208400238163494748198) (lf 130851011411976) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3252619)) (node (node (lf 1876141) (lf 1026926274868150312) (lf 1876141) (lf 1876141)) (node (lf 121509793849485) (lf 8634103152771341254720) (lf 121509793849485) (lf 121509793849485)) (node (lf 1974385) (lf 7674566191972782178324) (lf 1974385) (lf 1974385)) (lf 864785690750451723))) (node (node (node (lf 188423) (lf 1117002667811340360) (lf 188423) (lf 188423)) (node (lf 132504104607917) (lf 8633977040986658373676) (lf 132504104607917) (lf 132504104607917)) (node (lf 1827027) (lf 8855491114249139077204) (lf 1827027) (lf 1827027)) (node (lf 3244303) (lf 8191102054232423186464) (lf 3244303) (lf 3244303))) (node (node (lf 11879456905) (lf 819749693805658136) (lf 11879456905) (lf 11879456905)) (node (lf 4362575931) (lf 1053954475205410870) (lf 4362575931) (lf 4362575931)) (node (lf 1827023) (lf 7674512142180183867400) (lf 1827023) (lf 1827023)) (node (lf 3391829) (lf 7674737355146901635140) (lf 3391829) (lf 3391829))) (node (node (lf 10478164998020239884300) (lf 1080987063388209176) (lf 10478164998020239884300) (lf 10478164998020239884300)) (node (lf 125907840311429) (lf 9150566947541339553850) (lf 125907840311429) (lf 125907840311429)) (node (lf 109412288167125515646877738) (lf 7010456379322219577356) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (lf 3539325)) (node (node (lf 26940786663433) (lf 128656551526440) (lf 26940786663433) (lf 26940786663433)) (node (lf 5436465223) (lf 1117004871196672072) (lf 5436465223) (lf 5436465223)) (node (lf 974965) (lf 122055723565076) (lf 974965) (lf 974965)) (lf 981884783385329718))) (node (node (node (lf 1138699) (lf 1080980467862077524) (lf 1138699) (lf 1138699)) (node (lf 1466515) (lf 8855419034664868462636) (lf 1466515) (lf 1466515)) (node (lf 16711950549) (lf 8486529217773582450784) (lf 16711950549) (lf 16711950549)) (node (lf 3391773) (lf 111061412429856) (lf 3391773) (lf 3391773))) (node (node (lf 12013723795) (lf 1008906378532012056) (lf 12013723795) (lf 12013723795)) (node (lf 12953575607) (lf 9150593966940080570422) (lf 12953575607) (lf 12953575607)) (node (lf 15101206689) (lf 6493974564656153624584) (lf 15101206689) (lf 15101206689)) (lf 3514795)) (node (node (lf 14966579355) (lf 954857684640038952) (lf 14966579355) (lf 14966579355)) (node (lf 13893165251) (lf 7822320312737077985344) (lf 13893165251) (lf 13893165251)) (node (lf 7315742765) (lf 96766418878476) (lf 7315742765) (lf 7315742765)) (lf 109960223064088)) (node (node (lf 8633913991695816810634) (lf 1053965465221333032) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 16040714439) (lf 8634085142770878251080) (lf 16040714439) (lf 16040714439)) (node (lf 991349) (lf 7231871356900223533078) (lf 991349) (lf 991349)) (lf 900822189384204346)))) (node (node (node (node (lf 1597573) (lf 1026926277485690944) (lf 1597573) (lf 1597573)) (node (lf 7449485359) (lf 9150404810258172526636) (lf 7449485359) (lf 7449485359)) (node (lf 8265082710607389065360) (lf 1117012568046501978) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 761917) (lf 6125039693076896153626) (lf 761917) (lf 761917))) (node (node (lf 1187975) (lf 1053967666190827620) (lf 1187975) (lf 1187975)) (node (lf 101717107859607) (lf 8264979114614571089974) (lf 101717107859607) (lf 101717107859607)) (node (lf 6510321755) (lf 765696606900404250) (lf 6510321755) (lf 6510321755)) (node (lf 3391803) (lf 7674737340853250474026) (lf 3391803) (lf 3391803))) (node (node (lf 13745439023113) (lf 1026926274868150296) (lf 13745439023113) (lf 13745439023113)) (node (lf 106115288670369) (lf 918844287629197370) (lf 106115288670369) (lf 106115288670369)) (node (lf 13134604257418382426180) (lf 12349145096) (lf 13134604257418382426180) (lf 13134604257418382426180)) (lf 3342703)) (node (node (lf 1400995) (lf 112162668757032) (lf 1400995) (lf 1400995)) (node (lf 120410282221763) (lf 9150539929242110165056) (lf 120410282221763) (lf 120410282221763)) (node (lf 13503516619794991923246) (lf 6272586620770541846548) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 13691346984))) (node (node (node (lf 9463472261) (lf 1008916276754251848) (lf 9463472261) (lf 9463472261)) (node (lf 35737416622125) (lf 8265006130714777223212) (lf 35737416622125) (lf 35737416622125)) (node (lf 1744981) (lf 8412724220483030745172) (lf 1744981) (lf 1744981)) (node (lf 3449251) (lf 828755800259641370) (lf 3449251) (lf 3449251))) (node (node (lf 2214731789) (lf 102258474024984) (lf 2214731789) (lf 2214731789)) (node (lf 32439015923739) (lf 7822320307239519846454) (lf 32439015923739) (lf 32439015923739)) (node (lf 12913153249393756454942) (lf 1507451) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3162439) (lf 12752191550) (lf 3162439) (lf 3162439))) (node (node (lf 8043618172539877081226) (lf 131955086458904) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 15235375299) (lf 8043735281518988918842) (lf 15235375299) (lf 15235375299)) (node (lf 127008828350631) (lf 828743704692031500) (lf 127008828350631) (lf 127008828350631)) (lf 3449251)) (node (node (lf 30239724216359) (lf 112163608395816) (lf 30239724216359) (lf 30239724216359)) (node (lf 121510062301325) (lf 8855473088855513284672) (lf 121510062301325) (lf 121510062301325)) (node (lf 1657386792662171728) (lf 8191102047635353419796) (lf 1657386792662171728) (lf 1657386792662171728)) (lf 981879286095626284))) (node (node (node (lf 1237127) (lf 123158993625184) (lf 1237127) (lf 1237127)) (node (lf 1080969475564880044) (lf 1035940076024807468) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 1826967) (lf 8855446081551400173658) (lf 1826967) (lf 1826967)) (node (lf 3162391) (lf 828759099197227040) (lf 3162391) (lf 3162391))) (node (node (lf 14027202705) (lf 112161729118232) (lf 14027202705) (lf 14027202705)) (node (lf 532541) (lf 8265096208204882935862) (lf 532541) (lf 532541)) (node (lf 53332555735073) (lf 6493929528659879837704) (lf 53332555735073) (lf 53332555735073)) (node (lf 3539285) (lf 8781587035567761784900) (lf 3539285) (lf 3539285))) (node (node (lf 2080595991) (lf 1080989262411497496) (lf 2080595991) (lf 2080595991)) (node (lf 8412634141899923931268) (lf 8855446063959214129210) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 131407411962059) (lf 7674539165976971395084) (lf 131407411962059) (lf 131407411962059)) (lf 100064618266635)) (node (node (lf 1400875) (lf 1008922871206674472) (lf 1400875) (lf 1400875)) (node (lf 6375989323) (lf 8486457146985404858440) (lf 6375989323) (lf 6375989323)) (node (lf 974899) (lf 7010456384819777716246) (lf 974899) (lf 974899)) (lf 1026920779659116598))) (node (node (node (lf 614411) (lf 1008926172627337306) (lf 614411) (lf 614411)) (node (lf 12550824099) (lf 8855446056262632734764) (lf 12550824099) (lf 12550824099)) (node (lf 1794139) (lf 9150621011627589025888) (lf 1794139) (lf 1794139)) (node (lf 3162407) (lf 96768163708966) (lf 3162407) (lf 3162407))) (node (node (lf 1220629) (lf 1116992771199516696) (lf 1220629) (lf 1220629)) (node (lf 12819325103) (lf 9150611981338590085174) (lf 12819325103) (lf 12819325103)) (node (lf 7181475939) (lf 828753600028393480) (lf 7181475939) (lf 7181475939)) (lf 3424613)) (node (node (lf 6509830175) (lf 1035922479140667432) (lf 6509830175) (lf 6509830175)) (node (lf 44535120453701) (lf 8486403099391829803072) (lf 44535120453701) (lf 44535120453701)) (node (lf 16175177963) (lf 7674737324360576057356) (lf 16175177963) (lf 16175177963)) (lf 119856096296984)) (node (node (lf 33538393350187) (lf 1080989262411497512) (lf 33538393350187) (lf 33538393350187)) (node (lf 62128917192721) (lf 8634103157169387765832) (lf 62128917192721) (lf 62128917192721)) (node (lf 8121147447) (lf 91269531746326) (lf 8121147447) (lf 8121147447)) (lf 981886982677020730)))) (node (node (node (node (lf 1204363) (lf 1080969472745799744) (lf 1204363) (lf 1204363)) (node (lf 7449468967) (lf 7822257251347178405932) (lf 7449468967) (lf 7449468967)) (node (lf 8855446076609772716176) (lf 1053967670821339236) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 16040845503) (lf 7010483408616565243930) (lf 16040845503) (lf 16040845503))) (node (node (lf 1302667) (lf 1117018061242564708) (lf 1302667) (lf 1302667)) (node (lf 855785096552530086) (lf 8855274924974350483510) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 794717) (lf 101165808132128) (lf 794717) (lf 794717)) (node (lf 3522875) (lf 936849889374634032) (lf 3522875) (lf 3522875))) (node (node (lf 1261025489527668744) (lf 112163608395800) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 106115221553312) (lf 8412616119798322495546) (lf 106115221553312) (lf 106115221553312)) (node (lf 15906676963) (lf 107761266884616) (lf 15906676963) (lf 15906676963)) (lf 3457393)) (node (node (lf 12013854883) (lf 1026922976333217832) (lf 12013854883) (lf 12013854883)) (node (lf 8043708269824413548682) (lf 8855419045659984740416) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16175194319) (lf 7305604288900155785236) (lf 16175194319) (lf 16175194319)) (lf 125353654517800))) (node (node (node (lf 10000375941) (lf 1026930672914726923) (lf 10000375941) (lf 10000375941)) (node (lf 35737416605713) (lf 8855301941074556616748) (lf 35737416605713) (lf 35737416605713)) (node (lf 102762974726246480931749908) (lf 9150593983432754987092) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 3383707) (lf 891813891624452122) (lf 3383707) (lf 3383707))) (node (node (lf 3288473609) (lf 116553870016536) (lf 3288473609) (lf 3288473609)) (node (lf 94905178115550791936065562) (lf 8486403093894271664182) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 15101321435) (lf 828739306377019400) (lf 15101321435) (lf 15101321435)) (node (lf 3342663) (lf 936857586492899398) (lf 3342663) (lf 3342663))) (node (node (lf 1812111373) (lf 1053958868151468056) (lf 1812111373) (lf 1812111373)) (node (lf 112713432342723) (lf 8634031091878768312378) (lf 112713432342723) (lf 112713432342723)) (node (lf 130857387475110) (lf 5682272791614206427148) (lf 130857387475110) (lf 130857387475110)) (lf 3187075)) (node (node (lf 88859811084653856798556166) (lf 1026930672914726952) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8707854109071898132676) (lf 9150666030031676768320) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 132507192107185) (lf 96766955749396) (lf 132507192107185) (lf 132507192107185)) (lf 1080958477897957420))) (node (node (node (lf 40133852274697) (lf 131955086680176) (lf 40133852274697) (lf 40133852274697)) (node (lf 1080969475564863632) (lf 8043735273822407524396) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 122059885166742) (lf 8855464095949909688410) (lf 122059885166742) (lf 122059885166742)) (node (lf 3293463) (lf 855785095008075808) (lf 3293463) (lf 3293463))) (node (node (lf 1812111379) (lf 1080958476085461016) (lf 1812111379) (lf 1812111379)) (node (lf 35738356244527) (lf 8855392018564662329398) (lf 35738356244527) (lf 35738356244527)) (node (lf 1585320401457250336) (lf 7674521149379438624776) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3490139) (lf 8191264204709729747014) (lf 3490139) (lf 3490139))) (node (node (lf 6375596055) (lf 1080992560946429976) (lf 6375596055) (lf 6375596055)) (node (lf 1630279) (lf 9150611983537613340730) (lf 1630279) (lf 1630279)) (node (lf 1071986469458690250) (lf 7010483400919983849484) (lf 1071986469458690250) (lf 1071986469458690250)) (lf 9060024344)) (node (node (lf 90068884478223274941366282) (lf 1117009263874179112) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14027448523) (lf 8265123239698251857992) (lf 14027448523) (lf 14027448523)) (node (lf 811091) (lf 6125039690877872898070) (lf 811091) (lf 811091)) (lf 1053942377691824182))) (node (node (node (lf 1663115) (lf 1117012563415990362) (lf 1663115) (lf 1663115)) (node (lf 1515669) (lf 8855464070661142249516) (lf 1515669) (lf 1515669)) (node (lf 104576584816600607743361050) (lf 8855473108646722584676) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3162411) (lf 107763280150566) (lf 3162411) (lf 3162411))) (node (node (lf 10182981044251920580612) (lf 954865381221548056) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 7084410014100092207262) (lf 9150639002936354357302) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 15504023779) (lf 828755799051681800) (lf 15504023779) (lf 15504023779)) (lf 3359079)) (node (node (lf 53330676293657) (lf 837769590141796392) (lf 53330676293657) (lf 53330676293657)) (node (lf 1477224663142137864) (lf 954875284074168384) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 16175177957) (lf 5903633724897170210836) (lf 16175177957) (lf 16175177957)) (lf 126452897726488)) (node (node (lf 11068532865974057410602) (lf 1117024657037197352) (lf 11068532865974057410602) (lf 11068532865974057410602)) (node (lf 132505178595533) (lf 8855473093253559795784) (lf 132505178595533) (lf 132505178595533)) (node (lf 206716307161204) (lf 891813891356016662) (lf 206716307161204) (lf 206716307161204)) (lf 1053944576715079738))))) (node (node (node (node (node (lf 286739) (lf 1116994971498381370) (lf 286739) (lf 286739)) (node (lf 11879686285) (lf 7822239236948668891180) (lf 11879686285) (lf 11879686285)) (node (lf 114912724066449) (lf 1008922878454530132) (lf 114912724066449) (lf 114912724066449)) (node (lf 1007707) (lf 107762206408726) (lf 1007707) (lf 1007707))) (node (node (lf 112711552868493) (lf 1053965467167572064) (lf 112711552868493) (lf 112711552868493)) (node (lf 11437512784544503578662) (lf 9150638997438796218412) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 120410684874907) (lf 8855491124144743727206) (lf 120410684874907) (lf 120410684874907)) (node (lf 3457325) (lf 828759099868315690) (lf 3457325) (lf 3457325))) (node (node (lf 30238650343447) (lf 1053944574500093976) (lf 30238650343447) (lf 30238650343447)) (node (lf 1441187619047702560) (lf 8043645209526441345082) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 15504007363) (lf 7305703361494888349704) (lf 15504007363) (lf 15504007363)) (lf 3359083)) (node (node (lf 123158188531870) (lf 1008906378532012072) (lf 123158188531870) (lf 123158188531870)) (node (lf 936859236700815496) (lf 1080976073640771648) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 15906480301) (lf 7010438369321756573716) (lf 15906480301) (lf 15906480301)) (lf 136348770959384))) (node (node (node (lf 1597603) (lf 1116998270033264704) (lf 1597603) (lf 1597603)) (node (lf 11745452199) (lf 8633913990591875072044) (lf 11745452199) (lf 11745452199)) (node (lf 14295916739) (lf 1080992567120494698) (lf 14295916739) (lf 14295916739)) (node (lf 15973728446) (lf 87971265249306) (lf 15973728446) (lf 15973728446))) (node (node (lf 1695879) (lf 1080992562489983082) (lf 1695879) (lf 1695879)) (node (lf 12953526455) (lf 8265006136212335362102) (lf 12953526455) (lf 12953526455)) (node (lf 15101305045) (lf 101166479269930) (lf 15101305045) (lf 15101305045)) (node (lf 3473729) (lf 107763951239216) (lf 3473729) (lf 3473729))) (node (node (lf 50031738707987) (lf 1035937872303685656) (lf 50031738707987) (lf 50031738707987)) (node (lf 13356277955) (lf 954875283671515194) (lf 13356277955) (lf 13356277955)) (node (lf 61029808136231) (lf 8191291192222633558024) (lf 61029808136231) (lf 61029808136231)) (lf 3424627)) (node (node (lf 15369347235) (lf 900825483422728232) (lf 15369347235) (lf 15369347235)) (node (lf 130306155323595) (lf 8855446067257749012544) (lf 130306155323595) (lf 130306155323595)) (node (lf 16040911055) (lf 7010483405318030360596) (lf 16040911055) (lf 16040911055)) (lf 136348770959400))) (node (node (node (lf 1613957) (lf 1080973870792310856) (lf 1613957) (lf 1613957)) (node (lf 132503030849709) (lf 8265042159511796252716) (lf 132503030849709) (lf 132503030849709)) (node (lf 14832803989) (lf 8634112170965712289876) (lf 14832803989) (lf 14832803989)) (node (lf 3195149) (lf 6494001599448057430048) (lf 3195149) (lf 3195149))) (node (node (lf 11879456909) (lf 128649974317080) (lf 11879456909) (lf 11879456909)) (node (lf 104466155454618) (lf 1008918478931623990) (lf 104466155454618) (lf 104466155454618)) (node (lf 14967070927) (lf 6493920521460625080328) (lf 14967070927) (lf 14967070927)) (node (lf 3342667) (lf 15973417070) (lf 3342667) (lf 3342667))) (node (node (lf 4093812749) (lf 1026943867054456856) (lf 4093812749) (lf 4093812749)) (node (lf 125908377215173) (lf 8486484160886587736122) (lf 125908377215173) (lf 125908377215173)) (node (lf 61030076604459) (lf 6125012663782550487052) (lf 61030076604459) (lf 61030076604459)) (lf 3441021)) (node (node (lf 1035923583015338118) (lf 123158993305640) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 8707854109071898083468) (lf 1035940077903855688) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1085498367919390896) (lf 8191246162823429537812) (lf 1085498367919390896) (lf 1085498367919390896)) (lf 112162400985142))) (node (node (node (lf 79174032212100) (lf 1026937272333533268) (lf 79174032212100) (lf 79174032212100)) (node (lf 1499315) (lf 9150539918246993887276) (lf 1499315) (lf 1499315)) (node (lf 2040033) (lf 8855491117547673960538) (lf 2040033) (lf 2040033)) (node (lf 3522841) (lf 7305793446681575456800) (lf 3522841) (lf 3522841))) (node (node (lf 12013707411) (lf 112162400288792) (lf 12013707411) (lf 12013707411)) (node (lf 106115691405471) (lf 9150566945342316298294) (lf 106115691405471) (lf 106115691405471)) (node (lf 15101305041) (lf 7010456377123196321800) (lf 15101305041) (lf 15101305041)) (node (lf 3408225) (lf 8191291228506517274698) (lf 3408225) (lf 3408225))) (node (node (lf 14966595743) (lf 864785690750451752) (lf 14966595743) (lf 14966595743)) (node (lf 13490512067) (lf 9150639005135377612858) (lf 13490512067) (lf 13490512067)) (node (lf 1941613) (lf 7453250294686092181516) (lf 1941613) (lf 1941613)) (lf 102263641554968)) (node (node (lf 129205167038635) (lf 1117012562409111592) (lf 129205167038635) (lf 129205167038635)) (node (lf 14966972619) (lf 9150566955237920948296) (lf 14966972619) (lf 14966972619)) (node (lf 1859763) (lf 8191075027137100775446) (lf 1859763) (lf 1859763)) (lf 1116992772206690358)))) (node (node (node (node (lf 1138821) (lf 981890280943468608) (lf 1138821) (lf 1138821)) (node (lf 3288719403) (lf 8486322023603420708908) (lf 3288719403) (lf 3288719403)) (node (lf 132505178546321) (lf 1117009269511618644) (lf 132505178546321) (lf 132505178546321)) (node (lf 1007677) (lf 114359276273686) (lf 1007677) (lf 1007677))) (node (node (lf 918828891447050372) (lf 1117015861950873696) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 101717107957927) (lf 918836590779252790) (lf 101717107957927) (lf 101717107957927)) (node (lf 990912328639266970) (lf 720650715424620552) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3424567) (lf 999900283755282474) (lf 3424567) (lf 3424567))) (node (node (lf 12282159251) (lf 954868679756480536) (lf 12282159251) (lf 12282159251)) (node (lf 106115691389105) (lf 8633941019886220738618) (lf 106115691389105) (lf 106115691389105)) (node (lf 8634112179769926238370) (lf 891813890416492552) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3162479)) (node (node (lf 1335331) (lf 1116992771199516712) (lf 1335331) (lf 1335331)) (node (lf 12175328513094792527882) (lf 8412670166292385923136) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 62129856929839) (lf 82473304375316) (lf 62129856929839) (lf 62129856929839)) (lf 105562176487464))) (node (node (node (lf 4630585349) (lf 954873081494143048) (lf 4630585349) (lf 4630585349)) (node (lf 16040452263) (lf 918839888643096620) (lf 16040452263) (lf 16040452263)) (node (lf 1728659) (lf 8412697198885266473044) (lf 1728659) (lf 1728659)) (node (lf 3252619) (lf 828753601236353050) (lf 3252619) (lf 3252619))) (node (node (lf 7600842271574581133446) (lf 1117024658312331376) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 136352328261814) (lf 8855301946572114755638) (lf 136352328261814) (lf 136352328261814)) (node (lf 1826911) (lf 936845487368699952) (lf 1826911) (lf 1826911)) (node (lf 3178821) (lf 8781541988576371720240) (lf 3178821) (lf 3178821))) (node (node (lf 981871590588432522) (lf 123158993305624) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 14161600707) (lf 1053954475473846330) (lf 14161600707) (lf 14161600707)) (node (lf 13208400242012120989734) (lf 5534689831825006821388) (lf 13208400242012120989734) (lf 13208400242012120989734)) (lf 3375481)) (node (node (lf 1876101) (lf 1053947873035026472) (lf 1876101) (lf 1876101)) (node (lf 121510062301381) (lf 8855464081656258527296) (lf 121510062301381) (lf 121510062301381)) (node (lf 62129856946257) (lf 87970862596116) (lf 62129856946257) (lf 62129856946257)) (lf 900814492534374444))) (node (node (node (lf 319495) (lf 1117002668079775816) (lf 319495) (lf 319495)) (node (lf 132503030833297) (lf 8855337969871575646252) (lf 132503030833297) (lf 132503030833297)) (node (lf 1728711) (lf 9150639019429028773972) (lf 1728711) (lf 1728711)) (node (lf 3260687) (lf 91270202834976) (lf 3260687) (lf 3260687))) (node (node (lf 14026940553) (lf 837764092583575576) (lf 14026940553) (lf 14026940553)) (node (lf 4094124077) (lf 1080976072969682998) (lf 4094124077) (lf 4094124077)) (node (lf 1826975) (lf 8191020976244990836744) (lf 1826975) (lf 1826975)) (node (lf 3424597) (lf 108864805060676) (lf 3424597) (lf 3424597))) (node (node (lf 2214846491) (lf 1117015860944044056) (lf 2214846491) (lf 2214846491)) (node (lf 125908377182341) (lf 8412724206189379584058) (lf 125908377182341) (lf 125908377182341)) (node (lf 109412288176132714901618730) (lf 7231817308207136849932) (lf 109412288176132714901618730) (lf 109412288176132714901618730)) (lf 3383707)) (node (node (lf 162730942472230) (lf 131955086458920) (lf 162730942472230) (lf 162730942472230)) (node (lf 6376005711) (lf 8043735289215570313288) (lf 6376005711) (lf 6376005711)) (node (lf 1007735) (lf 5903651740395191353366) (lf 1007735) (lf 1007735)) (lf 981884783653765174))) (node (node (node (lf 106507) (lf 1117009264881107028) (lf 106507) (lf 106507)) (node (lf 12550856883) (lf 9150566939844758159404) (lf 12550856883) (lf 12550856883)) (node (lf 16711852233) (lf 8855464099248444571744) (lf 16711852233) (lf 16711852233)) (node (lf 3440925) (lf 114359947362336) (lf 3440925) (lf 3440925))) (node (node (lf 12013756563) (lf 1026920777309929496) (lf 12013756563) (lf 12013756563)) (node (lf 12953575599) (lf 8486529194683838267446) (lf 12953575599) (lf 12953575599)) (node (lf 1013431976714698912) (lf 828750301493461000) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3539297)) (node (node (lf 12819095703) (lf 981879282806915112) (lf 12819095703) (lf 12819095703)) (node (lf 15503777987) (lf 8043681241621995257920) (lf 15503777987) (lf 15503777987)) (node (lf 7584194661) (lf 12349177868) (lf 7584194661) (lf 7584194661)) (lf 13691314200)) (node (node (lf 8633913990596238000266) (lf 1080987063388209192) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 16040845519) (lf 8855446071655795523656) (lf 16040845519) (lf 16040845519)) (node (lf 958565) (lf 7305658333195195957270) (lf 958565) (lf 958565)) (lf 112162669420602)))) (node (node (node (node (lf 1204359) (lf 1053947873035026439) (lf 1204359) (lf 1204359)) (node (lf 3154468903) (lf 7084387488397454164012) (lf 3154468903) (lf 3154468903)) (node (lf 8855378520966094717072) (lf 1080987069562355808) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 14020074998952721350716) (lf 6272613645666841002010) (lf 14020074998952721350716) (lf 14020074998952721350716))) (node (node (lf 1302673) (lf 1053967666459263076) (lf 1302673) (lf 1302673)) (node (lf 105015642841255) (lf 8412553067204515938358) (lf 105015642841255) (lf 105015642841255)) (node (lf 6241869909) (lf 101165405528090) (lf 6241869909) (lf 6241869909)) (node (lf 3440955) (lf 8781541985277836836906) (lf 3440955) (lf 3440955))) (node (node (lf 18143619768329) (lf 1053947873035026456) (lf 18143619768329) (lf 18143619768329)) (node (lf 106115624272048) (lf 7822320309438543102010) (lf 106115624272048) (lf 106115624272048)) (node (lf 1603345246266892386) (lf 7305766411889671651336) (lf 1603345246266892386) (lf 1603345246266892386)) (lf 3375473)) (node (node (lf 1466531) (lf 954865381221548072) (lf 1466531) (lf 1466531)) (node (lf 129206375243971) (lf 8265123235300205346880) (lf 129206375243971) (lf 129206375243971)) (node (lf 132507192090855) (lf 828747003763834900) (lf 132507192090855) (lf 132507192090855)) (lf 116557292929064))) (node (node (node (lf 10000343173) (lf 1008916277022687304) (lf 10000343173) (lf 10000343173)) (node (lf 35737416622121) (lf 8412580083304722071596) (lf 35737416622121) (lf 35737416622121)) (node (lf 51132995625029) (lf 8486511196778003169364) (lf 51132995625029) (lf 51132995625029)) (node (lf 3482023) (lf 7010528444612839030810) (lf 3482023) (lf 3482023))) (node (node (lf 3288473613) (lf 105557411561496) (lf 3288473613) (lf 3288473613)) (node (lf 94905178124558541550665770) (lf 8043681236124437119030) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1576312652513787934) (lf 5460866824533992112136) (lf 1576312652513787934) (lf 1576312652513787934)) (node (lf 3211591) (lf 891820490707484740) (lf 3211591) (lf 3211591))) (node (node (lf 2214813717) (lf 136353133035544) (lf 2214813717) (lf 2214813717)) (node (lf 1613893) (lf 8265096210403906191418) (lf 1613893) (lf 1613893)) (node (lf 130857387704518) (lf 7010429357724455305228) (lf 130857387704518) (lf 130857387704518)) (lf 3473785)) (node (node (lf 56628003282983) (lf 954873077803057192) (lf 56628003282983) (lf 56628003282983)) (node (lf 130306155323533) (lf 9150620994035402981440) (lf 130306155323533) (lf 130306155323533)) (node (lf 1657386792662171696) (lf 91269397528596) (lf 1657386792662171696) (lf 1657386792662171696)) (lf 1008900883591462956))) (node (node (node (lf 1368199) (lf 123158993657952) (lf 1368199) (lf 1368199)) (node (lf 1080961229026328720) (lf 1053954474534322220) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 1630359) (lf 9150593986731289870426) (lf 1630359) (lf 1630359)) (node (lf 3211543) (lf 7453277327278972731424) (lf 3211543) (lf 3211543))) (node (node (lf 7674638256168252833928) (lf 1008900880973791256) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 499757) (lf 8412670160794827784246) (lf 499757) (lf 499757)) (node (lf 1585320401457348688) (lf 828744803935240200) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3359067) (lf 122058944790596) (lf 3359067) (lf 3359067))) (node (node (lf 4228112411) (lf 1117018059967332376) (lf 4228112411) (lf 4228112411)) (node (lf 8412670170696942895236) (lf 9150593969139103825978) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 131407411962027) (lf 6125039685380314759180) (lf 131407411962027) (lf 131407411962027)) (lf 116557292929035)) (node (node (lf 58827831877675) (lf 1026937269984591912) (lf 58827831877675) (lf 58827831877675)) (node (lf 7449731147) (lf 8634031099575349706824) (lf 7449731147) (lf 7449731147)) (node (lf 1007715) (lf 7231817313704694988822) (lf 1007715) (lf 1007715)) (lf 1026920779927552054))) (node (node (node (lf 1155211) (lf 1053962168901124186) (lf 1155211) (lf 1155211)) (node (lf 12550824083) (lf 9150593961442522431532) (lf 12550824083) (lf 12550824083)) (node (lf 52232909840411) (lf 8855491120846208843872) (lf 52232909840411) (lf 52232909840411)) (node (lf 3309863) (lf 12349390886) (lf 3309863) (lf 3309863))) (node (node (lf 5704425491) (lf 864793387331960856) (lf 5704425491) (lf 5704425491)) (node (lf 12819325087) (lf 8855473083357955145782) (lf 12819325087) (lf 12819325087)) (node (lf 7181492323) (lf 7305658325498614562824) (lf 7181492323) (lf 7181492323)) (lf 3457381)) (node (node (lf 4362346521) (lf 1053936877918584872) (lf 4362346521) (lf 4362346521)) (node (lf 40136939708425) (lf 8633977051981774651456) (lf 40136939708425) (lf 40136939708425)) (node (lf 15906726117) (lf 108861046964236) (lf 15906726117) (lf 15906726117)) (lf 123154362794008)) (node (node (lf 26941055131661) (lf 1117018059967332392) (lf 26941055131661) (lf 26941055131661)) (node (lf 12396716465226540187664) (lf 8855464086054305038408) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 7986798647) (lf 828759098526138390) (lf 7986798647) (lf 7986798647)) (lf 1008908580172857402)))) (node (node (node (node (lf 1335435) (lf 1080969473014235200) (lf 1335435) (lf 1335435)) (node (lf 11879702699) (lf 8043618180232095678508) (lf 11879702699) (lf 11879702699)) (node (lf 1728595) (lf 1080989268585611364) (lf 1728595) (lf 1728595)) (node (lf 1949918) (lf 7231844337501482516506) (lf 1949918) (lf 1949918))) (node (node (lf 1433739) (lf 1053968765970890854) (lf 1433739) (lf 1433739)) (node (lf 855785096552530070) (lf 9150422830154240180278) (lf 855785096552530070) (lf 855785096552530070)) (node (lf 761941) (lf 891800695404544032) (lf 761941) (lf 761941)) (node (lf 3350935) (lf 12349472816) (lf 3350935) (lf 3350935))) (node (node (lf 1269787) (lf 954873077803057176) (lf 1269787) (lf 1269787)) (node (lf 4765294659) (lf 8486403096093294919738) (lf 4765294659) (lf 4765294659)) (node (lf 15369789637) (lf 7674737322161552801800) (lf 15369789637) (lf 15369789637)) (lf 3482023)) (node (node (lf 15235080355) (lf 1035930175722176552) (lf 15235080355) (lf 15235080355)) (node (lf 8634004080183119200394) (lf 9150566950839874437184) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16175194287) (lf 6125039689778361270292) (lf 16175194287) (lf 16175194287)) (lf 126453166161960))) (node (node (node (lf 1155205) (lf 1026930675532202056) (lf 1155205) (lf 1155205)) (node (lf 62126769446957) (lf 9150449846254446313516) (lf 62126769446957) (lf 62126769446957)) (node (lf 12544308438262509764628) (lf 8486529211176512684116) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 3178761) (lf 8191210137324945391642) (lf 3178761) (lf 3178761))) (node (node (lf 5435957257) (lf 119852807553048) (lf 5435957257) (lf 5435957257)) (node (lf 105015911276699) (lf 8633977046484216512566) (lf 105015911276699) (lf 105015911276699)) (node (lf 15101321423) (lf 7305541231908302716936) (lf 15101321423) (lf 15101321423)) (node (lf 3424585) (lf 999907981276201030) (lf 3424585) (lf 3424585))) (node (node (lf 4093861909) (lf 1008926169741606936) (lf 4093861909) (lf 4093861909)) (node (lf 117111747289283) (lf 8855392020763685584954) (lf 117111747289283) (lf 117111747289283)) (node (lf 1071983720075411622) (lf 5903633720499123699724) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3219847)) (node (node (lf 88859811120682653817520134) (lf 1053952271081603112) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8117504253868195217548) (lf 954875284611039304) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 132507191877809) (lf 882806691967041556) (lf 132507191877809) (lf 132507191877809)) (lf 1116987274916986924))) (node (node (node (lf 40134926082057) (lf 136353133191288) (lf 40134926082057) (lf 40134926082057)) (node (lf 1466419) (lf 8265096202707324796972) (lf 1466419) (lf 1466419)) (node (lf 1843413) (lf 9150612001129799385178) (lf 1843413) (lf 1843413)) (node (lf 3326231) (lf 882806692772347936) (lf 3326231) (lf 3326231))) (node (node (lf 1812127763) (lf 1116987273641295896) (lf 1812127763) (lf 1812127763)) (node (lf 35738356244511) (lf 9150539923744552026166) (lf 35738356244511) (lf 35738356244511)) (node (lf 1585320401323032608) (lf 82472499068936) (lf 1585320401323032608) (lf 1585320401323032608)) (node (lf 3277151) (lf 8781560015069509140550) (lf 3277151) (lf 3277151))) (node (node (lf 6375858207) (lf 1117021358502264856) (lf 6375858207) (lf 6375858207)) (node (lf 12027628456416746422278) (lf 8634112156672061128762) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 1071986469458690218) (lf 7231844329804901122060) (lf 1071986469458690218) (lf 1071986469458690218)) (lf 9328459800)) (node (node (lf 90068884532267569981440010) (lf 1008926169741606952) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 14027448519) (lf 8412697192288196706376) (lf 14027448519) (lf 14027448519)) (node (lf 811059) (lf 6493974572352735019030) (lf 811059) (lf 811059)) (lf 1080963973643681799))) (node (node (node (lf 1155085) (lf 1117012563684425818) (lf 1155085) (lf 1155085)) (node (lf 12349489300) (lf 9150611975841031946284) (lf 12349489300) (lf 12349489300)) (node (lf 122610379350219) (lf 9150621013826612281444) (lf 122610379350219) (lf 122610379350219)) (node (lf 3195179) (lf 7674737338654227218470) (lf 3195179) (lf 3195179))) (node (node (lf 14295408787) (lf 981886979388424216) (lf 14295408787) (lf 14295408787)) (node (lf 1581121) (lf 9150666024534118629430) (lf 1581121) (lf 1581121)) (node (lf 15772459235) (lf 7305676339897124077576) (lf 15772459235) (lf 15772459235)) (lf 3408231)) (node (node (lf 123708011454623) (lf 900819985864507432) (lf 123708011454623) (lf 123708011454623)) (node (lf 13490512009) (lf 981896881838440512) (lf 13490512009) (lf 13490512009)) (node (lf 16175177933) (lf 6124994653782087483412) (lf 16175177933) (lf 16175177933)) (lf 128651921014808)) (node (node (lf 11068532865974057410572) (lf 6863008545114027376684) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 132505178595529) (lf 9150620998433449492552) (lf 132505178595529) (lf 132505178595529)) (node (lf 206716307161204) (lf 12349259798) (lf 206716307161204) (lf 206716307161204)) (lf 1080966172666970119))))))
set_option maxRecDepth 524288 in
private def p27971 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x10f221dc5f108750ade30482b688fb181c23e447b8c0e11ea389c6071e010af630482bc8577182415d42b98c120ae221cc5f108711c461698eee8a3717bc28d45158bde145228bc5ef0a2d1c3e39a87268e031cd438046bf8e6a1afa347c7350d1d198e39a86628deb1cd437a46ed8e8a1d0a342c7450d0919b63a2866c83771cf40dd46298e7a18a2356c73d0e1d1aae35686aa8d3b1ab434e46898d5a1a2233dc6ad0cf519ce35686728ccf1ab433346eb8dda1baa36ec6ed0db91b4e37686d28ce31bb4338470d8e3e1c32381c71f0e051b0638f86c08def1c7c37b46318e9e18c2383c74f0e0d1bf63a786fc8d3f1a7c38a46e38d3e1b8a370c6e10e251b7e38886de8c5b1cfc31646178e9a185a3a3c74b0c2d1d0e3a186168e831d0430b472b8e92185a394c7470c2d178e39585e28e471ca42f146318e46178a005c631001518b6316800a8c5318a40054fb38452166417481f09f37015c7cd4f4980f63d227a2c07b1e893d1e03d8f469e4f160c793439d80fa0e72047c077011d023603b808c838b015c0e2439f80fa0e7a0e4c0570391071e02b81c68397015c0e541f180f607c20f4c07b03d107ae03d81ea83db01ec0f64f0b80f63c2a0f7c07b03dd0dc602c837082230154088408b80ee022a044c07701113bfe03c8efe825f01e4097412d80f204b2099c0790265058e0b18f7f80aa3dfa7d8c50b00513e3605e8f8c9f5f06c47d6c5830c35030e02a8163022100d601a80c31e3d04a603881288cd313a430d41df82ce13940c24129825219a40ef4fab885612427d4c57b04191a062cc86248cd31a0433446c78d3e1b1a033c03900cd19fe0c981b08c9f19fc0ef406980a600e403440918c9e02427d3c0391e413e9606a8fa387c202ba319c63301093e0e35a863e8d871cfc36143a180fa0e827bec24f015d1c960688184874701f41d146c982ae01c436440078506001a364c0df05063e2a33bc09b04b51976015808487ef1b241fb46518ca20242324c44908e5190e0258117021506ee324809082131d1439285e2800f012c08486e10cee06ec00380031ef9042602586430cba04227c0c00b01223e0431646838dc21a0a396c07b1f051ac639686b08d7b1a7c35e46338c660242325c64b01213e867ce830c9f0b064c7c2471d80ae1c720edc07303b53e7e169823906191a563a286948d031c443404f8980ee031c1038f889f3b1ccc3524f9b844207122fec5fd1f33185c39887450e8519e638f86788bff17b421084970bfd18e631c86d28e3b088438e46d98e8a1b62350c58b0a711a4e349874f0d411cce39a87328d9b1d143664f97860a18f631e86929f0f0c740628f869f2b0f8c057403d812e027401e4f9380aa05bc14981108cff02447c0867e8cfb1cf433e4f8d809e07347c64f8b809a02447c5810c9f231d3c3494f8f81a613b40c54f8d805a0182323c73f0c8d3c362f186171e1a1c8a7bcc5e31ef21bc27c4c03f011119d639f867e8c67192439e86448c5719d433b862b0c6618fc35d8f888c9b19340484f899f120192084c0610002042232cc72d0cb13e2e32c872d0c993e2600283609f0f01dc01e46558e7a19527bbc06101223ddc31f4f85845a015c14881c49f0706540f846b58e7a1ad27c0c73f0c9504c603c81308c5f0244326862f0cb2042a7bfc0e302213df608480611ef7195439e863e8ca71cfc3294f798e9e1c8a794c07d1e511c263a287089eef1cf4324403d807a02227bac057045a1c760c981c480d7014c03546918b6e18de31b871c826b01e409a463b8b3618820cfc63b0d2106760ce819f0bd517fe21d86d30bfe18e631c87389ee712740bc84d88d431a841834f71866e0f1a7b7c5f30bf53db609181488c6b1ccc31a86a506093dae133827e9ed31bac31c86a9060d3d9e79680288c7b18f43504e478372391a7b2c24314f93d8e350868b8e9e1a2a7b0c6cd0e8a1b9a7afc4a50c353d760dc82868e4f1c9c2f14f5b881a171a7acc66f0d9f1cd436746658c7219927abc6dd0dda1a6a36bc74f0dad3d5606882529ea711ec7a8c5e30db61cd43934f4f858e0b2413a81ea9e9b3d2c2f5424984a209240574f4b804600942874f49834608ac0f54f47845207a27a2c22703d53d0e255858306920ef27a0c579094a0e641de4f3f8bf6135c20ec7330e6a1ba2209c4130136107279ec011004a0d4a0cbc197032a0b2a79dc2c705963ce603d8195045207aa79bc2e9058d019e02980cd00cd3c661968f189e6b01f41f2832d07453cce04d80ab0309196e388865a9e63028405380289e5f185c37a87350e8d3cb60cb8f2b833217aa794c3e707453c9e2bf858714f93c961f780ae9e4712a41e14f2181963c7e0298066831b038c0814187831a025c0c34f1d8b0e186a78dc3e108353c6603e83e507393c5e275861a9e2b10b42178f109e27185c18287430e8a1a8a788c1af035200a2787c4790c2e1b5c786c74f0e813c2e0cd81e89e1317b42fe85171e0f1cc4379c7450de51a1e0fe86170d0e1c7c3a44f058b0e3c0e254861a9e03125423d4eff81e204ba77ec5e50a7614dc11781c48c0317b43004efb8bda17d42ff4ef985aa0b445884ef785aa0b5c51e4ef5884e10a401449f98ada27e2779c571047e16e2778c60904c20b6c16682b69ddf08fc2b881fc9ddb06e40e745fb8bda17ea775c3f31831) (ReplayFast.packedGroup 6 0x15ec44e90b91155339e18783151baa3c7c70e811719cd436603b80791c2a364c0a08d46a1af0fc47dac72b0c6e16d264ac60900f601e415e8c951f6943562bd861aa1a7160410650d18ada075c15e854b219f1c3434c46918d221caa866c72b0dee145270bc1b91c61365603b807b00f2352470b81411b29432e386854aa19301dc106809304b5431e27b856d03ae40be817854aa18b18241679092a187216c7dc8858a183048c43b509780fa01e484b50bf80fa1ed47f887b89f9f01f403d8fcea17b3ee40d850bba17622a42b887baa17715a42b687bca17313d428b50b78c12424a85ad0b50ade15ac45450b5912e15a444d4da7860a1a946a6c7330c0134de03b80791a6e35326aec2d90c450a262fa82889a6f34dc6d3813d1ab91a3634a868c9a9b353470e50b38412095a858c07700f2386c6a581411b2d0a2614485fb215f067c39d50ad82463ed415c50a780fa01ec2b68573214e1f72855c41b078542a603e80790856123a853cfb90fad429631c843aa147007404e81109aab050409b8d54a143027c0498256a13f18dc3955035a06a1ca284ed0470871426e2cc85c6a13317b42fd87311b331bcc37685d70a2d35366cc81411a9934de09b81391a6d425e21584c909213e6e113819b038d110e068909503263e6c11081b104a6095c2be84fd0a460c4c133861b0bd609fc14f8443031942561109090a12715b40eb87411f220ada0d0c1a1034617aa848c193038d423e068831504a542361cf83a32117129482b508982d60b04096508782ca02ba842c4a90756186a6e0c0d102ce02ba6dfcdc106f636fa841c19503d14206012905f20ff3bd4081507d8ade417283dc4f51e1141e628d8f079e0e17ea83bc4f50a2941d60238fbca0e7419c057807905953e662f68efb05a63e62838c2d3047e3c4a837c5b70a6318dc39b428d87da187a142c2850baa0a32198c4530662187c2988370a0db151c1c7506b84460bf2834c6eb0e8d419e03d8229015d419635183068c5f013431750638322076a830c0470051417e28385eaa09b092c2c38087041936361f2904c9b1336342298d8884bb117c232835284ab097404c8254a0bb13cc28b505b8dfa1bc282cc4a70c35415e215848aa0ab03940965053868a148a828c66d0dcd413e2ba861aa09b0cb41b8504b8dea1c2a1adc57d0b950d461a8801506b5412639586370b710236064808ca08f1b4c3a35045892a1362821c425089541061a4844a8a9b1cac386854c86531794291804706520d4a81fc1e7059540f63678696a07712941cc8488a07319c43a3441d883a17ea81bc6d30e7217ea81ac6cf087540ce39885faa0631b9c37486cd0e6610ec2e985fa8a07140c2808028a00b1274802502f8e0e1d02816c425091140ae250861aa05312a43a24f7d848e3df27c1c4971f05409e2cf80aea04b3e74183502382e613ba810c2310b55407e2bb861aa03b16ac1188622a037159c30d501985b20c1a80bc24d063519ae7c8866aa02b079c2af50138926186a808c6170b9e17ea807c1e7201b09a4162500b832a07aa804c26905d2188c31082c504560fbc2d550078bf61ccc385500580e201bc801c2d5029705ec0a550018d2e3ffe39985fa9ffb0f8420880ae9ff70fa42d54f83884211f271fc077018a02ba700c4a5091d1c8e29587030e4537666ec81551c0137666ec8dd502ba38fa6ecc15b02ae057c6ec4e0182b2055c70043618c8e1ada032c3611f0601927d1c16701a63e8a322c6550c8902de282855c810b02dc0424ff9802e04ba263c4c7085612227fbc16901d604b27fac587078912162428efe9fe705a40884ff18856128425c84889fdf03940b0c161025902e605c8085806202127dcc5771f713fb6096813101e212227d8c257015a105a773c4550c453b762868fb09db73b741e783d91db53b7677383cd1db93fae29885ea9fd3143c2f54fe781a2060a197c331065e17aa327c20904a5086603982190566193a7f2c32b06a50f7e1ef83709fc7167430f4fe18c7e0f3c0dd4fdf80aa05bc0574fdd8982188a7edc5790ac53f667b183049faf168c30f4fd5801e3c7a7e9c4ff0a453f462ba8fcf8b3215827e6c3b50c3517062e0861a9f9705c417e4fc98956186a7e3c57f0c350b9e17380ae9f8b179c13f4fc3844605c47d24f2582e23c927e0c5050ac53efe18f835e9f7b0cac1ab4fbb853217aa792c2311e493ee627f85628417082c0444fb7870601aa005c65b0015082e105861a9f6b3e443a04f7f804e0d52777c1bb0ca218fc35e8eee9e033cb40d84eef80ca00141af43f783760fda2f1c69d0bc51b7e13482ca8123024436f84b681db03b4088474f85fa08c430f473d85261cf23a6c16f1efd1d2e35586168e9310142e547458af2186a076c0ed04fd1d0e26884728e7f185c355830686570cac19485ea8e7b3e4c07682cb0e6b0bf411887278982187a38fc0cb006e3c7a38ac0d3082918ce03786328c57014431546c984361b22321c1510c851976037865c80cb012c032406180960182031c04b00c5153e302854e8a9b18142a6454b8c0a152a2a4c6050a9111e630384788a3317bc28c408580de02120eec07303b90d8e028836286c301441b0438f80ea0e3a1afc05106bd0d960288364837f013c0df41bd809e06f2086c04d0219042e026810a887f17c421f443d8be2)) (q (ReplayFast.packedGroup 6 0xb3c2f68609024610843a086d70e0e3e0c23d87c707aa048c3e5849f214e1d4c167807700da01ec03c885709521f9420187dd03ae0e346a48dd1192a0204041815d0bbe0994131854b0c5a163c3254857895234ca429cd81094e1f3c091848f80f601e471a81d70fba1d143e341fba1461e2c2a18859091e360442981fb20b221d20fdc5ed013e01dc03d801f00f212640918261059e182471a8d4b1ba607ec30b869d05720a0c0e28e2e90a7150c851878b04c20b3c2f6860900ee003c03c856710a612640918617192a352c6e9869d03ee0ae471c82d905060c642218e2e90a721642478d8108be21d2247c54310b2220c247885710ca216c24c885290b7075c2b68261059e216c64a4857859e15b46d0448f90b2220c24788890e8a215a247c883091e21ac201885090b7048c429cd5910c5123e2a18883059e182424f848f10b617d42f68d33217617f2247c5431106127c2fa82cf0bda1824201848f0ace17f2247c07d00f601e42b185e5091e214a201c07d00f63ee403b8021001e15e42014d698b16189269fc5751f9d220e2a18859110612842548d3f04c2075c2b68493059e43b464a4d3f8a86216444184a90942124c30c885384c20b3c304885b0bea17b403e807b0ac613c46c388511e1a108442948838926186413085f5059e17b4304807d00f6219442b84a510ea10840918d3f11123ee42b1888309e215cc7864d3f84c20b3c2b690e49a6b1b4c21c489b8afa186a44bc7311df5216624e8543059e17b4304878b10b234d42fa85fb0e621bb42b385710ada15cc44d8fcf112d34d624e85ed214e34be37687310c01339e28285a10ac9216603e807b1f72127416785ed0c1201dc03c88591df61cc437685670ada186c6b48e3503f6352a42cc07d00f63ee43ee81d71d211fee2c5876185b218822a1c78b0f521d842a147b382460ae22a1c7b3093e0b4413085f50c12150a3ddcda51b2e04e469a47b985a234fa2a1c5ed00fa01ec2fd87310dda159c3d887b9021213c42b187bb0a86151474547b980fa01e420f84211c021ed23b0c78b1b021ed4091845f0ec2027404980790f7206140bc8e1a8f17428c1568ce70f161fec42c87a91a5e0b442fa8609203636c43d98d810f6a126486f4db185a2368624f8d3f8bea182486f4d338afe438a201c3c50786100c1ab4d2f8bea34bc3d984ab0f6134be24990370ec201f403c80f90876107c21087b5217e12440bc84af2062136242cc85904660c3c6998d2f035a18243eb856f05a234fc24f84990f9636043e74d3f8bda1bb469ec7190b6e34de2c586209a5f216404f801f038a34ba699c09f003e07146ca87e51a5f0c3c18a827d1a6634dc1598d3c90b301dc03d820d0ace161c2bd858510b217d43e348598bf61cc4379885b217221623fdc2ad19ce1f0c2fa90330f161eac13e90a3055a339c3e185f5013e01dc03d801f00f21bcc0e2878d0bf61cdc33c87fb041a08cc1878315039e34dc69e82831a5e04dc09e8d3e9b2b01dc03d824d21a51fee2b3857b0b0a1ff485c87fa99c71864106478b855a339c3c587c31af617d42f6807d00f60b5c67187f9093a3bec39886ed0c0a1ff47dc90990ff535ee03e807b0ada15cc3fe8fb90ff5338e2fa8ce30fea35962508d5899c7338c30d84a90fdd338e24c860705ae159c86f478ba146338c6b2809d012609f46bd8d33062a0c440c2878b094212a48764d7b81263f526b2cce32146027c00f81c503e601f4007807b03ae3594187908f217a1f746b48d3d21b612ac42d4d3d80ee01e469e8d369acb075c67182ad19ce007c16781f300fa003c03d8d6506360b646bd81b11f721f742fa826120020ae26bdc1d71b4235a23ecc5f50be61f626b4d0c1094a216a6b2c1d703e602740498dd5030a12a442d4ce3a14607cc0078d95062a0c447908d651b9e1e2e04f801f038a01ec03c8dd11c5638cc71b8ce3050607343c54d65a1ce003c188809f003e07140f9807700f609f47d78d651ad201dc03d8079027a35ec8748db09acb01dc03d8db9027a3592873c1f31b9f075c03e800f00f6007c0d88faf1f72216a6cad0a31b2a373c87381f303ae43aa876c12310a543ae03e800f00f6007c0d88fb9215243026e7c1f3012601f4007807b003e01e487381d7036209f47dc8f1f0f0222240bc8dcf1b22045467050e985061f1a873c27d1a6543960eb8c94a1c701f403b8409078536561568ce7059e182430d856704fa3654699849903ae36843ee90e18bea437e2f685fc9b4307cc6ea4d9584fa36546ac887790ee075c6994d958c3615e44298d5980fa01e425e848c9a6701ec6ca8d33027204f46d04d339b2a01dc03d8d33026e3562861c1231c2d375603e800f00f6007c85e4d8780fa01ec2b685732185360603e8079094637526bdcd811a5e0c446c34d2f9af634bc09c8d7ca1bb0b647ee4d819b020acc6bd4ce7a146201c673812310fe4374252885ea1bb201c8518ce7024642a443f50db803a003c08150d9884210ea6eac425091d339e03e800f00f6007c03c8ce703e6375413e81b11f7222ac0eb8e370622365270ec1d71c55339e16887e904c21efc6738dd5813e007c0e282d90fd201dc03c827d1baa0c5469ed0d9050635ec6e781411a793756049809d06363f740c24ce7812601dc007807b00f20ae434b86f50f0e339c10685670b0a) (ReplayFast.packedGroup 6 0x153c1e182d90baa174c2e785ed0b4e1684633812305721a6c34e86dd0c2e11f43da84a9184d1ed61c485671fba1c9c11888a7115202bc2608c270f4f102c2778e3f1e45020e2a782b11fba1c9c11882d9098217cc2fa85d501062bdc3f287e115ca169c56787a705e22abc479812302ee1a4c15c47a789520bf405786998302102c27740838786020c25384a90f4d020e7ee82fb05da1c9c260808301360f8c0c184ee81073f742ea85ed0b9e0b641e1909301061ef478e885c81073f7426087270462153c2a082fb0b561a6422f82ed0baa17b42e782d90786424c04187a7981a24d47ee82d90bea17542e980f90f6a10ec81e87a68f6b1ed40bb90648f6b174c36680c581f210ea041c2b1018a102c057800d002e21b440e8879026a13b40818783024605dc04140c58ba6173c27780c51e460efc2b38587066e1d1c69a8a64818b03140c1469987463cd4283842d1f7611722a7c3c305623f7439382310b160b6426085f50baa174c2e785d10bda128485490571fe2117c08f816b07120fa415c86970d321a7434a86cf0e1a185c35185670f6a424c2a781d50fa60bb43e784ef02e60c1c40e8b93147a2e1c0578439010e3dc23e9c2fd0fc2284c567904d015d1ed626087270be617d43da87d30f1a1f5e57b85a115f51f4e5da85a117711ed67ee84a10982415c0b582d905fe1f4c39a43c39fba0b6426085f30bea17542e886110926117c3e3847520ae047c15c86990d2a1c3435183c30f6a1f4e3e79023060d1f3e6ac842b0982415c3938ff107d211947ee816b04621f3c22e877500b20cb42d080af08160e7a3e7c72707d23f7411882991fbe102c2f587cb87d2155419a839e8f8f126424f8c308f8717542e8848b0912047c1c482b9219e15223d5c72b0e1a15223d3cfdd09820b643d387ab0f1a0ba45728a9d0942415c08f82b88f573f7416c84c1173a2abc250905705e6047c15c8b108f4f3f7416c87a7155e0bcc3d98b108f4f3f7416c84c10f1a0ba43d98a9c87873f7439384c10f561e9c7ee87270462162c40e8bb5103e2abc2d385a105f60bcc0578bb9162215242a5838903ae2e1c51e84a90816021c2c383c28f571c9c2c58fdd0f6a0bb45da8b9d0b423fc43d58bb88f6b1c9c2c58af715ca16847f88afb0f570e242a447a78462162c3c682f105d22bdc3f287e1153a169c2d080af02462bec868854b142607548268ace8f471264303826102463d4a3d0c59b0c3d1e7e21185ea8f3b00dc035478d85da188a3bac42b0912363422e476589fa148a2fec58d09ee1522040c07d00f63f0200fc081003d04a637d867b039d007e04f801f038a01b46ca878b02521f943d181f9114504a60368d950f1601f403b807b0bfa04a43b28fb90af6158c3ce820d0ac213c42b782330b1616dc32585168ecb1e7c050809f0f4216ac2c68ec682531f640368d950f16028404f807d00f604a47488ec30bf61cc437987650b56227c2a38ec68ecb01f403d8fb90af6158c44984f10ade145a094c09f003e07140368d950f16028403e807b03f204a42d58fb90eca15bc3eb4129813e007c0e281f902523b1a3b2c12900fa01dc03d8fb90af61f5c10682330b6e41f4325c6f50e3504a603e807b0b16163409487dc8bfb027c00f81c50f1622943f487a703f306e473b41298af61582036c06d0102201c325878b0f8617d4851876505b217ec2fe85f50bda1eac6bd807b00f21cc4397868b03f21bb430385db0c0a329c6488c97050e085c0c8815501be04a20fcc8030f56027c049807700f61e3412b823b1ad607e4743476580da192c401878b0f861eac851809f0126007c3b2878c8bfb126424f85fc8ecb08ec0e282570e8b37dc73982831d31192e3c5806d0102201c2f687c30f5635ec3a287f91df6192c39887530dda01dc03d8e9103f235ba3a9c6051a7e1ff23a2c06d10ae1fba325c49b092a17f63f98d810fe9136e25784da8b1f17b424e85fc81031e2c301406d8b1e119c2c7808100da217c254864b1ab221fa325c7bf10ae22bc2b882cf04c2048c24c902921ca22aa2c7c06d0b1e0204130864b10be224425587530e8a22aa3a9cd8110fe12543df856d03ae360443f82cf02463252325c06d0b1e1efc167889101020984304878b10e217c424d87650f6a1d4c45785710e561c343ba88ab03ae431416c86210b16152c27884f5113a160c45788910142024c32590530835192e03e807700f60f04325834507e6213a3bac07d00f615e42b184f10a0a3c342fb88a48ea701b42c78765112202043c5857f10e21ed424d87bf00fa01ec3ba8fb911561d4c21c843b066e03d47e285228ea7075c16782610da21b2c3868f910ea61d8415b47538b16075c2b687530a951ed603e8079083e1084700887e8eeb003c00f81b08ecb01b42c7885e8ea713dc2cd88a48c97075c746462d81ea10ea2c7c4630f16028404e8093003a003c84b8469030a040c858812310ea163c4318775106634fc0bc80f910f6106c1f98dac8b1f0274049801d001e1ed42318185020621da2a1c5ab0c3d07ee12b831c810301b43f4808103f6425c3e7448fa0d213620fdc7d3013a024c00e800f00f2048c23187cb0eca06140818179010703e46c840818f16020404184a90f8d020e091848f0f5101b63c590a30a8621640fd87d310a601b4040cd650f9d01b63e5849f214e))) (q (q (ReplayFast.packedGroup 6 0x372a6e7cdcd00a60de46684dcd80b236046e44dc78ca21b8c25a4d2783ae3bc231cc6390c01335e02c80550bca117225bc3af1996186a0ddc6e3096d01862f4845c800302f40e68211037618bc31f800100c1332e05380950762330c20b464982b6001a270c4a906a502360068dc301190196324805319ae01942718d2a80cb335c03280531996138469383751b02346a270c0650c92335c665837309c2371c1ba80530c3634742248db89b8f335c6d8c0531a51332e66b8cca9a93125c86c4cd78c92019466b837706f60cdc02c8d4909c63b926a4c05904fa352266bc64900ca335c27180591b6236044548eb89b73006c00683570b060d4a6c0c4491b09335e02c8cd704fa3afa66bc37306f23ba4273845f1dae006c00683571f5a0d4a324ccd71b7236043c7806506e6014c3244dc38b02186a6d8c27d00c919263248473088e34741ba8db09b03370c665c06500b2014c13e8d0e8c930dcc32440659b02019402c80531996370e66b8db89b03019402c84c11b8d01961b980a7012a01941bc83771b9637146e684e31b0136e63bb805f0f35190e7bd86429b170c540c54d598c621cba66bc05309a21dfc6ac878f19ae33341b980a7012a362a66bc4d104fa335a6d8cd291b5b21d430d4cd79ab2335a6d0c4f50ad6145a6cbc6010f09361600b800d020535666c2827d1ab1364627985149b17105443a8d899f9211ca6c2c77f06e6029c04a8d7b06ee372c6e28d81882a21d44014d7b80b237226b7c0a3012a062a6b0c02b1eed35666e183730f1e016423984491aa33aec1bb8ec09a933af4643c3771d7122b61dd861a913b2274710813d1ac122760a081371aa11dfe456837b113a0dcc3c7805900aa1dfc6438d490c92380c08b8e669a93028c04a8184990f1dfc456889d0146025402a8d49030a321a6a4c119022e3622643c05900aa379408a8daa8eff22b4643837b07e60dcc3c787850ede180439886f30efe1dec2398ce1884612ac820477f8f0633843be859b0efd338627985188eff016402b853f09e2141428a856b0efd321e456837b0f1e1e143b78c870c021cc439c86cd0dd6338469ac49d09b1338607a84d5087e3f243b848ad80b222740298d22913b0fcc670889d0f1e22b4699c6010e721bac7b94ce186e61e3c239805306f20dd468e844506e6186c661c01b001a15fc2be83549977028c7fc4cb98946186a65bcc97198a32dc09c8cc2992f325c65d813d19c1325e0a08137197132560518095031621ea438c8a91a1d1e3e450878f0146025402a8c95031611a42318c97106a2174416800909361b9c3668d3310e2132441890d9022a37a2699c85d014602540c5886a992f028c04a818b192e21ac653811300ca09f466bc0531a2901960298cd08013126c26c40038012000c0324ca780aa014c66f4c9780b201541bc8e0d022e39aa64ac78f192a228405180950eee062c44e88530ed2015c449881f02f6393a64ac4690ed93246126831c990f22742bf876e90f70154029887a91530de41bd8eb6914b15bc24742ab8556180a451c3791a5522861568602913f161430d489d8eee0fcc3c1489385521fba448c2430619222608b881e91071f4444281b90f35207e3ae881f0ec521ee43c887b19920154029887f8226335a43dc05510f2014c677487990f2045c08c8d8490f3369408a8de090ef111c30d4875814e025420d857f082921c643881171ce121c602a8e1090d7014c6794863822e04646c7485d906a1db40be880890b70a0c7324859822e04646c5485380b2015c2cd853c8f1f180c23482ad0f1d207e0dc877c90070ebc30d478f8f1e200c40f817702f61dda40fc81102f21da2401c0a3012a062c05380531cde106c40f8803101220743b4481f903e1dda401ce6f09ba1bbc3558802903f014c41a881d80be33ca401c05700a633cc7278803039a0c2c2df87608f1f028c04a818b0eba1e6c3c7817d09ba1bbc3558e6f0f361e3c3ae817d014602540c580a7083610542bf82a90f120b541838fc90eba015c02a8017001a1e5c08180f91b3e0a0c6be480380ae014c3e9c7d319e5200602b805505e61ff613782a48feb016402a80531bfa343c08b8e608fe709a4081827e8fdf015c02a82670541190602c80570ab713f429d42a380ae015417682a2800b190435c837906be001403145598ab2156c29b41bd8c5606f23f2cf63060d1b1601d8fb68d631ac436247d99e620dc21f6c3ed06e11f5e28285648fa739640e68e4e8f9f02ac04d818a8f7b06740e240df82aa037c08647b586220b123d3c42d066a17aa36ec04508920d6234dc15b0219131e2528391098d153e0be83c3a04a1802041c5f30bea174c7ee872709820b6411880830786153c22f86dd16c2200c4008a9d16222cfc2d382fb015e3be4598840b09de05cc484849f0d351b762fa8fdd010613041e182f3155e0b542fa85f31fba1c9c04184c10786153c22f82f315ba08c43f282f70fc22bdc2d380af155e0b642e9849f159e102c277817311e61a6e07c830708761b3c352454f89522cc41798ace87871e341748a9c81070b447ee8727046217cc3da88a30bea020c3eb82fb1142321c2d180af0a9e318c1e182d9098217542e985cf0bda048c15c869b0d3a1b7430b847d0ace0e243de87a718451ef62f984a918451ed67ee85f50be61c9c04187d705f6) (ReplayFast.packedGroup 6 0x2360758f9280cb15e428583970ab9001e05a800700ca329c02a81df043637a2032c08d00aa02d4003806506e612d41bb8379041606ec1d98dad0282350a1d9c055094a32ec1d983af1a8204e46eb43b380aa383a0ddc20b06e60ecc1dc83b503750ece1b9837700aa14841d98e068a4322b40dd420b86e60de402a80a7012a1054707408d816a001c0328373041612d41bb84e709da015430d808d1996378c0a08d40896b02d4653420b816a329c00380b503bf01541bc8e0e8377015466c837706f2381205ac007016a0ddc1bc81bb1da6086c03280b5022a1d4400383770376036c07a8373014e025402b820b0836105412e84730f1e39a473e815d07b202ec0ef862f1d4e08742df8ed8842f12ac225420b80ca02d400383770376139c734820b0cd102d60328007037612d40898053016a0fc410b44b58376001c0328373096a1614239878f0a4212bc66b458581ea028c04a8053002e0034211844b0956128c0c2812f0116325a290c37300a6118c05a877110ea148c3bd84dd8672347225ac4b508ce1e1225ac1bb00ca036c003845f0ee2180439886cd09ba0dd41e681db09a2014c3b984b91a36057425a44dd8c021cdc360837d08be1dc43b783390ef611062c18f0281fb042c32b865301f9076e24b8421087106ee0ed80650a4206ec08a821780a634a410d8cf2837706ec23181bb0a42076c19b805900aa1dc423387770f1e126c257845d083e10e436686e709bd06ee1b98337003600343c2844106ae11cc3b885850376085a220c52103b6016402a844108be1ddc6cb87390dd6192426e452183b60cdc03280db06e6044c0a8852109a2190c2398d97086a1cdc08586c10cae194c1be802d01f91926257845c8c871484268806502e60dcc02c8055003600343c784af08c611741a98db9085632ec30d83af07721924321452180ca044c3bb846700ca044c3bb8373003600343c2845f06ae14842c2c5f30c821df2290c37300ca044c3c2845f0ee2006c006835703760cdc10bc5fb0e621b3402c80550982190422e8775083e1dcc24b843883b7019410b81130ede0dcc03282170226076c3bb81bb000e0de40298141115a330210bc217000e0de402985210b0a3302290c37910d5085e0038217088a0dcc00d800d0032186c29083550b0e3eba10bc37306f236e400d807f0cfa003410b83528cfb0dcc6dc801b001a0d4c1f880a3012a3c8c0c2886a8ceb41a426f4669828235ca105c095001a082a324c00706f201941b98649077205046bc4649800e0de41bb80650146005c32484a5025e04dc7214649800e0ddc1bc8065012a003404581411ae1190e0298c9689c31bac35443b39996029c04a83b3082a06ec30d43b9803600341dc84e087530eac10bc3a90c35064606d810a800f016476080650322001c10d82168b0b028c04a800d030a022c27488ac842f085c2c281150ea2190c1888d6f09ca045402c805700923a047708ead1dca084405f8f8d02ba3f82321c58500b2015c7408ee11d5a3b2c10880bf039a19222c2c05900aa383225bc3111fb90c5611f82d30619086e051809509da061210bc217062a0dcc02c8d8104360966767837b1dc1086e05280950036003466182590b0e16141aa4217862a19a46b74007800e016473541df83be3e320edc4d103b5077e06d8642800f077c0c88065023202ec04a805900aa00340a08137043638246ba8e4502a202240f98f89002e028c09682b100aa016470480571cfe3aac10b8f8d039a001c31f8ec90cfa42248318e94843701940c8837b096e050402c821b1aed1386222835284370254006808b0112161c05180171ebe04ba10bc059002e084410d82171d42422474444b7826e016404a800d113a39046e8808a83bf01940ef84e100b212da270c0a7012a0dcc43a8fcd08290236273808c83bf016403281df096f05046bb41df812a003404584a906e602320c8c05300b2019468781df19e205040c88cbe83b7134c3bf419180a6016404a800d011207cc0c884b719fd0646029805900aa336c0a880db0226042c32b867500ae33dc0518017042e06440ed82b1025a04dc67444b7812a0034101808883bf0164029805519b6036c02b805900a633dc02a8cdb0146025400b81df030606146908315062213b40ae8d071a2e347c10880c105060f3c3648f8b19d21d543fe812c8377006c00684a709c1019625b806503760dcc43a80530dc63342328c47304bb12ac211844a8377097425b805900a6348c05acd1d06ea34a2032c4b704ba016402980651a46014c68e8053016a13b467940b586ea36c2032cdc509a212dc12e806506e6016402981531b9a343c68683d906ea344427381bb016a023465e40b580a6012400b806f016a194410d82171a1633f409c908919c906ee02980591a1e0f640dd408d8c36029c04a83b7011a105a66ec05900ae14ea66cc05500a633641ba8cdc9b9b12dc029827d19a1371625b805700a633ea6bdc4e70c351b8e43b8d84896f1b8c25b827d1af512de12e84b69b0313b443a4d518e6e1802371c37704ba12dc13e8dc4896f01646a844b5821612d4371865e84bb0dcc0538095003600346e684b706a611246c083791b96097420a4d8180a60dcc00d800d06a6112466844b79b0212da669c05500a6054c0ae8cd2896f373c1b984b69ba30ee445644b7896e)) (q (ReplayFast.packedGroup 6 0x6ea891c5f520f5448619f844aa23f108c2258461223b011c1aa911b804e06c288ccd510a2d41ee2b5907aa22f10b482f51158ae615ac54351138b361e842e28fc30b8544462b591069aa31bdc6a8510fa14a180285cc5f520f53756266861e83eb15cc2f78dd503ea42e438c5107a20e1802886c58b0a95442e20785c8a21315cc2b58a62a20f1cc485cc6f32171441619c8bcaa2070dac29e421b8ad6090c10d90b8a20342e487fc6fb0de61aac38c83050ff616da87ec6f520f943e611c89d49b03360487c50fb8552180a66cc0430cfd29f612185b683eb13d42db81f519b243e253dca7b0ad215b42b58a7ca1f313d42a550778c0a3cbc83b50f78d121bea87ac49b092a2f3a879d0d9060934f611f90710dda0b6469e50f188b214fa865c72b09ea432a877c2431cb143b627b85f70b1a43ae0dc852aa1d31884873c3ef0c450e4626583910919101e1f48d4287f30fe420350e585ea1884115900ca14f429c8204e0986560d5260ece091839438e2f78dd4a1b708bc3de4d2f8bda34ba86cc6370d4d3bb611c8eec8dc713f437147218b164142298c2430a611b6e6a686da89af1c8426b50d185b2075480650cd848628b2721c2d302fa390c30b50c1847616da85fc42d0bd542f62168f10a16308fc34850ab85523daa854c6d708f539f673e86c519f5429e36d86cf03b51c863758720a13b12bc6ae5093847e16da38bc6fd0e2d422611f9088a11f064c29d5089847626aa7a7c2e91e9d418e27e9062a0d315f429150658b3a0ffc2e146af845e0712314c6290d5e0cea831c36b0a6d414e2578622a0a312bc30f504b895e1e82823c4af1add41062108712a06f13f42f545218a4215a42b68a649ab335647b74ad98bea17cc56c5023847607f2808c2390609401e62b84211879400603b807d01260284855476d800e1db27fcc49b087d09d613a82c49cff0f9c73f4ff389ee16342a542c9858e0b2403d82749fc301e403d82c884eb09d413b80289e9f0b2403d8f4e9fbf02b404d82569fab0ba418c4fcf8e7640426e6cdcd07893f361e280c908353f1610f81ea9e9f0ba47a782c9045618827e0c2c50efe17aa52bca570ada15a452c4fbb9f76319c2b68a6c9f7715a42b88a6a950b2a142b6856915113ede614856d14b53e862b4856d14e905a62c181689f1b09bc17982c69f1709bc17982c49d1b181c7464c818dda309e351830c950b32342b88a8694af309c2b88a5694f72a142b8856f14f52a16640857315093dee088845c994f12746534e558472395264bc49d192d031e06380889ee3127424c8c569edb1ccc7b74f5380be04727a8c2cb058e08a40f54f498afe3f227a2c49d17513cd62be87649e431e845f54e878ad63a1a785c49d18312e0624e8b809e0f128c21280470086112a76bc2391e253b3e2be85c29d93126424e8c2c9d8f05cc67b46358c6a17ea327c5c30c9e1722761c2330b8d3afe2b58f0720ed3ae62b986ec9d6f17dc7a84ea1892e304274cc33908713a5637a86a49d23011c1ab4e8d88423902743c56d146d39fe1f4861e9ce71bf43974e6789e617cc7844e658bee18c2722c7311edd390e3558f9e9c8317c484e4e3780fe0532717c40909dd38ae20285c283ef05dc7cf414b82f6052c0fb83089c4300fc0474e11823e122a704c56b1c11307660e857314ad38262b68a529c0b127c24e8c06811700fc0454e0382f61cfa6fec6730d5605ec16a82cb058a047c16c814b061201fc119820c9bef15ac6104de585b218926f1c17b1b150f761ee839e9baf0bcc31143e5a08e10fa196c32d07ca0e7a6eac60509ea15ac6e9cf2f0a2d1eae30284f50ad61eaa6e8c33301e23cc41d14dcf82f605dc4a34dcd87460f741e3441d883a13626e2c2db19ed2136003884c9013001c4044db9800e210a270c4e1061936c62b78d2e880f101c0574dad82e60c1a6cbc42d0051362e7d085fa9b031c1c38b4d799efa171a6b9c4fd0a7d1be636986f88bfb17cc80385fc82d30d143b240eb82d203ac0974d7181a6106a6b7c2e90c45350e3d383a28c6713cc2b790cc80a301443194d4181aa096a690c02904ee347e21785ea9a3710bc087845c9a2f03041fb4d0f8ad62e82372c6d70dc933fe07c85fe8e971d2c1844cfd8dd61aac26f85b3061933de8128efa99e310141a2838699d31a547784cdb82f619d266cd04b0a2d332e2b48c84998705e448a4cbf8456172265dc007105915362f7854c994f05ec0a44c9782f6137c8288148915b03bc01448a78336089c0f8489982f62ef22a6c6050ad613d42a64895991a15bc6414219843215a42b58898843322542b788a682af055c10c4005817e001243ac0d11b1509661f8825883bf0b440ef47498afe1d22201c4a9080517f62b485fc8ffb03ac7f9465d816619723a9c6090ea512160b684848eff155c7a44777844e3c2a3b7c2c106351d56119831a8dc7114c29b46c18326071233ec2ed0c4119a62b9905c844308840e5465383260722325c56f0a2914c62dc85310c0106f605e81bc8c9317a4150464384d20b1a1b1c31f06c506f600181bc8c5f132482b45858b0a18bc2b78c1c8c5f309c2c2c5690ad6307a290ca630ae2313212cc37904b112d627e8536819b033412d43b98596080479d43b3867226d210dc64b0b6d082e0ca81b083bf12647b641bb8a1200a205ac19b1e89) (ReplayFast.packedGroup 6 0xe3c358833aa10314148404d4ba1ce466c6a545978b2e02da873c1411a95351e0a081371a8d3e5e87385aa9c3f08ac0f84d9d8bee06e41e94d939de20b6c7cb4d5fa306188a6adc5f1093e1bb26a7cd4f027a04dc6af4d4f9a9e050470f4d399b2634e2698cd5b1a61364e6d581391b39356e6c981391b3d352e6ad81371a95466e09e8e1aa333050409e8e269ac707346b1519784fa0c728cac19d038d464e0108354a32306840f442c182d60b047f6518f9b960de46e44f4783423d1a8b8c5710ade292289fc011227d335613082b8998f05b4096488b91163354663513f804a0d520cdc19b044e0712865c6c10072429604c8f1e910f032c0c5428b84ce0a9c021827e82b715dc443400b8516056c026800aa0f30e64700448b894212f4245422f845e072a834c4a30c5d40ce24e848e9eaf15bc2f790990ba2173c6e94ed38ffa11720adc2870516056c0854eb387ce0e726c1c2a71ed5357624c8d2b85a21bb2678c4f519a71bdc28b447b9eae11ea657c6ed091e1a8c2578d5d060d223e2f790ca8abb18240bc82d10ce906f610881bc83db06740e441a383da07a40d1855c9117046408b8d82910f13fc2af48858b321712441c5990abd2206188862290e7141480a40e181c2036c21d485584c20a1a41ac3771da50d1e1a390689023126c20e47f780b201543e8c42b099211723dbc57322311e6e08a811319e51d8624f90de8eb302f405d830a812302443cd46b780aa363a048c0910d6d1d2685285fa87a7098416d8286836f15ac379905c81231d8444285f32066001c41a83d301221d2412681b68e930f4c3798007106a1d84442805900a61edc334888119e22152048c3d3000e20d405280950122094c0dbc74910a902463b088850be617ec39d86ab0e6e1c0c40883d30eb2015c02a805300921f442c58599110e13dc2958529110606dc40087f7059a099c15282d90c3a0c141838241039a05cc6958cd307b202423e8c3d30b021d8444285f30bf217ec39d86ab1022015c2e282330fa20abc65747d1900218843fb82d922e11d8642983d28a4f016402b80550a76179c15243d387a6016402b8527111e1e3c2578cd70a751b0e1218df88a4f1d843e88007106a222c36188810ade149c2c5805900a617d42fd87370c6e16d41f88387066e41e23b0c88b0d862204293858b00ae01544498267111e0a84153913f10211b0e32083d387a61ade447800708d220d21e9c88b110a149c2c585f30bf61cdc31b83d31022090c2db85710ade1edc0d6888087a7149c05380a50b5622142f985fb0e6e1c0c2c587310546220c29584f3110215dc397868b0fa2177c14384f90bba14bc36c80070a820b6430d84930c4612bc264887308f20f4c1af86b70d860e3a293ceb30a4e463c44285f30bf61cbc345867d0fa2220c3b0828704c21fdc1748620a02b15ec80a518f80ae016429e452780ae016429e85269d67223c828878e8a4f222c4088885012a029412d824300b2015c7598ead0a4e39d28c0c33707e20e1a8b8c2cd06090a8e15382a2a27f15bc300824320dd1d962be83470ec9329e16a8ca6800b0f340024edb895e3b6a840c57522e13b262b5913e872312941c84eb9893e3b2225cc4a10971229601390808e7b17bc45243c182de1cf21dfc3c10c320efa017c37b005e018a6ccc5ef1d712b6e2f78d98848b092c12280ae8fb7130427744e989d21f6c2608ada9de712848c04adb95b613ba566c0451e7a040a3eec1771eb11f6e566840908160fec25483f10fba1f6c7ee918308ce2ab457e86010e6e18dc779518d8b5218828c5c2431e2546263d0859b0c763f0c2e25027a22618ea779cafb1de63c745084adb89522b32274cadb09ca188c27482d9155a0b54571c173078513a627284e90c452b6e2338afc95370b4c11f83088b3b167481344e985d22a6c3ed87dd0302460c26188f102fe05cc30f83e909d23fb42468ae31eb2117c56d4f598932108407c843b1eb2077a8c3c317230b08946e0518385e20bbc0575181897a13ba69ac17b1a6945fe6148569185500ee01d806aa2fb157c3bb853ea2f701dc03e83c4a2f309c468f51778a020d0c2914e8d892e3a3266ac119022633528bacbbf09362f0a82fc26720bd21fe0eb81fc897312e482b487990f233bc43f8cc8a2e70d0c213844aa2e3165c2af516f8ada2e128b6c171058d45ae24d84dea2d3024c04f8252a2cf10ac2f55165832a07ba8b1c26904fd04d60b58134a2c327540dc8c369db70f5476d515f845207c28aec333073942f68ab8d1f2179456e1699010a2b308b40e3515784ce17aa8a9c3df07da1722774c5cb22a61712772c2730bd50c9e193827291473b944518ee8a2ab1134796427384d609b4014427184e209ca8a9c3e3082909ce13980289d470f8420a4e799d4634640e68e78a2a3001c3c8514f845e071a000c04f0001453616d82cd19ed452e68a8e9f039a39da8a4c42f04e617aa073c0e701d217aa657c79b0fa207e444242e7995e4122172c2e505cd451e218839ea28b108424b90a8a287001c3d7514188021044839513f89ea152289ec2e9058944de89b85b6a2771fec18251398bde36c289bc58b0e4d44d626087a0a2670ba47ee50a9a1521d02898c339179944be17a912d8b3e1882895c40b07f602ba894c45d06d611ca893cfc10c4d44962f581bb8a0e)))) (q (q (q (ReplayFast.packedGroup 6 0x172a1a5c34b042d3c262eb8f08a41305dc1e152078ba6173c24f90348237180408d86650e7148161b5855aa1e743cc2db444384ce0a9c6c1831706320a740218442a407127c90150d9847e2a6c86c85b6a40703e481a5201849a0c5a8ffc17d208947f62c08587082d3fce2b48ff2a3f70b4c6cc4e5b8af6079c2b14e5787323f6a728c177047e395c72d85471ca147e624f849d187945162f89144a10f08c4843506d81ca04ba190c32120d947de102861a9ddf012c77751eba3d6105a112c0d5044903be07780f123e547d616381f0a3e714d42f551f18a6617aa846c5570bd53e561f48555211908961128f94a3df0dd47df4d93859a364a8f6c1a103e147ae782841aa3d30cbc1b851e78b62345a830c32b20c11396272845c87c302bc2ce8fe307c2171a8eec60523b947967b591e38086040a608c931182230245c187dd1655352e0eb888e8a5b3dbc739852c8f77352c3dd51e1889e17aa296c4f30a59477e10983f6a3bb181c3048b48a3b7130c7f14359808e0d6266dc2d519b5358e165816b058913ae2758714998335b46b18cc0a3b305b42408130a3af47648eb485b9bd2216c72751d982f205dc4d551d7918205ec45b51d59b7a33440e68db6a3a703bc09651d18ae63c4a8e7c2ad16d513860be84e109b147361bc83751a391c462ba8d3f0b321c4430f85c3095e138c3c751cb82f6077a85bc2cd04c20b6c85b517b8b0645ea8e4c7470ce205228e3c421018947162be9058868b10141a24851893e1274428885710c942d62b38081216945ee255834922f5470e04190de8e970b343a551c1854e0bb414f51bf895e1e328dec07700f63ea21a2c07d00ee0d141df4e2b8afe38aa8ddc09f013a0bf431d47ab8bde1eaa3ebc07d00f61f5a29bc5e70a6d41c62b89070a1a73e447784e5d80ee01ec8694dfb9cba045c6fd51b99af6172a8dbc49d05a218240bd8c809aaf04f46ab4d398dbe007a44ec89d1a71336e24e8cdaa36b027c04e806d05f9193e04f80930c9d46ce22483568dbf01ec03c86de915b141445651b18b06148a700c49d093e2cda663c025086238046638488972f12745c64b358932127c59a42c9893a12645cb42758592078c13a42c9805204ac164476f8ede08328d7c07b00fa3ee28d6c6050ad2437a8d5c4c90c3d1a462f68690a3530b5c24e86eca34f15bc2db51a39b2a01b28c3c19f0e0945f60178948a21b3e747b750778ad641da87bc4cd1fc543ae27d800aa1d30fbc2e15011881e172a767c57b0a0a157a75ac5f721d51c462ba85990e22170a497c57d1d9e1c4635885c48d5b39dc6ff82831d691a8615686a082cf059c6b746a185d243a431186a10c410b0e16184851f811a868c38fd4872714141a6c5a10abd087616d86ac805f0d344a3821d0b42252c302858b005e1a844a688c10e2224bc1c985ef0c36124c1568913048616dc38c82d50dd90876350894d069a251c460892f0726188430f82d9043a235c11d90f705d2244c16990110d46186c2498adaa1ef235c480910d129621fc87b8da0a21b14148be855f08b23d1a10ec62105b21a844a6834d128e230449783930bde087448982430c36124c356890110e6252c3028d5185aa3c4a356c609059a3c4a10ec21d005f00bc476834d128e1c4449783930bde253c1578efb0c361cc439b84930d5a188417489011a57182469546ad87260d344a385a119e2252a2cac4f1221908761568710805f0d344a388c10e220e4c15482a7129e244c88386a1129a090c1a68947072614946a8851b0a2e17442fd87370cf218dc0e981cf0b6e16e405f802f043a0f4431f86ad0b291c463888603129d46862488ff708b9440611687bc8e2324bc3bc80912202252c28285a10abe02dc38888ed04ce17ac1998f6b0086065449fc0e700511c4649791011296168405b85050abe0d344a386a1129a0e4c2f787111226187c30d862108fe0ba449f8901112e45e63038d5c8e2317d40ea85fb0e621a1434a8ef11202079c38888d6a2030d348bc89469b830ba418b492fa20224bc2c388d70af2252c350894d07260d344a387790122230411d8da10df61a2443f890121ca370416b90ff122537067ea82e91ade3ccc6e0831690ff0b3c43f5101925e161c46b857912961a844a68393069a251c8d0894f055a244c84482d3220146861a68947125e15e44a5917989ea0e4c88c41c58bd614fc0cec19d0389419e3048f7f85a2437a456c5a10a6d0a5e0098f7e838b08b414b81c48d431de404890270afe24ba1c9c34d128e1de404885670ae615ac2b788d7125e252c4a685050b42165c44187a10c760e4c0b890671efa3d6a1a6c779012213f48c2894d125e160c2918341069a1a842b8856911ae252c0d3919b0b42056c014917903351a8646080910ef246144a686a1129e180c45691a3234d22b60488779230a2534371858b0b6e02443bc892f09fa160c291834912720d341a083370e321b340ed893f094a10ac31785eb1e5a22b2350c0910ef246144a684fd0c021cdc33c86372342073c2db81b30d41469e1568912a34b06b412a51a384862302371c6e30c3d468611d81ad11ad46268bc8028a30b166c2be91890b850fbe1f79184a33f168430f519d899e188a8b6c16d22d9466e2d08538a1cf10ac8ae4855837221526f3c155029e05646f346b18c3e3f0c310438f8642) (ReplayFast.packedGroup 6 0x1d46b3428f9dea112a0a7d0bf231103c613f8267219503be168928481c717ac067c433086200a205acaff177a0b6c5b440318062432c14d829500723c7c04c90910126064c029827f01c648b2018d0cb21f60e0c01a80391e3e033c02980672196024c04c809b212200c47c2828f029e064c05a83bf06d2274407780f1245903be2f591f1206e13c42e489c924c6446205ac19301de0ccc05a848702d219fc2c3820c86670ccc82f448780520e7c07885050bd50da60a790cb00620a9c14780391e3e026484880cf012600d403383830326014c1df9117005203c48a491f1206e13c428285c90b0a0da46159119183d0da61b486c317110da63619119170503be1b480ef0051053e8658031051e00e478f80992122024c0c98053245a00e478f80992122024c02990cb00620a3c13e814f229109c66a28ddb027a363a0a7c5e524e100c60188051a196099c01c8f1f01324244049805300a206ec072827e80a300e478f80930326014c2f5827f01e241fa018d0cb00723c7c04c90910126064c029803104ce47c4074827e806309c401c8f1f013242441c184b50cfe07cc01c8f1f019e02c401a80671f4e381c7078df91a8a37a46ed8e131c1a00c40a783d1042a0142138d0cb00723c7c04c90910126064c029853506d209c401b827e84eb04140a88de702ba389205ac559016a47d424391ed04ea0e8a1e5c3cd07a20f2c76f4ed193fa25ec11f89b2838f42940e34295852a432a749cd41015a4a5a714c4110b8d388e5bc817b17dd14360a88e2283cb15ec28681e50abd05560aa81511c51305e0f38fa8809704540254361893a305a05cd12106c202e215fc16b057e474a6fac0970156106a49fced91d26151c768415382a605746f4404f809a013c6fa403780a600dc49f529d87663aea94dc49f181d04fe09f8d5aa3cf0f448f344bb894212ec246529982de0442326c073041e193294bc0d508350fbe3c682ed054e0fba81ccca7093a40e28e4c2d52391445688a8a7f0ada320a94ac4bd0c454a4e16c873e9ec73d8c183400b89f613e4005529182f23d62947c17b251b048c349528b8bde15bc6954fd985b63f646ce528985b61f963f28d9c8d1b49ac3468d9ca0ef17bc83b528782da04c2942c4210c1240d2349c2db0d2649aa941c5ef1c053536375866f895e34d20efc17903be353433740b78b4202da372d0410dca34d2940c1652339464e0079192a4ff18e4663527d80fe400a93dc2d9078549e627b8eb4a4ef05cc39f527582ca4862939c5e70bca043c0794dc78ade2caa23dc49f0246108423d8cd487ab01c423b83d51b8d380e24e8e02a4e303cc0dd452d8be614b2937c6091a5d49b624e8b56a4d70b6c66a52699b5e499e3cd8de8a4cb474c7a6812c972f127c5cb5263939215bc4e75261928e15ac4a5525f8812172a687cd0f17492bee579856b15f524d649a89550ad6257249ac56f0ad2254a498c9310ade24d292ed13f0895496692c8ba502ee252a92dc94d02f6246244cc89918f547be3ba91c788aa3fdc82b519b8b3246aa146c4cd0519424e2b890928acb14142b24f95892e471a74cc3351f29331e24d8e98872b0e54663487f8ada21fa350c6df0d4137466e8863aa00712748015121879a47ba889c5871ebd40b625591209fa714148cd48838aea220a34cc4a90d313f3e251902c9ecf15dc7e945978aea165a0a5c2d70295229601088a4992f17b47e743c185aa325a046c08d078137464299112890f121c6e84ebd80863d9a438c8711d7949660bc817b122d1d2e304874a8bc3178415c525789563c7292ac4c90c5e188c0468774a4a717bc1218c80a4a313cc27d8628a49f17dc42a524d84a240462be9010a49715cc797cf2f0cd149262cd867ca48f17cc2b990de9fc7132c7f14e958cd23a547cf524582fa0022921c5f12069490624c8123215141be83785faa40717c4901523f81f21d2291ec4f31d6948ee16b85710e5142b613090aca3170b548c5502385aa1ca2791c2cd21bd38be2548e2e9bf710947838f009ac312f430f4d0b8ae2408a020c35106ae010479140b39bf6342a025c06f009602cc6b047778ad615cc51d45658b4202dc2b2857b0eed48e62f785f117a5439e87385eaa1d343a42e551b3808a46ca91bc0d10315465614f82a1045a46526f5c4931f8d33d67248deb022e33d2335c12305a205dc16d81df0cd6335291ac2431d3d48ce2c18fc888870bb4221523187de188a85ec267217948be24d85f10c121d2c84e848e9ec73d8c143522da22e00a2915c60904c20422914c24312d1489e264842b2075489669586fea0f3395c2f29078a20b3e7c4ce4c0da20a30322dec5bd0c3516768c1919d0b39488e26192218b4e187a1f7c319062e0fbc310521f85ae0b5451a43e585ae0b44515432780b20c9a1ebc5f107c90c861eb832087670ecc4e4521d8026008c08149c5845a3f2a1d9c3b313890f1e1e384a507460efa90dc5990cf948663a78622a30f46740884f77809607341088f76831305940c4809905f9433e049809d0311365e0eb8ff281d303a46cb4e9d90aa461c75a4e9b8a96433c15b463d8b0232e2115c2db1de218f418441ef804e07a40f7822b00c9340e6818e9d06f63a6a90bc023002206c290ac03900d5484e2bf8f02a42315ac447520f8b321882906c2db02ee33da905c581049a)) (q (ReplayFast.packedGroup 6 0xb8a0afc42b093a107c30087310e721b34375843b10c205e40ef815f0fe10b8e02c80571b5e1adc29d888880c3016402a806084af335c17140a78006005c006848704ad006e053801b0af6161c1cf4257895e1194191825687970b4492042578fee02440518095030a095c16c83cb0ee21d9c3b184390ee50f2e30d8567070a0f2c437880510fa10e6168847a879712742fa84b502f220421c2c7c10f921f9c3e680f903bd095e3fb8003014a0254310858b0c360c6c2b382330b7a095c44f83851a661274437880510fa0a6c07c80ee870b1e143b183cb0f050c8e05180170fee04bc1c2800285c7000c02b8055054e19248ab415f80060ba41714107820e057c14442e38fee188c43084af20890a1e02b80551be6134c6f841b584c206d41718286837b44840de8323087112d683387f0890f040c6c143db8be633fa1e6c42124050e16174864287071be432542a38546000a1afc2692279094e0bb830a843312bc7b941bf8946410a00cc00d003206c2001c3db00a6025405280030432094c02b838304fa47540df835f0fa508660df821901463f9c1c283cd1b5e10c602a805324cd0f3613e8382870b0e140bb81be84330f342c081bf00060e1402b80530432172c78b81770fa50f360df800307060294051809500ae014c12d827d23aa0d7c0c187d286bf015402981130232337a0a0c7d30282330210cc1bf00060e14051809500ae014c048818b02fa1f4a0dfc1bf08d21db20dfc383055e015c02a8267054a0b641c288010ece0b343c2876d08ca02440bd83c2837b0f341af4003a2a20e140518095002e00340c1846908c21194081809102f6000c3c2886f009303e46d74003a2a21194048849d070a05ec16a8461014602540c18219000e012400181bd0be6362c2fd87310e721cec33686eb0d56401469a84df060e0f3c060821302be10c486f85b307ed06f63be80f910d1000e8a88465012212741c2817b05aa005c00684610206028c04a8183000e016402b805500a635f46628d9f1b56121c8188d3509be0f6405f84b5037a18ac0018d8b0bea06fa25ac17b05aa17cc2fd83c30e621b243368ca6890f45442308796886301640298c9f1dde323a10cc0070f22086423487a48433214c02b80590a7a001c1c2853b09e2190410c883b0ef611842328cd710ce024430e84af02fa149c40885f50fa90866243851100ae016429e858b070a0d9410c853b08621e0c230846519ae21b4048861d095e05f429388110bea1f82218c6010e621cdc37986370861121e0038cdd0fee335c3008831095e130439c809110ba1bac822443180b2014c28a91810b690f9e6c584df060e03042d991de87070f9c1c184310ee111b6166926a87070f9c1c18785090e11b404844878fde121c268838507ce028c04a805900ae0154029875103161d8c6f08e611c9233bc2fa8efb0506204439d83d902ba1aac000830a890f05ec1c2448385b240921f3c3e7070a10c424184870a1a12d43f787c8896b1d5c02a80530fea015c67a83731df61ce439d86eb0d5614cc1ec84650fee0244430817d092a12cc6f08cef09be0a0c05f84b5061514ce77d87390dd611943fb809123fe2182286c385090e120c43d80f507ce14342328091093640c4922450d895e121c241887b01ea01541f3805908ca024424d845d083e443a243c48310f603d402a80530fea015c67a843107ce0dcc1c1838510de09ec2368091093605f46f08cef090e12bc1ec815d19ae17ac3ad805700aa107c324843b0fce1b5414186ab06161d6425ac211039a3bba243c87b01ea491437386cd1a921fdc43e40b385b602ca241c0a3012a062c236c46507cd10c623083e787060e1402b805500a6001c42683db0eda0b540bb8cf51bc21fbc3e2828319ed0f6e051809503050f4690988288707224c1c1876d07a232542318d8487a30e0c3b680a3012a11b46c2818310f50e0e0518017001a0e0c23784af0fe648621e5c5f520dd0e16404846908c2208c3b4880d0c721fdc7ca880e870711c43c7436580b2015c28285a10a7d0d8e27c9250864317bc319429fa30648c20e3c1c71a5220d477042598bce17a429d90db0a6d071e12c91cd1a45055658a83f31661054616b89fe821b16843714105837233ea078d0ed01bf1c5c2db40d985f64672058d12f0c42170c2e2861f05ee3e92042c59d2306188203ac2db10aa42bc7b7406f8d1221fa018c0312429014603780751aa5013624183e722b900de72c8d6d027238ea018c039032603c48658f1f0132424413d827d06fe019c0188105053e071c33f8035006e083445682f3114d00de01c8193070603c438f90cb1e3e0264848827b04fa0dfc0338031038e19fc0f985250162026c0498281006a0e141b98053040a161c2bd8051114a00dc014839f0a660364026815101be195c32f86470d7a04347558d75010a3b32086c3db06c9037e06f850d021905461e8832106ca1ae435d865b0dc2037c086815502a23862190c3210cbe037c71e43218d8e1a7c0aa8e891d4a0c84754415587a208542d88592809b01340aa810d0cbe196435e836307960d94757864d1d2d0d8e77183631da9071e049805309fa053a078c19301e200e40e340f1a19603c40c982791f0a00e40298f1f01260a540a743698472090c544429b8bde17c462242958a661882039c07300de) (ReplayFast.packedGroup 6 0x2ddc16c828717da05ec18386a90dd60b04337861e8583018c3028257050e2fb41798abf05b205d40518b770bb6173c307859b17f605ec7b181b9137d0a1e233828682eb02ec0ba84c90c450a8e25283991cae0b0424642878c0a095c05d828705462fec2cd91aa8547181412b8c0301462ddc05d85cf054612bc25e8bed1ffe1ba469a42a38c0a095c60180a316ee018c6eb8abf1df61cdc33c82a317ea06b45268eed137d0a8e3058e66850f02ec12b8287054613f4031842b04d217aa151c2570c0a300c0518b7701762fec7b787390dd60a8c25784bd1a6a2fb2151c25701760a1c031842b04d206b40ba9126850f1814601860d0b9e182c307909917e909be5ed913117f1095e05d84c90176466c0ba8622844b128425e85e5091215546b041df82f6248a0dec0031db905d603182f3017609a40ba842b037a46ac3fe908d059506f621584c9235611742f585a3066106ce2d0887282eb02ec8d586051802028c5bb82d90b161814305860f137e090c879415f9ec234d205dc6070c0a2f8c0ba8be50aea057c05d8bdd01462dbc30681bd0d4a1ba40d982330b8e0fc40ef82d90602136c34041df837a1a9430380bb17ba028c5b7860f02f60c1a0dec0030c0e18145f1817517ca15d40af883300c6176c2e7868f0c42409c16c82f313722f847ae8ab68367181c3028be302ea2f940518b6f0c1e0c140c8c2d9241d05d630380a316de057c30f81750c0e18145f18063046608fc522857b03ce405430d8c170ac2142c1d68eb282eb181c0af862105b2187c25780bb17ba028c5b7860f060a1aa43758d3482bf181c0518b6f0c0a2f8c031858b0b4216645f08be502ea0bcc0af417582ea181c3028be300c6155c80641758c46181c3028be30b322f942d08be10b16028c5b780630b9e175c0c881e7148a424c38d87010a5606cc0ba85eb08b60a940af41758c0e05d403141918c0e18145f1859917ca16845f0858b01462dbc03182c502eb09bc0af40bb8c0e18145f1806302ea02ec2618fd682eb0bd42d286208177181c05d846717cd057e55b89b901bf182c2eb824301be3ad205dc0030c0e028c5b7860517c620cc03185cf0c1e02ec5f285990aea483c16c82f7015e38a411986348177000c30380a316de18145f1883300c6173c30785fb0e761aac05d858b0c3e18840b882d9015e0c14119823f148a15ec0f38c17202a1584043810b8a163aca05dc5cf0c0e028c5b7860b20de090c4dc40a38006018c30285cf0c16181c1748fe1014602ec25e84c509862f8c0858be70c42483c2c585a517ca02bc83781810ea902ee30380bb02162f9c3028be317ba028c257806305d218342e7860b0c42483c2c58be520de17ec119873906361bac0b984d88217000c35080628177132405140a780061a82052c5751109028e6b78062812b415c3fe877481231e8458f40638c12181459086071632489c3048b1480c33da426f40598c46187c16c858b056e177c2a5405585aa126485440078c0e3c3a002c0030af6305c0f38e5b0ac2179c6b182248007000c00282ad000a119c00380050f1e12bc04882a300c6000c02c80550f8a118c22e8061105a107c13f849b01ea10ec36886cb0dee1a2c3118d6f05b21fac04a8841249e1e4204ac64106ca20ec6d0884280c711a400240578c1213cc2f68f6f21be1cc4379922b086e3642029c5cf0bb21d2200bc49f1ead001600b8461000900660c2831c800b00143cb8019000a1fdc15187890eba1e6400dc5f519fd006600287a4802f4544002c005109a001400b800705461f142fa801919763bec39887330d9a014c0488057108e17b407c8f95093e1d2441885d91fe2128491d861b00361eba02bc00707a1014e00287430033001c00280530032015a029c005000e014c02bcfc91051014e00380050b0e20a200cc567000e001415187c50bea016402b914300a6211c77d823b0e6e41bc381858b003215dc6dc90ed1ae62102029c0070afa15d441d91231b71005e3b68005800a1e14232809108c21fdc437887d06464a4440240058546001423280170ec63bec39884610ee21fdc3b980910d9a35241b981db00661b6434a84210ec617d42f6849306461d9c13082d120ce048c915851320820af47c184b10a8a0e3a00bc4610fee119404882a306460e1477d87390dd61cc434a805900aa3dcc257845d0c460b640af80f90fe2218413082d10f6500162308004801b33bc68984d31a2100162328091014602540538cd7030a095c002886b02f2015c0298cdd103e33ea002c00d014e016402a825708ca02441b9802d002e02fc00284d3023213543c287710ec6018c0ba8efb0c7e1cc435a86550d9a06440de8e0a800b029c12b800d002e025423280a3030a015c05280051c9902960538257001a025423280a3030a335c05d400580b2015c02a8ddd1c96057406d81150216196c0024017812a1194051818519ae005c05280bb99ba10c440f40a580ae393a00bc02d19ae016402a846501220dcc02b80bb02321e143b18063093a05d42fa863f1e7e1ad432a8191002e0a1c6f7838107b23efc6f6401799ba207a006c0a704ae005c0068103012a119405181850122015c02980a505c6077c6da8d9f09a636ca171ccc5199e134c66640a5814a025402b805323aa186c2e090b283bf119400b800d02060254051818519ae))) (q (q (ReplayFast.packedGroup 6 0x34f450c40a385aa161c7818b1b02f622444c940658c5a42aa003c0610146001c0328bce871b1bd4092c5dd0a2d019658b82d117b22f6c5e9856f105e48e41438ab500ca290c09282d9071a12547ee8bd0871b2f6c4178287156a0c7e2fa8256824b20bc1438ab505a2018c0928bd70af2186c24990ac824b098427a81d7218a3a6c24a858b0e4e2f42032c5f505a20c7a003c0a3000e04940328be705a230142b784970842213c91c8063050e2b0c30b869d041f048c920909d19a9019691c80610146001c107812500ca2f944258287158217d424b842100c6437c2fd87310d9a0e2e91583018a26076a032c56f00ca20cc1438ab7060215e48918be2860320cc1438ab70bea018c180431f80c6161c180c61b0926437a107c0a305a204965928b19092e108409241d9a2462c82092c7ed050e2a342fa874901f223e2003c0a300c248e45ef8b1d17f22fdc00385670ad2125c210883f050e3c0c55d8be90bea048c3a485fb01f61cc436686d903b641047c1803389620e3a003c2d1092e108441e883900c61cac3a386370da60c045fa82570ba217d455d878d0cfa1304257858b17d245140038fb50b6e40bc6a483f5071a0e2c10781d91d1a00cc092430180c6438455d867d0b42095c2f98bf2817720fc031828721c22aea051c0a3179e2f645b6849917a648e458b8bdb059a0992051c0a301760c045ef8b6f17c6127c16690e280ff01fc1c483be8603028c05d8301063e125c16883e7a1c6300a18fc0bb05a248e4051830107ce0c7a1f7c56f19e10f9e05180bb0602125c03182cd07ce30042b58d2e87cf02ec91c80a306020b340324301892e2fdc5b98bf504c70b3403185691a5e2fe206ec5b7048626f205dd23901ba2c72051c0612472028c06e826317ca2f9c5b782cd01762f8413285a109361c9c5ee40bb80c6127c2f980ba84c748e403080a301ba098c2b78b790ade30142b98a4f0c2610842bc830115820f9c5fe85a10af2141460282670bd63c0c49588ad17de153c22c8de487cf15bc42288490c26125c2f98f6f0e721cec37586ab1e062fbc495854f02fa491416f84b107cd0c0603183ef0bea2ff42fd85a11d9e1cc40ea8ce884c7125c210923900c2028c06e857900c60b4439586170dee1a74131830117fe141405b85a10abe0e240ea8007095e189c16c82b70677177c28b431f80ca2de2180c49705c7018c697426580c636c2032c063092e36c2020c00300ca15e425484030c42187c17c82fb095e44ac003838900820ef2131c063092e0374168843083bb090c4e140dd80c62c645918b25092e36c416a8b0081472f7c5fc8b7301462fcc2bc80b70712125c210919f095e1b6c23c40a397be2c741668bf717f2125c210883d1072150403185f301ba1d242fd90df0e6215c436686d90146076c2c88033071e414423c40dd97f217cc58e82cd17be125c41e88390a82018c2c582570ae2028e2f982cd092e10843a485fb0e621cdc34a86cd0e06076c01980a30bbe13ec27c833b24a21acc06e868305720af416e81dc81470424294826504c60c7c3144061860222840518bc1162a2efc5e28b6b00c20b8c5e442c18cd208e4037c06f0df501860018b1516d60b345e08497105616642ba920f0c3e0b640b8810b0452068c1608bc321ee3df448e85c702fa0fc403044318e521bd482e42c18006476c7fe8d78834708a40d182c11e8d0e1607a8f6a82173f4408588828603028c91c8bc1179a2c545df8bc508420c045b584810862166c1c2867d17922acc2fa84f5087110c62408421178a2f345e384f30be610c421c8bc8890320ac1308287156510e603186310de23682218cbcd178e17cc5e284f30842486c559922b1c890c065e08421178a2c5403182cd06021e842578385179215ac92043858c76166c28283850b2d0c065e682cd092e2f145e385f306022f242b58256860320ac2cc8575014a0c042e143ef8be613cc1308d5887b309842fa870e87a317dc38743ad80c60b347b68728870b3c6416081c486cb000c2ba85990b86029469f861f1f86483a180c0030d61028e0518bc117922efc5e284970602438a191c0f909ea352466986d086030b4458a42e3859a125c871428780060fba093cde50571049609281271f01067677d8aba8147028c91c8bc1162a2f2c5df8bc5092e0b8a051c0a3115a3f4c78c85648147028c20f923900c62f045e68b1517962efc5e28bc70be6125c2b784f3033a018c14390de858345740268fd681470b04051849324722c545e58bc505c726d430191cf05c615bc03182431e260b6c1548ab285c70b348e742c18146186416085050b4202dc3108f1903890b0605184932472018c5e08bcd162a2f2c5df8bc5178e10842f9856f09e6067686f85f309260b345b58f6f0e921cc407a922b1b062aca051d23900c6028c1c48f191cfe0e7419a85eb04be06745e08b1517962efc5e28bc70842125c2b784f321aa290416782c116d6186c2a8861f0cfa12bc5598eb708f10b068588721000d06762f585a10a7e06743104287859e4354520425780c6437a051c0a319ce43545e08b1517962efc5208bc7092e0b3c5e285712472018c7974175859e0b3451640bb8ade3c8a051c0a30c42154c30d40a38452186c2bd919080c7018c05d817501461884311900d0c8612046e182c28147183c30280a304ae) (ReplayFast.packedGroup 6 0xa1c0ce41f5894a20fc25e81918f1a1a6404a80dd8006488c6af40bb96e6001c5e28bd3006602ec5f48bf70936098c9138bf48177001c5e28bd3006648e424f8bf7222645c45b982cd00c61cac31b8d610b160372019c00701762c740038b2300661fb458b8b15041e2c6c24d8f5f222615e450c8b21032207d2107c003094a12f4311869905e2357c73f8fed097500ce58e8b230066001c91c8b01162a119c16a856f00c62c5c58d849b222628640ecd0b10323162c8d54033800e00cc05dcb1500ff15fc7af4033964a2c740038033162a01fc54680a389921e3203fd22703b100ce5808b1d164615bc5928b17000e48e40318b1500662a3403f8b1b09360b546d8407f80061fb425e8d610c46444c2c5823105b20bec50c90d9225605cc77940338ade2c5c2fa85fb00661cc2030c2d521bd00ce031800985aa356a003c009114200240308007247200cc5e78b1717a62db400184990afe20bc8138bd505a2018c03f924b148501fe00182d1024615fc417902717aa26dc3468ab500fe2f4405190ab0ad603d45eb83c10b32483c1f885c705f643dc7be407f800626dc2bf882f204e2f5416884a91b86247c5218177047219a416086fb17ae1aac90782d9060500ce1998eb900120184003857f247200cc16890fb032201fc5b78bdd17c226e455b817b251101fe0318421071e01fc5ba8aa1134e13cc13085f703721e8c390872280ff01fc05d4191800646ec81340bb97d64a3c55e407f8842018c279812300fe2ae494888e480ff09842fb85e324d500ce58e8b1916022c6c16a88f902f6108403180f91f2a40d436a856b0d562c840c883068013000c03080070afe018c004807f00662c5c4178bd314860b449098bd121ea43dc042840d04a2171c2c5859917ae075c908403380fe0024003923900c60d9416883331d7200cc5ef8be7148a15cc39487331ede2f842cd867d1df62ada019c3331d7248e4003800900fe0d941a6844305a200cc21080bb04c217d4210806304ae0c042fd40bb80c6280c2b9820f24821664828403388420b4441f8a4917d20a1c0918abb0bea02ec2b685fb0e621b3436c8d4903b61c4c7c180fb00650d9603187ed163a2c645928a19092e15cc16b828721c22a321a6c92d25222fc2107c063041e46fc1e5420f80c61ca41e58733095e3dbc3d08abd17f613d41ec407f80c2001c00480031b2a0d9487b808500ab0264396904c8013001c91c806300122f3c58b8bd317b62db4168807f148615cc24c8055075a2f5202ac4990e823e4409187a10c7612bc16c85e100a901fe0048b6d162e01840038bcf09322f6c1688bd324720d345e8817b00fe15ac1b28bd680ff018c394848f0e6612bc7b787a117a90026003806100120ccc1078eb902ea48e4031807f17be2f9c5b78a4517ba15cc8d4817b0e620fd4247407f82ea48e40318421070a01fc5bd8a2d16e215cc8d4924107a31cc425783d080ff01fc2b98041148e166409190510dc910c603187a10c3e292c5fd858b1a950e160ba806316e629245f481230dca12bc3d08bf30c3e162c2cc90c717e9083e1998009000e083c03043018e621b34180810883e307c470f82290c41083e107923900c6370c168849306ca0e145f38b6f17ba2f8c0bd856b0e52123c39983f5895e3dbc3d08be0870b48e4168807f0ad62fb46018b7702f6048c37284af0f422fec7b784830c4501fe21082d100c60e145bd8bf10246336c74687410c2e0fc419b86d70ce611f403f9002870b0b4403183850246451439484af0e660f463d08f6f16e90e1621080631d1a1ca419b87331ede0e141f8924119b612bc790438580c6185c33987410dae048c920847d095e0e243d083bf24fa2faa199c00724260182020c5730ad62932004c061000e48e458e8b19164a2c0424b800914320b4c2b98041163605ec0484041963a0184003800914322c6424b8421081212a40208b19092e018c1698d990e6215cc210857f1f3239047b78a8d066e2c7c1de87a106663ca2020cb1d0ae60b4c58c800700c248e4031859900823e64546400996320d3458d800911f10246031872920661ccc2578f6f012100260bd849719fe03e42f99031163e412c004434d8952370a19dc5790699049639592430dee0492032c1231f2a40f466a4007800e2284032420f871e2f7a032c00700ca2f645b68bd30ade018458b82d1179e48e40518a43041e12542338bd0841f083c5b640a385a2018c2c3861b092612a43a0874717a2048c7c88671239649ac07a90ab15690196003806124720194051420f80c634f2032c2d100ca083c5ef8be516de291411f856f00c6127c858858b0c420b643a58177124101be0378da0841f0b440318421092e083c19d8b79149e15cc1c28ac104c20b6c85b8c01024611ec93584af0d2e467c5fe84f307a10e1615484970842018c1c29242867715bc24b842105a2018c39587410dee3e440919241095e188c16c833b0571083e24b82d100c62fdc5b98a4922e234f2032c2d10b0e3c0c0328bdf17ca2dbc5ee856f02f60fd44dc40658b0e3c0c1c7806517de4a4449540658842161c30d849305a2018c2b7874100ca3e4410740658842161c30d84931e060b4403187470da601945508ab912fe05ec1fac243245d0e3e5f492911249028e58e8b1916462c042b7849700c60b5437686a30146)) (q (ReplayFast.packedGroup 6 0x15e46b08bd70b1602ea1a6c2d500c61bb43518333136d01860039239069a2dcc5bc806116e224340bc80f9093615bc0318b6b071e098c90187470e7a107c2108671095e2dbc0a484a51c210e3e4868b6b01f2444c5b78d490da21bdc1f78b77036641f45ba434d80c2127c0039239069a2fdc5f78e2312560b5413480f9071e0e642b3823d0532444c0f38be51bfa1b547ca439981f20b541348063207240cc901811f095e107c21082cb0c3e17ac5f291130efd0e3e03182b9181a0f5a1a6c34d0ade018424f800724720e3a1c8c17b06290e3e03182d50dda1a8c1c78923117205ec448438f85aa018c0bb80f92392047c9498642870b09a41b2c2f722da188a1a6c061093e001c5f48bc5124a09a41a680f90ace45c42b4911317ea2f7c0f38d491bfa1b521a6c2d500c6356c35189bd0667090c190c2d502ee0c32181c50b217d018623380608603129431742f582f60b542b7806304d20c5452885871bfa079c0ea888f1805099603185f519ee437c16c823d201e0a62030c473000e018c2608dd700c212a41328b7316f22dec550856f093e17d418090de84cb000c03084a9000e3f7417b82f505b21304393923900c60c04132884f180a2fe4895856f093e49dc2774265800612a42c580071bae48e4132832110960c0c56043218952127c2b780632162438478e8a0286033c741314265800612a441f8abb22560b54180406196d62f3424f923900c62f1415c826501060182132c49f05aa0992181d12b06033b1c27742bb855e458a15cc56f17950a662b5856f1801098e16a82d7145908f62b9856f149d08d625e903a824b0cb41cf845d004a0442019c17b195d001e01980071fc60494252842b0992466c8d586230f4208d42488e99065a0e7c873845d004a0a6494c412580660494003423582d604b42199264841f12f4245914709190496264812483b308a49074175865a12420acc5731481052e67b8aba824b1e848f740578ad62f22019c033000e049402b8bd305a205d40a5815882eb015c5e9812500660b44003817502b32f4424e815921c62f5a0accbd1093a2f642528063073215e405b8bd506420cdc7a081591bea132c7f6839082eb015c5ec8b6d17a615bc0928007097a3584311858b05b2247c0bb911321b2290a05dc21b136d015e02b80bb0c0505662bc8399094a3f347a040bb80ae0ab405d414b9aca083a05dc1250066001c91c806305a202ec24f8175109221145fb8b7917de388c8898a4f0ae646a43a086170d463e443398675245e123c11e8235095e0f3c31183f705b205640a582ba82eb127c092803305a2001c91c806302ea2dcc2b786170e561a2437b9113145a269c2b78d0b21c6145c0ea8b7709e2395a0bac49f00660b44003923900c605d48b881d92472001c01982d1017605d48b8826302f648a49174263893e018c0ec8a4682eb001c8898124824f075c74d4125977e02ec8ba80332472018c5e28bcb123a0b4407c856f024902ee233805681473fb424640578066001c91c80bb0146015c09384c917b605d45f8849b05a2129478e82b914a105d64278174824f30145bd8127099215bc1318bf08573129421592270912300c1c481d70a99098e5ed849b059a018c3a08707094a10ac913848918060e2427a85490b16189c0fac06305b2380a0c8c11f0c5d049e5bd82cd0ade2f6c03184bd093e4a2c3a081270d463e442ea862305b20ae49039113026e2a6c5284127800612f45bd82cd0ade213c03186ed0e521d043518f91024e2b0c6b0862305b208c417d912b1b5a3bca093c2cd00c609849358ef1023e07542459079083e300c27a870e80af001c264812700ae2f640518033000e018c3c68ac10bea06445f7849b05a2437c252901a8323212c0bac4a50321049e00384c90066015c5bc82cd17b2001c05184a5017648e4031817517de126c0fa85d50856489c31784891802047c1c4856b0f561d042c58f91024d07d602b8bd92472001c01980bb014605d45f7849b16f20b3403190df0ad6489c600417580062de4166884b02ea098c560417581060b3477d87310d2a49ac778811f03aa122c83c841f180213d49154057814602ec0198007247207d40ba84c90f1a15bc1688057156a17d42fd87310d2a1c24889922714862f5c0eb805880af15bc160849b157217d402b85fb17d61cc48cf8bed09ea3afc21b922a84af162c7644175800e13240fa8007014600cc05d817504ae2db45e8862305b2153c48f425782ea15bc25282570be6187c311858b05b20b0424d8beb233e10ac3e18bec858315bc17142578ade018c86f85fb09361cdc5b886370c3e162c8d38243137507d600380a3094a12f46b28191000e02ec2b780a3094a00cc91c817503ea2db41328257097a17cc6b0862317aa162c16c85a108561f0c5eb42578006359425e85fb0e621cec34a86ab04ae2ad4131cd610c460b6411882fb22562b8c7794257a4d60b6c09d830683eb001c01980a302ea02ec031849f227105d6889817481472efc5e6825703ea02ec0198007179645d42b782d10146098a12bcbcb000e07d425e878d0176095c5e6856f093e098e03190df0bea2aca12bc2d1006507d65df8bcb017600cc91c81f5179a127c13241f5859a2daa05dc033000e48e45e98bc5094a02ec0fa8be90936406c5fc806305a21ca4399819d907e) (ReplayFast.packedGroup 6 0x144c019818716e62fa40bb81a3157607745248217047226f210bc0dd1b1613842f984af0f422fca0eecb1d01ba001c6e184a317be048c06c81311c4d068e5b98bf917d22c740be8dc482ab12bc218410b8346042a06ec00708c603720a3c83f050e2aea06ec155028e124c06e82570c3600cc2148579093a2fc485c8bec82ab051c0ee800702aa12742998837050d055624c81550f1a0a1c25e883282ab124c30d852915660184212848b097a3f3c27c90851fde085a0a3c14702aa301442581dd00c60a1c12b90e1158105560a38155051e08d4592428f82aa095c06e85ef00c6051c30b868903ba0d7c0ea89c3051e342c528428f86be0754174806303ce300c69b9210846b001c12b80dd0bde018c3a08f9103ba213c1438ac3051e0b644e1823517fe18842d083e6851f335408f812320d22f9a11ac6fd0d1613cc2fb88550ff63ad20aac0dd0582051e16882d703ba001c0aa8b25109e24b452882e904d20d7c14382350c8606ac0f081e31386066c5618bf10ffa01ac1cc828f02f2188c356885b0bd645b4799887507ea06ec66080ff028e47520aac0dd04ae07740aa82e904d2190c311848505710a3e1af82e903c2079c132cf970c4108d61af84a723ed055616882d703ba001c47c8a190fda0a1c54685f50bf61ce43758033163605e426f925702a903760ee8007107e2fdc5fc8265093a12645e28be917be109425e82351f9e1a645fa838901ba17f45f9426597f22fdc2f6883f03ba001c0318257033a1cc439987091a5648ec58e8a4905d209a41af81ab03aa079c0f18bf5073218842ca85ea84af001c2b38fc909f508f621184ba83bb001c0ee823d16e6118c5bc8b7b0ade101a11ec00708c60b5414781dd000e00cc12b8c051c462fbc24e82dd047a0a640f38f8b04ca2b0216ecbef093a301416a82e284af0b5416e8429093a12645f8892317ba489c2648fcf0c0248245f683890e620b6438482570c4d0b762b782d50bde018c6d886ed0c2e24b45f886a302ee336c18685b105ea2f3215cc5eb09e24462147c28f00660b5429b41dd800e118c019851300c614dc2f7852b03ba2de45bd8b71093a36c20eec5370bde0ae46028bf10ade07748db42b9800e180439c873b0dd61aac2a0861105320ae42b79227109221147118bef17ca13641e1830d09be12cc25882dd1a2d150630087310e1217bc0318d2f1aba10a424e8bdd1246489c2648fcf24122fb41c482d909ea35a42a4452b8bde018c5918b250a5636c229bc06317f22fdc5b98be90c0205ec24e87390e7633f46974533893a2ae2295c49d163514a624c8ab6885312745e14427889610a421381ab034a00a2293c4c923dd144e16a82d1160114362d086268a07026c055818289f70ae45e244cd899a02ba27cc4bd1de60e9c7e744db898a188a26ac4cd2441101e134911909e21e7a17bc2f923190a3e23180068177011c193403388be001e0038033014e02ea13bd217025d021687b8084817702ec23941f5890a04bc13b8fc08177001c899803280c312f46b7403380662db405d8bd117a620bc03080072472018c4db8bbf0afe37445ea82d502f63a5452182f717ae15ac819909d1c0502ee030803324262efa019c0bb00662dc424d880b16e60184003923900c607d42bf8dd116ea0a3c8718b7705ee492c51642f79f8e12941c28269225e483c87b8407086d0a3e01981f500c2001c7e384a5070a44bc405826321ee101c05741f596d600ce0038061225e02ec36f838500663f1c25290f7015e101c1318007070a3f1c25286df225e02bc203840d093e15fc6e882692472018c26a82f700821ca437686f50dce0a3c69a84af03ea188a17bc57f0b32483c2e382d904660bdc03191d1148d135600383851f8e129436f912f015e101c24f82692472018c5f489bd149205ec11c82f717ea15b464042f782f6166417b861f1a9a1aa2203c40d0afe1b7c1348433010e171c60b840703563ef41df428fa0ba2faa019c0bb00c2001c91c8bc5051e0564131917500c600cc5e1428f870a1b7c13485811b86374425684c9233610ac6eb85eb1e960694287832f1ef5000e001828e853f000c14f40e38006038a067c003019d02c600180b0829f000c0a744d380063af2265c0032461130e00190e881d3000c07441bb800606ea25dc003224912d60018ee4810b000c042449180064182246c003210d0f8600183e08913000c281448780063482241c0031abd1206001918488fb000c49742458006091223cc00321790b9600182e484e7000c139443d800644aa21cc00322810fe600183f8886f000c839443380063df21fac0031c7d0f660018fa287af000c79243cb80063f0a124c00304910f060018f10875b000c78a40af800602ba014c00300510e660018ef48613000c77e414b8b32079c0a542f7800615fc8978599241e0b6417b907306121034761438f8f42375c55e40bb88ce02ea1a6c6ff1d6902ee03080bb24262daa0a5c10b0c3d02ee0309213123a02ec03082d50296015c2cc87268297127c91c80630e8e19c4369814b04de03e40bb843d0292107c210811f09162f9a0a5c49f00c6437c2e992028177001c5fc892505aa05dc2608fdd1bae0b640a54061a47201845ec8bd301762f4424e856f16da0d3448f40bb80c22f4c5b69239123e2f642b7834d0926126430d8bcf177e))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2f47bb4683859a4832340c5cd240d19fe24d90de842b08548f3422b859a08aa305c60b1e1119ce57d856f0ad22bc2338d2590ad6373c6618d0e8cdf0b5c1688a268caf0b5432b465f85ae234232dc2d7140119661688a8a8caf0b4447b465585aa0b5c51d464d85aa0b44581464b85aa0b44587459d894a167423946498c4a34ba323d1dd1a5d169e0d58e08853f169c14f42178ec22e4a0ddc1bb042d190624e8c388c7f482446c463d893e126456946398bd240b431746358e761aac39b86370c6708fc89d90928c631274505462f84d6052c1a582728c5b4034321862305870b0c310459d86d610ac2ce462b9ab6281a314d2750c45189630485cf0bb2181459e923f120d18360c3860524b2328a2fec6090c0a2cba2f1c2d105ae25922f0c2d105ae288a2efc2d105aa2c2a2edd22b0e61175616882d71451174e24e89468b83127c49d45bda40a1abc83145b589322b922d9c36b0856135431784c9094a11747d585b1822200941cf4485890a17aa2cec4c91da6415a2cbc49d15d116562b489cc8b270dac7698faa8b23127c24e8c3a8acb3f7481087268ac317d42f98aee8abf160416041679faa37040b3872484c7098c16982cd144915666988d471aae38522a9c6090c0a2682206cea1181109de20682768a9f153c86f4551893e30222a7c5f50be62b2a245c2d50915153616b82d11449152615f816b20aa09fa2a2c49d158d150624f8b7c8a6f127c4744533893e2a92295c52b141a15ac508452b8ada15cc57842c584d2402c16245298eee3a1c5d6451384fe485c8f14309a11e0c2227dd10914c215b462044f9893e2b12275c49d093e30d2270c49f093a275226dc17b1f3d13160d68006898729042b68bc883eb05b40fa44bb81920832259c0c90115125651b8bad03ae2c2a245c2d7146d11d623a82cd05a628a223aca3d059e2c42219c5831ebd10c621783c0885b18243028b64885310a4600856d149d10a62b485711499016625e8058881b0b341698a2286830d048d840e781ce040a203c2930c450ffe3048605161d0ff68ec80f287cf0be489643d18ae229521ccc56d21bd0e3e4ae856d11b90e2e0728f3a863f27e44bc42f58296112a171c1eb043e32fa16ec17702f62522160c08b04190ae61e0850108f10a6620683fd015d0a5e7a580e6851f0bec26d4277946e0b3c585426394720b3c58642578866172a11ac2d505a20b5c50b4027804e00540d841278c12049a10cc42308b9085e1cc85ea83bb0ffc20780ae83470a5c248414b8202052a0cec5bb1af505662f2853508b9055630c85c4829703fc01441479a3606ea093c60516b1042e21684ba81bb039408140918afe497a030c4210715015e2cc85750216483a019c2db024d001e0038463006501061288f5a806700cc06e80071e922f32019c06101ba0104003803300ae0ba431d814b06be02440a38f070415051e7338be08123010402b803305d2190c23a919d04ed018606e8041000e00cc02b8061029617b40318be9149246a4398819c80c33d242538061209e3d3c0488eff025e41b492e409185d213140b386250b7a0c6a02bc0dd008200cc003858120b20ba480b8dc31e923ccc275920a8067051c01980070ace015c7e4815880af037402081470066001c1268f49014a015a019c04101ba07740a380330346085c06e80071e9210a404887b905a23d24214806315722adc50188e50946366482786e70e623dcc7b78154812317b458d8a1911f20b5c0bc8090842f03742f680070c7a370c58c8ab7092634ac44b41a3808203740d181dd888619f42cf82ed0f1a16046ca901707b2130a0d1c0dd034600cc16881dd09320c7a0eec5ed00c62ae447281791aba40cc39884af1ede1e8455e41a380821fb41438a8d00662c6c24a85f50082037403188f902f23bec86f873905ae1bac50c84df0b0209341f885ca828f077458e8041028e17d40d18be9093a419a0d1c0dd24262f12020c1a3008224b20d1c1a3008224320d1c2170346052e2b380dd000e3f2465c81dd02b2052c02b41dd800e159c11a41a3806601040d182630bda037403188d303ba248a0d1c0dd0346001a10bc033000e037428985ed0082018c48689251246068c469857303bb46a439885ed00c6380c7b782d90c76249a0d1c5811f922472020c0dd000e00cc0208bf916f62fc424e85ef00c6086412b40418066037402084931f8e10a2020c1a300660374003804116e62dc40bc828f03ba085a147c5671f922daa10bc5ed00c640cc86f84af0be617d41c741dd884609a42f584f10c264462020c1a300660374003817705aa077402082170b0215ac65c8fc902962f220eec2d502ee17b401980dd00c62fa41478a4903ba2fd42b68cae851f03740038581046b3f245e241a38066068c5f8849d16f62fe42f78063046a095e52885731c86270a11ac1a301ba001c10ccdc309562f320d1c03301ba001c0d18f490851077693d920e834717b4289803301ba001c03181a303ba08645168b710ae636640bc83d1091d08660bb8041842e01040ac84ab209d085e2f680630dda1cfc39882d91ede18ec3118beb095e123a0eec0dd000e370c2558b6b000e03746e184ab034617b4289803300c605dc0ee80570e8e1bb439f86eb0e620b647b7863b0c4608645f541dda1ee166469f920f0c3e05c421980a48347) (ReplayFast.packedGroup 6 0xb4c2b682391f3e07fc697403d801a002447186010e761aac39988b30c0a17b401e88f30ad2090c29883f105aa408c363830d093223b40b98ef311d500f6006800911c60b5401e81ad11dd00f62c086050ad634bc363853720b223b2004c00d007a050c16a86010e761aac00480e103ee0ccc50940098286180439d86ab001a00f40a2800903ee003401e8143028a002430087390cca1cc4366866d05aa18140bb8a0500a6184410b8a0701f205240c886bc842f1ea42558349035e06a4001814b01ea140408e834700be280a029c57d0c021cc4697862b20b218c2004c57d0c021cc416a860512c615b4029905900110516300873b0d5614ac0a281f7220e28320a1c03d001a1814500865b0ada1b1c5538d2f08be14ca070c6010e761aac39b8637131a18cc4b1403d835a00f400682d501c219cc0a181450c021cec355832104863c145674145a20e2622070c00d007a0b5430087390cca1cc4366866d03e618140a286c31a5e15ac56b8177241203e408d811d029a038434d86450cb905162c0803d001a416416a81430ad61b2456441438c0a34bc8838596801300244c14059879e02fa029c6c7130d00f60069111035a2aa2006c6050bf20abc2f685f50bf61cec39986ab001a107c02985c104aa016410b856905aa408c363848b04860c1418682d9027605140a18e391ad636ec3fe803d0e8a1b8482a448b9182110445d42178bea17ec39d86ab0e621a1446488dd071e08e47cf87171f3101662fa85fb0e6e18dc39986050bda22dc48c86b311a2197c11d923b0b1e16dc24c858b1ac22442029c41f001a17d42fd87370c6e17e415782170ad2014c2e080590df2122a02cc2550ad2181491a8058891717d42fd873b0d5605dc18a863e80b317d42fd873b0d56475c18a848b12e1014e10b8569083e00342fa85fb0e621c2434a85f9055e170436d871f0d4212548d6805309322c14358805917151c7e2fa8b970d4246b236dc5f9055e117c36d471785ae07fe0a281fe8db709542fa85fb0e62061c36d8e9f1cc608ec389c1791469085e3898217001a170420f85f50bf61cec355871702ee3e7c2208a588e2f11044e74713842e05dc2fc82af0e1f061c731470789fa1e7a369d0051119085e00685c11dee17d430286b30d8e2e9c22f82168d333fac22e463f888225aa2e0c1ad083d10ee0d485bc883f00342fa85fb0e6618142fc82af0bda1b4c891863f083e24d448a85c12045107e2fa85fb0e6e18dc3988605083e1a642b486f90012275a20fc5f50bf61cc43668605171e2ebc40a80f91f2a127c2b4843b1732437c20f84b91fe2177c134916302561e9c26946998bea17ec39d86ab13ea05dc7cf8699183d1be612191368d333c9c781463f88be1b4a245c2d50d8d0ade0c391d71cc50746003805f091500362fa85fb0e761aac39886950c0a17e415782b7035a074400682d50c7e1be438386990ada3e7c69390e102e623ec24c8e2f097a23fa383c2d521ba482237cc57d20b2125231fc2d50c0a1be4909896a801b074431f85f9056e06b423985f50bf60b540c387390dd618142fc82af0e0e1be446b88d511a605ec69a849d069212bc26f92151cbe0fc41bd800c8e0f17e415781771cc507462fc82af056e06b42fa86050e0e1a840e888d1121e15b43b041d18e0e0adc0d6863f0bea17ec0e887310d9a110444d84a116fa3e545bf4707856e18fc0d691c503a11a8611a8495835209a48b184951ea107462fc84730bea18142fc82af0d4217d42fd87310db6061c39b86790c0a1c1c2b682d70d8e2dc402f81d1170234ba0e8c3491e6a07440dc8ba28e0f28d40bc8e628db718142f689ab0d3e259a31fc2b7035a18fc23285f9055e17d42fd87310c0a061c73186db02ee05ec46b89390ada002237cc56d21c2124c44d46dba3ae17e415787650ca607e416e463f88ca0adc0d685f50c0a118431f86a18cbe23442b6858e8c7f17e415781871cc617d42fd873102f2487c51a8b8d0ada014a24ac1af01b90d0e1a182728917485468a42b78bea17e415791230bf61cc439d86950d561b6c369863f056e1a843418177220a288a15bc48b1616125413082b7057a0b640919295173118fe24585f50bf61cec35591632426010c105900d05b22e0c31f915b13911b6e2fa85f9224617ec39886cd055e160436d86d320b21be46e184a10952304237cd1631b86484c0d580f50942040c072864305b230246a489410dcb0b5490446d3a2461b4a370cf750336403236dc5810bea17ec39886cd122a1b4c82c8b8f1f2a2e6436bc4a11b851b4e2fc82af030e18bc73140bf823a3d4c05f83f68d9706e472446c98956370a363c49d1a5d1b0e27c91130c791af65038d4914111aee5538aa5155619fe2f9867e8d7303e44ae46258c4a44e20bec17d2299014e07c849f00a6356a35bc4a908123f7426092750fb51ad65a990531a690a5e14b8102832312940c846b38ada15a451e45038e4e15941f185030fb51ac658281d714611abe16682d314351aa651782cf1605163e2c789128d4323646938902899b133c266469f8ada46a234cd21311a918be6e78cc317410cc614683308aff17a431740418afe0102346c2cd0d1901d62f980748c17173c3054395894a0e521a0c267238101c6280834080a301c4028429b8bda0a6a34bc5f71d39157624e855c817b)) (q (ReplayFast.packedGroup 6 0x137e30e821889af001c3118453038d132e0e384a78662478224ace691a3a045c703448b8f36337a235cf4906a910fe337907b0bc1106e20d8e8288771b7c03640d3849a1604648920102ca0e34799818507ea034c1068fb30b8d0a1e1398286883f0d1c00343c589560f1220dccf906f639ea00bc8cb116a22f446488c305a2005a1ffc6191ba10fae0218f2d0bd6134c28081b0879f19bc32343c792ba15c446d4357a2360d5a1d1c71d1eea0c5a1c6c09901520612199c4130666016214fc1c7000d071610984ed063900b6050829f0c3e0fac0e2402b805a00ac69d43759a0a0dd4683437d9a4a34042a38d2c86930a9c36f878a86131794184421381aa3ec2063c589018e0efa025c3791d5a3a046e48d771c1a3b2c10981cd00950d1e7628d1506f63aea10fc871043e321c688400d88920cfc00643338126028420d41fb815a026c79981fa8617345476283791d810b162f385070a120a1e0a5827e8507075c533421f91520dd4686418d89ae16e2022c4f70b1a1a5a001c00300b6011208ec27f00860632032c5350541016e234895f00ca016c4fd8c89054e2bf40dc846518f205e42308c4f01f240245b3929118d210ac26481ed0c460c4418791971b3d016e2348065054e1194230843b09aa27ec4af8c7902f2313c07c8c8d1156320c10f811d00b60a0c5b382691ade0ba41af83651e6e1324316819b20da09148ea428392be31e4627929118d21674614406588d222ac143846908ca11846278afd0506257c455816709962d9c16c82ef0a920b440328c69099246ac7fd8faa850711842328469189e2bf44af88ab02ce132c5b382d905e2152416880650b6631a210fc49d0cc2199c94586ef16ce411c7b9421785a2019207ac61d0389011600188a113f63234022845f12be300c02f8c79093a0fcc0bc84df0dd2198c35f8f5306fa03d419b825d185101164af8c03189e011407c849f1906225419c843f0da21bdc28d404588e611046144025808a46cc0128102841f3ccc6b841ff8ade17c416b923b071a480a0d3c5f10e561bdc19c85150bba3902044c3f30ab9000e5dd846908ce2ddc5dc8ba507e602240d38bad135e2e9424e9259122e137c02f86e90cc61afc7a9837d01ea03e419b8b91037e000a0d3cb7717722e941f9856f0bde2e9424e9259030e069c32a860d0ce9069e48b8b77035626bc035881c81132ee42098b77174a0fcc92c81871cdd000e8bd83490956160c8b98dcd007e000c0d38089013603241d18f4281470a3c25081ff097a358405183e9073e083c012812c83ff0bcc94a41f789322e2a0e8c49f093230ba0dac2d50cb1064624f8640829305ec6e240618d9a01820a2c5811ba1048621085da8237147c2f54107824611b2070c49918a50316302869e817f0b2c6b1906c80b301c41e0400d8afe09fa004c009001a23c455685f9055e05dc274870e801b00242fc82af0bea17ec39d86ab001a245c463805911b608e48ad82d905b6241c37082c5201a190c10f87fd0e890166004800d122e231c2fa85fb0e761aac398869505aa016448382db08da4534182812324b2090c4a186d712b90166004800d0bf20abc2fa85fb0e621b3405f893d22c601640d580f50206352407284b9128502fe004800d0bf20abc3c085f50bf61cc4379826922c606ac0d681a501fe254c02c84a7203641740dd895880b317e4004811a801b17d42fd873b0d56002400680590dca0b6c05f814503ee289a05fc0590dca0b642fc82af0dc2190c3fe86ac80b3002400686550bea17ec39c86eb0cca1cbc34587310d9a1a5439989af147605241ff8b0f036a02fc5c88f951736016425c811f21ba335202cc0f9093e206440b866d0bda49645d280e1247634cc8b5812100b102fe22f80c50bea17ec397868b001226bc0a48b0f036a09841ff800d1476206440b87390dd6199439985f90bda49645d2849d1a6648ec26f8b85020e0f3c05f834908c203d432840c582920ffc004800d0caa17d42fd87310d9a1bcc5d685290d8e145c5d285dd08be2e4424f80c48293002400686550bea17ec398866d0bf20abc134916300863cec07a811f01ca040c22f80e1a4b22e9424e8148801b17d42fd873b0d56002400680e1028a06440e8868324262cba0e8c00905aa17d42fd87390dd649648a683c305b21ad20c8c68306662d920a2c6831341038600685f9055e458c0d580e10206039432182d90dc9046e15792590e1d03862fc82af001200348b180f5035a1b84070811b08d6074208dcf05139903862fa85fb0e761aac39c866524b2061c15b811b023a39240e68283061500362fa85fb0e621b3433680090bf20abc07083ff0c962c3c0068b91093e03e47ca843f17360cdc0d68bad0c4a0ce45dc8b8516ee160490984c7072a101492c8e37078d003600685f50bf61cbc34589af036a09840a28bb90ade1b1c5d28f05170905162fa85fb1032206c40b89af0e721bac33285ad0b02416492c8ba5093a34cc26f8107079e2e1405f80f5028718e413f40e1801217d42fd87310d9a17e41579163035603845c881031f2a03945cd83011709038600485f50bf61cc42fc82af035a2eb40d581a522c609a440d86f301fe014c5dc907d03762eca029c58110ed00f653185ff14d500360d68bac80131814006800911c622cc30087310e761a14355803d119a) (ReplayFast.packedGroup 6 0x9fc136841304b20dbc05d83c1083d030613d802b000203040d681a50032052c224832f053d0066049809d0031030607f842308760faa048d11d053d00ae000860300560934221802b00a30944126843b010900ae0008317063a05940c2809308e6108c0158d830516099c3cf8f2d01fe111c1628489037a143c6e18026805711cc0158445017a226c6e1911e8057000418b8f7500020c5c028854908e60c740b2838d20d201cc21184351e661c541fa82d90122114c198861f0f4217ac2cc825f04d6034c8ee827b0896124c060802b09862f345208bc305ae1b1a015c0c30056017c06a80ed0836057406d8dbe81db073468140d591ce0a2449b40c3997a339409e8cc8818326042f189cd139625ac4e885f707310246211845d0c3a1722039c16301d9014600081668097114c1968fce80030ab4025800100e60ea40288f4301e5014602582ad00a2000413c804703620d5c0cc879e80e70ec4401400180960ab40008441246611ca000c04b055a0004028cf050b0e3622000c001061e135c0258001061e0ab40288fdf00e50146204805080e73f7494b404b80e602441a4804a817b11245664073812206b40488001069209e40d781a9021602f48f0832f0a3a0f7c1b883ed00e502f6000830f01223d9c0d48fc5201a3b9c1a48279035e09f405e861b0a3a022a05ec6190a46179424483fd08b90246000809106a2111430d820922390246000830f09ae0004048824d041235ec2094091800203541a48085042501ce2e18fde809709e428f808a802f1b347ca4001800209f41568133002e0c44153804b009f1b048c6865280970ab404880170622000413e827906920a9c7ee8311071a3ccc107865108e6011c19f8fc90956161c2bc83bb0756485c8058faf018608f43da8073031e455402785ab06e2001c0b088a31bb23b6c060802b231e012c7428eb11c1e045405e40c19a323424694837d1a0233ac060815681230004156809100a1005e000827d055a005c099cce101e71104239408f9cde0de47354017802e0c6a02ec86324d1005e000827d04f20d2415682a71eea03cc25492131e063c1400392171f26005c277845322aa12440e34017809e134420583fb076e138c1d382e5002e3fc4099808f00ba218c7388e4f1cb239b4713815304220f52079c00104fa09e4156865108e6111402384231e3a3cac0d8408f99a204dc679408b8bd642fc21840519e9211ca000c08b096e09f4045845f054e0c6c7ba8001035e06b4047805101e63e4c79e8457038e05044da40f3800201441ad8279011606bc1a481a9021603cc22f84c10fb6159430c828d06521172028c08b000209e40d783490352042c079805101fb1c9c1f1856481e7117c27f8577065217aa028c41101090006045845f04f20d4400384cb055a0d24045831b000201440d280fd054e09f422f8f75000e0d44259801701e6115c3fe809a802f117c0a09133002d03f60d1920a80a3000413e808b08be0d44153831b1eea09e41a49217004e388479c8f9301fa162402840fd863646e430c80fd0b92035c1eb84ee81fb46e422f83dd0b760d440798933127e05041d940f386a212541d991d501e6122a000c08b08be0d4413c80010af601460038d7b099500de28280fc800309f4045845f06a20a9c18d8f7504f2485c0138e211f2610040038135038e114c6c683711fe202ac1e4812f00a209c413a837b0ab200dc0008cb686f713a424a879b06f6334209ac02704f20a9c045831b1eea09f490b8e2108020f7c27184e708be0d448998095026a026a200c50523c214ea0d1c4110802157c172915e81170ab40458472823706a4085c4fd01f9022e045810b06220e3479987150346046c1ad84268237068c085838d1e661c54188808b0236482c213c5ab0c41068e0858f330e2a0c4413c87070346169c26b41a39e660c4438387150237447426b410b884609e4085811b021606b40d7808f0346022c15382790e0e194c211827d055a06fc22586190a460c6c80482f106624774098842683470a9c13c810b035a06bc04787070ca6108c045827d055a15f418d91771972454c0d182e90bd61ff48ee851f084f026c2618427028305048ea44279386178c36389ba8217022c13e82790216109c0d281ab1c12108c2258619063612ec14f91e1065e143a25dcee90b9617140648fb30419109e2119217223a009c88f861906363e4c0d1829f23c23cb428741a38b8a454c26f410b84f20d24085827d04f2108c3cf834903460ffe2098509000d068e1ff844a8273169c225410ba27e068a04dc89d196e0ddc6a78d3b013604e46cd408b855a022c23940fd9a3e042c014408b84f2108c04584ff0bd5036e06d80fc82330dec1bc8ea481e703cc08a81191bba07346ef40f381e6368c0e68d9e81e7222c08b81cd1afd026e6d483771b55022e15382790a36108c13e83490a62142c29981ab0af6169c0de8427037e12ec14f845706e203cc04d80ab1e6604c4045876e897715ec0aa8ee90b96155c25d45338a1606643299217223a37ec0d8803f014a104c14f837101563ccc09780070a6647548cc8cc08a6713b46e58d551cdd14c613c879e853f104c14f4137826e33aa28dc5050f3d03d607a845c8a2f0ef46c681c68a130cc40e34507865e071a280c4530f4113b64e383f3139d13a669488591cdd))) (q (q (ReplayFast.packedGroup 6 0x127c24c8a5c82771ccc39486070c12045c5838635143d006e09d801a830316848cf89c50c4101ce11a830b059e17ec86f8731053e01cc153830f03010c2e11a86011a5e1cc414f807306150c46303860905d644345a3430f82f64532185ca230ae22d6a175c6090c0e045c50f8b0707222d0a153cc6f0ae229c2151c6070c122ca2138c2db15d1089686f90e10be62a620e2c4a308c2149a0c0ca0d0ae22bca016c599233600b202bc599005b015c30f401b803602f40e28b2b0c121544697401b838a0024112802d12062a5c59c801b168900b615381d10c1234bc016827101060602138c02d0ae209c4506866b14d104ee05e81c502760a8c3048b310c122c0c2e785fb0c1218d450d42e5a47e23ea151d139238504ee2a084f90c021cc434a813b093e2c9a09dd14d027611b2112c4bd044a0a8c31141c5801240a40e2417d805a0a7c172857116b631bc0be8af285cb288c538817d141901ce2b791fb00e628a48a68a12859f17cc2fa8aef0b9e17cc2fa913915ed0aae86f86070c12176491f88fe854f0a9c5c780f912290a9e14f8b8f173224543408cfe80e705ec10f402d805a01ca14fc29f0ae215cc5d7429f947a15bc51b428b9bee30a2144c2d705aa28fa0bfc17f12350a0e24e894e84f7048c631427597562c342b78f7e84e315c41388a6081b7036c541427181f200b2136c2d32161097e25485790a2d09368f081c6849708fc6c9424596d22bfc4b08c51042e31aa11ec957188a317c5ae87dd1761083e59f80f9121101460288a890ade29fa02ec05d09163342104c20f0411087e2b9856f14e904f6006813d026d00b6016856f11b1084e1a783428423143c8f0420f859e0b4c589420994560b3451f41ef989e0a0c5a040f38a1607bc07941c58d5e1aa20d1c1a3038a31120fdc49f093230ca0fbc49f03ed077e6c387b0838b0ce461041a38672303a0bac45302e9063e7758bcc8303317467f8c4282ff05e40bb8ba882cf15bc610416589e605820b1c1df121905862f78dd282bb1ff43a682c682b3368483e8c8881db17ec07687310c1e181c3048adb1689055e2d18dd482a72bb423d8c56819f13248d580cf1f560e6c2aa84b48287181c3048b4c827b15c42b788d914462984534929114e10036006802c826f23745148a6514ea4a4453641358bce03cc13941338c0e18245a241178c0e18245a5410b991a438c64240ed8bf6437c39886f301d903ce1cb8fda81db178483e854c81b7256c6258c6505ae0f3206ac33d07f20e1a063cd151cc6045c6ff40bd817a15c42b78a52817b307c2b98a5880e700b446e406d98a231ac5b48961252231ea028c5710ae63212016c5710ae62552006c5710ae631bc5ad8c4325223172000d215001a00040168d830516014418e826708be479408e842f09ca01948ca4051805a0034000806d02fe0142036c02d001a000418c82eb00a3117c133828b1b064794073811d003a0a8484a84fd02b202f425f8244805b0034000802d00a201b418e818101090146028802d801a00040168f05035a0e8c039914b08be0d4494e40738002003401681ad1e0a092c104905906a20352016c00d000210ec0638317063a06040bf807301b609fc2f485e709ca02ec1d1828d005a110420b914b068e26d2016c28d0746009c1b88181005a123429c40db80020034063843b04f60e8c06d844108be2b340e2914b04f626d410f83310115036e22f8512818f036c000827f1f12031c15f83130f75036e21d800d000209ec0218fdf08be144c220811b159a3d9c2b240d5800e0d1c20b83e30e4d031e7ee800d8002180c006408182f223f201bc985130e260c459929112f9003600684728033020401b400d801a495c00c40c1884603fc79683eb22f606c2006c443001902f6133851280db1b7c72e806c80b310fc86f400d88e6006400084ab1f8e003405e805904fe02ec12e4059818236342558fc7020203fc02c80c706e21f640d281fa818f12ac19f802706da031c7fa808723d5031e1de83bf0b0e15e40638f8681830dbc06040bd8dbe02f403640c1858a15fc3cf400d803200040608d390286000400c80c11a7203fc02c8001003212ac7e3800704f603fc06a8df50222003421183eb0bd6134c10c8587066a3c6c04383c481ab00340e340c189563f1c2118f2d0056096413f879f02020b140d880bd8b0e4002015cce104f61c1a00cc019055600641458d83000200ac05e847280cb099c073811d00c902f6133832f084603fc79687d923e6115c150402b88e600ac20980191b06024407f800710560ae200cc0010c060062048c0bd038d0066239802b08260004060801922c609fc00f826d01a6001c04880bb068d0246000801922c6030400f802b04fe09b40698091000d00660158019020203fc06a81ad2142122413d81ad2142022a06ac27b0056006408080ff0182035406d81a5065e1f6206dcfdf004e0dc206ac02b018702f414f40c18002006401580c104fe09b412c80c3035a428406940c384fe104c0038347008e464c19340c1800200ac209810101fe09ec11e87072326107a048c41306150066239800100323ccc18e40198056104c00080c104fe09ac04881ad0356006400382870186194c8a584ed1d89030e1b782588123000413f826d0876030c069802706e20242069c3c122ee18648b940c38002) (ReplayFast.packedGroup 6 0x6e40918e2c8617050c4bd90711365006e1d18328802705ac22f8235071a1824009801b07e20c2c3e38083074602f486f430b871a18242f687270b1605ac22f8235097a0c2c7da401b898218a422f87db0952006a009cfdd05b2004c04183fd074617ec397873b0d161aac116915b170d0ff6041816b08be276c4f28cff1191004e1c686090bda1c9c2c5816b08be08d425e801306161a44394823b04861ccc77d8a00802712f41c686090bda130431487270b1605ac22f823507fa004c25490d709dd004e11a84bd0bda0e34304845f02d60ff439487330aee13fc7ee84c10e9e05bc31487270026025c1578f1f01ce21e47b788c4897b13047ee874f012e1c9c11782550ae212f423282af00d2452a25ec16b08be25b44b789750be633fc458438d9fba0b641c68b611452268c5888f6f1f3a456a1c6c45f02d62cd4393858b046a0e3425e8607072a2d1c4cc80df152512f62f687290e6612f477d89ff151608e434844bd8bda25941368990871b05ac22f8571144a287c50e85f319fe233a123c5810132091c11482c1041a0ed42e340b78af616841c680b6897726945ab926d16d22d74589817b24a5041e083898e896f27ec23a8afc820f26cc08389e6871b0e3430d44998bea0f0224bcc4d18ce1ae46a4440d9d7200dc2fa840c86470c8c60a42d785ae0b4450d43b198ba25547ca8c4286170ff431e830b0f8e17d41d842eb846a34bc64b86ab05d50e460048a85069e25ec4ee89b3093e0e42244c34f047641c4244449595122da46468bbd18d6075c09182391c6512265898bbb09122e7a246c4f502c10b9e209818f05cd122e12a897b13f6269476889e70913075c0918e3288ff13d427b89f287670ecc547443f9df639cc87643b38bf61cdc3818b2d21da2cc21cbcb33184a2e241d98c1486272d9c5a08b690be215a4189434d887e2d720acc5ef04961ca437a815886270d3c5b18b6724da2da418990ec808b2d746418c8518fe2bd41cb8044836f13d40db834c88f72b5c9458adc88eb0b6c8c543b7876e2e52225c56f159d11262b79263170e01d4611443f98be27dc63f8af507662ec21eac3d516ad10ee0bd8692886305ec0bf43d59752315c4f8812307a9109e57685f718e9107e8038c751ef219a202cc57300b1106e27d856b01f2236a20bc8c313ae3e544f044119f763524290440d8bc6154c86f440b847246da204c3f917750c568fc81ef0be20c521e2c3d104df17ec397873b0d161aac1168f9f02f609ba1dec00915fa0f145dd431b877a28fa116ca3d14522a046ce8a12807b15ac01e40e18bc2038469742218442072c116831a880331c40bd8bb087fb126424f89d287f719a461243f9847616342db87190e361c243808d9721da2a7a1fac70d1fe630921f1cca906290f5e1218caa87a30f442b88a05143601d451743d595da31d43468b56862b00241a78a85002a22640bd831523150f361948243183205ec1868c0f0d4617c46958b32879312b444d43c596ce31a41d98c88872327ec4ee898f134a075c2f8839080a32e247b88051028630842f7817b002901ce308807287830a8c86f43bd942a2a0c51583b314dd09be53a826f22b50eee6358bbd13fa322c5b483b315fd0ede6198adf189627745a083b382461a321d8c23b20dd0e3623f861e86370e3418d43298652296a070c49d01c10e761218d8a86cf1c9c260869884130824003416b9fba12e40b58734841308240a18f7106ce17bc1ce42a785aa0b44589421792362ac410b8b12843f087c15343758c5e24545cc8b0b1eb22e3a08cc11906e909c61388b4e875712a4281424b912a15ac66541ef96822b7c5ca8a6718a207bc125415982b2042a1d4d11505360d3c8fc8b4115be2e540f78390872f0e5c5d840db8536014411a814303f601b411e80db21fa1ca21d3cbbb16ce31a462787dd12bd0e8e81480aa83b345940ec8276873b01441ce891b16262ea40448bbc873b08d419a81770029085e10b8b9e84df2d545d382db15d5068e0d1826e873736347d542778b3209dc907439796ba0b6c57a43958c0e1824583439185aa434c3a0437d85aa0dec2f7836686f70b5419a86ed02ee309a046c5e50e4e3f742608557011a1174232833086f310bc7a6401584121cfc00a80b482eb132421592190c4611740b5817486db115490c436797620d26317834886af061c2f7862f19410d3e304860516cd0d2662f8b5d251a2bd219ac94f066a380a1a1cf93230d0cfe17e82648457075c115433d813e02843c388270f7e22ac45785ab1ca102ae2b28fdd098202ac3a7432d92362c4c5cf8b9525222ea218acb5705b62bb20f4d071065a1cfa00ac6170e7e1aac18a8a2b05b62852009c015002616942d181e9073a158a0b6c13102d605b4311433592160b6c47a432d82ee237a194c57118550c9e02e831d0c12176417288fc863b17b4300805d0e62195c49886ec84ef3f2c30f42139116368c67681151bbd0846109879e83a30d9c1084059a3ba016413b81d0862f0e54287916686271bf43a042778bf641ec39886f320ba318424b8c4684c704cc18b8e67081904ce1318277026634ba131c3130ba2173c2f9826302c10c4e2fd90990e621bcc18943179816125c609431388ea09dc83e8262827704ec300430f8c122cc20fbc6010bda04ee11a813b03ee0c2c31a87c68617)) (q (ReplayFast.packedGroup 6 0x59c0058015069e0a9c0418f0b0976012c14d89d108ea2b42025c00b008a014404180150112132402584a3238e0862044c2a7011217bc1a44089854e0d3c0b384bb0112090c78586ed0e3216e4230818e8113059c4c789f713e20b6c941408382ce0a9c393845f02d6162c2d0929b05364774376871914fa2742028c045001601440418b13177615a4055816900562dec5ca85f101de2ea4044891a81df3f740b582d9042d02ae0228b8901070114028800b0106090c07780ab005606b418a40ab854e3f7422f816b05b207ec7828a85015503be0418243008a014400580ef035a090c18a82551e1645fc1a784fd054e1e7c13585bd05cd03be8bf82a71fba117c16c929b035a02ae1a78f130be207ba041c04500a2020c0d681488107117c0d6839080a3002c27e80138b4206040ad80130a7d01160058009002b14142d081810a71004e00981ad089e3d1a009c36f0b421f5c282850d08b206bc25a400b80160a9c00980b519162bfc5b489fd177a06e42fb868d04c2048c635816b11323d8a009c00b054e004c00a83a3035a02ac0228bb116262edc55889b30bde15bc30484f30bee09847868159244e04d45cf8421172901160058013002a0e8c05581ad054e01441a7824b0976020c02285ef00ea12da055d1f9038a3dc2041c9f113f627dc24e85ef00eb0fbc3954051802600541d1800b054e489c0d68f7107aa050c1a685ef0ade185c25d869d020e090c8db401580162e240058013002a06b45688167048601447858397038a0a6c1578cb506f501460b38fdd08be05ac16c929b0536050c6a8401593a2002e00985ed0012002c77c801500a20e8c91381ad026a01d45da8aaf16222ebc5ce8b930be63dbc279812080eb164403a8af7153a1f7c3f18aeb15e62b9456e85f31ede05ec210927f1b160f0c39c841d048208dc16f86eb09620fdc8b540758bea17ec398872f0d2a1a2c03a80831b3a09ec23640838bea17ec398866d0da61cec35587390dd61cdc38186cd16aa2d843ff8b3f169605ec91e8421198e33dc186916b05c2085203acc7d00ea2d6a028c0150016004c0558b871df201441b0830f159e17d487085fb215e2cc46ce844918f9014677c80090af61c9c7ee84c108be05ac041858b0b4a1d3c3e381170bf6025c86f87310e6e096c16086950e060754028807388962bca028cef116c248f45ad401580163be400489b11346263400a83a3244e27bc94789e4802b273c005c0090026005403980ef00a2489c0d68395059204d400580f7036a1aea07bc0090bea3bec13a90df0e6e177c381923d0b1607940e482af03f1002e16483950bda15bc2b08b0b17322aa44098bab171e33fc13085fb037210843a487310e5e042407d80f70d16002a09ac57b084612ac23082af03da4854800914b035606941008287026a0c0a028c0ef002a02ac0288609160501465c0864d00a217b439487331df63dbc55540ef80e6005400981ad01de0abc0c38e630c5e399c16e40ef8486184c2b785610bf61cec3558305061a05ec13840ab835a004a00dd26f00362a4a039c225002b004c004857b0e4e3f74260816b1e0a186c2d2874f035a124c04b825b002a0c941ca8aa300a217d432690de80a315bc5c14015a4c626a416a84991301004e00980ab001200545448aff16d227f45de8899191a08e41154015802602ac0048a85029200545db8409147d005600980ab0012052412a8243062a07141578f7107c5004e11a801300e6005405a8c8b15fe2da44fe8bbd11321f9200ac073002608d40a4817d00a2489c7b883d502860c6c11d801516262edc5588821104a2e7c13085f703122e542f8842101de1ca48248f0d01f603dc36783f306c6076a0c4d22700e6004c2308211041100560098073029201449138f7102fa0054009807302920144913831b0476050c7b8817d04220df2028c0731712004c03981491e16014411a83cc802b0f541db814302f617c400a4051802601cc0e2821100a20f520bec3290ae2489c18d414984aa25ec4f8898f134a3b444d9857105b612740bd874b193206246564073802608d42f6817d029208bc913811700e608b439485b504de0b22039c22f244e004c0be8149046a01cc1858bb5053e2e4c5578b9d16223dbc09182610e621a5436c82bd1f0607541c48fb8861708d41378af714262bac2f982391bc509be2fa826e80e705f41179227022e004c1088072845f004c0be81490bda08d41b0822f045a1a94394860916aa28a426d8b10845b17b4399868f1ede08b46398b6108162ed2117c01302fa05245678b870bea0f120a4c2351362268c4f78149131905f60098235045e05f40e292271c0a0c2c3048b0304aa0abc1eb417d845e004c12a8235062205f469782c9064b0abc91a417d802608bc18882350ae215bc0be83251416283c500817b0be60e72192c5ed046a17d477d87310e5e1cec36686d90d161aac1c68a17146628d45188a390f5a09840919291084235240dc8f83021203ec07b832521d50e36121830d060a0b6c0bd8a2082fb08440be430b87a234ba15bd0df0ba205842b0426d8e521ccc8708f6f131508be0098225855e0ada108c4ff235e08447b3401b8c0e0892009c16b00260eec22f816b076e17c40a181fb1fba05b416c8727045e162c12a801b06160c6c1d1823b184a09b45898ab1173e) (ReplayFast.packedGroup 6 0x6b41458b33003606840f8401780120f5415391dd055e05b40ec8fb7002e006e0c384311c36394c64e81230566380c5cf401780122cca006c05704ee483c2cc82471b85002e0058001001a0dac0098461002e003c00e8093013a428c3c58103030a09fc18c85e90bce03d200bc00b00020034009801b08c21674028806d02d2015406786091d72007c26a82ff01da000c00b83e50ade1232030c07313b901560058001001a004c00d84610b3a3ae400f816909aa01440a1806d16ba242c5ab8b41169a3e540ff86cd14561b9c7b984af233e005a028c00b00020034009801b08c216740b4829b0002004c2308eb9003e05a426a80ed0c024774398801714f6014403a86ec80a33ae453d83cf23ba17d483d80e0802f005c02a8482805706540f8401f85de463200bc44d099a47b4826400d8016004c110801b010205b40008461003e01b430087310e721bac00b86cd0056045c75c82d107620b3c0778051001a01845758ae5252223ca030c2d10d9a19b42f6806118c631544f28945037205e407c852d22d63fe405c814c81df30c462489db21862b7200fc01b003e0206913804a803f005c005800108c2004c110801f1d72050c0408089019e0b4405bc56f02c902065b189a5153e2d0448581b901f239dc13e8db6803f002c009800108c205b400b8221003e0b4404086091d72180489c8d2f059e1cc439b87390d9a1c0c3758417016e2b8467f88ee816f02dc4a890c3128102de67f923f18b2314c2ee81791d6a16bc8b540819d722b642fd873108f64a2c61f89d7218630ba00fceb90442007c11080810ade180439887370d9a1c0c05b88e11f2a2a4a05bc6cd02da17d4155860f016e03bc67f8d49120a04fc70b40ef91fe2d0c5a38d3309e61c8475a40b7933233fc45a40818ac2240c67f8b44803f265c59d8b3711fa020454881f9037234cc72784af1101005e00580130442000400d8461086605b475c801f23ba005c03685ed0c021cc43668497035a04dc2b685d50dd9014616886c718aa3e544a6402b96962cfc1078d48802f00042308eb905fe00ac0018017011215a402885f100e602ac91290ec815702ac576407393e2232c94889e680a315a456f89dd186606e487681230dfe324c8bc401796c6269454f8b41169a242c87680170dfd00ae0008461005601cc8ee8eb900a101ce2b485710c021cc403980b7035a236a05bc6cd01f206b42084073835a298a02dc9d913c6231c94889ec8057008c2b491dd1d7234bc0d680750a9a10fc2064023920e2d2459e83db16bd007e005801b003e13fc0d680f3035e09cc045401b8016000400d802309aa0dac21584c90c46467c2c9845d05e216c2011c00b004600ac039801b00262ccc05b800101da016c0678c0f064624da076c00106d622b2067cc7118be31149488956816f159c2c280bd0c3602dc25640238016006c26a800106d622b412c9117073e0c2401184c90b25008e039800b002612b430d80230ace3814304805185a234ba011c013151e17d47028b2705ca1084594401b8016007c00980730442006c4e88b3300a213248d5804b0c46162c16c82f10046309456881b90bee10ac22e835d0a5e1c140cf924e80a305b40448051016b2bb456f80ab95ce4a4447a408998ca256c625929118e901460dc80511c6101ce00a800a80a3048c60a401b8016004c01585ed002a381400d830f00a21804398872f0d162cc404484c90c460b646958c23249e01ca044c00b0026005400d8b310c021cc470285ed095a186c2b38d2a8037002c01580150026006c26491ab0c46162c16c808880473fdc08880230022033a044ce05015602d40448a8f16563bec39b8703247a2cb205ac56f1b8e24c460485611592306c91f85dd0d2d02ae7029263132a0226304808385a2153a00dc00b0056005400984ad0c36020c2b382a31c0a153c044857b003638142fa906707662cba044c0750bea03b2041c015002612b430d80370bea159c7029067132901461b089a3131a0b4493190e08037151454782d1003501164cc899d12ca181c923402b8016000400981a90b7a072400f80150056012c0f884ad02da186c44f8567008a27440288c8b191a31ac5448aff16d206e40918e1c80a327440288af915fa0fe450a405193a20f9418983e5069e3c2c6148a5b07f2075c62583f50be21caa022c00b000206a42de801f002a004c015804b095a186c2b3889f008a0d8421685d500a22bdc575867f15b9014621690e0808b002c009801f002a00ac02584ad008a186c44f856700a21534337843f00eb0b440a84051a3ba3814697404b885613248d58623046216ac14683e9234101160058013003e005401585530b2a38142f684ad113e178c136402b8aee13fc30d84ad085613242f5862304d60afc0d780ce802b1184000401388ca0002005c00b008a3be4009801500120d3c12580b5177a32142f78e0318f6117c02840138096011477c800b0056004c57f8b69177a014463d843b023e048c1808c6a80a302d40b582448027002c27e80130011012e022800b002a00246154045801601141538051002a0d3c125804b17762ec42f780831e8a01d2041c45f01de2e52025c04b008a0144005801504960d3c04182a7055e061c6598e6302ee0cd2041c2a71fba117c0b582d905363c140fd81e8809701145c48051008a)))) (q (q (q (ReplayFast.packedGroup 6 0x1860018d8304ce019c03083ab0096000c6c1818722ca09540208eb900fe01f485d82eb067901fe133807e80c3000c13380671b0608d402080611c0a295c324804b0103000c133885f00ff0ae403a847880cf46bc0364061835e000c13384c108ca3f947b3856501420a3468d82b88083000c133879f038a01847b581ad00ea019c6e18f4921ee1e7c0cc845f084611840208445242a001c1988293038e117420a861d049e0552033c00304ce1e7c0cc845f08c2019c12e84ab0b0e40042484075a4e6043c09882fb054901ce12d91bc80cf06b422f8461242a169c1ff40618846071400182670f3e018406c813124e6066403381b1004e00541a5802c80cf43dc22f80031b06338423082b9012645a420a835a80c3117c21181c50006099c3cf819900c206c401cc34b0072011c23083fe80c3117c00182670f3e147c6708461242a104c0b6833124e6071c41580d280a30a6c12a813b03f60144245404d8a0a01342f54051892a122402840598b0e081c04383e080af438c1d3404da33e013467340418c42453c0094023806a008a01bc64d1a5d008e033820c80273b9c152400b90be077c69740098a0a12142864003801609a4001842b099235bc00482cb025609a436f82af0ffa458c22e832f09a500260058003099235bc21580410026078c0f382690dbe0abc8b181ad02ba1174197814b22520052001c00b04d2000c1af80608007000c005804103ce1b7c0048dc3035606b40a28447052d0026005800304d2057402081e303ce066c00986df00b20abc0048f71035a06ac10080e9006e008c89480dd058e18748818472806f061c74f8057006e398a001c04100160814100820322c609a40d681e103ce075400986df055e0bfc0008f3705d235bc3b7861b233a047c0978eff0c4212bc266817301960f6424983790bd6162c0a28feb09e20e1c230833700e6000c125854b0e161bd428a8c7118be429c62240738c021cc439c86f30d9a1bac28c84d9128e30d47ca8c5280db13fc0454041801609a436f804106be0b2c1579163008602fc07280dd084a0faa020c00b04d201041578f3705d20b0c6b7404184d21b7c8b18043032a03a410585eb07d613fc1c540138082002c36f801308be09a4157811d035a458c0d281ab01d20374081836700b740fc1bc404180b6002c009845f098209a4250842b08ca17ac02084fd0129016e005801304d2016c030c0bf0575016e00582690dbe004c22f87270efe17ac1d6804080b309a479b836520d9015e4fd8605007901562008bb119060b54302873e80a32a1c51f8a89008b18148c5401b8512438c56d8bbb0d46006a020c2af0a2500de01b817e807b27ec23f89b313ee0b542b58160806f090c16a810a804709a436f81ab01fe06ea00fc25b0581006e8ad830702f629da00bc1c7070e001a00acf2d1fd1003e0d281ab04f2038a006c2cd0d25002e00590f7001a10ac264909723361e84311800f0002021403f82f1249a49940928faa801f002c00691ab0b3e1324311919b055e0bf42a4816f211605d2006c00b21ee00543d0859b226a133c007800d00020214124910a801b002c00a91350b36003400b8e2b08e5005e0058015226a003c240800d0c761e8426782fd0452420400482a723ba0a6c16c84af095a0a2c6e180570752007c0a94015801600548d1801500020034005808500264934128840f0536005c8ee802b00364134020858b004600dc04480cf09e6018401e80450cd21bc437e923d0169011646f8a67252229ba01ecaed084e29dc130841e806f28ac5b189a5153e2d74028923c80470a6c01191dd1d720b4401b8055007a14ac15b403da3ba3ae42fa804521be106c01e40558ac217ec86f873709f614ac38180550ada49e453c405598b633fc4a940458bea016201bc29b0046477475c803700b617d4022856b21bd01161cc897280473ae402280550046180439887370e0603144ff8a25247a288a02acb51169e28842f98058808b267c2f180448037002c00a808504a200042078017001a493414d8013095a370c00d80550112033c2798a5b07f61bc460a91dd181e02ac21082611cc901560058015010a0944000840f002e0034009924d095a370c00d8c1d23ba3ae4041401b9d722ccc54785f5183a0b5c1e040178aea426a00ac00d0016005400483b700361adc0c383d5002e02243298187055e018421886cb0155007e00481fb055e05b40ec801e802f0abc589890b002e05ec07c81c9243a369200dc01500120a9c8ee82af001605b4006805507aa12b45998dc303b23edc00d4055802a002c87b83a100120abc00687271fba130439a8097166601540d6858100560b042df8465000e0d44034834680ab00240b681d913a20ef418d81d71d1638d47478477182900560058277241e088c052400d8016117c007800d09921e840e2400f801e024c04e809f214634fc8d190cf1e3e002415782fd104e201c3f480b30f0d0036005842308be00343d0863b0b36133c8808015055e0bf42308099044601542e38f491d45015e1538b131c062d5a02ac4230c320b143cf853f04d602ec1b782f4801b00540064051a0b619a2006c00b1e92003200fc1870862386c7298c9d02460acc15a8c69218a29ba00bcb1316c6269454f817b0d95003622f82af0846002c0b6800d0012477415383d5002e) (ReplayFast.packedGroup 6 0x1661698ed68077195c45f88b5024600ea02bc3ed07be170a02ac099012e0bf2029c16f06d9014602888d1048608e446e4051847608e448c404d815a19da025c7a707b9010691b80a90081010e24f88bc8083034412d403f8f9e35c201ec099012e0cfa01dc8b3116e22d421d88c0807300e411c8f64807325cc11f89f4806f2324458823f116d00c680e861e805b15c484f90c080570c7c2b8856912ed00a64ed89e513621f744d14027893a127c52f401f80420ce400f40218ade069a00fc5d70bb2018c1c18cc6803b029c001401b8b32056a00cc5f90005004e1c78569078d002e282833b0099000e001800b00131b7c7c582671f1a0bcc00982a51f3600240ca822703d606ac88b8295090d004e7c680eb0992375a005c0030016004c00d8019003e009c6e185810356111c081801d1ba1006e133867d0f1a0d0422d91f08033004c00182670016070401381ab0032229c00f827d0062008400d829b01ce040c032811d0bca13c468d8367095e13240c38eb923ba031c32b802f126a0584317848e803700840e081c304ce445c3cf845f01fe052c29a8f31012643242c384190dba0e1c00d40278006002c009801f19b2008613384fd0e0e06bc073401f8026000c133800b1ed60a443108623089a47c200cc57b0031004e00182670016007c3d0801304fa115415040138026002c00f859b22061e8400184c9249244d40d581a504ce445c01e847301263d24751864e803f000c1338021003e09f408e82a0803f004c0d5800b0006099c013836b003e459c2649097028d007e00580031b06004c0d281ab035a3f4c010801f04ce445c8ee803d1d7201ec03b8093013e42d412d820d0b0e00dc32680570479009e001800b002606940d58fd3004211cc00fcd8304ce445c14784c105ee488c782802b014600f403b809304b6060c00f8ce309de11948fe40218016004c0d681a50006099c88b802104fa052c14e82a100f601dc049809f05da096c106858708c2117c22b801a8043000c133879f09e2117c0058013035a3f4c0d581a5222e360c0c38021037600f408781bf054a118401d82d906ae017432b8935004e0d3c3058126804f009c141816100a9009e69791190ba50086211807b00ee024c04f825b041a338c2c384610271004e001800b0886008406c91350f42166c2648013220604c42f284fd242a3c0401f8043008e001c0c38331013500860058029242e009c0018443005a4794010842b0992101c89440219fa60082016c02900163f4c53d9165242e009c0018443051e3f7409682d909720142014c00b004e4814239800304ce002c0d7811b235e009c27e80e7088642ec81b842b088207dc04040278006099c3cf87070846117c7808101007100868ee829b046a3ae453d872b0dee0bac11e8da1074d004e87891568017002c0c99159229e1882005c00304ce002c009827d053a0a84176810f023a108c7a4805304fa010c1f5809322d23c7c8a587948027002c00182670026010c13e81a5035a0a7415082ed05f2043c08e879f08be0054287832f08c2495c00dc79d0185005601381bc8027002c0018267008609f41508451021e115c08e8f0107d6117c23080c110561e7419980908017000c1338d830082002c7b581ad0356069400d80151b861604014802b004600a41bc8013052600848b3831700f900862398029092643dc1f380d9095a350c202802d00420cac02c83be805b00a48ee801305b2061c01e805d0cae1e1c033876a80530c0c69f919b00790056014804b0016000c13381a50082006c23981ad005207446c181871ed63ae48ee802d05f60be4149915f002a42fc2788061054e092c0b0823c80c3018401185670b0e00da030c02101aa018200ac379034a06ac00a8f31089a150a016c00304ce004a014c041003611cc0018d8304ce002c0d68187034a06ac7b58303005a0be41498027005200f421784c9244e1174702837f00ba24dc030c3270b9e0c7201ec02900ea053a016c2a508aa043c31380290b4a009e04980728037002c0d581ad00821c9c00d8dc30b02166401580230006099c232807f09ce001c7de85068037000c7b581ad1b0606ac001826708ca48540038fbd0036159407e828d038d006e2bd808d1af60932005c00300c20f9c84180d91b060104133800b242e009c096801305b201fc01680150856477475c8083222a08f400d803c8107477475c823500ce14a4697406781060f0a016c29b0006360c016859920f2220c052861f09e208cc2578085047a0cb40a18eb9046a47440338a6e810b08d46d383750f6e23446998a3480ff43dc3938465242a001c7488371033a071a005c06121ee000c1f380d91b060104133857d010a11cc00591670992466c84b8f5f00fa188c057810f1a360b64808837f046638140c382350bfa017449b8da711a245bc697400b8006360c11a807f1d721d4c1a2800a810b01842be902b00c21c9c2cc80031b0608d4020807f23ba215c428800a810719c469740679456299c3ee88de80c301040018d8304ce01840138067010602148b3922703320c5a042c13d01b63ae40994083851e1c9c23283ab0b4a48540038e91080610f412f406780c2009c90b80410006360c133835900ce459c03ec4c9002646ac17d87cb025a3eaa033c0bd04aa098c06d89d1171211941b481a31d4d)) (q (ReplayFast.packedGroup 6 0x23c0c34011803a01ac001809705521ff413c9215005a43dc3e8846708c6004438881c71a86001c1df83c8802301e40b6912f070a0a640978eff095a00446e1889b1e01007601d801d070a000c89786df0532025c32182790872065c38884631ea2012c2c08dc3015602a200ec09704f2190c1c28003225e1b7c1658197003a43dc21b921501ae1c441dc401d80061c440ee82e3003a370a01dc00308d2025c13c827d242a00b404d8003012e485413e82a911420004029805c805b43dc197850106e1007e48988ed0372252c3bc894724c200b446b801f0126253200fc01f0b1606da00fc5810c42187c05a801f1b8500b611c8086803f1864058401d8c32077483282568003000c00e892900021c4403d40018006000400f84c511a5007e48680190486007449482d3003e23e401688e51fb201f4493402d8b5a07cc12a890d0032090c04f401f803e0024472401f8b5a07cc12a890d003a24a400f8493203e001a00fc01f0b1601dc14085710032090c03189270372188432982d9194a016200fc28105a60064121801d1252018c003810d0aee249c329861b0372124c652802c803b001c00e81ad11a50076001803b003e0074000890c807717c4231891e803f023c24e8922803b0b4c047892305fe15b40318163195d006600180490146000445b801f0032010c45e801d08ce230200ec03b11860ce400e9077118e466c2cc88bf0c3e108425780a48093007c00c8043003a00ec46185ef114222dc3888471118e23048eb86050ad632ba005cfd30336002a00fc03b11860094001808f1182006402188bd003a11a400f80a28033006423188ca803b0b4416a88b5003a22da01dc8bb0882012445e85f1004e02242fc88c10ebe029c01d8057118e181405d88b723ae0b54657405789fe09e4045403b807615c4056403b9176022401290fb017602843af847d0b3e1204234857d242a028c03f80710076475c02b8385053201d205dc8a1011102b60d688b0809348cc45d4029830e475c0564025811e27bc00c89fd017626c40bd88c9030e0094231804913b50096012801908c627f2012c9cf004a160c7af89db017626c4464808f13de05ec16a89e500523e541c286d520da1aac80c8642804b276c05e807b011e27bc05d89b1030e05ec4fa8025067209f472f40bd803211a44fe40bb803222844fe40b983ea4a1a051c0a30f26025c13c8007035a022c4b484ff0ada26fa051c001134e0b54031808f137605ec24e8187014502d630e817120d6171203fc07f0c0501466fc8d09022a36f201bc051006d02ce0018469016602ec05a80b8817702ec5aa899b1636090c480805f03a619e435383208177000458440b9969e00645ab80bb00322d5c23180b8817711a458d40b98c0614441b98b1b169e006c19c8901242a09e44cd805f20ea347205ac603055211a458d899b1202017c90a8a95016a2d443298104816b1fe424040b380322d5a056ce6b1cd20ddc67940ab8c3a0f2c2e240a99f5612b2053c603119502960af8cc68147328465740a1a50248dc7c7835a808b011c1aa846f06b100ce2358e908037025400188a110ca006c52f8045187616046e88032808b006c52f8045035a30d2022c9d5171a090c56a801b14be009c2f7856f043a2cdc02282d90c42162c807900d0b6e30e40ea8d80808b006c52f8027171a2b544ea82430ade17bc10e8b37006606cc0228c38813f0aa474f40978c06000a019cad50ca6458400d8a5f035600cc035c469000500ce4ea893917a201ac02f8cfa8037000c00d88a11719006e050809515aa025c59b82db004e18240198c350bde006c04f40a18036025456a8097166e0b6c3048027187a17b404fc05913a900ce04a8ad5012e2cdc16d860905a6009c87c8033187641c46c983050b9a07540eb86a518721a3c2bb839322c20f4a019c09515aa025c59b826105a62194388848108fa30e461b858b09ee00ca00dc571187615b461c8573186a025c04a90f915aa2cdc6c981d50035025e04b8c3b012a2b5417f81f310ca275411c809f0afa44bc6e881cb22c239d47aa8e4f02ee24e204fcc350ae617bc04f82d3004e185c2b989d504720b4c355868903fa0754806893905b2094a04fc6070c0a30b461c9227180d025e04b89d50c0e30b404a8ad52356181461c858b0b42037c61b4097804e0b4c2d682ff03e6095411f8cb10105025687d80028127163412180f081233e84539857118ed023e2338002811b118c00140898032232a043c1290cd1021691384c7099200c2037d2810315009e7028493004e3eb4275402789c23ae47029113004e02142c8823b0c2218548098579032201bc6d08e0121fe00745cb40859bd63812033c06724b5020e2b8907121a21a1a040c27d00b901fe252925480f7000c0008b79138201ec5918269000e212c031892b08ce118c5f78bd9093617c40d6808b149e13fc2148e4280f701ec560800700fe06b4527407b80f624aa03fc00116f2270411c82cd1b263f640eb8bfd180201f62d0807680f7119c5f78179000e270400082a916f2061c0d68a4f04aa3952019c56d006501de3718006807300e45d789ad047628da03ac08f19e501ce7568d23039a3a02034c46900d201ac04b80110221019e0bc8177174d014e22a80530c45019600182ad06fe01a422980550c45018694084532431) (ReplayFast.packedGroup 5 0x26004917c801f11a490a400b88d2001a004c947016e2532002c0030c06003c0d682690016000c002801105fe0054026803108a6002422a90e5019a3504020800d003a017400b832b08d246ca00ac00d002a090c007800b0006001400482ff035a007400f8069008a37e472c811304fa36f200fc27d00a200241348032802b003c0088015035a31ba00ac011001a4394004800b039631cc57581b9000a31dc4a6826505b20bfc00a804500ce393a00accfb04fa36846db86f1022a1a2c142400f8006118c00d90e500160044002826505b2003417f82550122008400a40058dbe09a403690e50012002c0e5800d05fe00440028ae918de31b40dc82431cea01043178e4e800b09a401282cb0dbe439417f8011003e06ac0078003004a007c23190d50af6008c00584ad08d2435436f90e5070a09a4003802d20ea055c0e380af01920e94002401f8022087c008800d00560bfc12a800b0012061c00f4025a1ca002400581cb001a0bfc00881e704aa087c0c380250056007e00f8c7305ba43ba015c243047229d200fc00d05fe061c00882551cb2019c023801e804b061c12a8ae918da18bc01c8e4680170024134800b004a00242278308804b0094001800d08d2000c87280090f7a09a42f5846305fe004400383310a7a162c90a9075038e00fc74987d300ce18bc10d9258804b003417f8011000606b412a80910c5a0b640108049002b0b5400a402185fe061c3028c7724b2090c64d4015886a009c2f882ff1e26010c39f400d85fe0044012800d13d602544c3808d004e006c2f88015035a04344b8803b005627b4169821d0c0a020c0594015811a006c0138095001a27ac0088025000627a401080b304d2002c4f6860505aa0052010c609059a0056010846901450036001800d21f6261a006c00d0166006429282ff0006475c16a801513be00d416c83070d461b347ca804988c6006a01ad0e504d200443118621058e099480780b8802b14940088085138d0036140852505fe000c1588053002a277c8eb800d023e11a4264839b0fa1005617f91d70069003e007812b0029011e33486fb0cf6073c0dc8aa705a643fa022d281110d010e033823b003d00ee8448970806b048c006403386861ff402d9216805b0a348f4401f803e23440bd88d6803f05dc389401d803e2522008c09704f2000c45080110656011c00e8fc7075e01ac01981ad06b6147c8b4808a803b011c13c832b114200742378471070201140d681a90a3e226c30c85cb095a45a4071401d808e118c1a94011803a004401684b3076a3f1a016c01d002200d47c4806b012e09e401681c706b6001a00ec0031142))) (q (q (ReplayFast.packedGroup 4 0x22c3fe81870bca0cc4109845d0032000400984af0fa604640c680668013000c04b82ad002209e413e81ad04aa00347b39215012a014c00485e509fa0cc422e84cf067e02640378f1b0426071c00040098bd6022c2268008801b025404b800308c60ab413c90750a3e022c2f5809d0dbe113490c400b8bd6022c22686df001346d43114005800643ec00188a1000600343298009000a2e8448989ab154e2e8c0dc84630036002c02f83391cf900360048005000622840178ba11356025c231801b04f211a40039075242a017c26e4009812a002437185a90d82002427e80030c06156c13c91e08013003c04a8009000a0044329800c801f2284001400d974e26ac5538ba3037206b473a9089146900260088003012e0ab48d2400580220bfc00491a5012a002400280b3059a003417f80110006014c00780150c0606b4015801f04fa084c8be8fd911d9007e00886c51ece06bc01e8f1e802b0bfc0c3400f85fe00140298009005e00542ad8061001d005637185a90d81003e00186030ab601940404009800a02cc166860905fe004400180970552118c0298027001200540078080803b000c1548f85009d005600882ff000a02cc30482cd0006025c2318027001209f41548053001a4a0402088870316026402a86c11cf20b6c575824300a1) (ReplayFast.packedGroup 2 0x485400e800100060ab400881ad000a147c0054005800a08cc0e3803f0052010c3e94005814601ec11d90cc8003025c13c84a70002001c04b9215003a003400182ad0022005c749802900e63a9c1bb8d088003025c90a801d04f209f400680950006118c01382ad000a00440d681a91ece095400486df1ea2)) (q (ReplayFast.packedGroup 1 0x4119827d04f2007490a84a7000a001c83a8017082600fc0048f1d00520ed40a0400984fa000c1568011006e485c1a1805c800b025404b8279094e) (ReplayFast.packedGroup 0 0x308ce000c2348003012e118c15680950022))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27971 : (runProg 6 (evenMask 217) (s27971,get4 s27971 0) p27971).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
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
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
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
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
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
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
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
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2725 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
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
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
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
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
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
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3914 := (m.poolC true [26] [2, 4] 0 1 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4357 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4409 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 55] [2] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4489 := (m.poolC true [35, 49] [2] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4501 := (m.poolC true [35, 55] [2] 0 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 52] [2] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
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
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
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
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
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
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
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
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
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
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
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
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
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
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5971 := (m.poolC false [3, 15] [60] 0 0 (by decide))
  have Z6195 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6241 := (m.poolC false [12, 18] [57] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6255 := (m.poolC false [12, 27] [60] 0 0 (by decide))
  have Z6305 := (m.poolC false [15, 23] [57] 0 0 (by decide))
  have Z6307 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6309 := (m.poolC false [15, 27] [57] 0 0 (by decide))
  have Z6323 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6341 := (m.poolC false [15, 51] [57] 0 0 (by decide))
  have Z6343 := (m.poolC false [15, 51] [60] 0 0 (by decide))
  have Z6405 := (m.poolC false [18, 23] [57] 0 0 (by decide))
  have Z6455 := (m.poolC false [20, 27] [60] 0 0 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6513 := (m.poolC false [23, 39] [57] 0 0 (by decide))
  have Z6525 := (m.poolC false [23, 51] [57] 0 0 (by decide))
  have Z6561 := (m.poolC false [27, 51] [57] 0 0 (by decide))
  have Z6563 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  intro h14 h28 h38 h52 h64 h76 h82 h84 h90 h94 h107 h108 h116 h127 h128
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u78 := (R u14 Z652 14)
  have u18 := (R u82 Z864 82)
  have u26 := (R u90 Z1288 90)
  have u43 := (R u107 Z2189 107)
  have u44 := (R u108 Z2242 108)
  have u57 := Z2931
  have u121 := Z2932
  have u123 := (R u127 (R u121 (R u107 Z3056 107) 121) 127)
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s27971 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4410,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u82 Z1103 82),Z5209,(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨Z2064,Z5702,Z2064,Z2064⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64),Z7262,(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64)⟩⟩,⟨⟨(R u14 Z261 14),Z4650,(R u14 Z261 14),(R u14 Z261 14)⟩,⟨Z1341,Z5304,Z1341,Z1341⟩,⟨Z2325,Z5857,Z2325,Z2325⟩,⟨Z3522,(R (R Z7616 u52 52) u116 116),Z3522,Z3522⟩⟩,⟨⟨(R u90 Z486 90),(R Z4819 u76 76),(R u90 Z486 90),(R u90 Z486 90)⟩,⟨Z1614,Z5509,Z1614,Z1614⟩,⟨(R u121 Z2541 121),(R (R Z6827 u52 52) u116 116),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3787⟩,⟨⟨Z804,(R (R Z5091 u38 38) u84 84),Z804,Z804⟩,⟨(R u108 Z1855 108),(R Z5601 u38 38),(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R u126 Z2813 126),Z7041,(R u126 Z2813 126),(R u126 Z2813 126)⟩,(R Z4036 u76 76)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4461,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u71 Z1161 71),Z5228,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u57 Z2089 57),(R Z5741 u38 38),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R u127 (R (R Z3259 u123 123) u125 125) 127) u128 128),Z7300,(R (R u127 (R (R Z3259 u123 123) u125 125) 127) u128 128),(R (R u127 (R (R Z3259 u123 123) u125 125) 127) u128 128)⟩⟩,⟨⟨(R u71 Z326 71),Z4698,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R Z1391 u123 123),Z5431,(R Z1391 u123 123),(R Z1391 u123 123)⟩,⟨(R u126 Z2377 126),(R (R Z6341 u52 52) u116 116),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3614,Z7698,Z3614,Z3614⟩⟩,⟨⟨(R u14 Z602 14),(R Z4841 u76 76),(R u14 Z602 14),(R u14 Z602 14)⟩,⟨(R u1 Z1666 1),Z5528,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u82 Z2605 82),Z6866,(R u82 Z2605 82),(R u82 Z2605 82)⟩,Z3831⟩,⟨⟨(R u65 Z854 65),(R Z5111 u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1921,Z5632,Z1921,Z1921⟩,⟨(R u127 Z2862 127),Z7070,(R u127 Z2862 127),(R u127 Z2862 127)⟩,(R Z4176 u84 84)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4494,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1199,(R Z5247 u38 38),Z1199,Z1199⟩,⟨(R u108 Z2164 108),Z5775,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z3355,Z7370,Z3355,Z3355⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4761 u76 76) u84 84),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1487,Z5451,Z1487,Z1487⟩,⟨(R u127 (R u107 Z2433 107) 127),(R (R Z6729 u52 52) u116 116),(R u127 (R u107 Z2433 107) 127),(R u127 (R u107 Z2433 107) 127)⟩,⟨Z3656,(R (R (R Z7752 u28 28) u52 52) u116 116),Z3656,Z3656⟩⟩,⟨⟨(R u14 Z663 14),(R Z4877 u76 76),(R u14 Z663 14),(R u14 Z663 14)⟩,⟨Z1744,Z5549,Z1744,Z1744⟩,⟨Z2719,Z6909,Z2719,Z2719⟩,Z3873⟩,⟨⟨Z958,(R Z5135 u84 84),Z958,Z958⟩,⟨Z1973,(R Z5655 u38 38),Z1973,Z1973⟩,⟨Z2920,(R Z7132 u28 28),Z2920,Z2920⟩,Z4314⟩⟩,⟨⟨⟨Z162,Z4558,Z162,Z162⟩,⟨(R u57 Z1248 57),Z5271,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u108 (R u107 Z2270 107) 108),Z5828,(R u108 (R u107 Z2270 107) 108),(R u108 (R u107 Z2270 107) 108)⟩,⟨Z3433,(R Z7446 u28 28),Z3433,Z3433⟩⟩,⟨⟨(R u1 Z402 1),(R Z4799 u76 76),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1559,Z5482,Z1559,Z1559⟩,⟨(R u108 Z2481 108),Z6764,(R u108 Z2481 108),(R u108 Z2481 108)⟩,⟨Z3756,(R (R Z7825 u52 52) u116 116),Z3756,Z3756⟩⟩,⟨⟨(R u71 Z733 71),(R Z4901 u76 76),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1788,Z5578,Z1788,Z1788⟩,⟨(R Z2769 u125 125),Z6939,(R Z2769 u125 125),(R Z2769 u125 125)⟩,(R Z3984 u76 76)⟩,⟨⟨Z1051,(R Z5166 u84 84),Z1051,Z1051⟩,⟨(R u71 Z2012 71),Z5682,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u57 Z2947 57),(R Z7192 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z4358⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4422,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u82 Z1115 82),Z5214,(R u82 Z1115 82),(R u82 Z1115 82)⟩,⟨Z2070,(R Z5711 u38 38),Z2070,Z2070⟩,⟨(R u62 (R u57 Z3131 57) 62),Z7273,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R Z294 u78 78),Z4660,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R Z1364 u28 28),Z5310,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R Z2342 u125 125),Z5864,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3534,Z7636,Z3534,Z3534⟩⟩,⟨⟨Z514,(R Z4823 u76 76),Z514,Z514⟩,⟨(R Z1630 u64 64),Z5514,(R Z1630 u64 64),(R Z1630 u64 64)⟩,⟨(R u121 Z2548 121),(R (R Z6837 u52 52) u116 116),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3803⟩,⟨⟨(R Z808 u78 78),(R Z5096 u84 84),(R Z808 u78 78),(R Z808 u78 78)⟩,⟨Z1871,(R Z5606 u38 38),Z1871,Z1871⟩,⟨Z2821,Z7046,Z2821,Z2821⟩,(R Z4130 u84 84)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4470 u38 38),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u71 Z1169 71),Z5232,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 Z2119 121),(R Z5748 u38 38),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3317,Z7306,Z3317,Z3317⟩⟩,⟨⟨(R u71 Z330 71),Z4712,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u90 Z1424 90),Z5437,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u126 Z2388 126),(R Z6493 u28 28),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3618,Z7712,Z3618,Z3618⟩⟩,⟨⟨Z625,(R Z4845 u76 76),Z625,Z625⟩,⟨(R u65 Z1694 65),(R Z5534 u38 38),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2634 u52 52),(R (R Z6876 u52 52) u116 116),(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3839⟩,⟨⟨(R u90 (R u82 Z899 82) 90),(R (R Z5116 u38 38) u84 84),(R u90 (R u82 Z899 82) 90),(R u90 (R u82 Z899 82) 90)⟩,⟨Z1955,Z5636,Z1955,Z1955⟩,⟨(R u127 Z2869 127),Z7074,(R u127 Z2869 127),(R u127 Z2869 127)⟩,Z4196⟩⟩,⟨⟨⟨Z88,Z4503,Z88,Z88⟩,⟨Z1217,Z5252,Z1217,Z1217⟩,⟨(R u108 Z2177 108),Z5780,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z3382,(R Z7413 u28 28),Z3382,Z3382⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4765 u76 76) u84 84),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R (R Z1497 u94 94) u125 125),(R Z5458 u38 38),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R u127 (R u107 Z2439 107) 127),(R Z6738 u28 28),(R u127 (R u107 Z2439 107) 127),(R u127 (R u107 Z2439 107) 127)⟩,⟨Z3689,Z7777,Z3689,Z3689⟩⟩,⟨⟨(R u14 Z675 14),(R Z4884 u76 76),(R u14 Z675 14),(R u14 Z675 14)⟩,⟨Z1755,Z5562,Z1755,Z1755⟩,⟨Z2740,Z6920,Z2740,Z2740⟩,Z3877⟩,⟨⟨(R Z967 u84 84),(R (R Z5142 u38 38) u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1977,(R Z5659 u38 38),Z1977,Z1977⟩,⟨(R (R Z2929 u116 116) u128 128),(R (R Z7156 u52 52) u116 116),(R (R Z2929 u116 116) u128 128),(R (R Z2929 u116 116) u128 128)⟩,Z4330⟩⟩,⟨⟨⟨(R Z190 u84 84),Z4570,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u121 (R u90 Z1268 90) 121),Z5286,(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨(R u108 (R u107 Z2276 107) 108),Z5833,(R u108 (R u107 Z2276 107) 108),(R u108 (R u107 Z2276 107) 108)⟩,⟨Z3446,(R (R Z7466 u52 52) u116 116),Z3446,Z3446⟩⟩,⟨⟨(R u65 Z422 65),(R Z4803 u76 76),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u127 Z1583 127),Z5488,(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨(R u108 Z2493 108),Z6772,(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨Z3760,(R (R Z7846 u52 52) u116 116),Z3760,Z3760⟩⟩,⟨⟨(R u71 Z742 71),(R Z5061 u84 84),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1794,Z5584,Z1794,Z1794⟩,⟨(R u62 Z2774 62),(R (R Z6980 u52 52) u116 116),(R u62 Z2774 62),(R u62 Z2774 62)⟩,(R Z3998 u76 76)⟩,⟨⟨Z1070,(R Z5172 u84 84),Z1070,Z1070⟩,⟨(R u71 Z2019 71),Z5687,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2963 121),(R (R Z7200 u52 52) u116 116),(R u121 Z2963 121),(R u121 Z2963 121)⟩,Z4364⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4442,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u7 Z1135 7),Z5218,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2076,(R Z5726 u38 38),Z2076,Z2076⟩,⟨(R u62 Z3191 62),(R (R Z7290 u52 52) u116 116),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u7 Z317 7),Z4668,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1372,Z5421,Z1372,Z1372⟩,⟨(R Z2347 u125 125),(R Z6195 u28 28),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3579,(R (R (R Z7650 u28 28) u52 52) u116 116),Z3579,Z3579⟩⟩,⟨⟨(R Z540 u76 76),(R Z4830 u76 76),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1638,Z5518,Z1638,Z1638⟩,⟨Z2560,(R Z6843 u28 28),Z2560,Z2560⟩,Z3823⟩,⟨⟨(R u1 Z823 1),(R Z5102 u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1899,Z5613,Z1899,Z1899⟩,⟨Z2831,Z7053,Z2831,Z2831⟩,(R Z4142 u84 84)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4482,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u71 Z1175 71),Z5237,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u121 Z2126 121),Z5765,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3323,(R (R Z7330 u52 52) u116 116),Z3323,Z3323⟩⟩,⟨⟨Z334,(R (R Z4751 u76 76) u84 84),Z334,Z334⟩,⟨Z1447,Z5441,Z1447,Z1447⟩,⟨Z2403,(R (R Z6525 u52 52) u116 116),Z2403,Z2403⟩,⟨Z3635,(R (R Z7725 u52 52) u116 116),Z3635,Z3635⟩⟩,⟨⟨(R Z649 u78 78),(R (R Z4853 u38 38) u76 76),(R Z649 u78 78),(R Z649 u78 78)⟩,⟨(R u65 Z1701 65),(R Z5539 u38 38),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2651,Z6888,Z2651,Z2651⟩,Z3859⟩,⟨⟨(R (R u82 Z913 82) u84 84),(R Z5124 u84 84),(R (R u82 Z913 82) u84 84),(R (R u82 Z913 82) u84 84)⟩,⟨Z1962,Z5641,Z1962,Z1962⟩,⟨Z2888,Z7095,Z2888,Z2888⟩,(R Z4212 u38 38)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4516 u38 38),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1228,Z5256,Z1228,Z1228⟩,⟨(R u108 (R u107 Z2219 107) 108),Z5786,(R u108 (R u107 Z2219 107) 108),(R u108 (R u107 Z2219 107) 108)⟩,⟨Z3390,Z7423,Z3390,Z3390⟩⟩,⟨⟨(R u71 Z368 71),(R Z4771 u76 76),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u62 (R u14 Z1510 14) 62),(R Z5462 u38 38),(R u62 (R u14 Z1510 14) 62),(R u62 (R u14 Z1510 14) 62)⟩,⟨Z2454,(R (R Z6746 u52 52) u116 116),Z2454,Z2454⟩,⟨Z3712,(R (R Z7806 u52 52) u116 116),Z3712,Z3712⟩⟩,⟨⟨(R u7 Z710 7),(R Z4889 u76 76),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1759,Z5567,Z1759,Z1759⟩,⟨Z2748,Z6925,Z2748,Z2748⟩,(R Z3895 u76 76)⟩,⟨⟨(R (R (R Z994 u18 18) u28 28) u52 52),(R (R Z5146 u38 38) u84 84),(R (R (R Z994 u18 18) u28 28) u52 52),(R (R (R Z994 u18 18) u28 28) u52 52)⟩,⟨(R u7 Z1987 7),Z5665,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z2939 57),Z7176,(R u57 Z2939 57),(R u57 Z2939 57)⟩,Z4342⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4584,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u121 Z1276 121),Z5292,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u108 Z2285 108),Z5841,(R u108 Z2285 108),(R u108 Z2285 108)⟩,⟨Z3456,(R (R Z7486 u52 52) u116 116),Z3456,Z3456⟩⟩,⟨⟨(R u65 Z431 65),(R Z4809 u76 76),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u127 Z1589 127),Z5495,(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨Z2507,Z6786,Z2507,Z2507⟩,Z3775⟩,⟨⟨(R u71 Z751 71),(R Z5066 u84 84),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1814,Z5591,Z1814,Z1814⟩,⟨(R u62 Z2787 62),Z7011,(R u62 Z2787 62),(R u62 Z2787 62)⟩,(R Z4010 u76 76)⟩,⟨⟨Z1075,(R Z5176 u84 84),Z1075,Z1075⟩,⟨Z2030,Z5691,Z2030,Z2030⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7222,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩,Z4382⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4455,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u7 Z1143 7),Z5223,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2080,(R Z5736 u38 38),Z2080,Z2080⟩,⟨(R u126 Z3207 126),Z7296,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u71 Z321 71),Z4682,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1379,Z5426,Z1379,Z1379⟩,⟨(R u62 (R u14 Z2358 14) 62),Z6305,(R u62 (R u14 Z2358 14) 62),(R u62 (R u14 Z2358 14) 62)⟩,⟨Z3594,(R Z7688 u28 28),Z3594,Z3594⟩⟩,⟨⟨Z557,(R Z4835 u76 76),Z557,Z557⟩,⟨(R (R Z1655 u94 94) u128 128),Z5524,(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨(R (R Z2584 u18 18) u52 52),(R (R Z6854 u52 52) u116 116),(R (R Z2584 u18 18) u52 52),(R (R Z2584 u18 18) u52 52)⟩,Z3827⟩,⟨⟨(R u82 (R u65 Z847 65) 82),(R Z5107 u84 84),(R u82 (R u65 Z847 65) 82),(R u82 (R u65 Z847 65) 82)⟩,⟨Z1905,Z5626,Z1905,Z1905⟩,⟨(R u127 Z2853 127),Z7059,(R u127 Z2853 127),(R u127 Z2853 127)⟩,(R Z4158 u84 84)⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z4489,(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨Z1193,Z5242,Z1193,Z1193⟩,⟨(R Z2157 u44 44),Z5770,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨Z3337,(R Z7343 u28 28),Z3337,Z3337⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4756 u76 76) u84 84),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1470,Z5447,Z1470,Z1470⟩,⟨(R u107 Z2428 107),Z6715,(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3647,(R Z7743 u28 28),Z3647,Z3647⟩⟩,⟨⟨(R u14 Z654 14),(R Z4861 u76 76),(R u14 Z654 14),(R u14 Z654 14)⟩,⟨Z1726,Z5545,Z1726,Z1726⟩,⟨(R (R Z2661 u116 116) u123 123),Z6894,(R (R Z2661 u116 116) u123 123),(R (R Z2661 u116 116) u123 123)⟩,Z3863⟩,⟨⟨Z926,(R Z5130 u84 84),Z926,Z926⟩,⟨Z1968,Z5647,Z1968,Z1968⟩,⟨(R (R Z2904 u52 52) u64 64),Z7109,(R (R Z2904 u52 52) u64 64),(R (R Z2904 u52 52) u64 64)⟩,Z4228⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4532 u38 38),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1232,(R Z5265 u38 38),Z1232,Z1232⟩,⟨(R u107 Z2226 107),Z5823,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3425,(R (R Z7442 u52 52) u116 116),Z3425,Z3425⟩⟩,⟨⟨Z387,(R Z4778 u76 76),Z387,Z387⟩,⟨Z1553,Z5468,Z1553,Z1553⟩,⟨(R (R Z2477 u44 44) u64 64),Z6756,(R (R Z2477 u44 44) u64 64),(R (R Z2477 u44 44) u64 64)⟩,⟨Z3735,(R (R Z7817 u52 52) u116 116),Z3735,Z3735⟩⟩,⟨⟨(R u7 Z720 7),(R Z4894 u76 76),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1763,Z5573,Z1763,Z1763⟩,⟨Z2761,Z6934,Z2761,Z2761⟩,Z3947⟩,⟨⟨Z1041,(R Z5153 u84 84),Z1041,Z1041⟩,⟨(R u7 Z1995 7),Z5669,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z2943 57),Z7185,(R u57 Z2943 57),(R u57 Z2943 57)⟩,Z4352⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4638,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u90 (R u82 Z1316 82) 90),Z5298,(R u90 (R u82 Z1316 82) 90),(R u90 (R u82 Z1316 82) 90)⟩,⟨Z2316,Z5848,Z2316,Z2316⟩,⟨Z3512,(R (R Z7603 u52 52) u116 116),Z3512,Z3512⟩⟩,⟨⟨(R u14 Z453 14),(R Z4814 u76 76),(R u14 Z453 14),(R u14 Z453 14)⟩,⟨(R u127 Z1597 127),Z5501,(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨(R u57 Z2521 57),Z6815,(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3782⟩,⟨⟨(R u14 Z771 14),(R Z5070 u84 84),(R u14 Z771 14),(R u14 Z771 14)⟩,⟨Z1825,Z5595,Z1825,Z1825⟩,⟨(R u126 Z2806 126),(R (R Z7029 u52 52) u116 116),(R u126 Z2806 126),(R u126 Z2806 126)⟩,(R Z4024 u76 76)⟩,⟨⟨Z1084,(R Z5187 u84 84),Z1084,Z1084⟩,⟨Z2057,Z5696,Z2057,Z2057⟩,⟨Z3071,(R (R Z7246 u52 52) u116 116),Z3071,Z3071⟩,Z4396⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4412,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u82 Z1108 82),Z5210,(R u82 Z1108 82),(R u82 Z1108 82)⟩,⟨Z2067,Z5703,Z2067,Z2067⟩,⟨(R (R (R (R Z3119 u116 116) u122 122) u123 123) u128 128),Z7265,(R (R (R (R Z3119 u116 116) u122 122) u123 123) u128 128),(R (R (R (R Z3119 u116 116) u122 122) u123 123) u128 128)⟩⟩,⟨⟨(R u14 Z264 14),Z4652,(R u14 Z264 14),(R u14 Z264 14)⟩,⟨Z1358,Z5305,Z1358,Z1358⟩,⟨Z2332,Z5858,Z2332,Z2332⟩,⟨Z3524,Z7624,Z3524,Z3524⟩⟩,⟨⟨(R (R Z488 u76 76) u78 78),(R Z4820 u76 76),(R (R Z488 u76 76) u78 78),(R (R Z488 u76 76) u78 78)⟩,⟨(R Z1627 u28 28),(R Z5510 u38 38),(R Z1627 u28 28),(R Z1627 u28 28)⟩,⟨(R u121 Z2542 121),(R Z6829 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3789⟩,⟨⟨(R (R Z805 u76 76) u78 78),(R Z5092 u84 84),(R (R Z805 u76 76) u78 78),(R (R Z805 u76 76) u78 78)⟩,⟨(R u108 Z1859 108),(R Z5602 u38 38),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u126 Z2815 126),Z7042,(R u126 Z2815 126),(R u126 Z2815 126)⟩,(R Z4038 u76 76)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4462,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u71 Z1163 71),Z5229,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u121 (R u107 Z2112 107) 121),(R Z5744 u38 38),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R (R u127 (R (R Z3260 u123 123) u125 125) 127) u128 128),Z7302,(R (R u127 (R (R Z3260 u123 123) u125 125) 127) u128 128),(R (R u127 (R (R Z3260 u123 123) u125 125) 127) u128 128)⟩⟩,⟨⟨(R u71 Z327 71),Z4700,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1392 u123 123),(R Z5432 u38 38),(R Z1392 u123 123),(R Z1392 u123 123)⟩,⟨(R u126 Z2380 126),(R (R Z6343 u52 52) u116 116),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3615,(R (R Z7703 u52 52) u116 116),Z3615,Z3615⟩⟩,⟨⟨(R u14 Z609 14),(R Z4842 u76 76),(R u14 Z609 14),(R u14 Z609 14)⟩,⟨(R u1 Z1674 1),Z5529,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R (R Z2607 u116 116) u122 122),(R (R Z6867 u52 52) u116 116),(R (R Z2607 u116 116) u122 122),(R (R Z2607 u116 116) u122 122)⟩,Z3833⟩,⟨⟨(R u65 Z856 65),(R Z5112 u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1923,Z5633,Z1923,Z1923⟩,⟨(R u127 Z2865 127),Z7071,(R u127 Z2865 127),(R u127 Z2865 127)⟩,(R Z4180 u84 84)⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z4498,(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨Z1200,Z5248,Z1200,Z1200⟩,⟨Z2167,Z5776,Z2167,Z2167⟩,⟨Z3357,Z7372,Z3357,Z3357⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4762 u76 76) u84 84),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1490,Z5452,Z1490,Z1490⟩,⟨(R u127 Z2435 127),Z6732,(R u127 Z2435 127),(R u127 Z2435 127)⟩,⟨Z3663,(R (R (R Z7757 u28 28) u52 52) u116 116),Z3663,Z3663⟩⟩,⟨⟨(R u14 Z665 14),(R Z4879 u76 76),(R u14 Z665 14),(R u14 Z665 14)⟩,⟨Z1746,Z5559,Z1746,Z1746⟩,⟨Z2725,Z6912,Z2725,Z2725⟩,Z3874⟩,⟨⟨Z961,(R Z5136 u84 84),Z961,Z961⟩,⟨Z1974,(R Z5656 u38 38),Z1974,Z1974⟩,⟨(R (R Z2925 u116 116) u128 128),(R (R (R Z7135 u28 28) u52 52) u116 116),(R (R Z2925 u116 116) u128 128),(R (R Z2925 u116 116) u128 128)⟩,Z4316⟩⟩,⟨⟨⟨Z163,Z4560,Z163,Z163⟩,⟨(R u57 Z1253 57),Z5273,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u108 (R u107 Z2271 107) 108),Z5829,(R u108 (R u107 Z2271 107) 108),(R u108 (R u107 Z2271 107) 108)⟩,⟨Z3434,(R (R (R Z7451 u28 28) u52 52) u116 116),Z3434,Z3434⟩⟩,⟨⟨(R u65 Z415 65),(R Z4800 u76 76),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1564,Z5484,Z1564,Z1564⟩,⟨(R u108 Z2485 108),Z6767,(R u108 Z2485 108),(R u108 Z2485 108)⟩,⟨Z3757,Z7826,Z3757,Z3757⟩⟩,⟨⟨(R u71 Z736 71),(R Z5058 u84 84),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R Z1789 u43 43),Z5579,(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨(R Z2770 u125 125),(R (R Z6969 u52 52) u116 116),(R Z2770 u125 125),(R Z2770 u125 125)⟩,(R Z3990 u76 76)⟩,⟨⟨Z1054,(R Z5168 u84 84),Z1054,Z1054⟩,⟨(R u71 Z2013 71),Z5683,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u57 Z2948 57),Z7194,(R u57 Z2948 57),(R u57 Z2948 57)⟩,Z4359⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4424,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u82 Z1121 82),Z5215,(R u82 Z1121 82),(R u82 Z1121 82)⟩,⟨Z2071,(R Z5712 u38 38),Z2071,Z2071⟩,⟨(R u62 Z3181 62),Z7275,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R Z295 u78 78),Z4662,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R Z1365 u28 28),Z5418,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R Z2344 u125 125),Z5866,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3572,(R Z7646 u28 28),Z3572,Z3572⟩⟩,⟨⟨(R Z515 u43 43),(R Z4824 u76 76),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R (R Z1631 u28 28) u64 64),Z5515,(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R u121 Z2550 121),(R Z6839 u28 28),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3805⟩,⟨⟨(R Z809 u76 76),(R Z5097 u84 84),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1885,Z5609,Z1885,Z1885⟩,⟨Z2825,Z7048,Z2825,Z2825⟩,(R Z4132 u84 84)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4472 u38 38),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u71 Z1171 71),Z5233,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 (R u107 Z2121 107) 121),(R Z5750 u38 38),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨Z3318,Z7320,Z3318,Z3318⟩⟩,⟨⟨(R u71 Z331 71),Z4716,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1427,Z5438,Z1427,Z1427⟩,⟨(R u126 Z2391 126),(R Z6495 u28 28),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3619,Z7713,Z3619,Z3619⟩⟩,⟨⟨Z644,(R Z4846 u76 76),Z644,Z644⟩,⟨(R u65 Z1695 65),(R Z5536 u38 38),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2635 u52 52),(R (R Z6881 u52 52) u116 116),(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3841⟩,⟨⟨(R u90 (R u82 Z907 82) 90),(R Z5120 u84 84),(R u90 (R u82 Z907 82) 90),(R u90 (R u82 Z907 82) 90)⟩,⟨Z1956,Z5638,Z1956,Z1956⟩,⟨Z2874,Z7075,Z2874,Z2874⟩,Z4200⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4504,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1222,Z5253,Z1222,Z1222⟩,⟨(R Z2187 u122 122),Z5781,(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨Z3384,Z7416,Z3384,Z3384⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z4766 u76 76) u84 84),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z5459 u38 38),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R u127 Z2441 127),Z6741,(R u127 Z2441 127),(R u127 Z2441 127)⟩,⟨Z3707,(R (R Z7780 u52 52) u116 116),Z3707,Z3707⟩⟩,⟨⟨(R u14 Z676 14),(R Z4885 u76 76),(R u14 Z676 14),(R u14 Z676 14)⟩,⟨Z1756,Z5563,Z1756,Z1756⟩,⟨Z2741,(R Z6922 u28 28),Z2741,Z2741⟩,Z3878⟩,⟨⟨(R Z968 u84 84),(R (R Z5143 u38 38) u84 84),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u7 Z1981 7),(R Z5660 u38 38),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R Z2930 u116 116) u128 128),(R (R Z7165 u52 52) u116 116),(R (R Z2930 u116 116) u128 128),(R (R Z2930 u116 116) u128 128)⟩,Z4332⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),Z4576,(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨(R u121 (R u90 Z1270 90) 121),Z5288,(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨(R u108 Z2279 108),Z5835,(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨Z3451,(R (R Z7472 u52 52) u116 116),Z3451,Z3451⟩⟩,⟨⟨(R u65 Z424 65),(R Z4805 u76 76),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1585,Z5491,Z1585,Z1585⟩,⟨Z2495,(R (R Z6777 u52 52) u116 116),Z2495,Z2495⟩,Z3762⟩,⟨⟨(R u71 Z745 71),(R (R Z5062 u38 38) u84 84),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u107 Z1799 107),(R Z5587 u38 38),(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨(R u62 Z2777 62),(R Z6982 u28 28),(R u62 Z2777 62),(R u62 Z2777 62)⟩,(R Z4000 u76 76)⟩,⟨⟨Z1072,(R Z5173 u84 84),Z1072,Z1072⟩,⟨(R u71 Z2021 71),Z5688,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R (R (R u121 Z2964 121) u122 122) u123 123) u125 125),(R Z7217 u28 28),(R (R (R (R u121 Z2964 121) u122 122) u123 123) u125 125),(R (R (R (R u121 Z2964 121) u122 122) u123 123) u125 125)⟩,Z4374⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4447,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u7 Z1137 7),Z5219,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2077,(R Z5727 u38 38),Z2077,Z2077⟩,⟨(R u62 Z3192 62),(R (R Z7292 u52 52) u116 116),(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨(R u71 Z318 71),Z4676,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1373,Z5423,Z1373,Z1373⟩,⟨Z2348,Z6241,Z2348,Z2348⟩,⟨Z3589,(R (R Z7665 u52 52) u116 116),Z3589,Z3589⟩⟩,⟨⟨Z547,(R Z4831 u76 76),Z547,Z547⟩,⟨Z1640,Z5519,Z1640,Z1640⟩,⟨Z2566,(R Z6845 u28 28),Z2566,Z2566⟩,Z3824⟩,⟨⟨(R u82 (R u65 Z840 65) 82),(R Z5103 u84 84),(R u82 (R u65 Z840 65) 82),(R u82 (R u65 Z840 65) 82)⟩,⟨Z1900,Z5614,Z1900,Z1900⟩,⟨(R Z2850 u63 63),Z7055,(R Z2850 u63 63),(R Z2850 u63 63)⟩,(R Z4144 u84 84)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4484,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1182,Z5239,Z1182,Z1182⟩,⟨(R u121 Z2128 121),Z5766,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3326,Z7332,Z3326,Z3326⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4753 u76 76) u84 84),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1461,(R Z5443 u38 38),Z1461,Z1461⟩,⟨Z2405,(R (R (R Z6561 u28 28) u52 52) u116 116),Z2405,Z2405⟩,⟨Z3639,(R (R Z7732 u52 52) u116 116),Z3639,Z3639⟩⟩,⟨⟨(R Z650 u78 78),(R (R Z4855 u38 38) u76 76),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨(R u65 Z1703 65),(R Z5540 u38 38),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2652,Z6889,Z2652,Z2652⟩,Z3860⟩,⟨⟨Z917,(R Z5125 u84 84),Z917,Z917⟩,⟨Z1963,Z5643,Z1963,Z1963⟩,⟨Z2894,Z7102,Z2894,Z2894⟩,Z4216⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4524 u38 38),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1229 u84 84),(R Z5262 u38 38),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u108 (R u107 Z2220 107) 108),Z5817,(R u108 (R u107 Z2220 107) 108),(R u108 (R u107 Z2220 107) 108)⟩,⟨Z3413,(R Z7424 u28 28),Z3413,Z3413⟩⟩,⟨⟨(R u71 Z369 71),(R Z4772 u76 76),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u62 Z1515 62),Z5465,(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨Z2463,Z6749,Z2463,Z2463⟩,⟨Z3713,(R (R Z7810 u52 52) u116 116),Z3713,Z3713⟩⟩,⟨⟨(R u7 Z714 7),(R Z4890 u76 76),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1760,Z5568,Z1760,Z1760⟩,⟨Z2749,Z6926,Z2749,Z2749⟩,Z3914⟩,⟨⟨(R (R (R Z996 u18 18) u28 28) u52 52),(R Z5149 u84 84),(R (R (R Z996 u18 18) u28 28) u52 52),(R (R (R Z996 u18 18) u28 28) u52 52)⟩,⟨(R u7 Z1990 7),Z5666,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z2940 57),(R Z7178 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩,Z4344⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4622,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u121 Z1277 121),Z5294,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u108 (R Z2294 u76 76) 108),Z5844,(R u108 (R Z2294 u76 76) 108),(R u108 (R Z2294 u76 76) 108)⟩,⟨Z3458,(R Z7578 u28 28),Z3458,Z3458⟩⟩,⟨⟨Z436,(R Z4810 u76 76),Z436,Z436⟩,⟨(R u127 Z1592 127),Z5496,(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨(R u57 Z2509 57),(R (R Z6791 u52 52) u116 116),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3776⟩,⟨⟨Z758,(R Z5067 u84 84),Z758,Z758⟩,⟨Z1818,Z5592,Z1818,Z1818⟩,⟨(R u62 Z2790 62),(R (R Z7014 u52 52) u116 116),(R u62 Z2790 62),(R u62 Z2790 62)⟩,(R Z4018 u76 76)⟩,⟨⟨Z1076,(R Z5178 u84 84),Z1076,Z1076⟩,⟨Z2047,Z5693,Z2047,Z2047⟩,⟨(R u57 Z3020 57),Z7224,(R u57 Z3020 57),(R u57 Z3020 57)⟩,Z4384⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4456,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u7 Z1146 7),(R Z5224 u38 38),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2081,(R Z5738 u38 38),Z2081,Z2081⟩,⟨(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128),(R Z7297 u28 28),(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128),(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128)⟩⟩,⟨⟨(R u71 Z322 71),Z4684,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1381,Z5427,Z1381,Z1381⟩,⟨(R u62 Z2360 62),Z6307,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3595,(R Z7689 u28 28),Z3595,Z3595⟩⟩,⟨⟨(R (R Z569 u28 28) u44 44),(R Z4836 u76 76),(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨(R (R Z1656 u94 94) u128 128),Z5525,(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨(R (R Z2586 u18 18) u52 52),Z6860,(R (R Z2586 u18 18) u52 52),(R (R Z2586 u18 18) u52 52)⟩,Z3828⟩,⟨⟨(R u65 Z849 65),(R Z5108 u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1914,Z5628,Z1914,Z1914⟩,⟨(R u127 Z2856 127),Z7060,(R u127 Z2856 127),(R u127 Z2856 127)⟩,(R Z4162 u84 84)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4490,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1195,Z5243,Z1195,Z1195⟩,⟨(R Z2159 u44 44),Z5771,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z3339,(R (R Z7351 u52 52) u116 116),Z3339,Z3339⟩⟩,⟨⟨(R u7 Z339 7),(R (R (R Z4757 u38 38) u76 76) u84 84),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1471,Z5448,Z1471,Z1471⟩,⟨Z2429,Z6716,Z2429,Z2429⟩,⟨Z3649,(R (R (R Z7746 u28 28) u52 52) u116 116),Z3649,Z3649⟩⟩,⟨⟨(R u14 Z656 14),(R Z4862 u76 76),(R u14 Z656 14),(R u14 Z656 14)⟩,⟨(R Z1735 u38 38),Z5546,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R (R Z2663 u116 116) u123 123),(R (R Z6899 u52 52) u116 116),(R (R Z2663 u116 116) u123 123),(R (R Z2663 u116 116) u123 123)⟩,Z3864⟩,⟨⟨Z938,(R Z5131 u84 84),Z938,Z938⟩,⟨Z1969,Z5648,Z1969,Z1969⟩,⟨Z2907,(R Z7118 u28 28),Z2907,Z2907⟩,Z4240⟩⟩,⟨⟨⟨Z141,(R Z4540 u38 38),Z141,Z141⟩,⟨(R Z1233 u84 84),(R Z5266 u38 38),(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨(R u107 Z2228 107),Z5824,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3427,Z7443,Z3427,Z3427⟩⟩,⟨⟨(R u1 Z389 1),(R Z4780 u76 76),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1554,Z5469,Z1554,Z1554⟩,⟨(R Z2478 u64 64),Z6757,(R Z2478 u64 64),(R Z2478 u64 64)⟩,⟨Z3737,Z7818,Z3737,Z3737⟩⟩,⟨⟨(R u7 Z722 7),(R Z4896 u76 76),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1764,Z5574,Z1764,Z1764⟩,⟨Z2764,(R Z6936 u28 28),Z2764,Z2764⟩,Z3967⟩,⟨⟨Z1044,(R Z5154 u84 84),Z1044,Z1044⟩,⟨(R u7 Z1996 7),Z5670,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z2944 57),(R (R Z7186 u52 52) u116 116),(R u57 Z2944 57),(R u57 Z2944 57)⟩,Z4354⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4640,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u90 (R u82 Z1322 82) 90),Z5299,(R u90 (R u82 Z1322 82) 90),(R u90 (R u82 Z1322 82) 90)⟩,⟨Z2318,Z5850,Z2318,Z2318⟩,⟨Z3515,Z7609,Z3515,Z3515⟩⟩,⟨⟨(R u14 Z458 14),(R (R Z4815 u38 38) u76 76),(R u14 Z458 14),(R u14 Z458 14)⟩,⟨(R u127 Z1598 127),Z5503,(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨(R u57 Z2522 57),(R (R Z6816 u52 52) u116 116),(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3783⟩,⟨⟨(R u14 Z774 14),(R Z5071 u84 84),(R u14 Z774 14),(R u14 Z774 14)⟩,⟨Z1831,Z5596,Z1831,Z1831⟩,⟨(R u126 Z2807 126),Z7037,(R u126 Z2807 126),(R u126 Z2807 126)⟩,(R Z4026 u76 76)⟩,⟨⟨Z1086,(R Z5188 u84 84),Z1086,Z1086⟩,⟨Z2058,Z5698,Z2058,Z2058⟩,⟨(R (R (R Z3092 u44 44) u52 52) u64 64),(R Z7248 u28 28),(R (R (R Z3092 u44 44) u52 52) u64 64),(R (R (R Z3092 u44 44) u52 52) u64 64)⟩,Z4400⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4414,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u82 Z1109 82),(R Z5211 u38 38),(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨Z2068,Z5705,Z2068,Z2068⟩,⟨(R u62 (R u57 Z3129 57) 62),Z7267,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R Z270 u38 38),Z4654,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R Z1362 u28 28),Z5307,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2334,Z5860,Z2334,Z2334⟩,⟨Z3528,(R (R Z7625 u52 52) u116 116),Z3528,Z3528⟩⟩,⟨⟨Z493,(R Z4821 u76 76),Z493,Z493⟩,⟨(R (R Z1628 u28 28) u64 64),Z5511,(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨(R u121 Z2544 121),Z6831,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3792⟩,⟨⟨(R (R Z806 u76 76) u78 78),(R Z5094 u84 84),(R (R Z806 u76 76) u78 78),(R (R Z806 u76 76) u78 78)⟩,⟨(R u108 Z1862 108),(R Z5604 u38 38),(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R u126 Z2816 126),(R Z7043 u28 28),(R u126 Z2816 126),(R u126 Z2816 126)⟩,(R Z4042 u76 76)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4463,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u71 Z1165 71),Z5230,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u121 Z2115 121),(R Z5745 u38 38),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R (R u127 (R Z3261 u125 125) 127) u128 128),Z7304,(R (R u127 (R Z3261 u125 125) 127) u128 128),(R (R u127 (R Z3261 u125 125) 127) u128 128)⟩⟩,⟨⟨(R u71 Z328 71),Z4704,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R Z1393 u123 123),Z5433,(R Z1393 u123 123),(R Z1393 u123 123)⟩,⟨(R u126 Z2382 126),Z6405,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3616,Z7705,Z3616,Z3616⟩⟩,⟨⟨Z615,(R Z4843 u76 76),Z615,Z615⟩,⟨(R u1 Z1678 1),Z5530,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2613,(R (R Z6872 u52 52) u116 116),Z2613,Z2613⟩,Z3835⟩,⟨⟨(R u90 (R u82 Z895 82) 90),(R Z5113 u84 84),(R u90 (R u82 Z895 82) 90),(R u90 (R u82 Z895 82) 90)⟩,⟨Z1952,Z5634,Z1952,Z1952⟩,⟨(R u127 Z2866 127),(R Z7072 u28 28),(R u127 Z2866 127),(R u127 Z2866 127)⟩,(R Z4182 u84 84)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4501,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1210,Z5250,Z1210,Z1210⟩,⟨(R u108 Z2173 108),Z5777,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨Z3372,Z7378,Z3372,Z3372⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4763 u76 76) u84 84),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R (R Z1495 u94 94) u125 125),(R Z5454 u38 38),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R u127 Z2437 127),Z6733,(R u127 Z2437 127),(R u127 Z2437 127)⟩,⟨Z3665,(R (R (R Z7761 u28 28) u52 52) u116 116),Z3665,Z3665⟩⟩,⟨⟨(R u14 Z667 14),(R Z4880 u76 76),(R u14 Z667 14),(R u14 Z667 14)⟩,⟨Z1750,Z5560,Z1750,Z1750⟩,⟨Z2726,(R (R Z6915 u52 52) u116 116),Z2726,Z2726⟩,Z3875⟩,⟨⟨(R Z964 u84 84),(R (R Z5138 u38 38) u84 84),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1975,(R Z5657 u38 38),Z1975,Z1975⟩,⟨(R (R Z2926 u116 116) u128 128),(R (R Z7150 u52 52) u116 116),(R (R Z2926 u116 116) u128 128),(R (R Z2926 u116 116) u128 128)⟩,Z4322⟩⟩,⟨⟨⟨Z164,Z4564,Z164,Z164⟩,⟨(R u57 Z1254 57),Z5274,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u108 (R u107 Z2273 107) 108),Z5830,(R u108 (R u107 Z2273 107) 108),(R u108 (R u107 Z2273 107) 108)⟩,⟨Z3437,(R (R Z7459 u52 52) u116 116),Z3437,Z3437⟩⟩,⟨⟨(R u65 Z418 65),(R Z4801 u76 76),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1581,Z5485,Z1581,Z1581⟩,⟨(R u108 Z2487 108),(R Z6769 u28 28),(R u108 Z2487 108),(R u108 Z2487 108)⟩,⟨Z3758,(R (R Z7830 u52 52) u116 116),Z3758,Z3758⟩⟩,⟨⟨(R u71 Z739 71),(R Z5059 u84 84),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R Z1790 u43 43),Z5581,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R Z2771 u125 125),Z6973,(R Z2771 u125 125),(R Z2771 u125 125)⟩,(R Z3992 u76 76)⟩,⟨⟨Z1056,(R Z5169 u84 84),Z1056,Z1056⟩,⟨(R u71 Z2016 71),Z5684,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z2961 121),Z7195,(R u121 Z2961 121),(R u121 Z2961 121)⟩,Z4360⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4430,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1126 u94 94),Z5216,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2072,(R Z5714 u38 38),Z2072,Z2072⟩,⟨(R u62 Z3182 62),(R (R Z7276 u52 52) u116 116),(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨Z296,Z4663,Z296,Z296⟩,⟨(R Z1366 u28 28),Z5419,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R Z2345 u125 125),Z5869,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3574,(R Z7647 u28 28),Z3574,Z3574⟩⟩,⟨⟨(R Z519 u43 43),(R Z4826 u76 76),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R (R Z1632 u28 28) u64 64),Z5516,(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨(R u121 Z2551 121),(R Z6840 u28 28),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3806⟩,⟨⟨(R (R Z810 u76 76) u78 78),(R Z5099 u84 84),(R (R Z810 u76 76) u78 78),(R (R Z810 u76 76) u78 78)⟩,⟨Z1888,Z5610,Z1888,Z1888⟩,⟨Z2826,Z7050,Z2826,Z2826⟩,(R Z4136 u84 84)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4474,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u71 Z1172 71),Z5235,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z5761,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨Z3319,Z7321,Z3319,Z3319⟩⟩,⟨⟨(R u71 Z332 71),Z4722,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u90 Z1433 90),Z5439,(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R Z2396 u78 78),Z6497,(R Z2396 u78 78),(R Z2396 u78 78)⟩,⟨Z3620,(R (R Z7716 u52 52) u116 116),Z3620,Z3620⟩⟩,⟨⟨(R Z646 u78 78),(R Z4847 u76 76),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨(R u65 Z1698 65),(R Z5537 u38 38),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2637 u52 52),(R (R Z6883 u52 52) u116 116),(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z3854⟩,⟨⟨(R u90 (R u82 Z908 82) 90),(R Z5121 u84 84),(R u90 (R u82 Z908 82) 90),(R u90 (R u82 Z908 82) 90)⟩,⟨Z1959,Z5639,Z1959,Z1959⟩,⟨Z2878,Z7077,Z2878,Z2878⟩,Z4203⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4506,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1223,Z5254,Z1223,Z1223⟩,⟨(R u108 (R u107 Z2216 107) 108),Z5783,(R u108 (R u107 Z2216 107) 108),(R u108 (R u107 Z2216 107) 108)⟩,⟨Z3385,Z7420,Z3385,Z3385⟩⟩,⟨⟨(R u71 Z366 71),(R Z4769 u76 76),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u62 Z1504 62),(R Z5460 u38 38),(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨(R u127 (R u107 Z2444 107) 127),Z6743,(R u127 (R u107 Z2444 107) 127),(R u127 (R u107 Z2444 107) 127)⟩,⟨Z3708,Z7798,Z3708,Z3708⟩⟩,⟨⟨(R u14 Z678 14),(R Z4886 u76 76),(R u14 Z678 14),(R u14 Z678 14)⟩,⟨Z1757,Z5564,Z1757,Z1757⟩,⟨Z2744,Z6923,Z2744,Z2744⟩,Z3879⟩,⟨⟨Z976,(R (R Z5144 u38 38) u84 84),Z976,Z976⟩,⟨(R u7 Z1984 7),(R Z5661 u38 38),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z2933 57),(R (R Z7170 u52 52) u116 116),(R u57 Z2933 57),(R u57 Z2933 57)⟩,Z4338⟩⟩,⟨⟨⟨Z194,Z4578,Z194,Z194⟩,⟨(R u121 (R u90 Z1271 90) 121),Z5289,(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨(R u108 Z2280 108),Z5838,(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨Z3452,(R (R Z7477 u52 52) u116 116),Z3452,Z3452⟩⟩,⟨⟨(R u65 Z427 65),(R Z4806 u76 76),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u127 Z1586 127),Z5492,(R u127 Z1586 127),(R u127 Z1586 127)⟩,⟨(R u108 Z2498 108),Z6782,(R u108 Z2498 108),(R u108 Z2498 108)⟩,Z3763⟩,⟨⟨(R u71 Z746 71),(R Z5063 u84 84),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u107 Z1802 107),Z5588,(R u107 Z1802 107),(R u107 Z1802 107)⟩,⟨(R u62 Z2781 62),(R (R Z6990 u52 52) u116 116),(R u62 Z2781 62),(R u62 Z2781 62)⟩,(R Z4002 u76 76)⟩,⟨⟨Z1073,(R Z5174 u84 84),Z1073,Z1073⟩,⟨(R u71 Z2022 71),Z5689,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7219,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,Z4376⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4448,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u7 Z1139 7),Z5220,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2078,(R Z5730 u38 38),Z2078,Z2078⟩,⟨(R u62 Z3193 62),Z7294,(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨(R u71 Z319 71),Z4678,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1375,Z5424,Z1375,Z1375⟩,⟨(R u62 Z2351 62),Z6245,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3591,Z7668,Z3591,Z3591⟩⟩,⟨⟨Z548,(R Z4832 u76 76),Z548,Z548⟩,⟨Z1649,(R Z5521 u38 38),Z1649,Z1649⟩,⟨(R Z2581 u52 52),(R (R (R Z6846 u28 28) u52 52) u116 116),(R Z2581 u52 52),(R Z2581 u52 52)⟩,Z3825⟩,⟨⟨(R u82 (R u65 Z843 65) 82),(R (R Z5104 u38 38) u84 84),(R u82 (R u65 Z843 65) 82),(R u82 (R u65 Z843 65) 82)⟩,⟨Z1902,Z5615,Z1902,Z1902⟩,⟨(R Z2851 u63 63),Z7056,(R Z2851 u63 63),(R Z2851 u63 63)⟩,(R (R Z4148 u38 38) u84 84)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4486,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1184,Z5240,Z1184,Z1184⟩,⟨Z2136,Z5768,Z2136,Z2136⟩,⟨Z3333,(R Z7333 u28 28),Z3333,Z3333⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4754 u76 76) u84 84),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1464,Z5444,Z1464,Z1464⟩,⟨(R Z2423 u43 43),(R (R (R Z6563 u28 28) u52 52) u116 116),(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3642,(R (R (R Z7739 u28 28) u52 52) u116 116),Z3642,Z3642⟩⟩,⟨⟨Z651,(R (R Z4856 u38 38) u76 76),Z651,Z651⟩,⟨(R u65 Z1704 65),Z5543,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2655,(R Z6891 u28 28),Z2655,Z2655⟩,Z3861⟩,⟨⟨Z922,(R (R Z5127 u38 38) u84 84),Z922,Z922⟩,⟨Z1965,Z5644,Z1965,Z1965⟩,⟨(R (R Z2899 u52 52) u64 64),Z7104,(R (R Z2899 u52 52) u64 64),(R (R Z2899 u52 52) u64 64)⟩,Z4224⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4526 u38 38),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1230 u84 84),(R Z5263 u38 38),(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨(R u108 (R u107 Z2222 107) 108),Z5820,(R u108 (R u107 Z2222 107) 108),(R u108 (R u107 Z2222 107) 108)⟩,⟨Z3422,(R Z7434 u28 28),Z3422,Z3422⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4773 u38 38) u76 76),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u62 (R u14 Z1516 14) 62),Z5466,(R u62 (R u14 Z1516 14) 62),(R u62 (R u14 Z1516 14) 62)⟩,⟨Z2469,Z6753,Z2469,Z2469⟩,⟨Z3715,Z7811,Z3715,Z3715⟩⟩,⟨⟨(R u7 Z716 7),(R Z4891 u76 76),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1761,Z5569,Z1761,Z1761⟩,⟨Z2757,Z6927,Z2757,Z2757⟩,Z3915⟩,⟨⟨Z1023,(R Z5150 u84 84),Z1023,Z1023⟩,⟨(R u7 Z1992 7),Z5667,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z2941 57),Z7179,(R u57 Z2941 57),(R u57 Z2941 57)⟩,Z4346⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4624,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u121 Z1279 121),Z5295,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2295,Z5845,Z2295,Z2295⟩,⟨Z3498,(R (R Z7586 u52 52) u116 116),Z3498,Z3498⟩⟩,⟨⟨Z440,(R Z4811 u76 76),Z440,Z440⟩,⟨(R u127 Z1594 127),Z5497,(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨(R u57 Z2512 57),(R Z6808 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3778⟩,⟨⟨(R u14 Z762 14),(R Z5068 u84 84),(R u14 Z762 14),(R u14 Z762 14)⟩,⟨Z1819,Z5593,Z1819,Z1819⟩,⟨(R u126 Z2800 126),Z7017,(R u126 Z2800 126),(R u126 Z2800 126)⟩,(R Z4020 u76 76)⟩,⟨⟨Z1078,(R Z5180 u84 84),Z1078,Z1078⟩,⟨Z2050,Z5694,Z2050,Z2050⟩,⟨(R u57 Z3022 57),(R (R Z7225 u52 52) u116 116),(R u57 Z3022 57),(R u57 Z3022 57)⟩,Z4392⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4458,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u7 Z1148 7),Z5225,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2082,(R Z5739 u38 38),Z2082,Z2082⟩,⟨(R u127 Z3257 127),Z7298,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u71 Z324 71),Z4688,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R Z1389 u123 123),Z5428,(R Z1389 u123 123),(R Z1389 u123 123)⟩,⟨(R u62 (R u14 Z2364 14) 62),(R Z6309 u28 28),(R u62 (R u14 Z2364 14) 62),(R u62 (R u14 Z2364 14) 62)⟩,⟨Z3596,(R Z7692 u28 28),Z3596,Z3596⟩⟩,⟨⟨(R (R Z572 u28 28) u44 44),(R (R Z4838 u38 38) u76 76),(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨(R (R Z1658 u94 94) u128 128),Z5526,(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨(R u82 Z2593 82),(R (R Z6861 u52 52) u116 116),(R u82 Z2593 82),(R u82 Z2593 82)⟩,Z3829⟩,⟨⟨(R u65 Z851 65),(R Z5109 u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1919,Z5629,Z1919,Z1919⟩,⟨(R u127 Z2859 127),Z7061,(R u127 Z2859 127),(R u127 Z2859 127)⟩,(R Z4168 u84 84)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4491,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1196,Z5244,Z1196,Z1196⟩,⟨Z2161,Z5772,Z2161,Z2161⟩,⟨Z3341,(R Z7355 u28 28),Z3341,Z3341⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4758 u76 76) u84 84),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1472,Z5449,Z1472,Z1472⟩,⟨(R u127 Z2430 127),(R Z6721 u28 28),(R u127 Z2430 127),(R u127 Z2430 127)⟩,⟨Z3651,(R Z7749 u28 28),Z3651,Z3651⟩⟩,⟨⟨(R u14 Z657 14),(R Z4864 u76 76),(R u14 Z657 14),(R u14 Z657 14)⟩,⟨Z1739,Z5547,Z1739,Z1739⟩,⟨(R (R Z2664 u116 116) u123 123),Z6901,(R (R Z2664 u116 116) u123 123),(R (R Z2664 u116 116) u123 123)⟩,Z3866⟩,⟨⟨Z940,(R Z5132 u84 84),Z940,Z940⟩,⟨Z1971,Z5650,Z1971,Z1971⟩,⟨Z2908,(R (R Z7126 u52 52) u116 116),Z2908,Z2908⟩,Z4244⟩⟩,⟨⟨⟨Z159,(R Z4544 u38 38),Z159,Z159⟩,⟨(R Z1234 u84 84),Z5269,(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨(R (R u107 Z2241 107) u123 123),Z5825,(R (R u107 Z2241 107) u123 123),(R (R u107 Z2241 107) u123 123)⟩,⟨Z3428,(R Z7444 u28 28),Z3428,Z3428⟩⟩,⟨⟨(R u1 Z392 1),(R Z4781 u76 76),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1555,Z5470,Z1555,Z1555⟩,⟨(R (R Z2479 u44 44) u64 64),Z6759,(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,⟨Z3739,Z7820,Z3739,Z3739⟩⟩,⟨⟨(R u7 Z723 7),(R Z4898 u76 76),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1765,Z5575,Z1765,Z1765⟩,⟨(R Z2766 u125 125),Z6937,(R Z2766 u125 125),(R Z2766 u125 125)⟩,(R (R Z3978 u76 76) u84 84)⟩,⟨⟨Z1046,(R Z5155 u84 84),Z1046,Z1046⟩,⟨(R u71 Z2007 71),Z5680,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z2945 57),Z7189,(R u57 Z2945 57),(R u57 Z2945 57)⟩,Z4356⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4642,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u90 (R u82 Z1328 82) 90),Z5300,(R u90 (R u82 Z1328 82) 90),(R u90 (R u82 Z1328 82) 90)⟩,⟨Z2320,Z5854,Z2320,Z2320⟩,⟨Z3517,(R (R Z7610 u52 52) u116 116),Z3517,Z3517⟩⟩,⟨⟨(R Z464 u26 26),(R Z4816 u76 76),(R Z464 u26 26),(R Z464 u26 26)⟩,⟨Z1600,Z5504,Z1600,Z1600⟩,⟨(R u121 Z2535 121),(R Z6819 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3784⟩,⟨⟨Z777,(R Z5088 u84 84),Z777,Z777⟩,⟨(R (R Z1844 u44 44) u52 52),(R Z5598 u38 38),(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,⟨(R u126 Z2809 126),Z7038,(R u126 Z2809 126),(R u126 Z2809 126)⟩,(R Z4030 u76 76)⟩,⟨⟨(R Z1098 u18 18),(R Z5190 u84 84),(R Z1098 u18 18),(R Z1098 u18 18)⟩,⟨Z2059,Z5699,Z2059,Z2059⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),(R Z7250 u28 28),(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩,Z4408⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4416,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u82 Z1114 82),Z5212,(R u82 Z1114 82),(R u82 Z1114 82)⟩,⟨Z2069,(R Z5710 u38 38),Z2069,Z2069⟩,⟨(R u62 (R u57 Z3130 57) 62),(R (R Z7270 u52 52) u116 116),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨Z289,Z4658,Z289,Z289⟩,⟨(R Z1363 u28 28),Z5308,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2339,Z5863,Z2339,Z2339⟩,⟨Z3531,(R Z7633 u28 28),Z3531,Z3531⟩⟩,⟨⟨Z499,(R Z4822 u76 76),Z499,Z499⟩,⟨(R (R Z1629 u28 28) u64 64),Z5513,(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩,⟨(R u121 Z2547 121),Z6832,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3801⟩,⟨⟨(R (R Z807 u76 76) u78 78),(R Z5095 u84 84),(R (R Z807 u76 76) u78 78),(R (R Z807 u76 76) u78 78)⟩,⟨(R Z1867 u116 116),(R Z5605 u38 38),(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R u126 Z2818 126),Z7044,(R u126 Z2818 126),(R u126 Z2818 126)⟩,(R Z4044 u76 76)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4464,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u71 Z1167 71),Z5231,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 Z2117 121),(R Z5747 u38 38),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u127 (R (R Z3263 u123 123) u125 125) 127),(R (R Z7305 u52 52) u116 116),(R u127 (R (R Z3263 u123 123) u125 125) 127),(R u127 (R (R Z3263 u123 123) u125 125) 127)⟩⟩,⟨⟨(R u71 Z329 71),Z4710,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u90 Z1421 90),Z5436,(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R u126 Z2386 126),(R Z6455 u28 28),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3617,(R (R Z7710 u52 52) u116 116),Z3617,Z3617⟩⟩,⟨⟨Z618,(R Z4844 u76 76),Z618,Z618⟩,⟨(R u65 Z1689 65),(R Z5532 u38 38),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2632,Z6875,Z2632,Z2632⟩,Z3837⟩,⟨⟨(R u82 Z897 82),(R Z5115 u84 84),(R u82 Z897 82),(R u82 Z897 82)⟩,⟨Z1953,Z5635,Z1953,Z1953⟩,⟨(R u127 Z2868 127),Z7073,(R u127 Z2868 127),(R u127 Z2868 127)⟩,(R Z4184 u84 84)⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z4502,(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨Z1212,Z5251,Z1212,Z1212⟩,⟨(R u108 Z2175 108),Z5779,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨Z3373,Z7412,Z3373,Z3373⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4764 u76 76) u84 84),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R Z1496 u94 94) u125 125),(R Z5457 u38 38),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R u107 Z2438 107),Z6737,(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3670,(R (R (R Z7768 u28 28) u52 52) u116 116),Z3670,Z3670⟩⟩,⟨⟨(R u14 Z669 14),(R Z4883 u76 76),(R u14 Z669 14),(R u14 Z669 14)⟩,⟨Z1752,Z5561,Z1752,Z1752⟩,⟨Z2735,Z6919,Z2735,Z2735⟩,Z3876⟩,⟨⟨(R Z966 u84 84),(R (R Z5141 u38 38) u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1976,(R Z5658 u38 38),Z1976,Z1976⟩,⟨(R Z2928 u128 128),Z7155,(R Z2928 u128 128),(R Z2928 u128 128)⟩,(R Z4328 u38 38)⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z4566,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R u121 (R u90 Z1265 90) 121),Z5275,(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨(R u108 (R u107 Z2274 107) 108),Z5832,(R u108 (R u107 Z2274 107) 108),(R u108 (R u107 Z2274 107) 108)⟩,⟨Z3439,Z7461,Z3439,Z3439⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4802 u38 38) u76 76),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1582,Z5486,Z1582,Z1582⟩,⟨(R u108 Z2491 108),Z6770,(R u108 Z2491 108),(R u108 Z2491 108)⟩,⟨Z3759,Z7834,Z3759,Z3759⟩⟩,⟨⟨(R u71 Z740 71),(R Z5060 u84 84),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u107 Z1793 107),Z5582,(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨Z2772,Z6976,Z2772,Z2772⟩,(R Z3994 u76 76)⟩,⟨⟨Z1058,(R Z5170 u84 84),Z1058,Z1058⟩,⟨(R u71 Z2018 71),Z5685,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2962 121),Z7199,(R u121 Z2962 121),(R u121 Z2962 121)⟩,Z4362⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4438,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u7 Z1132 7),Z5217,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2075,(R Z5715 u38 38),Z2075,Z2075⟩,⟨(R u62 Z3183 62),(R (R Z7285 u52 52) u116 116),(R u62 Z3183 62),(R u62 Z3183 62)⟩⟩,⟨⟨(R Z298 u78 78),Z4666,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1369,(R Z5420 u38 38),Z1369,Z1369⟩,⟨(R Z2346 u125 125),Z5971,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3575,(R Z7649 u28 28),Z3575,Z3575⟩⟩,⟨⟨(R u107 Z535 107),(R Z4828 u76 76),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨Z1637,Z5517,Z1637,Z1637⟩,⟨Z2556,(R Z6841 u28 28),Z2556,Z2556⟩,Z3818⟩,⟨⟨Z811,(R Z5100 u84 84),Z811,Z811⟩,⟨(R Z1894 u38 38),Z5611,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2829,(R (R Z7051 u52 52) u116 116),Z2829,Z2829⟩,(R Z4138 u84 84)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4476,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u71 Z1174 71),(R Z5236 u38 38),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z5762,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨Z3322,(R Z7322 u28 28),Z3322,Z3322⟩⟩,⟨⟨(R u71 Z333 71),Z4724,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R (R Z1445 u76 76) u84 84),Z5440,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2401,Z6513,Z2401,Z2401⟩,⟨Z3632,Z7717,Z3632,Z3632⟩⟩,⟨⟨(R Z647 u78 78),(R (R Z4852 u38 38) u76 76),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨(R u65 Z1700 65),(R Z5538 u38 38),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2638 u52 52),Z6884,(R Z2638 u52 52),(R Z2638 u52 52)⟩,Z3858⟩,⟨⟨(R u90 (R u82 Z910 82) 90),(R Z5123 u84 84),(R u90 (R u82 Z910 82) 90),(R u90 (R u82 Z910 82) 90)⟩,⟨Z1961,Z5640,Z1961,Z1961⟩,⟨Z2881,(R (R Z7080 u52 52) u116 116),Z2881,Z2881⟩,Z4206⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4508,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1224,Z5255,Z1224,Z1224⟩,⟨(R u108 (R u107 Z2217 107) 108),Z5784,(R u108 (R u107 Z2217 107) 108),(R u108 (R u107 Z2217 107) 108)⟩,⟨Z3386,(R (R Z7421 u52 52) u116 116),Z3386,Z3386⟩⟩,⟨⟨(R u71 Z367 71),(R Z4770 u76 76),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u62 Z1509 62),(R Z5461 u38 38),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R u127 (R u107 Z2446 107) 127),Z6745,(R u127 (R u107 Z2446 107) 127),(R u127 (R u107 Z2446 107) 127)⟩,⟨Z3710,(R (R Z7801 u52 52) u116 116),Z3710,Z3710⟩⟩,⟨⟨(R u7 Z707 7),(R Z4887 u76 76),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1758,Z5566,Z1758,Z1758⟩,⟨Z2745,Z6924,Z2745,Z2745⟩,Z3881⟩,⟨⟨(R (R (R Z992 u18 18) u28 28) u52 52),(R (R Z5145 u38 38) u84 84),(R (R (R Z992 u18 18) u28 28) u52 52),(R (R (R Z992 u18 18) u28 28) u52 52)⟩,⟨(R u7 Z1986 7),Z5664,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z2938 57),Z7173,(R u57 Z2938 57),(R u57 Z2938 57)⟩,Z4340⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4582,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u121 Z1274 121),Z5290,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u108 Z2282 108),Z5840,(R u108 Z2282 108),(R u108 Z2282 108)⟩,⟨Z3454,(R (R Z7481 u52 52) u116 116),Z3454,Z3454⟩⟩,⟨⟨(R u65 Z430 65),(R Z4807 u76 76),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u127 Z1588 127),Z5494,(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨(R Z2504 u128 128),(R Z6783 u28 28),(R Z2504 u128 128),(R Z2504 u128 128)⟩,Z3764⟩,⟨⟨(R u71 Z748 71),(R Z5065 u84 84),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u107 Z1805 107),Z5590,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R u62 Z2783 62),(R (R (R Z6999 u28 28) u52 52) u116 116),(R u62 Z2783 62),(R u62 Z2783 62)⟩,(R (R Z4006 u38 38) u76 76)⟩,⟨⟨Z1074,(R Z5175 u84 84),Z1074,Z1074⟩,⟨(R u71 Z2023 71),Z5690,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7220,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,(R Z4380 u38 38)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4453,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u7 Z1141 7),Z5222,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2079,(R Z5735 u38 38),Z2079,Z2079⟩,⟨(R (R u62 Z3194 62) u64 64),Z7295,(R (R u62 Z3194 62) u64 64),(R (R u62 Z3194 62) u64 64)⟩⟩,⟨⟨(R u71 Z320 71),Z4680,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1378,Z5425,Z1378,Z1378⟩,⟨(R u62 Z2354 62),(R Z6255 u28 28),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3593,Z7672,Z3593,Z3593⟩⟩,⟨⟨Z551,(R Z4834 u76 76),Z551,Z551⟩,⟨(R (R Z1654 u94 94) u128 128),Z5522,(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R (R Z2582 u18 18) u52 52),Z6849,(R (R Z2582 u18 18) u52 52),(R (R Z2582 u18 18) u52 52)⟩,Z3826⟩,⟨⟨(R u82 (R u65 Z845 65) 82),(R Z5105 u84 84),(R u82 (R u65 Z845 65) 82),(R u82 (R u65 Z845 65) 82)⟩,⟨Z1903,Z5625,Z1903,Z1903⟩,⟨Z2852,(R Z7058 u28 28),Z2852,Z2852⟩,(R Z4150 u84 84)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4488,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1187,Z5241,Z1187,Z1187⟩,⟨Z2141,Z5769,Z2141,Z2141⟩,⟨Z3335,Z7334,Z3335,Z3335⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4755 u76 76) u84 84),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1469,Z5446,Z1469,Z1469⟩,⟨(R (R Z2426 u43 43) u63 63),Z6713,(R (R Z2426 u43 43) u63 63),(R (R Z2426 u43 43) u63 63)⟩,⟨Z3644,(R Z7741 u28 28),Z3644,Z3644⟩⟩,⟨⟨(R u14 Z653 14),(R (R Z4857 u38 38) u76 76),(R u14 Z653 14),(R u14 Z653 14)⟩,⟨Z1712,Z5544,Z1712,Z1712⟩,⟨(R (R Z2660 u116 116) u123 123),Z6892,(R (R Z2660 u116 116) u123 123),(R (R Z2660 u116 116) u123 123)⟩,Z3862⟩,⟨⟨Z924,(R Z5128 u84 84),Z924,Z924⟩,⟨Z1966,Z5645,Z1966,Z1966⟩,⟨(R (R Z2900 u52 52) u64 64),(R (R Z7105 u52 52) u116 116),(R (R Z2900 u52 52) u64 64),(R (R Z2900 u52 52) u64 64)⟩,Z4226⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4528 u38 38),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1231 u84 84),(R Z5264 u38 38),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨(R u108 (R u107 Z2224 107) 108),Z5821,(R u108 (R u107 Z2224 107) 108),(R u108 (R u107 Z2224 107) 108)⟩,⟨Z3424,Z7438,Z3424,Z3424⟩⟩,⟨⟨Z386,(R Z4777 u76 76),Z386,Z386⟩,⟨(R u62 (R u14 Z1520 14) 62),Z5467,(R u62 (R u14 Z1520 14) 62),(R u62 (R u14 Z1520 14) 62)⟩,⟨(R (R Z2475 u44 44) u64 64),(R Z6754 u28 28),(R (R Z2475 u44 44) u64 64),(R (R Z2475 u44 44) u64 64)⟩,⟨Z3733,(R (R Z7815 u52 52) u116 116),Z3733,Z3733⟩⟩,⟨⟨(R u7 Z719 7),(R Z4892 u76 76),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1762,Z5570,Z1762,Z1762⟩,⟨Z2758,Z6933,Z2758,Z2758⟩,Z3935⟩,⟨⟨Z1032,(R Z5151 u84 84),Z1032,Z1032⟩,⟨(R u7 Z1993 7),Z5668,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z2942 57),Z7180,(R u57 Z2942 57),(R u57 Z2942 57)⟩,Z4348⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4636,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u121 Z1280 121),Z5296,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2310,Z5847,Z2310,Z2310⟩,⟨Z3505,(R (R (R Z7595 u28 28) u52 52) u116 116),Z3505,Z3505⟩⟩,⟨⟨(R u14 Z447 14),(R Z4813 u76 76),(R u14 Z447 14),(R u14 Z447 14)⟩,⟨(R u127 Z1595 127),Z5500,(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨(R u57 Z2518 57),Z6811,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3780⟩,⟨⟨(R u14 Z770 14),(R Z5069 u84 84),(R u14 Z770 14),(R u14 Z770 14)⟩,⟨Z1822,Z5594,Z1822,Z1822⟩,⟨(R u126 Z2803 126),(R (R Z7020 u52 52) u116 116),(R u126 Z2803 126),(R u126 Z2803 126)⟩,(R Z4022 u76 76)⟩,⟨⟨Z1079,(R Z5181 u84 84),Z1079,Z1079⟩,⟨(R Z2053 u38 38),Z5695,(R Z2053 u38 38),(R Z2053 u38 38)⟩,⟨(R u57 Z3033 57),(R Z7238 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩,Z4394⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4460,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u71 Z1158 71),Z5227,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2083,(R Z5740 u38 38),Z2083,Z2083⟩,⟨(R (R u127 (R (R Z3258 u123 123) u125 125) 127) u128 128),Z7299,(R (R u127 (R (R Z3258 u123 123) u125 125) 127) u128 128),(R (R u127 (R (R Z3258 u123 123) u125 125) 127) u128 128)⟩⟩,⟨⟨(R u71 Z325 71),Z4696,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R Z1390 u123 123),Z5429,(R Z1390 u123 123),(R Z1390 u123 123)⟩,⟨(R u62 (R u14 Z2367 14) 62),Z6323,(R u62 (R u14 Z2367 14) 62),(R u62 (R u14 Z2367 14) 62)⟩,⟨Z3613,(R (R (R Z7695 u28 28) u52 52) u116 116),Z3613,Z3613⟩⟩,⟨⟨Z599,(R Z4839 u76 76),Z599,Z599⟩,⟨(R u1 Z1663 1),Z5527,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u82 Z2596 82),Z6864,(R u82 Z2596 82),(R u82 Z2596 82)⟩,Z3830⟩,⟨⟨(R u65 Z853 65),(R Z5110 u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1920,Z5630,Z1920,Z1920⟩,⟨(R u127 Z2860 127),Z7069,(R u127 Z2860 127),(R u127 Z2860 127)⟩,(R Z4172 u84 84)⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z4492,(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨Z1197,Z5245,Z1197,Z1197⟩,⟨(R Z2162 u44 44),Z5774,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨Z3351,Z7367,Z3351,Z3351⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4760 u76 76) u84 84),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1485,Z5450,Z1485,Z1485⟩,⟨(R u107 Z2432 107),Z6724,(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3654,(R Z7751 u28 28),Z3654,Z3654⟩⟩,⟨⟨(R u14 Z658 14),(R Z4876 u76 76),(R u14 Z658 14),(R u14 Z658 14)⟩,⟨Z1743,Z5548,Z1743,Z1743⟩,⟨(R Z2665 u123 123),Z6902,(R Z2665 u123 123),(R Z2665 u123 123)⟩,Z3868⟩,⟨⟨Z941,(R Z5134 u84 84),Z941,Z941⟩,⟨Z1972,(R Z5653 u38 38),Z1972,Z1972⟩,⟨Z2914,(R Z7129 u28 28),Z2914,Z2914⟩,Z4248⟩⟩,⟨⟨⟨Z161,(R Z4548 u38 38),Z161,Z161⟩,⟨Z1235,Z5270,Z1235,Z1235⟩,⟨(R u108 (R u107 Z2269 107) 108),Z5826,(R u108 (R u107 Z2269 107) 108),(R u108 (R u107 Z2269 107) 108)⟩,⟨Z3430,(R Z7445 u28 28),Z3430,Z3430⟩⟩,⟨⟨(R u1 Z398 1),(R Z4782 u76 76),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1556,Z5471,Z1556,Z1556⟩,⟨(R (R Z2480 u44 44) u64 64),(R (R Z6762 u52 52) u116 116),(R (R Z2480 u44 44) u64 64),(R (R Z2480 u44 44) u64 64)⟩,⟨Z3754,Z7822,Z3754,Z3754⟩⟩,⟨⟨(R u7 Z725 7),(R Z4899 u76 76),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1787 u43 43),Z5577,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R Z2767 u125 125),Z6938,(R Z2767 u125 125),(R Z2767 u125 125)⟩,(R (R Z3980 u76 76) u84 84)⟩,⟨⟨Z1049,(R Z5165 u84 84),Z1049,Z1049⟩,⟨(R u71 Z2010 71),Z5681,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u57 Z2946 57),Z7191,(R u57 Z2946 57),(R u57 Z2946 57)⟩,Z4357⟩⟩,⟨⟨⟨Z247,Z4644,Z247,Z247⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),Z5301,(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨Z2323,Z5855,Z2323,Z2323⟩,⟨Z3519,Z7613,Z3519,Z3519⟩⟩,⟨⟨(R u90 Z476 90),(R Z4818 u76 76),(R u90 Z476 90),(R u90 Z476 90)⟩,⟨Z1606,Z5506,Z1606,Z1606⟩,⟨(R u121 Z2538 121),Z6822,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3786⟩,⟨⟨Z794,(R Z5090 u84 84),Z794,Z794⟩,⟨(R u108 Z1853 108),(R Z5600 u38 38),(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u126 Z2812 126),Z7040,(R u126 Z2812 126),(R u126 Z2812 126)⟩,(R Z4034 u76 76)⟩,⟨⟨(R Z1102 u18 18),Z5208,(R Z1102 u18 18),(R Z1102 u18 18)⟩,⟨Z2062,Z5700,Z2062,Z2062⟩,⟨(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z7255 u28 28) u52 52) u116 116),(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z3094 u28 28) u44 44) u64 64)⟩,Z4409⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27971 ok27971)
