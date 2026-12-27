import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1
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
private def s41188 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3342663) (lf 6272640665065582018582) (lf 90117)) (node (lf 1008894837821505680) (lf 1080987064931844192) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 44535120437257) (lf 8634103141776224976940) (lf 44535120437257) (lf 44535120437257)) (node (lf 130307497681061) (lf 8855491120846208843872) (lf 130307497681061) (lf 130307497681061))) (node (node (lf 1138699) (lf 3375481) (lf 882806692772347936) (lf 1138699)) (node (lf 129205167055019) (lf 1080966172666970136) (lf 129205167055019) (lf 129205167055019)) (node (lf 7449747535) (lf 900822185693216826) (lf 7449747535) (lf 7449747535)) (node (lf 7315742821) (lf 7231790284410349322248) (lf 7315742821) (lf 7315742821))) (node (node (lf 10805715085) (lf 1116978478823964700) (lf 891820490707484740) (lf 10805715085)) (node (lf 1080961229026328720) (lf 8264961085922410414108) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 102762974726246480931749908) (lf 8412679177889687191624) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 1007699) (lf 936849886690279432) (lf 1007699) (lf 1007699))) (node (node (lf 102814874558611) (lf 1035937872303685643) (lf 102814874558611) (lf 102814874558611)) (node (lf 21475328032) (lf 7527091331768779194412) (lf 21475328032) (lf 21475328032)) (node (lf 14832738461) (lf 1053959967663112276) (lf 14832738461) (lf 14832738461)) (node (lf 3326223) (lf 828755799320117260) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1204359) (lf 3359063) (lf 909828289865531414) (lf 1204359)) (node (lf 12013887651) (lf 1117019159478976523) (lf 12013887651) (lf 12013887651)) (node (lf 99739700883462732043010058) (lf 7896107283534492270646) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 131407143297191) (lf 909801899371872264) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 95117487743109) (lf 126452897726475) (lf 7453232293481722200100) (lf 95117487743109)) (node (lf 90673421238059478307651620) (lf 1026932871938015256) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 16040845519) (lf 1008908577555513402) (lf 16040845519) (lf 16040845519)) (node (lf 15906676941) (lf 8781325793804024987656) (lf 15906676941) (lf 15906676941))) (node (node (lf 10403094675) (lf 1053936880133685292) (lf 10403094675) (lf 10403094675)) (node (lf 12013838485) (lf 8412616103305648078876) (lf 12013838485) (lf 12013838485)) (node (lf 122609976533143) (lf 8486529204579442917448) (lf 122609976533143) (lf 122609976533143)) (node (lf 7986798679) (lf 5534689831825006821388) (lf 7986798679) (lf 7986798679))) (node (node (lf 18143888187405) (lf 1026932874555457612) (lf 18143888187405) (lf 18143888187405)) (node (lf 15235375299) (lf 8633913990591875072044) (lf 15235375299) (lf 15235375299)) (node (lf 15101321431) (lf 1080989262411497556) (lf 15101321431) (lf 15101321431)) (node (lf 3277083) (lf 828744804740546580) (lf 3277083) (lf 3277083)))) (node (node (node (lf 4630618117) (lf 3440993) (lf 7305631313796454940698) (lf 4630618117)) (node (lf 88859811120685952352403462) (lf 1026906483658555416) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 44535388921925) (lf 1026920777310175286) (lf 44535388921925) (lf 44535388921925)) (node (lf 8121098341) (lf 101165808181280) (lf 8121098341) (lf 8121098341))) (node (node (lf 385035) (lf 119856096296984) (lf 7453277330577507614758) (lf 385035)) (node (lf 1062946280693858444) (lf 1080981565829988376) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 132505178595529) (lf 8634085135074296856634) (lf 132505178595529) (lf 132505178595529)) (node (lf 132507192058031) (lf 6272631650169745866760) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1237015) (lf 1080963975187660854) (lf 1237015) (lf 1237015)) (node (lf 12416639127) (lf 1008892084881096732) (lf 12416639127) (lf 12416639127)) (node (lf 104576584825608357357961242) (lf 1080976068271833164) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1941725) (lf 6051207673089068548108) (lf 1941725) (lf 1941725))) (node (node (lf 990879889489084564) (lf 126450682986507) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 125907571875973) (lf 8265060173910305767468) (lf 125907571875973) (lf 125907571875973)) (node (lf 15101321437) (lf 8486529212276024311894) (lf 15101321437) (lf 15101321437)) (node (lf 3244331) (lf 7305631310497920057364) (lf 3244331) (lf 3244331)))) (node (node (node (lf 188423) (lf 3506539) (lf 6493992592248802672672) (lf 188423)) (node (lf 303113) (lf 1116987273641295896) (lf 303113) (lf 303113)) (node (lf 130306155323589) (lf 9150566945342316298294) (lf 130306155323589) (lf 130306155323589)) (node (lf 109412288176133265261412394) (lf 936856482887630916) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 1433759) (lf 900805696441352220) (lf 909828291207708714) (lf 1433759)) (node (lf 16040452263) (lf 1053968763756265496) (lf 16040452263) (lf 16040452263)) (node (lf 8855446076609906933904) (lf 8265060189303468556360) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 132507192107185) (lf 8191102041038283653128) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 10330320810210796666888) (lf 1080966174479351866) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 12550758555) (lf 8412724189696705167388) (lf 12550758555) (lf 12550758555)) (node (lf 1810525) (lf 8855446073854818779212) (lf 1810525) (lf 1810525)) (node (lf 3178761) (lf 7674539165976971395084) (lf 3178761) (lf 3178761))) (node (node (lf 1302683) (lf 1117010364661170262) (lf 1302683) (lf 1302683)) (node (lf 127007486189767) (lf 8412679162496524402732) (lf 127007486189767) (lf 127007486189767)) (node (lf 15772459235) (lf 8634103167064992415834) (lf 15772459235) (lf 15772459235)) (node (lf 3506491) (lf 8781559987581718446100) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 155659) (lf 3490125) (lf 7453232285785140805654) (lf 155659)) (node (lf 123156108116112) (lf 1035953265466703883) (lf 123156108116112) (lf 123156108116112)) (node (lf 13490512069) (lf 8855473077860397006892) (lf 13490512069) (lf 13490512069)) (node (lf 129757741858980) (lf 8855473108646722584676) (lf 129757741858980) (lf 129757741858980))) (node (node (lf 614411) (lf 3506553) (lf 999900283084193824) (lf 614411)) (node (lf 8633913991695816810634) (lf 963880277192015896) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 6375989319) (lf 8412616119798322495546) (lf 6375989319) (lf 6375989319)) (node (lf 7584194637) (lf 8191020976244990836744) (lf 7584194637) (lf 7584194637))) (node (node (lf 11879456905) (lf 918828891043889196) (lf 999907981276201030) (lf 11879456905)) (node (lf 3959873587) (lf 9150404801462079504412) (lf 3959873587) (lf 3959873587)) (node (lf 52232641372183) (lf 9150548940839411433544) (lf 52232641372183) (lf 52232641372183)) (node (lf 679987) (lf 7453367386077380771848) (lf 679987) (lf 679987))) (node (node (lf 120409073868947) (lf 1080973870792310856) (lf 120409073868947) (lf 120409073868947)) (node (lf 1597507) (lf 8412535047308448284716) (lf 1597507) (lf 1597507)) (node (lf 53332690034767) (lf 1026940568519524436) (lf 53332690034767) (lf 53332690034767)) (node (lf 3162391) (lf 7453277316283856453644) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1335435) (lf 3391835) (lf 7453367393773962166294) (lf 1335435)) (node (lf 6778363941) (lf 1117021359509012586) (lf 6778363941) (lf 6778363941)) (node (lf 113813212455107) (lf 8486403093894271664182) (lf 113813212455107) (lf 113813212455107)) (node (lf 130857387475110) (lf 747680009367633942) (lf 130857387475110) (lf 130857387475110))) (node (node (lf 95118293049477) (lf 94567060045848) (lf 6494019616045590200356) (lf 95118293049477)) (node (lf 97318390292645) (lf 1117004865827602456) (lf 97318390292645) (lf 97318390292645)) (node (lf 53331750395977) (lf 1116994970223018042) (lf 53331750395977) (lf 53331750395977)) (node (lf 1957999) (lf 7305604282303086018568) (lf 1957999) (lf 1957999))) (node (node (lf 12013723795) (lf 1116987274916986924) (lf 12013723795) (lf 12013723795)) (node (lf 101167016476820) (lf 9150485866255372320796) (lf 101167016476820) (lf 101167016476820)) (node (lf 16711868617) (lf 8634112164368642523208) (lf 16711868617) (lf 16711868617)) (node (lf 206716307161204) (lf 6124985642184786214924) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 85837127663781805736230924) (lf 1080976069815566412) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 55530505150531) (lf 900814489111822380) (lf 55530505150531) (lf 55530505150531)) (node (lf 122610245099679) (lf 1117019159478976596) (lf 122610245099679) (lf 122610245099679)) (node (lf 3440925) (lf 6125012668180596998164) (lf 3440925) (lf 3440925)))) (node (node (node (lf 10000343173) (lf 3375461) (lf 7453223280784909303834) (lf 10000343173)) (node (lf 1035923583015338118) (lf 1116978477548142616) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 59928820162629) (lf 1116992771199762486) (lf 59928820162629) (lf 59928820162629)) (node (lf 991333) (lf 792723702222815268) (lf 991333) (lf 991333))) (node (node (lf 81605370723245044590002182) (lf 125353654517784) (lf 7305793449980110340134) (lf 81605370723245044590002182)) (node (lf 7449485359) (lf 1053962166686400536) (lf 7449485359) (lf 7449485359)) (node (lf 114912724066449) (lf 8634103149472806371386) (lf 114912724066449) (lf 114912724066449)) (node (lf 16040943823) (lf 7305649318299359805448) (lf 16040943823) (lf 16040943823))) (node (node (lf 84023517438318590189256710) (lf 900822189384204346) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 100617327796375) (lf 1080949679992766492) (lf 100617327796375) (lf 100617327796375)) (node (lf 122610379350227) (lf 8412679180088710447180) (lf 122610379350227) (lf 122610379350227)) (node (lf 3162371) (lf 828744804203675660) (lf 3162371) (lf 3162371))) (node (node (lf 1302559) (lf 131950724382804) (lf 1302559) (lf 1302559)) (node (lf 8412634141899923931268) (lf 8855355984270085161004) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 123710025113761) (lf 8634112172065223917654) (lf 123710025113761) (lf 123710025113761)) (node (lf 3375405) (lf 7453232284685629177876) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1237127) (lf 3309935) (lf 7453232291282698944544) (lf 1237127)) (node (lf 58827831877675) (lf 1053942375476805656) (lf 58827831877675) (lf 58827831877675)) (node (lf 121509793800333) (lf 9150593966940080570422) (lf 121509793800333) (lf 121509793800333)) (node (lf 130307900137643) (lf 5903588682303826657288) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 1187857) (lf 981870490002604060) (lf 7674755355251759988778) (lf 1187857)) (node (lf 401453) (lf 1117021358502264856) (lf 401453) (lf 401453)) (node (lf 6107603027) (lf 8855355999663247949896) (lf 6107603027) (lf 6107603027)) (node (lf 132507124990128) (lf 7231889363602151653384) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 1261025489527668744) (lf 109960223162440) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 4094124061) (lf 9150593952646429409308) (lf 4094124061) (lf 4094124061)) (node (lf 6241869853) (lf 8855464088253328293964) (lf 6241869853) (lf 6241869853)) (node (lf 3326217) (lf 6272613637970259607564) (lf 3326217) (lf 3326217))) (node (node (lf 1826975) (lf 1035947770123173978) (lf 1826975) (lf 1826975)) (node (lf 8486430125394151096454) (lf 8265123224305089069100) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15504007363) (lf 8855473103149164445786) (lf 15504007363) (lf 15504007363)) (node (lf 3408193) (lf 6125039690877872898070) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 548899) (lf 3244369) (lf 7453250300183650320406) (lf 548899)) (node (lf 2886000675) (lf 1080989264223535204) (lf 2886000675) (lf 2886000675)) (node (lf 13490512009) (lf 9150666019036560490540) (lf 13490512009) (lf 13490512009)) (node (lf 1892455) (lf 9150666049822886068324) (lf 1892455) (lf 1892455))) (node (node (lf 1663115) (lf 3375485) (lf 7453376406470775062560) (lf 1663115)) (node (lf 26941055131685) (lf 1035937872303685656) (lf 26941055131685) (lf 26941055131685)) (node (lf 14027448519) (lf 9150485882748046737466) (lf 14027448519) (lf 14027448519)) (node (lf 7315497005) (lf 6272568599774962565128) (lf 7315497005) (lf 7315497005))) (node (node (lf 14027202705) (lf 963864887317676076) (lf 7674737355146901635140) (lf 14027202705)) (node (lf 1466515) (lf 8412553052910864777244) (lf 1466515) (lf 1466515)) (node (lf 14967038163) (lf 8634058121173113978952) (lf 14967038163) (lf 14967038163)) (node (lf 1728691) (lf 7453376393276635529224) (lf 1728691) (lf 1728691))) (node (node (lf 8043618171440365453450) (lf 1117002668079775816) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 13356277955) (lf 7379535393577343860780) (lf 13356277955) (lf 13356277955)) (node (lf 105784551419033653416149022) (lf 1117012562409111636) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3326231) (lf 1071957875780075532) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1597603) (lf 3539291) (lf 7674755344256643710998) (lf 1597603)) (node (lf 11611185285) (lf 774704900767711256) (lf 11611185285) (lf 11611185285)) (node (lf 129207314784459) (lf 918834385179476022) (lf 129207314784459) (lf 129207314784459)) (node (lf 6913040457) (lf 882787998591647766) (lf 6913040457) (lf 6913040457))) (node (node (lf 7526974222789667537028) (lf 109960223064088) (lf 909828290805055524) (lf 7526974222789667537028)) (node (lf 97318390243469) (lf 125351037141016) (lf 97318390243469) (lf 97318390243469)) (node (lf 101553901350691461298487368) (lf 9150548933142830039098) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 13503521126143398363182) (lf 6493974564656153624584) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 7748434236364146507923) (lf 963870384875814966) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 65424633159703) (lf 8265060165114212745244) (lf 65424633159703) (lf 65424633159703)) (node (lf 16644833494) (lf 9150639012831959007304) (lf 16644833494) (lf 16644833494)) (node (lf 1007675) (lf 7231790286609372577804) (lf 1007675) (lf 1007675))) (node (node (lf 86322065875085) (lf 117656804573268) (lf 86322065875085) (lf 86322065875085)) (node (lf 55531042086981) (lf 8412616112101741101100) (lf 55531042086981) (lf 55531042086981)) (node (lf 14967038111) (lf 8265123247394833252438) (lf 14967038111) (lf 14967038111)) (node (lf 3211553) (lf 7453178241490100633620) (lf 3211553) (lf 3211553)))) (node (node (node (lf 11074117765) (lf 3506533) (lf 828755800259641370) (lf 11074117765)) (node (lf 3288653861) (lf 94563637493784) (lf 3288653861) (lf 3288653861)) (node (lf 100344827939109294114947084) (lf 8634040096878999814198) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 925769) (lf 909818392046288934) (lf 925769) (lf 925769))) (node (node (lf 1433745) (lf 128651921014808) (lf 7674737338654227218470) (lf 1433745)) (node (lf 11879702699) (lf 1035951066443415576) (lf 11879702699) (lf 11879702699)) (node (lf 132506252353737) (lf 8855473085556978401338) (lf 132506252353737) (lf 132506252353737)) (node (lf 8855513644349823500462) (lf 8781388844198808289288) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 963857191810515078) (lf 963872584167505978) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 1531963) (lf 8412679153700431380508) (lf 1531963) (lf 1531963)) (node (lf 122610245066907) (lf 8412697194487219961932) (lf 122610245066907) (lf 122610245066907)) (node (lf 3252619) (lf 5903651734897633214476) (lf 3252619) (lf 3252619))) (node (node (lf 2080595991) (lf 981902375839809622) (lf 2080595991) (lf 2080595991)) (node (lf 1630279) (lf 1008900880974118956) (lf 1630279) (lf 1630279)) (node (lf 15101206689) (lf 9150639020528540401750) (lf 15101206689) (lf 15101206689)) (node (lf 3359031) (lf 8781442893991406600212) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1677860873) (lf 3482023) (lf 7453250305681208459296) (lf 1677860873)) (node (lf 90068884478223274941366282) (lf 918836583665713176) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8707800064226900869260) (lf 9150611981338590085174) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 129207851638955) (lf 7305541231908302716936) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 5435957261) (lf 1026906486276390940) (lf 1071957878195994672) (lf 5435957261)) (node (lf 7583703085) (lf 7527046286976412385308) (lf 7583703085) (lf 7583703085)) (node (lf 14430134419) (lf 1008916274136907848) (lf 14430134419) (lf 14430134419)) (node (lf 974965) (lf 7231916385199915925512) (lf 974965) (lf 974965))) (node (node (lf 50031738707987) (lf 981894679258415176) (lf 50031738707987) (lf 50031738707987)) (node (lf 1532087) (lf 9150611967044938924060) (lf 1532087) (lf 1532087)) (node (lf 6241820749) (lf 9150621000632472748108) (lf 6241820749) (lf 6241820749)) (node (lf 3260685) (lf 7305631306099873546252) (lf 3260685) (lf 3260685))) (node (node (lf 53328528777241) (lf 1053962168901124186) (lf 53328528777241) (lf 53328528777241)) (node (lf 1646665) (lf 8855419034664868462636) (lf 1646665) (lf 1646665)) (node (lf 8634112179769926238370) (lf 9150666044325327929434) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3522881) (lf 7231844335302459260950) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 1204357) (lf 3424597) (lf 7453277321781414592534) (lf 1204357)) (node (lf 15235063971) (lf 1053968765970890854) (lf 15235063971) (lf 15235063971)) (node (lf 14027399305) (lf 8855274924974350483510) (lf 14027399305) (lf 14027399305)) (node (lf 61029808136231) (lf 9150666053121420951658) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 81000833945388945089052676) (lf 3473789) (lf 8191291205416773091360) (lf 81000833945388945089052676)) (node (lf 24741897609229) (lf 112155823800344) (lf 24741897609229) (lf 24741897609229)) (node (lf 14966972619) (lf 8486421110491804434490) (lf 14966972619) (lf 14966972619)) (node (lf 15906726061) (lf 7305586267904576503816) (lf 15906726061) (lf 15906726061))) (node (node (lf 1812111379) (lf 1026915282100977708) (lf 8781560015069509140550) (lf 1812111379)) (node (lf 12550824099) (lf 900805693018800156) (lf 12550824099) (lf 12550824099)) (node (lf 14967038103) (lf 8486511190180933402696) (lf 14967038103) (lf 14967038103)) (node (lf 958549) (lf 7674755336560062316552) (lf 958549) (lf 958549))) (node (node (lf 18143888236557) (lf 981896878013235276) (lf 18143888236557) (lf 18143888236557)) (node (lf 13624729795) (lf 8043618180232095678508) (lf 13624729795) (lf 13624729795)) (node (lf 123710025195735) (lf 1080987063388209236) (lf 123710025195735) (lf 123710025195735)) (node (lf 3522841) (lf 8191264172823892541452) (lf 3522841) (lf 3522841)))) (node (node (node (lf 1409359877) (lf 3318163) (lf 6272613645666841002010) (lf 1409359877)) (node (lf 1026915284114751620) (lf 918820090991050776) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 8634058124478226456714) (lf 8633995060882726027318) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 925799) (lf 747685507328426016) (lf 925799) (lf 925799))) (node (node (lf 139275) (lf 9060384792) (lf 6494019617145101828134) (lf 139275)) (node (lf 792728653582860428) (lf 981902372551442456) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 114912858317001) (lf 8855419042361449857082) (lf 114912858317001) (lf 114912858317001)) (node (lf 132507192090831) (lf 7453205256490795139080) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 83418980732527781374738436) (lf 1035927978913873974) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 11437512780695877238806) (lf 8855355975473992138780) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1794139) (lf 1008918473160163404) (lf 1794139) (lf 1794139)) (node (lf 893021) (lf 8191020978444014092300) (lf 893021) (lf 893021))) (node (node (lf 121506840682645) (lf 123154631229524) (lf 121506840682645) (lf 121506840682645)) (node (lf 125907571876035) (lf 9150485875051465343020) (lf 125907571876035) (lf 125907571876035)) (node (lf 1585320401457348688) (lf 8855419057754612645974) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3260711) (lf 6272613642368306118676) (lf 3260711) (lf 3260711)))) (node (node (node (lf 13221798021) (lf 3359083) (lf 7674755346455666966554) (lf 13221798021)) (node (lf 401447) (lf 1026915279751708696) (lf 401447) (lf 401447)) (node (lf 114912724082829) (lf 8412697182392592056374) (lf 114912724082829) (lf 114912724082829)) (node (lf 59930564976683) (lf 882802292242808880) (lf 59930564976683) (lf 59930564976683))) (node (node (lf 1695883) (lf 136348502523928) (lf 8781559997477323096102) (lf 1695883)) (node (lf 11745452199) (lf 1035953265466703896) (lf 11745452199) (lf 11745452199)) (node (lf 8855446076609906966728) (lf 9150666026733141884986) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 62129856716849) (lf 7231871349203642138632) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 18143619768341) (lf 1035930175722176523) (lf 18143619768341) (lf 18143619768341)) (node (lf 11585104750433446215706) (lf 8412697168098940895260) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 999920078253867162) (lf 9150566957436944203852) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3482023) (lf 6493947545257412608012) (lf 3482023) (lf 3482023))) (node (node (lf 10805829783) (lf 1035945571368353878) (lf 10805829783) (lf 10805829783)) (node (lf 98531217821732469624815622) (lf 1080958476085788716) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7181475939) (lf 8634085152666482901082) (lf 7181475939) (lf 7181475939)) (node (lf 3359035) (lf 7674737328758622568468) (lf 3359035) (lf 3359035)))) (node (node (node (lf 900799099506311300) (lf 3424627) (lf 7453277327278972731424) (lf 900799099506311300)) (node (lf 129204361732267) (lf 1008908577555300376) (lf 129204361732267) (lf 129204361732267)) (node (lf 1695823) (lf 8855491097756464660534) (lf 1695823) (lf 1695823)) (node (lf 1062978719843958954) (lf 5903624711100845686792) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 3288604689) (lf 1053928084040663068) (lf 7674737344151785357360) (lf 3288604689)) (node (lf 132503030833297) (lf 8633850931400998748188) (lf 132503030833297) (lf 132503030833297)) (node (lf 46734814781461) (lf 1080973869248577608) (lf 46734814781461) (lf 46734814781461)) (node (lf 974947) (lf 8191147077034557440008) (lf 974947) (lf 974947))) (node (node (lf 85232590957989897410068490) (lf 1026930675263766600) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1499295) (lf 8855491083462813499420) (lf 1499295) (lf 1499295)) (node (lf 14832853197) (lf 981902372551442516) (lf 14832853197) (lf 14832853197)) (node (lf 3211535) (lf 6494001588452941152268) (lf 3211535) (lf 3211535))) (node (node (lf 87046200935750735069642768) (lf 1117012563684425818) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 5436416071) (lf 8634085127377715462188) (lf 5436416071) (lf 5436416071)) (node (lf 7315693637) (lf 9150612004428334268512) (lf 7315693637) (lf 7315693637)) (node (lf 3211591) (lf 6125057705276382412822) (lf 3211591) (lf 3211591)))))) (node (node (node (node (node (lf 155653) (lf 3195211) (lf 6494001593950499291158) (lf 155653)) (node (lf 123156108132508) (lf 1080987065200279648) (lf 123156108132508) (lf 123156108132508)) (node (lf 4899512329) (lf 8855464070661142249516) (lf 4899512329) (lf 4899512329)) (node (lf 125909316706469) (lf 9150639026026098540640) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 106507) (lf 3408249) (lf 891813892027105312) (lf 106507)) (node (lf 129205167022243) (lf 1116994970222805016) (lf 129205167022243) (lf 129205167022243)) (node (lf 5302214727) (lf 7896107285733515526202) (lf 5302214727) (lf 5302214727)) (node (lf 7315742797) (lf 7305577260705321746440) (lf 7315742797) (lf 7315742797))) (node (node (lf 11879456909) (lf 819749699241558060) (lf 909834889216999492) (lf 11879456909)) (node (lf 131953275027600) (lf 8412535038512355262492) (lf 131953275027600) (lf 131953275027600)) (node (lf 12544308438262509764628) (lf 8486466154184659615816) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 1007667) (lf 999900281473581064) (lf 1007667) (lf 1007667))) (node (node (lf 120407060603027) (lf 1035937874786959432) (lf 120407060603027) (lf 120407060603027)) (node (lf 175925887369248) (lf 819749695819005996) (lf 175925887369248) (lf 175925887369248)) (node (lf 1008927827197264028) (lf 1080981565829988436) (lf 1008927827197264028) (lf 1008927827197264028)) (node (lf 3178773) (lf 7453250294686092181516) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1335431) (lf 3408215) (lf 936849887629803542) (lf 1335431)) (node (lf 15235113123) (lf 1117019160754192486) (lf 15235113123) (lf 15235113123)) (node (lf 99740291179273090748661770) (lf 8043681236124437119030) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 130857387704518) (lf 936823497136144392) (lf 130857387704518) (lf 130857387704518))) (node (node (lf 95118293082253) (lf 136348502523915) (lf 7674593222366639472676) (lf 95118293082253)) (node (lf 90673421238059478307651596) (lf 1035940071326973976) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1712209) (lf 1026922976333430842) (lf 1712209) (lf 1712209)) (node (lf 15906676909) (lf 5903651732698609958920) (lf 15906676909) (lf 15906676909))) (node (node (lf 12013707411) (lf 1080958477629521964) (lf 12013707411) (lf 12013707411)) (node (lf 12416491669) (lf 8486403079600620503068) (lf 12416491669) (lf 12416491669)) (node (lf 999917328870719638) (lf 8634103157169387765832) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 7986798647) (lf 5682263784414951669772) (lf 7986798647) (lf 7986798647))) (node (node (lf 33537319477269) (lf 1035940071326973963) (lf 33537319477269) (lf 33537319477269)) (node (lf 8338874188302428700867) (lf 8855274919476792344620) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15101321423) (lf 1117018059967332436) (lf 15101321423) (lf 15101321423)) (node (lf 3326235) (lf 7674521155976508391444) (lf 3326235) (lf 3326235)))) (node (node (node (lf 2483200005) (lf 3490145) (lf 7453205266386399789082) (lf 2483200005)) (node (lf 127005875298467) (lf 1035913683047514136) (lf 127005875298467) (lf 127005875298467)) (node (lf 44535388921869) (lf 1035927976699134006) (lf 44535388921869) (lf 44535388921869)) (node (lf 7584129097) (lf 882793496149786656) (lf 7584129097) (lf 7584129097))) (node (node (lf 385031) (lf 123154362794008) (lf 7674638259462424887334) (lf 385031)) (node (lf 1433647) (lf 1117010363385823256) (lf 1433647) (lf 1433647)) (node (lf 132506252353743) (lf 8855446063959214129210) (lf 132506252353743) (lf 132506252353743)) (node (lf 16175194319) (lf 6493992579054663139336) (lf 16175194319) (lf 16175194319))) (node (node (lf 47830836387863) (lf 1080963975456096310) (lf 47830836387863) (lf 47830836387863)) (node (lf 101717107859607) (lf 1026906483659014172) (lf 101717107859607) (lf 101717107859607)) (node (lf 104576584825608357357895706) (lf 1117004865827668044) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1933532) (lf 6124994649384040972300) (lf 1933532) (lf 1933532))) (node (node (lf 990879889489084556) (lf 128651921014868) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 125907840311429) (lf 8412634126500250615852) (lf 125907840311429) (lf 125907840311429)) (node (lf 123710025212113) (lf 8634103164865969160278) (lf 123710025212113) (lf 123710025212113)) (node (lf 3260715) (lf 7453205263087864905748) (lf 3260715) (lf 3260715)))) (node (node (node (lf 319495) (lf 3539307) (lf 6494001599448057430048) (lf 319495)) (node (lf 401417) (lf 900819985864507416) (lf 401417) (lf 401417)) (node (lf 114912724033677) (lf 8412724203990356328502) (lf 114912724033677) (lf 114912724033677)) (node (lf 109412288167125515646877738) (lf 5460866824533992112136) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 1695903) (lf 918820095219302428) (lf 999900283755282474) (lf 1695903)) (node (lf 1958063) (lf 1080990361923141656) (lf 1958063) (lf 1958063)) (node (lf 8855446076609772716176) (lf 8412634141893413404744) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 132507191877809) (lf 8781397851398063046664) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1261025489527685140) (lf 1116994971498381370) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 102816283967642) (lf 8486511165991677591580) (lf 102816283967642) (lf 102816283967642)) (node (lf 6510321755) (lf 9150593979034708475980) (lf 6510321755) (lf 6510321755)) (node (lf 3211529) (lf 8191048000041778364428) (lf 3211529) (lf 3211529))) (node (node (lf 14966579355) (lf 1008926172358901850) (lf 14966579355) (lf 14966579355)) (node (lf 127008023060679) (lf 8634040091381441675308) (lf 127008023060679) (lf 127008023060679)) (node (lf 15369789635) (lf 8855464095949909688410) (lf 15369789635) (lf 15369789635)) (node (lf 3522875) (lf 6272586621870053474326) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 286731) (lf 3539277) (lf 7674593214670058078230) (lf 286731)) (node (lf 1335331) (lf 1035953267949748324) (lf 1335331) (lf 1335331)) (node (lf 110514274869385) (lf 9150620983040286703660) (lf 110514274869385) (lf 110514274869385)) (node (lf 125909249589412) (lf 9150621013826612281444) (lf 125909249589412) (lf 125909249589412))) (node (node (lf 1155211) (lf 3539321) (lf 7305793446681575456800) (lf 1155211)) (node (lf 8633913990596238000266) (lf 981894675969933336) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 7449731143) (lf 8486403096093294919738) (lf 7449731143) (lf 7449731143)) (node (lf 7584194605) (lf 5903633718300100444168) (lf 7584194605) (lf 7584194605))) (node (node (lf 14026940553) (lf 918828891312324652) (lf 1071965575314260038) (lf 14026940553)) (node (lf 1499315) (lf 7379535384781250838556) (lf 1499315) (lf 1499315)) (node (lf 12618104422856248672326) (lf 8265123239698251857992) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 111830139851395718072385586) (lf 7674728314962298044424) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 6862900449933387776138) (lf 1080973869248479243) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 4765294659) (lf 8633895976193365557292) (lf 4765294659) (lf 4765294659)) (node (lf 53332690034719) (lf 1035947767908483156) (lf 53332690034719) (lf 53332690034719)) (node (lf 3211543) (lf 882806691430170636) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1597579) (lf 3440987) (lf 7674728322658879438870) (lf 1597579)) (node (lf 11611185315) (lf 1117021359777448042) (lf 11611185315) (lf 11611185315)) (node (lf 120410416455883) (lf 8633977046484216512566) (lf 120410416455883) (lf 120410416455883)) (node (lf 1071983720075411622) (lf 747680009770287126) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 112710479093893) (lf 100064618266648) (lf 828755800930730020) (lf 112710479093893)) (node (lf 97318390292621) (lf 117653516222488) (lf 97318390292621) (lf 97318390292621)) (node (lf 62127843418185) (lf 8043744288718243676218) (lf 62127843418185) (lf 62127843418185)) (node (lf 62129856929895) (lf 7453178234893030866952) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 14161207443) (lf 900819990092513334) (lf 14161207443) (lf 14161207443)) (node (lf 11946721428) (lf 918820091528314908) (lf 11946721428) (lf 11946721428)) (node (lf 16711950537) (lf 8855473093253559795784) (lf 16711950537) (lf 16711950537)) (node (lf 2039992) (lf 6272559594774731063308) (lf 2039992) (lf 2039992))) (node (node (lf 88521223397525) (lf 1080976070084001868) (lf 88521223397525) (lf 88521223397525)) (node (lf 46734412161093) (lf 7896107278036934131756) (lf 46734412161093) (lf 46734412161093)) (node (lf 14967070927) (lf 1080992560946430036) (lf 14967070927) (lf 14967070927)) (node (lf 3473693) (lf 6272586620770541846548) (lf 3473693) (lf 3473693)))) (node (node (node (lf 11074084997) (lf 3391845) (lf 828753601236353050) (lf 11074084997)) (node (lf 1035927981061849222) (lf 837764092583575576) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 44535388872717) (lf 8043744286519220420662) (lf 44535388872717) (lf 44535388872717)) (node (lf 827465) (lf 792723702625468452) (lf 827465) (lf 827465))) (node (node (lf 1187979) (lf 126452897726488) (lf 7453367402570055188518) (lf 1187979)) (node (lf 3154468903) (lf 1080983764853276696) (lf 3154468903) (lf 3154468903)) (node (lf 132506252353741) (lf 8855464078357723643962) (lf 132506252353741) (lf 132506252353741)) (node (lf 16040943791) (lf 7453223270889304653832) (lf 16040943791) (lf 16040943791))) (node (node (lf 84023517546408279781031942) (lf 918836587893719098) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 828762948696850582) (lf 1116978477548601372) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 122610379350219) (lf 8855401037858544992332) (lf 122610379350219) (lf 122610379350219)) (node (lf 3187075) (lf 7231799293808627335180) (lf 3187075) (lf 3187075))) (node (node (lf 2214846491) (lf 136348502523988) (lf 2214846491) (lf 2214846491)) (node (lf 1026930679425286276) (lf 9150503889449974857772) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 15101305041) (lf 8855473100950141190230) (lf 15101305041) (lf 15101305041)) (node (lf 3391789) (lf 6494019607249497178132) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1368199) (lf 3342703) (lf 8191102054232423186464) (lf 1368199)) (node (lf 58827831894059) (lf 1080963973643681816) (lf 58827831894059) (lf 58827831894059)) (node (lf 130305886822541) (lf 8486529194683838267446) (lf 130305886822541) (lf 130305886822541)) (node (lf 131407411962059) (lf 6124949611188743929864) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 1140957193) (lf 1008892087498440732) (lf 882806693846089776) (lf 1140957193)) (node (lf 3288702993) (lf 1117024657037197336) (lf 3288702993) (lf 3288702993)) (node (lf 6107619411) (lf 9150503904843137646664) (lf 6107619411) (lf 6107619411)) (node (lf 1085498367919390896) (lf 7305676339897124077576) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 1269787) (lf 109960491597896) (lf 1269787) (lf 1269787)) (node (lf 499757) (lf 8486529180390187106332) (lf 499757) (lf 499757)) (node (lf 6510321749) (lf 9150611993433217990732) (lf 6510321749) (lf 6510321749)) (node (lf 3178765) (lf 6493974566855176880140) (lf 3178765) (lf 3178765))) (node (node (lf 1318945) (lf 1035947767908483083) (lf 1318945) (lf 1318945)) (node (lf 8486466154191170060422) (lf 8412697176895033917484) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15504007331) (lf 9150621008329054142554) (lf 15504007331) (lf 15504007331)) (node (lf 3440961) (lf 6272613643467817746454) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3342673) (lf 828759098526138390) (lf 77978150488493595035746308)) (node (lf 11208532131) (lf 1117018060974129252) (lf 11208532131) (lf 11208532131)) (node (lf 14027399365) (lf 7379535399074901999670) (lf 14027399365) (lf 14027399365)) (node (lf 7449927751) (lf 8855491124144743727206) (lf 7449927751) (lf 7449927751))) (node (node (lf 1155085) (lf 3391869) (lf 7674737335355692335136) (lf 1155085)) (node (lf 33538393350187) (lf 1053952271081603096) (lf 33538393350187) (lf 33538393350187)) (node (lf 14966989007) (lf 918836584202731578) (lf 14966989007) (lf 14966989007)) (node (lf 16175177963) (lf 6493929528659879837704) (lf 16175177963) (lf 16175177963))) (node (node (lf 7674638256168252833928) (lf 981879285827190828) (lf 8781587035567761784900) (lf 7674638256168252833928)) (node (lf 12550856883) (lf 8855274910680699322396) (lf 12550856883) (lf 12550856883)) (node (lf 14430134471) (lf 8855419050058031251528) (lf 14430134471) (lf 14430134471)) (node (lf 15168323762) (lf 7674737322161552801800) (lf 15168323762) (lf 15168323762))) (node (node (lf 8043618172539877081226) (lf 112159246417996) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 13624713411) (lf 7527109346167288709164) (lf 13624713411) (lf 13624713411)) (node (lf 12913153249393756454942) (lf 1026943867054456916) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3408153) (lf 7305793435686459179020) (lf 3408153) (lf 3408153)))) (node (node (node (lf 7158066364012550996100) (lf 3211615) (lf 8781587010278994346006) (lf 7158066364012550996100)) (node (lf 15369347237) (lf 819740897712504856) (lf 15369347237) (lf 15369347237)) (node (lf 129207314768067) (lf 8265060179407863906358) (lf 129207314768067) (lf 129207314768067)) (node (lf 843877) (lf 909809595953266710) (lf 843877) (lf 843877))) (node (node (lf 7527046280383705464964) (lf 109960491499544) (lf 7305793448880598712356) (lf 7527046280383705464964)) (node (lf 130304007577765) (lf 128649974677528) (lf 130304007577765) (lf 130304007577765)) (node (lf 101553310987325458780586000) (lf 8265123232001670463546) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 13503516619794991923246) (lf 828750301493461000) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1220629) (lf 981884783385329718) (lf 1220629) (lf 1220629)) (node (lf 1396146124410372118) (lf 8412634117704157593628) (lf 1396146124410372118) (lf 1396146124410372118)) (node (lf 16644751560) (lf 9150666034429723279432) (lf 16644751560) (lf 16644751560)) (node (lf 1007725) (lf 7305577262904345001996) (lf 1007725) (lf 1007725))) (node (node (lf 121506572230805) (lf 119855827861588) (lf 121506572230805) (lf 121506572230805)) (node (lf 46734412128261) (lf 8486403088396713525292) (lf 46734412128261) (lf 46734412128261)) (node (lf 8265145767599913156766) (lf 8412697199984778100822) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3244321) (lf 7674539170375017906196) (lf 3244321) (lf 3244321)))) (node (node (node (lf 13221601413) (lf 3539301) (lf 7453277323980437848090) (lf 13221601413)) (node (lf 2617548809) (lf 963864884028997656) (lf 2617548809) (lf 2617548809)) (node (lf 100344827939107644646129676) (lf 8855401025763917086774) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 991305) (lf 909818392448942118) (lf 991305) (lf 991305))) (node (node (lf 1695889) (lf 128652189450264) (lf 8191246172719034187814) (lf 1695889)) (node (lf 11879702695) (lf 1053965465221333016) (lf 11879702695) (lf 11879702695)) (node (lf 123709085524113) (lf 9150620990736868098106) (lf 123709085524113) (lf 123709085524113)) (node (lf 1974385) (lf 6272640657369000624136) (lf 1974385) (lf 1974385))) (node (node (lf 963870385950048390) (lf 981886982677020730) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 32439015923739) (lf 8855401011470265925660) (lf 32439015923739) (lf 32439015923739)) (node (lf 122610245001371) (lf 8486484170782192386124) (lf 122610245001371) (lf 122610245001371)) (node (lf 3293443) (lf 6051225687487578062860) (lf 3293443) (lf 3293443))) (node (node (lf 6375596059) (lf 1008923973335646294) (lf 6375596059) (lf 6375596059)) (node (lf 56630687899719) (lf 1026915279752036396) (lf 56630687899719) (lf 56630687899719)) (node (lf 1013431976714698912) (lf 9150666042126304673878) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3408183) (lf 7305793440084505690132) (lf 3408183) (lf 3408183)))) (node (node (node (lf 4899151881) (lf 3539313) (lf 8191120068630932701216) (lf 4899151881)) (node (lf 90068884532267570048622602) (lf 102260219002904) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 8707854109071898132620) (lf 8634112154473037873206) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1071986469458690250) (lf 7453115184498247565320) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 2214731785) (lf 1035913685262712860) (lf 7305793455477668479024) (lf 2214731785)) (node (lf 925745) (lf 8264916049926136627228) (lf 925745) (lf 925745)) (node (lf 14698569923) (lf 1026930672914825288) (lf 14698569923) (lf 14698569923)) (node (lf 958563) (lf 7305703361494888349704) (lf 958563) (lf 958563))) (node (node (lf 85231410240267290920763402) (lf 1008916276754251848) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1532079) (lf 8634112140179386712092) (lf 1532079) (lf 1532079)) (node (lf 6241820701) (lf 8855491109851092566092) (lf 6241820701) (lf 6241820701)) (node (lf 3293453) (lf 7453205258689818394636) (lf 3293453) (lf 3293453))) (node (node (lf 6509830173) (lf 1080983766396960858) (lf 6509830173) (lf 6509830173)) (node (lf 44535120453701) (lf 9150566939844758159404) (lf 44535120453701) (lf 44535120453701)) (node (lf 1876069) (lf 8486529217773582450784) (lf 1876069) (lf 1876069)) (node (lf 3547567) (lf 7453205264187376533526) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1335429) (lf 3473749) (lf 7674638250666331865110) (lf 1335429)) (node (lf 11476983971) (lf 1080990363466727526) (lf 11476983971) (lf 11476983971)) (node (lf 936859236700815496) (lf 9150422830154240180278) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 131407143526599) (lf 720650715424620552) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 81000834017446539126980612) (lf 3506557) (lf 8781587015776552484896) (lf 81000834017446539126980612)) (node (lf 33538124898317) (lf 963882476215304216) (lf 33538124898317) (lf 33538124898317)) (node (lf 16040714443) (lf 8855355991966666555450) (lf 16040714443) (lf 16040714443)) (node (lf 16175177957) (lf 7453160220494521352200) (lf 16175177957) (lf 16175177957))) (node (node (lf 1812127763) (lf 1026915282369413164) (lf 8781587036667273412678) (lf 1812127763)) (node (lf 12550824083) (lf 7896107269240841109532) (lf 12550824083) (lf 12550824083)) (node (lf 14430036119) (lf 8634085142770878251080) (lf 14430036119) (lf 14430036119)) (node (lf 8121147495) (lf 8191264170624869285896) (lf 8121147495) (lf 8121147495))) (node (node (lf 33537319477275) (lf 981896878281670732) (lf 33537319477275) (lf 33537319477275)) (node (lf 14161600707) (lf 8264979109117012951084) (lf 14161600707) (lf 14161600707)) (node (lf 123710025195727) (lf 1117015860944044116) (lf 123710025195727) (lf 123710025195727)) (node (lf 3162395) (lf 8781559983183671934988) (lf 3162395) (lf 3162395)))) (node (node (node (lf 2483101701) (lf 3342687) (lf 6493974574551758274586) (lf 2483101701)) (node (lf 1368103) (lf 85767544340504) (lf 1368103) (lf 1368103)) (node (lf 8634058123378647646346) (lf 8855355989767643299894) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 8121016393) (lf 792721503199559712) (lf 8121016393) (lf 8121016393))) (node (node (lf 253969) (lf 9328820248) (lf 7453250308979743342630) (lf 253969)) (node (lf 1062946280693907620) (lf 1008923970718318616) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 123709085573325) (lf 9150566947541339553850) (lf 123709085573325) (lf 123709085573325)) (node (lf 132507192090799) (lf 7674566185375712411656) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 10537312403) (lf 1035927979182309430) (lf 10537312403) (lf 10537312403)) (node (lf 1396180759362191382) (lf 9150503880653881835548) (lf 1396180759362191382) (lf 1396180759362191382)) (node (lf 51133398212635) (lf 1026932871938080844) (lf 51133398212635) (lf 51133398212635)) (node (lf 892989) (lf 8781316788803793485836) (lf 892989) (lf 892989))) (node (node (lf 121506840682637) (lf 125353386082388) (lf 121506840682637) (lf 121506840682637)) (node (lf 125907840311491) (lf 918828887621337132) (lf 125907840311491) (lf 125907840311491)) (node (lf 1585320401457348640) (lf 9150566962934502342742) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 3309863) (lf 6493974571253223391252) (lf 3309863) (lf 3309863)))) (node (node (node (lf 7231862348606289805445) (lf 3391851) (lf 8191264180520473935898) (lf 7231862348606289805445)) (node (lf 319497) (lf 1035922479140667416) (lf 319497) (lf 319497)) (node (lf 121509793849541) (lf 8486484158687564480566) (lf 121509793849541) (lf 121509793849541)) (node (lf 61030076604459) (lf 909823889604427824) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1302663) (lf 136348770959384) (lf 828759099868315690) (lf 1302663)) (node (lf 1433771) (lf 1053967664244621336) (lf 1433771) (lf 1433771)) (node (lf 8265082710607389065360) (lf 918844280784126024) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 7583965233) (lf 7305658325498614562824) (lf 7583965233) (lf 7583965233))) (node (node (lf 13745439023113) (lf 1035930178205564986) (lf 13745439023113) (lf 13745439023113)) (node (lf 94905178115550791936065562) (lf 8486484144393913319452) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 999920078253801626) (lf 8412724216084984234060) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3514795) (lf 7231817308207136849932) (lf 3514795) (lf 3514795))) (node (node (lf 1319071) (lf 1080981567373705302) (lf 1319071) (lf 1319071)) (node (lf 98531217821735768226848774) (lf 1116987273641623596) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 7181492323) (lf 8855446081551400173658) (lf 7181492323) (lf 7181492323)) (node (lf 3391803) (lf 8191246162823429537812) (lf 3391803) (lf 3391803)))) (node (node (node (lf 900799099506311300) (lf 3506547) (lf 7674638256163890004000) (lf 900799099506311300)) (node (lf 102815948431523) (lf 1026922976333217816) (lf 102815948431523) (lf 102815948431523)) (node (lf 5436465227) (lf 9150639002936354357302) (lf 5436465227) (lf 5436465227)) (node (lf 1071985919098699946) (lf 6124985639985762959368) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 5436088337) (lf 1080949681536499740) (lf 8781541988576371720240) (lf 5436088337)) (node (lf 97318457409680) (lf 8855211860285916020764) (lf 97318457409680) (lf 97318457409680)) (node (lf 12544308438262509879364) (lf 1117002666804412488) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 974931) (lf 882806691161735176) (lf 974931) (lf 974931))) (node (node (lf 87421711769747) (lf 1026930672914726923) (lf 87421711769747) (lf 87421711769747)) (node (lf 102266796621982) (lf 9150638988642703196188) (lf 102266796621982) (lf 102266796621982)) (node (lf 14832853149) (lf 1008923970718318676) (lf 14832853149) (lf 14832853149)) (node (lf 3244303) (lf 7305658327697637818380) (lf 3244303) (lf 3244303))) (node (node (lf 123705863954589) (lf 1026943869403299936) (lf 123705863954589) (lf 123705863954589)) (node (lf 44535120453641) (lf 8855446056262632734764) (lf 44535120453641) (lf 44535120453641)) (node (lf 6778560549) (lf 8634112177562782056544) (lf 6778560549) (lf 6778560549)) (node (lf 3227975) (lf 6272631657866327261206) (lf 3227975) (lf 3227975)))))) (node (node (node (node (node (lf 286725) (lf 3342667) (lf 828753600967917590) (lf 286725)) (node (lf 1008894837821505680) (lf 1117015861950873696) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 5436416009) (lf 9150611975841031946284) (lf 5436416009) (lf 5436416009)) (node (lf 130307497435301) (lf 9150666047623862812768) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 221195) (lf 3424633) (lf 909828290536620064) (lf 221195)) (node (lf 6862972516324592599178) (lf 918844280247222296) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 6375989323) (lf 8043681238323460374586) (lf 6375989323) (lf 6375989323)) (node (lf 7315742765) (lf 7453151213295266594824) (lf 7315742765) (lf 7315742765))) (node (node (lf 14026940557) (lf 837764098019508268) (lf 936856486981271620) (lf 14026940557)) (node (lf 131953275011216) (lf 8633895967397272535068) (lf 131953275011216) (lf 131953275011216)) (node (lf 1761367) (lf 8634040106774604464200) (lf 1761367) (lf 1761367)) (node (lf 811091) (lf 1071957875511640072) (lf 811091) (lf 811091))) (node (node (lf 120409073885339) (lf 1053952273028038728) (lf 120409073885339) (lf 120409073885339)) (node (lf 21475229728) (lf 8043600165833586163756) (lf 21475229728) (lf 21475229728)) (node (lf 1826911) (lf 1117010363385823316) (lf 1826911) (lf 1826911)) (node (lf 3195157) (lf 828759097855049740) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1597575) (lf 3424599) (lf 999900282413105174) (lf 1597575)) (node (lf 8338730055520019054755) (lf 1080992562489983082) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 99740291233317385855918090) (lf 8265042165009354391606) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 130857387704486) (lf 720657312494387220) (lf 130857387704486) (lf 130857387704486))) (node (node (lf 112710479126669) (lf 85770966892568) (lf 8191102056431446442020) (lf 112710479126669)) (node (lf 90673421238057828838834188) (lf 1053954470104891416) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 53331750412365) (lf 1035930175722389562) (lf 53331750412365) (lf 53331750412365)) (node (lf 15906480301) (lf 6125012661583527231496) (lf 15906480301) (lf 15906480301))) (node (node (lf 14161191059) (lf 1080958477897957420) (lf 14161191059) (lf 14161191059)) (node (lf 12349489316) (lf 8633977032190565351452) (lf 12349489316) (lf 12349489316)) (node (lf 15101255881) (lf 8855464086054305038408) (lf 15101255881) (lf 15101255881)) (node (lf 7986667575) (lf 5903624713299868942348) (lf 7986667575) (lf 7986667575))) (node (node (lf 85837127663781805736280084) (lf 1053954472051294284) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1613893) (lf 9150422824656682041388) (lf 1613893) (lf 1613893)) (node (lf 15101321375) (lf 1053968763756265556) (lf 15101321375) (lf 15101321375)) (node (lf 3375389) (lf 5903651739295679725588) (lf 3375389) (lf 3375389)))) (node (node (node (lf 4630683653) (lf 3514795) (lf 7674566195271317061658) (lf 4630683653)) (node (lf 127005875364007) (lf 1053928081825431576) (lf 127005875364007) (lf 127005875364007)) (node (lf 59928551710789) (lf 1053942375477051446) (lf 59928551710789) (lf 59928551710789)) (node (lf 925797) (lf 891800695404544032) (lf 925797) (lf 925797))) (node (node (lf 385055) (lf 123154631229464) (lf 8191147093527231856678) (lf 385055)) (node (lf 3288719403) (lf 1026940568519524376) (lf 3288719403) (lf 3288719403)) (node (lf 123709085556937) (lf 9150593969139103825978) (lf 123709085556937) (lf 123709085556937)) (node (lf 16175194287) (lf 828752500516749320) (lf 16175194287) (lf 16175194287))) (node (node (lf 47832447000599) (lf 1116992772206690358) (lf 47832447000599) (lf 47832447000599)) (node (lf 12282388647) (lf 1035913683047972892) (lf 12282388647) (lf 12282388647)) (node (lf 104576584816600607743361050) (lf 8043744298613848326220) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 1958111) (lf 6272568601973985820684) (lf 1958111) (lf 1958111))) (node (node (lf 990878240020267148) (lf 128652189450324) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1026932878649893058) (lf 8486421102795223040044) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 15101321425) (lf 8855464093750886432854) (lf 15101321425) (lf 15101321425)) (node (lf 3309867) (lf 7674566191972782178324) (lf 3309867) (lf 3309867)))) (node (node (node (lf 581639) (lf 3244399) (lf 828753601639006240) (lf 581639)) (node (lf 1400875) (lf 981884780365135896) (lf 1400875) (lf 1400875)) (node (lf 121510062301325) (lf 8634085132875273601078) (lf 121510062301325) (lf 121510062301325)) (node (lf 131407546245323) (lf 5534653800828964536328) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 1695919) (lf 85771235786780) (lf 7453367404769078444074) (lf 1695919)) (node (lf 1450033) (lf 1117019159478976536) (lf 1450033) (lf 1450033)) (node (lf 1728595) (lf 8486421118188385828936) (lf 1728595) (lf 1728595)) (node (lf 132507057660081) (lf 6494019600652427411464) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1261021641035644936) (lf 918844284206678088) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 499771) (lf 8634085118581622439964) (lf 499771) (lf 499771)) (node (lf 6241869909) (lf 8486529206778466173004) (lf 6241869909) (lf 6241869909)) (node (lf 3227913) (lf 6051252709085342334988) (lf 3227913) (lf 3227913))) (node (node (lf 1302679) (lf 1008926172627337306) (lf 1302679) (lf 1302679)) (node (lf 127008023044291) (lf 8855401020266358947884) (lf 127008023044291) (lf 127008023044291)) (node (lf 15369789603) (lf 9150612001129799385178) (lf 15369789603) (lf 15369789603)) (node (lf 3350935) (lf 7453178242589612261398) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 286739) (lf 3178833) (lf 6494019608349008805910) (lf 286739)) (node (lf 2617548835) (lf 1053967666459263076) (lf 2617548835) (lf 2617548835)) (node (lf 14027399367) (lf 8855491092258906521644) (lf 14027399367) (lf 14027399367)) (node (lf 1062975421309026468) (lf 8855491123045232099428) (lf 1062975421309026468) (lf 1062975421309026468))) (node (node (lf 1269899) (lf 3187075) (lf 7453367399271520305184) (lf 1269899)) (node (lf 8633913991695749628042) (lf 1008916274136809496) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 7449862223) (lf 8633977048683239768122) (lf 7449862223) (lf 7449862223)) (node (lf 7315693645) (lf 6051207670890045292552) (lf 7315693645) (lf 7315693645))) (node (node (lf 11879587985) (lf 94567060373548) (lf 936859785516154954) (lf 11879587985)) (node (lf 1532083) (lf 7527109337371195686940) (lf 1532083) (lf 1532083)) (node (lf 12618104422856248672278) (lf 8412697192288196706376) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 1859795) (lf 8191237149027105013768) (lf 1859795) (lf 1859795))) (node (node (lf 8043492070650799079562) (lf 1080973871060746312) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 5033730115) (lf 8855256905078282829868) (lf 5033730115) (lf 5033730115)) (node (lf 53332690001999) (lf 1053962166686400596) (lf 53332690001999) (lf 53332690001999)) (node (lf 3227927) (lf 909828289194442764) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1335443) (lf 3473755) (lf 7674737329858134196246) (lf 1335443)) (node (lf 125905692565667) (lf 1117024658043895920) (lf 125905692565667) (lf 125905692565667)) (node (lf 120410282221763) (lf 8855337975369133785142) (lf 120410282221763) (lf 120410282221763)) (node (lf 7584145509) (lf 792716005641420822) (lf 7584145509) (lf 7584145509))) (node (node (lf 112711552966797) (lf 102263641554968) (lf 7453250307880231714852) (lf 112711552966797)) (node (lf 95119232770189) (lf 119852807913496) (lf 95119232770189) (lf 95119232770189)) (node (lf 62128917192781) (lf 8265105217603160948794) (lf 62128917192781) (lf 62128917192781)) (node (lf 110620845065368920025317422) (lf 6051252706886319079432) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 12013756563) (lf 918834388602028086) (lf 12013756563) (lf 12013756563)) (node (lf 12349374612) (lf 7896125283639350624284) (lf 12349374612) (lf 12349374612)) (node (lf 136354475983048) (lf 9150620998433449492552) (lf 136354475983048) (lf 136354475983048)) (node (lf 1007723) (lf 6493920523659648335884) (lf 1007723) (lf 1007723))) (node (node (lf 88521223397517) (lf 1117004866834595916) (lf 88521223397517) (lf 88521223397517)) (node (lf 55530505183301) (lf 8043681230626878980140) (lf 55530505183301) (lf 55530505183301)) (node (lf 14967070879) (lf 1117021358502264916) (lf 14967070879) (lf 14967070879)) (node (lf 3490077) (lf 7231817312605183361044) (lf 3490077) (lf 3490077)))) (node (node (node (lf 13221568645) (lf 3424613) (lf 7453232287984164061210) (lf 13221568645)) (node (lf 1035927981531652230) (lf 900814488306286616) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 59928551661581) (lf 8412679167994082541622) (lf 59928551661581) (lf 59928551661581)) (node (lf 8121098313) (lf 792724801734443046) (lf 8121098313) (lf 8121098313))) (node (node (lf 1187975) (lf 126450682494987) (lf 7674728331454972461094) (lf 1187975)) (node (lf 7449468971) (lf 1117012562409111576) (lf 7449468971) (lf 7449468971)) (node (lf 123709085556881) (lf 9150611983537613340730) (lf 123709085556881) (lf 123709085556881)) (node (lf 16040911055) (lf 7674584199774221926408) (lf 16040911055) (lf 16040911055))) (node (node (lf 118209782145171) (lf 102263910203450) (lf 118209782145171) (lf 118209782145171)) (node (lf 16711622839) (lf 8043744272225569259548) (lf 16711622839) (lf 16711622839)) (node (lf 122610379350171) (lf 9150548943038434689100) (lf 122610379350171) (lf 122610379350171)) (node (lf 3195139) (lf 7453160222693544607756) (lf 3195139) (lf 3195139))) (node (node (lf 2214846487) (lf 136348770959444) (lf 2214846487) (lf 2214846487)) (node (lf 1026932878448541828) (lf 963864884029325356) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 15101304993) (lf 9150621006130030886998) (lf 15101304993) (lf 15101304993)) (node (lf 3457325) (lf 7453250299084138692628) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1630343) (lf 3408241) (lf 828755800662294560) (lf 1630343)) (node (lf 58827831861283) (lf 1116992771199516696) (lf 58827831861283) (lf 58827831861283)) (node (lf 8707854109071898132676) (lf 8634103147273783115830) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 131407411962027) (lf 6493884492663606050824) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 2214731789) (lf 1008892087766876188) (lf 909828291610361904) (lf 2214731789)) (node (lf 7583703085) (lf 6862963500321660567580) (lf 7583703085) (lf 7583703085)) (node (lf 14698602707) (lf 963880277192114248) (lf 14698602707) (lf 14698602707)) (node (lf 132507124760752) (lf 7453250292487068925960) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 50031738724379) (lf 963880280480464968) (lf 50031738724379) (lf 50031738724379)) (node (lf 499741) (lf 8634103132980131954716) (lf 499741) (lf 499741)) (node (lf 6510321741) (lf 8634112166567665778764) (lf 6510321741) (lf 6510321741)) (node (lf 3195149) (lf 828750301761896460) (lf 3195149) (lf 3195149))) (node (node (lf 2214846489) (lf 1035947770391609434) (lf 2214846489) (lf 2214846489)) (node (lf 8486466157489772093574) (lf 8486484153190006341676) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 15772442819) (lf 8855491117547673960538) (lf 15772442819) (lf 15772442819)) (node (lf 3473729) (lf 6493974572352735019030) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 1106053) (lf 3375445) (lf 7231916392896497319958) (lf 1106053)) (node (lf 11476967587) (lf 1117018061242564708) (lf 11476967587) (lf 11476967587)) (node (lf 114912455598217) (lf 8264979114614571089974) (lf 114912455598217) (lf 114912455598217)) (node (lf 7449927719) (lf 9150639029324633423974) (lf 7449927719) (lf 7449927719))) (node (node (lf 42334217805837) (lf 3416479) (lf 7674755349754201849888) (lf 42334217805837)) (node (lf 26941055131661) (lf 1080973869248479256) (lf 26941055131661) (lf 26941055131661)) (node (lf 16040730831) (lf 8265060181606887161914) (lf 16040730831) (lf 16040730831)) (node (lf 15906726117) (lf 828744803935240200) (lf 15906726117) (lf 15906726117))) (node (node (lf 1204243) (lf 981879286095626284) (lf 7674755370644922777670) (lf 1204243)) (node (lf 12282388643) (lf 9150422815860589019164) (lf 12282388643) (lf 12282388643)) (node (lf 14430134423) (lf 9150566955237920948296) (lf 14430134423) (lf 14430134423)) (node (lf 991349) (lf 8191246156226359771144) (lf 991349) (lf 991349))) (node (node (lf 1286173) (lf 112159514853452) (lf 1286173) (lf 1286173)) (node (lf 14161584323) (lf 837764094328520748) (lf 14161584323) (lf 14161584323)) (node (lf 12913153249393488019486) (lf 1035951066443415636) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3424537) (lf 7674737324360576057356) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1089541) (lf 3244383) (lf 6051252716781923729434) (lf 1089541)) (node (lf 125905692565637) (lf 837755296490422296) (lf 125905692565637) (lf 125905692565637)) (node (lf 8043708269824413548682) (lf 8412634131997808754742) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 8121098343) (lf 891797396467007514) (lf 8121098343) (lf 8121098343))) (node (node (lf 7527046286980976582794) (lf 112159246352408) (lf 7674728330355460833316) (lf 7527046286980976582794)) (node (lf 130304007577741) (lf 131948912214040) (lf 130304007577741) (lf 130304007577741)) (node (lf 101553901283135817486237712) (lf 8486484160886587736122) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 132507192090855) (lf 7231844327605877866504) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 46731190542357) (lf 1008906381149601846) (lf 46731190542357) (lf 46731190542357)) (node (lf 1396180759362289702) (lf 8486421093999130017820) (lf 1396180759362289702) (lf 1396180759362289702)) (node (lf 136354475983048) (lf 963882476215369804) (lf 136354475983048) (lf 136354475983048)) (node (lf 1007709) (lf 7453151215494289850380) (lf 1007709) (lf 1007709))) (node (node (lf 121506572230797) (lf 119856096297044) (lf 121506572230797) (lf 121506572230797)) (node (lf 97926681079912863791333380) (lf 8633977040986658373676) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1843297) (lf 8486484176279750525014) (lf 1843297) (lf 1843297)) (node (lf 3277089) (lf 6051252713483388846100) (lf 3277089) (lf 3277089)))) (node (node (node (lf 11074183301) (lf 3228009) (lf 891813891624452122) (lf 11074183301)) (node (lf 319525) (lf 981879282806915096) (lf 319525) (lf 319525)) (node (lf 114912724082885) (lf 9150548930943806783542) (lf 114912724082885) (lf 114912724082885)) (node (lf 13282196226605658701896) (lf 792727000757698602) (lf 13282196226605658701896) (lf 13282196226605658701896))) (node (node (lf 1302667) (lf 131950455947288) (lf 7674755353052736733222) (lf 1302667)) (node (lf 1450159) (lf 1080987063388209176) (lf 1450159) (lf 1450159)) (node (lf 132505178546321) (lf 8855491099955487916090) (lf 132505178546321) (lf 132505178546321)) (node (lf 7584211025) (lf 6494001586253917896712) (lf 7584211025) (lf 7584211025))) (node (node (lf 963870386419851398) (lf 1008908580441292858) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 11585104750433446281258) (lf 9150548916650155622428) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 120410684874907) (lf 8634058123372137234508) (lf 120410684874907) (lf 120410684874907)) (node (lf 3318163) (lf 6125012663782550487052) (lf 3318163) (lf 3318163))) (node (node (lf 6375596055) (lf 1035945571099918422) (lf 6375596055) (lf 6375596055)) (node (lf 98530627489893313900199942) (lf 1035922479140995116) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1859683) (lf 8412724223781565628506) (lf 1859683) (lf 1859683)) (node (lf 3424567) (lf 7453367392674450538516) (lf 3424567) (lf 3424567)))) (node (node (node (lf 79791760533807327459983364) (lf 3359091) (lf 7231916398394055458848) (lf 79791760533807327459983364)) (node (lf 90068884532267569981440010) (lf 963872580610506776) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 8707854107422429315212) (lf 8855473083357955145782) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1071986469458690218) (lf 7674476113383164837896) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 3288473609) (lf 1035913683047514123) (lf 7453367408067613327408) (lf 3288473609)) (node (lf 7583703057) (lf 8412490002516081475612) (lf 7583703057) (lf 7583703057)) (node (lf 14698569875) (lf 1035937872303784008) (lf 14698569875) (lf 14698569875)) (node (lf 958547) (lf 7453277314084833198088) (lf 958547) (lf 958547))) (node (node (lf 85232590831888008332066826) (lf 1008916277022687304) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1532063) (lf 8855473069064303984668) (lf 1532063) (lf 1532063)) (node (lf 6241755165) (lf 9150639015030982262860) (lf 6241755165) (lf 6241755165)) (node (lf 3326221) (lf 7674566187574735667212) (lf 3326221) (lf 3326221))) (node (node (lf 2214797329) (lf 1080983766665396314) (lf 2214797329) (lf 2214797329)) (node (lf 4899528773) (lf 8412724198492798189612) (lf 4899528773) (lf 4899528773)) (node (lf 7315693667) (lf 8634103170363527299168) (lf 7315693667) (lf 7315693667)) (node (lf 3178821) (lf 7674566193072293806102) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1597573) (lf 3490133) (lf 8781442895090918227990) (lf 1597573)) (node (lf 12013854883) (lf 1080990361923141643) (lf 12013854883) (lf 12013854883)) (node (lf 1663051) (lf 7527172402059630149686) (lf 1663051) (lf 1663051)) (node (lf 131407143526567) (lf 792708309060026376) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 81000834017453136398098442) (lf 3539325) (lf 6494001601647080685604) (lf 81000834017453136398098442)) (node (lf 59926403964941) (lf 981896874993221656) (lf 59926403964941) (lf 59926403964941)) (node (lf 14966972615) (lf 9150503897146556252218) (lf 14966972615) (lf 14966972615)) (node (lf 16175177933) (lf 7674521149379438624776) (lf 16175177933) (lf 16175177933))) (node (node (lf 5570256915) (lf 1035922479140667403) (lf 8191291228506517274698) (lf 5570256915)) (node (lf 12416606373) (lf 8043681221830785957916) (lf 12416606373) (lf 12416606373)) (node (lf 122609976631495) (lf 8855446071655795523656) (lf 122609976631495) (lf 122609976631495)) (node (lf 8121147479) (lf 8781559980984648679432) (lf 8121147479) (lf 8121147479))) (node (node (lf 15944730714125) (lf 1008918475777507404) (lf 15944730714125) (lf 15944730714125)) (node (lf 15235342531) (lf 8412553061706957799468) (lf 15235342531) (lf 15235342531)) (node (lf 15101321435) (lf 1035953265466703956) (lf 15101321435) (lf 15101321435)) (node (lf 3195163) (lf 6124994653782087483412) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1409392645) (lf 3375457) (lf 828750302701420570) (lf 1409392645)) (node (lf 3691307043) (lf 963856087935844376) (lf 3691307043) (lf 3691307043)) (node (lf 8634058124478159274122) (lf 9150503894947532996662) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 991335) (lf 792721503602212896) (lf 991335) (lf 991335))) (node (node (lf 385041) (lf 117656804573208) (lf 828759099599880230) (lf 385041)) (node (lf 1062946280693907596) (lf 1026938369496236056) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 132505178595533) (lf 8412724206189379584058) (lf 132505178595533) (lf 132505178595533)) (node (lf 16175194343) (lf 8191075019440519381000) (lf 16175194343) (lf 16175194343))) (node (node (lf 10537312389) (lf 1053942377423388726) (lf 10537312389) (lf 10537312389)) (node (lf 101717107957927) (lf 963856087936303132) (lf 101717107957927) (lf 101717107957927)) (node (lf 52232909840411) (lf 1035940071327039564) (lf 52232909840411) (lf 52232909840411)) (node (lf 761917) (lf 5682272791614206427148) (lf 761917) (lf 761917))) (node (node (lf 121506572181645) (lf 125353654517844) (lf 121506572181645) (lf 121506572181645)) (node (lf 125907840344261) (lf 7896125292435443646508) (lf 125907840344261) (lf 125907840344261)) (node (lf 1585320401457250336) (lf 8412724221582542372950) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3162411) (lf 828750302298767380) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1105927) (lf 3441003) (lf 8781559990880253329434) (lf 1105927)) (node (lf 3288637449) (lf 1053936877918584856) (lf 3288637449) (lf 3288637449)) (node (lf 130305886871693) (lf 8634058111277509328950) (lf 130305886871693) (lf 130305886871693)) (node (lf 109412288176133265261609034) (lf 936845487368699952) (lf 109412288176133265261609034) (lf 109412288176133265261609034))) (node (node (lf 1433735) (lf 774704907143184412) (lf 7305703380186586021930) (lf 1433735)) (node (lf 16040452267) (lf 1080989262411497496) (lf 16040452267) (lf 16040452267)) (node (lf 8855378520966094717072) (lf 7896125307828606435400) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 13577312605488510795824) (lf 7453232278088559411208) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 18143619768329) (lf 1053944576715079738) (lf 18143619768329) (lf 18143619768329)) (node (lf 12550824107) (lf 8855419025868775440412) (lf 12550824107) (lf 12550824107)) (node (lf 990912328639266970) (lf 8486511192379956658252) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3547567) (lf 7305604284502109274124) (lf 3547567) (lf 3547567))) (node (node (lf 14966595743) (lf 1080981567642140758) (lf 14966595743) (lf 14966595743)) (node (lf 98531217821735768159698950) (lf 8043744281021662281772) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7181459523) (lf 9150593986731289870426) (lf 7181459523) (lf 7181459523)) (node (lf 3440955) (lf 7674755343157132083220) (lf 3440955) (lf 3440955)))) (node (node (node (lf 109960357789828) (lf 3539315) (lf 8191147090228696973344) (lf 109960357789828)) (node (lf 129204227498147) (lf 1035930175722176536) (lf 129204227498147) (lf 129204227498147)) (node (lf 5436465223) (lf 9150666024534118629430) (lf 5436465223) (lf 5436465223)) (node (lf 1941613) (lf 6493920521460625080328) (lf 1941613) (lf 1941613))) (node (node (lf 5436219409) (lf 1080949681804935196) (lf 7674755358550294872112) (lf 5436219409)) (node (lf 131953275027628) (lf 9150359765465805717532) (lf 131953275027628) (lf 131953275027628)) (node (lf 12544308438262509879316) (lf 8043744296414825070664) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 974899) (lf 891813890416492552) (lf 974899) (lf 974899))) (node (node (lf 102815008792731) (lf 1026930675532202056) (lf 102815008792731) (lf 102815008792731)) (node (lf 4094042145) (lf 9150666010240467468316) (lf 4094042145) (lf 4094042145)) (node (lf 15101305037) (lf 1026938369496236116) (lf 15101305037) (lf 15101305037)) (node (lf 3260687) (lf 7453232280287582666764) (lf 3260687) (lf 3260687))) (node (node (lf 123705863938193) (lf 1035951068658057312) (lf 123705863938193) (lf 123705863938193)) (node (lf 4899528713) (lf 9150593961442522431532) (lf 4899528713) (lf 4899528713)) (node (lf 107598678076771388835266596) (lf 8855473106447699329120) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3260743) (lf 6493992586751244533782) (lf 3260743) (lf 3260743)))))) (node (node (node (node (node (lf 548869) (lf 3457357) (lf 7305658333195195957270) (lf 548869)) (node (lf 123156108132496) (lf 1117015862219309152) (lf 123156108132496) (lf 123156108132496)) (node (lf 114912455614661) (lf 8634112148975479734316) (lf 114912455614661) (lf 114912455614661)) (node (lf 129757741859012) (lf 8634112179761805312100) (lf 129757741859012) (lf 129757741859012))) (node (node (lf 352267) (lf 3449251) (lf 936849888300892192) (lf 352267)) (node (lf 8633859947400709554314) (lf 109956800512024) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 7449731147) (lf 8265042167208377647162) (lf 7449731147) (lf 7449731147)) (node (lf 7584194661) (lf 7674512142180183867400) (lf 7584194661) (lf 7584194661))) (node (node (lf 10805715081) (lf 900814492534374444) (lf 1071964475802632260) (lf 10805715081)) (node (lf 1466419) (lf 8855256896282189807644) (lf 1466419) (lf 1466419)) (node (lf 65427317907527) (lf 8855401035659521736776) (lf 65427317907527) (lf 65427317907527)) (node (lf 811059) (lf 7305793433487435923464) (lf 811059) (lf 811059))) (node (node (lf 120407194820755) (lf 1080973869248479239) (lf 120407194820755) (lf 120407194820755)) (node (lf 175925887369248) (lf 8264961094718503436332) (lf 175925887369248) (lf 175925887369248)) (node (lf 53332690034775) (lf 1008926169741606996) (lf 53332690034775) (lf 53332690034775)) (node (lf 3227925) (lf 7305703363693911605260) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1204363) (lf 3359067) (lf 1071957876451164182) (lf 1204363)) (node (lf 1351717) (lf 1080992562758418538) (lf 1351717) (lf 1351717)) (node (lf 99740291233317385788735498) (lf 8412616117599299239990) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 127008761233574) (lf 720658412006014998) (lf 127008761233574) (lf 127008761233574))) (node (node (lf 112711552868493) (lf 85771235328024) (lf 8781397866791225835556) (lf 112711552868493)) (node (lf 90673421238059478307602444) (lf 1080976068271767576) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 53331750412361) (lf 1080966172667183162) (lf 53331750412361) (lf 53331750412361)) (node (lf 8855504637150434525356) (lf 828747002958528520) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 10403111059) (lf 1116987274648551468) (lf 10403111059) (lf 10403111059)) (node (lf 12349489300) (lf 8855337961075482624028) (lf 12349489300) (lf 12349489300)) (node (lf 16711950551) (lf 9150611991234194735176) (lf 16711950551) (lf 16711950551)) (node (lf 2039929) (lf 6051198665889813790732) (lf 2039929) (lf 2039929))) (node (node (lf 85837127663781805736280076) (lf 1053954472319729740) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 46734412128323) (lf 7527172396562072010796) (lf 46734412128323) (lf 46734412128323)) (node (lf 14967070935) (lf 1080990361923141716) (lf 14967070935) (lf 14967070935)) (node (lf 3391773) (lf 6051225691885624573972) (lf 3391773) (lf 3391773)))) (node (node (node (lf 9463472261) (lf 3539297) (lf 8781370839695903424538) (lf 9463472261)) (node (lf 819750800901554310) (lf 1080949679992307736) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 42336231399437) (lf 1080963973643927606) (lf 42336231399437) (lf 42336231399437)) (node (lf 8121000009) (lf 909815093511405600) (lf 8121000009) (lf 8121000009))) (node (node (lf 647215) (lf 125353386082328) (lf 909828290939273254) (lf 647215)) (node (lf 3288719399) (lf 1035947767908483096) (lf 3288719399) (lf 3288719399)) (node (lf 132505178579145) (lf 8486529196882861523002) (lf 132505178579145) (lf 132505178579145)) (node (lf 16040943847) (lf 7231862342004387381256) (lf 16040943847) (lf 16040943847))) (node (node (lf 84022336846697872777953286) (lf 1116992772475125814) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12282388631) (lf 1053928081825890332) (lf 12282388631) (lf 12282388631)) (node (lf 104576584825607806998102042) (lf 8265105227498765598796) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 1949918) (lf 6493929530858903093260) (lf 1949918) (lf 1949918))) (node (node (lf 990879889489035404) (lf 131950455947348) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 918844288368394372) (lf 8633995055385167888428) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 15101321377) (lf 9150611998930776129622) (lf 15101321377) (lf 15101321377)) (node (lf 3326251) (lf 6494001592850987663380) (lf 3326251) (lf 3326251)))) (node (node (node (lf 1122439) (lf 3285391) (lf 7305658338692754096160) (lf 1122439)) (node (lf 32438747504683) (lf 1008906378532012056) (lf 32438747504683) (lf 32438747504683)) (node (lf 130306155323533) (lf 8855446061760190873654) (lf 130306155323533) (lf 130306155323533)) (node (lf 131407546245291) (lf 5682227753418909384712) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 7600842271574581133446) (lf 981870489734168604) (lf 8781541985277836836906) (lf 7600842271574581133446)) (node (lf 3288719405) (lf 1080992560946429976) (lf 3288719405) (lf 3288719405)) (node (lf 5839167571) (lf 8633995070778330677320) (lf 5839167571) (lf 5839167571)) (node (lf 132507124990160) (lf 828755799051681800) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 1261025489527685128) (lf 918844284475113544) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 4094124077) (lf 8855446047466539712540) (lf 4094124077) (lf 4094124077)) (node (lf 6241869901) (lf 8634103159368411021388) (lf 6241869901) (lf 6241869901)) (node (lf 3260681) (lf 6125039685380314759180) (lf 3260681) (lf 3260681))) (node (node (lf 14966579351) (lf 1026940571136852058) (lf 14966579351) (lf 14966579351)) (node (lf 7896134315035445444742) (lf 9150548925446248644652) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 15772475619) (lf 8634112174264247173210) (lf 15772475619) (lf 15772475619)) (node (lf 3375425) (lf 7674539171474529533974) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 548883) (lf 3211601) (lf 828755799991205910) (lf 548883)) (node (lf 2885984291) (lf 1080989263955099748) (lf 2885984291) (lf 2885984291)) (node (lf 114912455614601) (lf 9150638997438796218412) (lf 114912455614601) (lf 114912455614601)) (node (lf 129757741613220) (lf 9150639028225121796196) (lf 129757741613220) (lf 129757741613220))) (node (node (lf 1400971) (lf 3219847) (lf 7674728328156437577760) (lf 1400971)) (node (lf 1417261) (lf 1026930672914726936) (lf 1417261) (lf 1417261)) (node (lf 14027448523) (lf 8855337977568157040698) (lf 14027448523) (lf 14027448523)) (node (lf 7315693613) (lf 6124994647185017716744) (lf 7315693613) (lf 7315693613))) (node (node (lf 14027071633) (lf 94567328809004) (lf 1071967774337515594) (lf 14027071633)) (node (lf 1466531) (lf 837755298235498524) (lf 1466531) (lf 1466531)) (node (lf 12618104419007622332438) (lf 8486484168583169130568) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 1859763) (lf 8781532959386884407304) (lf 1859763) (lf 1859763))) (node (node (lf 8043618172539944263818) (lf 1117002667811340360) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 5033746499) (lf 9150404810258172526636) (lf 5033746499) (lf 5033746499)) (node (lf 52232909938767) (lf 1080983764853276756) (lf 52232909938767) (lf 52232909938767)) (node (lf 3277079) (lf 936849886958714892) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1597587) (lf 3490139) (lf 8191246163922941165590) (lf 1597587)) (node (lf 15369281699) (lf 1117024658312331376) (lf 15369281699) (lf 15369281699)) (node (lf 129206375243971) (lf 9150485880549023481910) (lf 129206375243971) (lf 129206375243971)) (node (lf 8121016421) (lf 101165137092630) (lf 8121016421) (lf 8121016421))) (node (node (lf 6346382602072256233604) (lf 102263909990424) (lf 7453277329477995986980) (lf 6346382602072256233604)) (node (lf 130303739125925) (lf 123151745450008) (lf 130303739125925) (lf 130303739125925)) (node (lf 62128917192777) (lf 8855401027962940342330) (lf 62128917192777) (lf 62128917192777)) (node (lf 13503521126143666798638) (lf 6125039683181291503624) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 14161240211) (lf 100064618512438) (lf 14161240211) (lf 14161240211)) (node (lf 1499191) (lf 8043699236229295472668) (lf 1499191) (lf 1499191)) (node (lf 15034138824) (lf 8855491107652069310536) (lf 15034138824) (lf 15034138824)) (node (lf 1007707) (lf 828743704692031500) (lf 1007707) (lf 1007707))) (node (node (lf 121506840682651) (lf 1117004867103031372) (lf 121506840682651) (lf 121506840682651)) (node (lf 55531042054213) (lf 8265042159511796252716) (lf 55531042054213) (lf 55531042054213)) (node (lf 14967038159) (lf 1117024657037197396) (lf 14967038159) (lf 14967038159)) (node (lf 3522845) (lf 7305604288900155785236) (lf 3522845) (lf 3522845)))) (node (node (node (lf 10000375941) (lf 3457381) (lf 6494019610548032061466) (lf 10000375941)) (node (lf 8486322024707295297670) (lf 918828887084204056) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 100344827939109294114947140) (lf 8486466144289054965814) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 991345) (lf 792724802137096230) (lf 991345) (lf 991345))) (node (node (lf 1302673) (lf 126453166161944) (lf 7453376409769309945894) (lf 1302673)) (node (lf 7449468967) (lf 1026943867054456856) (lf 7449468967) (lf 7449468967)) (node (lf 132505178579089) (lf 8634112156672061128762) (lf 132505178579089) (lf 132505178579089)) (node (lf 16040911023) (lf 8191093033839028895752) (lf 16040911023) (lf 16040911023))) (node (node (lf 819742003734659206) (lf 963872583899070522) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 16644513974) (lf 8265105201110486532124) (lf 16644513974) (lf 16644513974)) (node (lf 122610245066955) (lf 8265123241897275113548) (lf 122610245066955) (lf 122610245066955)) (node (lf 3227907) (lf 7674521151578461880332) (lf 3227907) (lf 3227907))) (node (node (lf 6375612447) (lf 981902375571374166) (lf 6375612447) (lf 6375612447)) (node (lf 1026932878649892996) (lf 981879282807242796) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 123709890896033) (lf 8855491115348650704982) (lf 123709890896033) (lf 123709890896033)) (node (lf 3522861) (lf 7453277320681902964756) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1122313) (lf 3457393) (lf 7231889376796291186720) (lf 1122313)) (node (lf 90067113590792198824411146) (lf 900822184887795736) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 8117504253868195217548) (lf 8855464076158700388406) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 131407411765419) (lf 7231754255613330292744) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 3288473613) (lf 1026906486007955484) (lf 936849889374634032) (lf 3288473613)) (node (lf 3288702993) (lf 7379472334386467536924) (lf 3288702993) (lf 3288702993)) (node (lf 14430134467) (lf 981894675970031688) (lf 14430134467) (lf 14430134467)) (node (lf 132506990543024) (lf 828759097586614280) (lf 132506990543024) (lf 132506990543024))) (node (node (lf 50031738740763) (lf 981894678989979720) (lf 50031738740763) (lf 50031738740763)) (node (lf 4094009373) (lf 8855464061865049227292) (lf 4094009373) (lf 4094009373)) (node (lf 6510321693) (lf 8855473095452583051340) (lf 6510321693) (lf 6510321693)) (node (lf 3244301) (lf 7231844329804901122060) (lf 3244301) (lf 3244301))) (node (node (lf 2214830105) (lf 1053962168632688730) (lf 2214830105) (lf 2214830105)) (node (lf 8486466157489704943750) (lf 8634058105779951190060) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15772442787) (lf 9150639022727563657306) (lf 15772442787) (lf 15772442787)) (node (lf 3506497) (lf 828750302432985110) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 1138821) (lf 3391829) (lf 7305703369191469744150) (lf 1138821)) (node (lf 12013838499) (lf 1053968763756265483) (lf 12013838499) (lf 12013838499)) (node (lf 13490495625) (lf 8633913996089433210934) (lf 13490495625) (lf 13490495625)) (node (lf 6912794663) (lf 9150666050922397696102) (lf 6912794663) (lf 6912794663))) (node (node (lf 80999653353768227677749252) (lf 3441021) (lf 8191264183819008819232) (lf 80999653353768227677749252)) (node (lf 33538124898341) (lf 1117002666804314136) (lf 33538124898341) (lf 33538124898341)) (node (lf 13893198023) (lf 8412634134196832010298) (lf 13893198023) (lf 13893198023)) (node (lf 15906726093) (lf 7231799291609604079624) (lf 15906726093) (lf 15906726093))) (node (node (lf 1543675923) (lf 1008900883591462956) (lf 8191264204709729747014) (lf 1543675923)) (node (lf 12282388627) (lf 7527172387765978988572) (lf 12282388627) (lf 12282388627)) (node (lf 14967038151) (lf 8412724213885960978504) (lf 14967038151) (lf 14967038151)) (node (lf 958565) (lf 8781541966586139164680) (lf 958565) (lf 958565))) (node (node (lf 18143888236565) (lf 963882479503720524) (lf 18143888236565) (lf 18143888236565)) (node (lf 15235326147) (lf 7896044227642150830124) (lf 15235326147) (lf 15235326147)) (node (lf 12913148743045081579550) (lf 1053965465221333076) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3490073) (lf 7674755338759085572108) (lf 3490073) (lf 3490073)))) (node (node (node (lf 872488965) (lf 3277151) (lf 6125039693076896153626) (lf 872488965)) (node (lf 15369281669) (lf 900805692213133336) (lf 15369281669) (lf 15369281669)) (node (lf 8634004080183119200394) (lf 8486421108292781178934) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 7584145481) (lf 738678308073668640) (lf 7584145481) (lf 7584145481))) (node (node (lf 7527046286980775231620) (lf 112159514787864) (lf 8191246171619522560036) (lf 7527046286980775231620)) (node (lf 130303739076749) (lf 136347495596056) (lf 130303739076749) (lf 130303739076749)) (node (lf 101553901350691461298454544) (lf 8634058113476532584506) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 16175194347) (lf 7305631303900850290696) (lf 16175194347) (lf 16175194347))) (node (node (lf 10182728842672787832836) (lf 1026920779927552054) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 1396180759362289686) (lf 8633995046589074866204) (lf 1396180759362289686) (lf 1396180759362289686)) (node (lf 16644833480) (lf 981896874993287244) (lf 16644833480) (lf 16644833480)) (node (lf 1007677) (lf 7674512144379207122956) (lf 1007677) (lf 1007677))) (node (node (lf 88521223348365) (lf 123154362794068) (lf 88521223348365) (lf 88521223348365)) (node (lf 112713432342723) (lf 8855337969871575646252) (lf 112713432342723) (lf 112713432342723)) (node (lf 53332689952801) (lf 8634058128869695373398) (lf 53332689952801) (lf 53332689952801)) (node (lf 3227943) (lf 6125039689778361270292) (lf 3227943) (lf 3227943)))) (node (node (node (lf 13221666949) (lf 3309929) (lf 909828290133966874) (lf 13221666949)) (node (lf 3288653833) (lf 1008900880973791256) (lf 3288653833) (lf 3288653833)) (node (lf 130306155323595) (lf 8265123229802647207990) (lf 130306155323595) (lf 130306155323595)) (node (lf 1925227) (lf 101166881873968) (lf 1925227) (lf 1925227))) (node (node (lf 1433739) (lf 131950724382744) (lf 8191264187117543702566) (lf 1433739)) (node (lf 16040468655) (lf 1117015860944044056) (lf 16040468655) (lf 16040468655)) (node (lf 132506252353681) (lf 9150639005135377612858) (lf 132506252353681) (lf 132506252353681)) (node (lf 7584210993) (lf 828753600028393480) (lf 7584210993) (lf 7584210993))) (node (node (lf 7896026205551422750854) (lf 1026922978950807610) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 11585104750433446281242) (lf 8265123215508996046876) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 999920078253867210) (lf 8855419052257054507084) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3350935) (lf 6272586616372495335436) (lf 3350935) (lf 3350935))) (node (node (lf 10805829787) (lf 1035945568885194763) (lf 10805829787) (lf 10805829787)) (node (lf 98531217785703672605851654) (lf 1053936877918912556) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 6913040483) (lf 8486511200076538052698) (lf 6913040483) (lf 6913040483)) (node (lf 3522871) (lf 7674728321559367811092) (lf 3522871) (lf 3522871)))) (node (node (node (lf 79174032212100) (lf 3391859) (lf 7305703374689027883040) (lf 79174032212100)) (node (lf 102816082665643) (lf 981886979388424216) (lf 102816082665643) (lf 102816082665643)) (node (lf 8707854109071898083468) (lf 9150620988537844842550) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1071986469458493610) (lf 5682263782215928414216) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 5435957257) (lf 1035913685531148316) (lf 7453376415266868084784) (lf 5435957257)) (node (lf 132503030849709) (lf 8486276978811053899804) (lf 132503030849709) (lf 132503030849709)) (node (lf 981902380672499858) (lf 1053952271081701448) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 1007735) (lf 7674638242969750470664) (lf 1007735) (lf 1007735))) (node (node (lf 85232590957989897477251082) (lf 1026930672914726919) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 1499311) (lf 9150620974244193681436) (lf 1499311) (lf 1499311)) (node (lf 15101305051) (lf 9150666036628746534988) (lf 15101305051) (lf 15101305051)) (node (lf 3162383) (lf 8191075021639542636556) (lf 3162383) (lf 3162383))) (node (node (lf 6509830169) (lf 1117012563415990362) (lf 6509830169) (lf 6509830169)) (node (lf 40136939708425) (lf 8486511174787770613804) (lf 40136939708425) (lf 40136939708425)) (node (lf 6778806341) (lf 8855464099248444571744) (lf 6778806341) (lf 6778806341)) (node (lf 3162439) (lf 8191075027137100775446) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1138823) (lf 3539285) (lf 891813891356016662) (lf 1138823)) (node (lf 15235080355) (lf 1080990363735162982) (lf 15235080355) (lf 15235080355)) (node (lf 58829979623499) (lf 900819986669961270) (lf 58829979623499) (lf 58829979623499)) (node (lf 127008828350631) (lf 792708309462679560) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 81000834017453136196747268) (lf 3383707) (lf 828753601907441700) (lf 81000834017453136196747268)) (node (lf 26941055082509) (lf 1008918473160097816) (lf 26941055082509) (lf 26941055082509)) (node (lf 16040714439) (lf 981886979388637242) (lf 16040714439) (lf 16040714439)) (node (lf 16175177901) (lf 8191029983444245594120) (lf 16175177901) (lf 16175177901))) (node (node (lf 10134659219) (lf 1053936879865249836) (lf 10134659219) (lf 10134659219)) (node (lf 12416606357) (lf 8265042150715703230492) (lf 12416606357) (lf 12416606357)) (node (lf 118211661586583) (lf 9150593976835685220424) (lf 118211661586583) (lf 118211661586583)) (node (lf 8121147447) (lf 8191291192222633558024) (lf 8121147447) (lf 8121147447))) (node (node (lf 33537051025429) (lf 1026932874287022156) (lf 33537051025429) (lf 33537051025429)) (node (lf 14161633475) (lf 8486340038001930223660) (lf 14161633475) (lf 14161633475)) (node (lf 123710025195679) (lf 1053967664244621396) (lf 123710025195679) (lf 123710025195679)) (node (lf 3244315) (lf 6493929535256949604372) (lf 3244315) (lf 3244315)))) (node (node (node (lf 2483134469) (lf 3408225) (lf 7231844337501482516506) (lf 2483134469)) (node (lf 6912663591) (lf 981870486713761816) (lf 6912663591) (lf 6912663591)) (node (lf 1679437) (lf 1008906378532257846) (lf 1679437) (lf 1679437)) (node (lf 843849) (lf 101165808132128) (lf 843849) (lf 843849))) (node (node (lf 647185) (lf 119855827861528) (lf 7305703377987562766374) (lf 647185)) (node (lf 1062944631225090188) (lf 1053959967663112216) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 123709085573321) (lf 8486511182484352008250) (lf 123709085573321) (lf 123709085573321)) (node (lf 132507192058063) (lf 6125057697579801018376) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 85771907383428) (lf 1053942377691824182) (lf 85771907383428) (lf 85771907383428)) (node (lf 12416639143) (lf 981870486714220572) (lf 12416639143) (lf 12416639143)) (node (lf 104576584825608357357961290) (lf 1053954470104957004) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 14020074998952721350716) (lf 5903633720499123699724) (lf 14020074998952721350716) (lf 14020074998952721350716))) (node (node (lf 720662262378037388) (lf 126452897726548) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 112713432342661) (lf 8043699245025388494892) (lf 112713432342661) (lf 112713432342661)) (node (lf 1585320401323032608) (lf 8634085150467459645526) (lf 1585320401323032608) (lf 1585320401323032608)) (node (lf 3195179) (lf 7231844334202947633172) (lf 3195179) (lf 3195179)))) (node (node (node (lf 73735) (lf 3457387) (lf 6125057710773940551712) (lf 73735)) (node (lf 401445) (lf 1080958476085461016) (lf 401445) (lf 401445)) (node (lf 121510062301381) (lf 8855419040162426601526) (lf 121510062301381) (lf 121510062301381)) (node (lf 109412288176133265261609002) (lf 1071953476592713776) (lf 109412288176133265261609002) (lf 109412288176133265261609002))) (node (node (lf 1695879) (lf 837755301926486044) (lf 7453277332776530870314) (lf 1695879)) (node (lf 1433767) (lf 1117018059967332376) (lf 1433767) (lf 1433767)) (node (lf 8855446076609906966672) (lf 8043699260418551283784) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 132507192107217) (lf 7674593206973476683784) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 18143619751945) (lf 1080966174210916410) (lf 18143619751945) (lf 18143619751945)) (node (lf 12550824091) (lf 9150566931048665137180) (lf 12550824091) (lf 12550824091)) (node (lf 999919527894007962) (lf 8634085144969901506636) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3383707) (lf 7453178237092054122508) (lf 3383707) (lf 3383707))) (node (node (lf 10671579287) (lf 1117010364392734806) (lf 10671579287) (lf 10671579287)) (node (lf 127007083520195) (lf 8265105209906579554348) (lf 127007083520195) (lf 127007083520195)) (node (lf 15504023779) (lf 8486529214475047567450) (lf 15504023779) (lf 15504023779)) (node (lf 3473723) (lf 8191264177221939052564) (lf 3473723) (lf 3473723)))) (node (node (node (lf 109960827576454) (lf 3252619) (lf 8781442900588476366880) (lf 109960827576454)) (node (lf 129205167038635) (lf 1053944574500093976) (lf 129205167038635) (lf 129205167038635)) (node (lf 6376005711) (lf 7527172404258653405242) (lf 6376005711) (lf 6376005711)) (node (lf 7584194667) (lf 828743704423596040) (lf 7584194667) (lf 7584194667))) (node (node (lf 9731940489) (lf 1116978478555529244) (lf 8191291214212866113584) (lf 9731940489)) (node (lf 1080961229026328720) (lf 7379517370382741323804) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 12544308434414017740820) (lf 8265105225299742343240) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 1007715) (lf 909828288926007304) (lf 1007715) (lf 1007715))) (node (node (lf 120407194837147) (lf 1035937874518523976) (lf 120407194837147) (lf 120407194837147)) (node (lf 21475328048) (lf 7379517379178834346028) (lf 21475328048) (lf 21475328048)) (node (lf 15101304989) (lf 1035945568885194836) (lf 15101304989) (lf 15101304989)) (node (lf 3293455) (lf 6494019602851450667020) (lf 3293455) (lf 3293455))) (node (node (lf 88521290514576) (lf 1035951066443415563) (lf 88521290514576) (lf 88521290514576)) (node (lf 5436416069) (lf 8486529189186280128556) (lf 5436416069) (lf 5436416069)) (node (lf 130307497681093) (lf 9150621011627589025888) (lf 130307497681093) (lf 130307497681093)) (node (lf 3293511) (lf 7231862349700968775702) (lf 3293511) (lf 3293511)))))))
set_option maxRecDepth 524288 in
private def p41188 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x19c03d5131811a44c20c6c08d0319062e046818a832302340c843eb80da0faa1f6c06d07d90f9e03683e6a2df0e648b751598096456203cc04d00f149e61719208a4ef1a843a1478d80d21e3293ac32321c149ce742819d1ce51ee603487b8a4e3021408c819702e5163e2c790baa4df17b401947cd90e21f32936c4670b9d49ae1318edc8faf1a9415d47bf8f7e06640cb8f348f7f3dcc0ce8fc28f1b011c3eb4779808e03fc8b040c98f821efc43f888f0f1a1de40648148a4d317343a143ef80da0fba2c7c2571dd903262c780c8a43f1a6415e47a1a43e1e82402c7e51009499e02591848f3722343cd5265822e05640a35263811a078c92a5261842608e28f9c3f923e544fe047913ea4bf019c025807aa4bb316c62f862d18b1496e02391628efb1df406452598096458a92bc1110922039a92ac11124a7124c07351f7a3ee026a928c7510ec1493e3ce87f8a49b06540ff524b82224922401c88f1005492604782d101cd10e60488438a48f0be407351ed819247b40a452458206490a21ec0910879490e03582d301cd490620084b2a47f034c181523d88f6017c1c783fb07ad48ee40684b48f031e04064523980be05740a447778eee032243bc89510ee1c2a91bc5b7096d48d614782faa46747bc3cf51e1802603248f0874c8f8b20e43e25231823e481a400c7e5100147de8fb80c8a45f1de4064522d85ae1b9a915d215070d48a608182faa44f0ee48a651e9842647a23b2c05f01d6025c03a87650edd48962b184eb0b0e15028eac06b23a909be043826ea4470dac910c2e9070d1f6e44a87daa43f219c3e1521d90261f943ba521b8f8a20e43b952198206485e15882faa3fb022c08182b123f9485644287eaa427089c195521185a6091a907c73f11062254449520d819e036c03b47298e2a13a42b287288eb71d6c40e51d585a64752271c4e30b7520a644a8828a39b0bcc1bf47d98fb2227c8e64885910e22123bfc77f0191205e44a8816a41718bc664475f86fe1d7c3ec51d982024762904c49501cd47d607f91f4a40f01a40f28341029d481608381fe8f7b22343de47b790fe1eda3b2c87f0ec9480e03080c923da052a900c89f0fb147fe08791438ba2081a3b6c88f0ed921d6385873f228621d28fec051015d47ee44787bea3f3072c0cc80c9013247de3bb888d0ed547d60458047015d1d5e40080c90eae1e023bdc77b019147ce06483d70ef61fee43f87faa3e30e3c28483dc80ef012403b51eba3d603228f7c87f0f1947b63c6887f0ef547ae3be9177028d476604581b723b11e264468788a3d30b7c8f3c06b067e091a8f2c8670f41478e19f83248fef07440a3479d911e1e723a8c88d0fed1d2e23e806503a603243bb877b0e961d4440687fb0966161c1ea51e1911e1de20c7c08d031d476e06782fa8f73047c0a7478f8f1e219c3dc4785911e1e128b6c08f23b51eee048916c8eab1d543dd51df808e01da42dc89510b547763dd80c90eaa1dfa8edc2db0511476602780aea3af01ac16f91d58426091a03ec06700f9474e1a6872a90df01ac16f821304911d663ac886e882b013420a47d7820e01da0c9c08d03251d763ae87d6a3a3087410f87128e5313f440e87290eb71d6c44451cf8ade07c42dd51cd8fce0e028e5c0a508ed47260b681a4a35346a43ec51c783ee0e028e2c2e506fd142e39083d30a15470e1858326a383210c3ad87ef070146fe39e8380a37b45c4019475f8ebe1f9a8ddc5bb0e32139c420881909f946e63f387d1913e1f428dbc817112a20fa8dac7150e5146ce2bc8742a363051419b487990f21c2a3d4c7a91033221c40c51af828a058a3cbc75b0f2d46b641788450fc146ae40a8827913e209a8d4c89f1101469e08682faa34b15fc0e151a38a16468640a8821913e20828cfc713233b00b401785f0a337160405281fd0385466611182dd050d465e3929195828a14328c9c2db0509464616c8286a31f16e4271c885110e210226cc4d901a6138a8c6c71909ce13ea8c5c019005e0f1a10bc217042a0d8a8c4c363230f023c10a82db050d460e24e9182a30b019c0848076a2a70e648a951838a2e45928c0c091092e0e6421e517f9a86192469d517d8c7a33428bdc49d03ce14842d951798ffa45de433878ea2eb0c34192517381b2037c0195171842e0864389516f80da125c1f3516d893210f28b5c10703b207fa8b4c12509ed459e2be8472a2cb07742d95163820e4586033807680f3041c033841700f1457e08f813e841315f423b42038412033c101515d8d4a1d0a8adc49309c14566033810900f5455e0868302a2ab1fdc446880ca2a7024424b84348b9f173c3a1445581220e4c22a441580ce042c20a807888ab11542478434881f124420783e6a2a313bc2788711229a0c928a7c73f06fe224c44a87e8a29b08dc1178032a2971a948a4c5810e85451e2b3872f083e1a0c8a2c53f0e7e209c8a1c89f11214506333913f85ba0a2289ec21b050944ee3978683083e1982425c895109544e635291378afa1d0a89ac72f0ace107c2a244d38ac6150225fc4bf09a6039a899c7150e3a1ca2898c12f031944be38686270c460b84123512d8e2a44ae38f8728a2530d941b68b12a24f0dac5ec4afb86d62bea892c73106120d941aa51238ac61cbc2c384eb0a7d4486344856d089d447e178868b0541) (ReplayFast.packedGroup 6 0x49fa90bd2bd1dba001408182d504c2485c85052c983d20dea962c69d0e854af600292bd25894b1e1898362a58b042416a82fb06064b1434f8227057d4b1693390a0a587496416a92c185f60c0c95fc69f057d4af62c78004a5770acc33c870f064d4ae616a81e924a94ade34e9148a56b04fc0918324a567179c33c458f80ce21fa002c58f000a43b293cc11f02ad43d60f2806924f11ec60fc80990eda1ec2857c3970795414e1a387129deb178433c48958a2e12741f3458f8b1e001486090df25663bd47c490c10596414c83c819901da00fc85783231f124304165905320f20664076803f215e012c04280631f9e00f48b0807d0216105c20890fd21ea43dc225847d112900fe14c803ea5674acc77a47838f0604da8fcc03701d647e2959c1db020e4814103857f22420712002c25900094ac620b807c800b413400290ba8b1f1de42c790c11deb096c77a52af89220f9a91dc31d0e25163e3bc923b0b1d4ab608092ab83b64aa68fb8206a477096491d52a7856e1d0a952c105037a119405852a3808a04da950c6a108d94a7e8b882388f071e243c1523b800a4132919c77724753c763f1870a84bb11e423f847d09023c6c7888f1d03d201b412e4fe1829248cc0ba452183961f043e191fb23de47943da922f02ea07e423c85390b1216d478d81e90e8a16cc78e85050916052478885211d353f7e23c8fdd08fe12047ef8fe103d2097294ec1b703fd4a6e1868362a5330d4c43a47a182e61e8413a52979dfe4a561918ecaa12311f4848529386f64a461718746a51f16d410351f7868247da946c61725170e2c1eb46af8d5e3c72936c0b124da0812944c46701651ee60f287b8a4fb3dcc3df927d1f854a1e3f8873ea50b13443775283893e039a940c1db24c949fe0ed81fea4fb00f404b526b898e1bba865c47f0902432a90dc6970e85432e78d87451e391d2e350914884bb0b8c073400584ba41a493590c701f2072c16287791efa0a540cc803f2142012c002807d22c2033c08590d50e963f24918900900c2105c20890cb219e0104225847d11311d2e1f881990396046401e8159012e40243b5834102aa105c28c84110f36432c86b90cf02ea112c1c5874a800b0b1407c87791efa0a540cc803f2142012c0e58087243648c403e920d22c24024068810b00c2435493d8097000a010413890cb23f6102c917847d219d49ee08d81cb0ede1dac8f7879b028e05cc197924186a20dea90dc0f91efa0a540cc8fc9023200f404b876f0f0e04da107c75d0e1500fe01f820f23f3025c90d827084bb0b148fc8f7d052a03bc9208edd04ba428486383231efa00dc0ed8fc9033a025c3b7876b23de1ef4139835124ae0dec06881ff24cb081c2bf81c4a4af0cbc1a0900902b61fda920d1211f92067401e80970ed61ef4138820f24b2428291cc73f246f1fc41c051f9a4b649aa1cbc397072a1c4a8fbd20702aa04a41b191f186f60b8c8efc5a10e8d4486083911f8092458257dc897113f210c2dc489d821e136a44dc809112d03260ea80c88e9702143a54899810647da44ac0ed23f1224e07b9240911f11fc91b488d890a47c23b2c0830ec9221e0e6926490ff04248ef487980da495a438c1cd247101d602f80748cc31cb433046638e5a198a32fc72d0cbd1976396865c8a8f1cbc2a345438e5e150a29fc72f0a7d17f638b85fc82e702140b9409b8106026a04fc083013d09c6043827082eb02140ba4179810a05e21ecc06507b10f5e03283d6812f020c04b44238112108a1eac06507a90f7603283dc87b701941ed4177810a05da120c0630481052e030814a829301840a4414780c2051a210c0890841109604484248133020c04c409d81060272435c4ad224113fe38c84fe8a071c6428145018e32140227ec71909f909d60438274884f022421343558e620d522a2c72f0a891506397854089a71cbc269435b8e620d6a1acc73106b10d5e398835689f71c6427d4273810e09ca434c36d15f5219e1b5911e80ef01a403b4855910e21e2412c88710491f5644387d48f2b221c3ca484d910e2132422c89511251f2e44a87ca8f4f22543d3474f90fe1d3a3f9c87f10a91e1e43f87868eef22343bb4749911a1d223f8c7f30fe11f8e3f987e28f9f1fcc3e747af8fe61eba3ccc7f30f31210e4228842905f2114417481d908a2072404c84510111eb642287ac90bf21c442f480790e2201a427c871109d216644f88588fcb1f94435483b8fca20ea409c7e5102520e641c886890af20e442b483790ce20da3dac8670f691d36447874c8e7f227439f489791361cfa449c8930e7d2246448873e90fb226439f487b912e1cfa385c87d0e151d4e43d870a80271d4c009474f8e9e004a3a6c74d00251d263a480128fef046c03087f6a4e3072c938521180d64842912c72f244948160ed9204a333023c8cc5191811e46428c9c08f2325460e2e39182881f01b42074435812210d205bc08b016d02ce04580b2848f01ac1234437812210da21dc0910875093e035824e849701ac125424980d60922126c06b04990a36047828c850b023c1424287811e0a1a144c08f051144f6047913c8517023c1455141811e45021f4c06d07d1053e034814e82ab01a40aa415780d2055a03fc06700fd02c604580b0815f022c05740b5811602d20a9c06902a50546034815080f7)) (q (ReplayFast.packedGroup 6 0x1de0ed914280874af476e8005001a010c7e480771efa043416a81db040e07fc2bf81950e86027c85082b305f5027e16a803f059a4364370915680ef043404f4043821a056c86392ab2011004e084925b25850036002800d00ee03a400981b91dda03cc07b80eb20e243a47c18253215a47f40288043017d06e60098077000a06e483880ed0b1e3e0a0dcc013001a05ce92c8255215904e641b8594823b0e5c1e340139f32004a05fc1bb0e85004e03b800d000a004c755858f1ebe03b4821925904aa4122009c07701d200340028013017e032473980ed1d723bfc91884a51d3502fe2c780b985aa486412a8eca813f076c94e4043856a4a22009c211017a03a4021801324e639cc0768eb903721482009c013013e02e205dc0bb01da03ec7cb40bb9ee603c484a40b99f1a03b4842409f802603a40ed809f24ca45aa04fc1db01d249340dc902080270b5410880bf017a03a40318e5325860c0c17d87bf21961b4c147811904e21f043e387c50f0e47bc3f2801301da03ec7a68f970fee1b8c11f86ad1f35004e3b980b91ee603c401e809f212a04e400983a7082a4232021c0e90b1e3a1408e905d1dfe03a405e80bb0172047475c80fb1e32046410887a106a20b54031825d24323a6c765817300860cbc1bd80e303d23c6c35791ef0e9e05241c485050a123c4420683e68d5f02fc05e80e90f822194138828f06021b4c37186ae823b3bfc0ed92ad023a3a6a867c855105614fa865cfc301da3cd282ece85032e3ae282dc6c30e8d01de006825b00ed4166185832480ef001403b8eed001a095493390aca09b12741f74ff380d2079407345c98b92081a03bc0771f33096c00647c38d2e19e23cdd1b906fd02a634b914880ef003400280771d5604240548fe51ca6415a3b4c6c90e8d02a608482d50152042403382d505960844043806305f60c0c147869f04e21f048fd91ef245e11e43b487c320b607a406490431f621e6c19788868f87123423f905d0dc641623cdcfb12086039c1bd808b06c63d7c0df870f034219e447c47698212019c16a81db0ed102a60e69043240a458c96180a905f51da6073801722c50326084911e80ef0b2c1088077019e0424081810d022239cc75c8f190332072c06487619d363bfc91887611d0a0d4408c87a08193072c16a82cb0422021c031811b0f420d441bd832f0fee45dc865877c80ef0b2c10880770192148674d8eff04bb079491887611d0a0d4413a87c323ca49c49548eb88193046c16a82cb0422021c03180c91ce6129475c819904b912960ed811da49a06e2064c11b05aa0b2c108808700c6032475c811d04bb14843cd411d81923ae404581d1059608440438063023a065c14782b51d0a09c402791fb245e097478c8267a54a1d0a064c1d105aa0b2c108808700c606e40ca817703b6022c16a847904ba039c78c801524d901de16a80c90126099c25281e51ca61da403b81bf1f32072c8424f99859600fc0338211010e018c85882fb051e4aec13888f923f6039c23c922e8ed31da4729d2071ca300648b044a584ce0b2c108806304e612923dec01722c105de0bb922e8f3748d4138478d8d261e0e2f086068ed3066484244a581260b54043911f05f61efc14782710f8647ec3e287b5245e1dcc93e8097013a07e401e8041094a3f5420a8fdc84cf024c96140c98596084413380c90b1e3dcc0e580770f7e3cd408c87a106a23e343b0c1e505aa0d041bd429d8d2605d635b867681930b2c108806304e61de47a6811b05aa021c17d828f04e21f048f787f7065e447c3df87a101920d449648f9881931f0c8f2811b019205d2139c1cb03a23fca133c2670f1a3e348b18019240d099e90281950372496c7a641b983b60b54165821103a2046c3d0835106f60cbc3fb878b02ef0bec8fd828f04e105ce03188870086045c3c1411d832a47d40578eb9009e065c742400d800a39448268e5321764af476e92171efa00dc07582d5259606e483481cb001a09cc08890d5080a01d43b287610ec61d9c14d829d04ce1e6c3b687b502e605dc04c81f9023a159c2db914484e70b3486c81cb01d600dc7298e510f7a1d843b187670f361db43da8097013207e4147829b053a099c2b6830102e605dc44886e3023a209c86a85b70a7d0036002904d257a3b7490b8f7d037241a40e592cb01d600dc02f8085001a044486a840500ea1d843b187670eee1db43da8099094a07e2006d0bb000a413495e8edd242e3df496580eb037241a416a8037259a072c96582d501d600dc02f80850f7a436417d828f23f2025c006876b0ee21e6c3bb87b502ea123424581f90a72435c86785b503d245ec93d90088373001482690bb257a3b7490b8f7d25960b540758037021a076c0dc80c7059a43643de87630ed21db44098097051e0c0436986e321aa101494784b68373001485d92bd242e3df4139810d209a3b7496582d501d600fc93490a103720bec159874284e704348268edd25960b5407580371f92046413980c5059a436496787bd80ea0c0c371840521a909ce8268edd1f924b2c07581db021a0b5401b82fb051e025c3b7876b23de1ef4139835106f6495c86352cf8ec21d8c3cd876d02e6099c04b5269821a076c10292cb05aa03ac01f926921414b363b1876d246a025a934c10d05f60acc93452cb832a0664834927f821a) (q (ReplayFast.packedGroup 6 0x447604280890b0a16742d089eb13ae13ac2a351179442268c39c873d142e287437a89ff0112021c3a386a905c619843688863092a1fc42e981eb07060bc48ae891c944315c44e049818cc2233635487468ccb287437a89ff0f5602240418087101627ac2ce88cd13461a24332855b00ee275c3a386a9222e285c330885d10c2221440484510956260429591331441445e0f082e30dea27fc45080810112020c04386c901ce1d0c3338f83020a3aac2e946658dea27fc2ce8664a1971a543a148cd8dea27fc2ce87470dea27fc2ce88cd0aae10c4215904985c61b42466c6f513fe16743a382e3119a10c421586d0919b1bd44ff859d0e8e0b8c35484e51062270404480872436285c3688661092a217442f881909f60e94865846c906319f43a146658e8e0b8c24d86d10cca1d0a405c085011244723d5c085011215842bb91428deb1bd439c91170f561f84417880b11ea1cec04187ad010a2332405c085011215ec8a147ab9062282488b86f50e76202c0428087209223d42c089a30d121a0c3488a1d142e24742f086b70cea09fc3d550498dea1ce482487ad0fde07cc39d8380919b069c0f888cc9063445c37a8739010a022434689a30af216044f588f513823bd441887af20911e9690087a4a15b09fc33a46f590161bd482ec5610e851bd6405874320ba021404486f510c220bc856914393d6447677a89c0a15b15ec1b688f48deb417437a8a1710160224043866321aa1754504836b123a08cc304505d8dea285c39680850112021c88b90ad0e7e225c44887af105e216433187050a8a27ac2bd905ca22f202c3a150e98e7e1bdc8da50b18bc2182282ed04911e91bd640586f50e851eae1ac89588deb202c042808901061bd447a857b0b0242c44e089eb1346287477a86b7105a201c22884a30dcd1bd6042808906da41243d587a50f5e201c413905d13d61cbc2a286f50e7d41764058089010615e44d1905d08a2287425186b70dcd42c604280890af616044e089eb13463bd482e8807105942b638c89c090170224041867d215a202c50e8f9b0d3a1a6c43089a31412202422983b1138141a610a8286901742b433e9069101641744d186970d42285c86a8a08a0bb0224041905c901719f40448087100e202c50486a30d2a247450b872d0cc61bcc858480b90161f3c33e8083010e435450b8699123a0a9486cc69921af0dac48e50d58112021c7cc5069a15a19f4044808310c2217c4049069219719f435286970d42247450b8a090e5a1c5c858c36b10f942b633e80890106021c39e856d13461a9434b86a1123a285c50485d90cc6218c3e782a584520a92834c9a320bb12b42285049810a020c810c36d202307cc0d34fdf910a46d27e4c49309ae039a7cdc089010e1a6c3498a09142e3e662ec86629e37126c3684ef589d2151275cc089090e1dda755c08b0202039a742c5790ab9221e1c8840907cd21fe02980b0906f10e421e839304111fde0ee810f24a51f060308509111a45e40a54789807a018407687a1110e1e243b547a18342025a3b9c5e70ce51d8607784470082026a370c44700822262357c57f038d1656928807487533dcc225908c83eb15dc2be818d003202c20ddc2d70dc61254368417389da155a08cc1df024e062a05fc6a508e902ee2a891308173077c0a7407789da15dc2cc855680e304840eb81ab0315010e11c830f064d00d607880410896026a009c6951de900360c5818f025e155a002c005001a004c85d803504b63bb201ac17320e2438408480c91f9a45840ac8019240e4042009c00d002601c4009800500ee00d4755904300ce03b443f8f5e806b01dc0098043001a001405d803501923ae40768e73019202e201ac2cb0422018c0dd841524ce019c074808710fe1efc86581bf22c201fc08c803505aa0bec181828f0dc61b9426382710cee183c3e08b6d166e1d3c1d481f5211901de00980e900ee02fa2c7c1db040d02ee00980050b2a07ac07d80bb0b1e3c622cac013000a165405fc013000a076c05f80f101d207fc10382d50afe171c3a386af258639ca357c7430dc20ad418045959d72163c05d4521815a070a252c5ef24dd0e9e1d3847f091244521d3d11d08fa445a139c02f024604941f782678c361c4a12ec6e30605004e021825b002507662f8871282ef1b84180403f81160712009c043059608440068005002605dc7558eb903763bfc75582cb017239cc0cc803f252906ee75c81cb1d0a41740ac876082ef00140bb81090373106403f4177800a003402180c9059605dc93390431f6241242c78f5f034200fa0bbd2670596084403181b90ef21efc0bb41b98212019c043887f22c21efc00b803505aa394c17d8273051e09c48fd87c5245e1dcc7ef927d012e05647a64013800a004c08680768027001408680430596004c89081db03fe06540db8e73007e4a5a0bbcf8d007e42c2009c0050086004c77f8005021a49fc3bc928080270b2c0098eab24ce496c0dc90491ebe065401f4013817e0434165821100c6021c00981db040e0b5412e8e9b03a2171c78d847f02ed06e6086925b24ce07fc07092c0817f004c78c4043801a4af476e804320d2057c0ae90c71f9248c4804409f873a0e6c3894043a57a3b740068005008603dc07590d51efa027c7e491d9009e0ad4133409f821a056c80481d92285) (ReplayFast.packedGroup 6 0x23c34686831236004c490512b8e2a44aa9acc5750ad2266a997c08b011e1a8c99753578e820af29aac5771f554d4e41c877ea6a33ed40cc8f26a69f098476947bd81961ef29a6c63d0c92282a9a5c6bd0dd13f2e7ef887a9eff022c0478f7f033a3f2a907c0910116132c2394fb98c9223c27d5c091011a16742ad4f69811e3eac7b48199033a3ee27b4cfab0116023c79581971ed11eae2b58715112e21ec40e87aaa257483c89553238122023c342868f26454d2620f853ea3631c948d853479f6e096c73c53458ae61c940a281350a1a468427e5343804e005c09f534189d213f299fc5d904d2107c331533d8116023419181c4a6771d040e15333857a1a8c34f9332a673191451753378d0a09a41ad865f266b217c3ef5333945e191450a4fab8116023c0468f57207206847d55331857a035c0658302a65f08cc15f532d8bbe1c4a995c5db0d0a09a4994c6650cbd4c9e398836725fd4c9643e87590db94c8e4d3801313414c86048808d260905d6048808f02e94c7e387832aa63b4c74513868b12414c7633f868512494c6e39892fea62f1c7c98b53198fb61f4a98bc337236a1d744455315911244b2989c4e108e54c46048808d09da1572987c02701aa053a7b0c1a1032e3d82986c64f12c14c2e27488f591ea21ea984d17b09f54c1e12d9036a60b13b42d3855ea6070b6410d8248a6030b4c97a52ff8d0a09a4448920106a9088611082230e254bf6389822306c54bee891858710524be641f85baa5ef021c162877ea5eb084c12452f38222137a978c61907b54bbe08d91eca5db10dc21e92eb8af2491a974c10d03b6039a973c10d03ba039a972c49f07d94b8e16882a925c3085414252df805e04fa96ec6470c8234aa96dc6350c7618bc69252d98aca453a96bc4ed13014b562ec85fca5a7016485752d1a51e039c0468362933f4b444b283af133d4b461d883ab12f14b3e22184411e614af695e834ea59b1c54965d12d06d6483a961c36b05e2453a7e8c81910b93f3e7e78fd10cb63f2a2cac59507a94b0633d869708694af60ed8527040d4aee24f87468677043c0808f3686670ccc37e833a8c37145c1ce87470c360fa2956c621049d4aae32d8422a5530b541bd529d85aa0bea94bc719229d4a564218896a51f023c16d80e6a5130b7c123528188ce02cc34f84dea4ff04b40c9527d8fd20e028f6c06123d949ee02c8032a4e717a438952718916184c1eb526f81ca034c124801b00f549b60ef812702ad49a624e83eca42b125c90a526583c20d8416d837aa4b70d848c952578a4a0f1a182c10301650bf618280d105f949462c080ad038d2c3e1b68b0ea3771cf48dd524d89ce13f2923c4ed0ab148d6090818aa42f1a4c3a1521587320fa21e7c69b0ddd0f161e2801d079d481608280b2a3f30e4c1e351d98e1e18328bdc81d112d44ee2b185baa23b061494d50d984660caa86bc30d065543560c281c49f370db44224f6390fa217c3314a218e1a18243038059072a0f1a194c30b0651287613f8362942f20643ee4a098bc219ca4ffc5790862155a4f5c57b130127063d68896934720fc2dc4981830a156248ec5e5006523d640c84fc908320fc42088170f57221427e86fb23691146256868908a11bd62f285e30065199642c8890854b13f427d8133074a071c23b81eb094616fa0d3c8f50f56069c41687cd0106021c33e8665142e1a5434c8a09054a2472332c1a7105a217c33e86f513fe19944f5859d0112021c4c047ab8dea27fc33289eb0b3a069c416885f11ea288450e874721b21aa43d58a1691eb1bd44ff866513d622862bb87428ccb23d43a186650e76069c416885f1142282486a90d9142d228633286a321ad199647a8665143a069c416885f1ec6285c33f90d514121d0c35188a1123923d63328a1d0e5e069c41786f513fe15842bf857d11ea268c4e086890e320db444b4f639ec6268c3328a1d0d121d0c450869912393d8e37a89ff1e7b15f490d48a1834e20b43e68083010e0bb415147ab8112021c33f86608ccb069c416885f0dea27fc45087ab134615f433248a18dea27fc0d3882d10be288445091371345275e17b92469143275c33286f513fe168c2d281a7105a217c51087cd1142020404180870afe170c47a86eb05ca0db416a80e705f2247434882a293af069c416885f0dea27fc332857d13461d1c3d5c0870d521adc89d8a168ccb069c7cd882c834f1bd44ff88a10102021404487ab223a19940d384e50e8e1b1436186b7142e275c4f58545226a15a44d188f5099625642e949d78cca1bd44ff911d034e1d1c35b86c30d8a1eac4508081010a0224041808709e613b427a83ef13ae45ec2ad84370996174c0ed8eab1ec63d7428481511e7945ee27a87470d861b142aa81e12286039c0c584d706c2174c7558f829deb159477a51438d8a1b0c073895909ae174a405c6c501cd069e33286f513fe44743d5880b2286069a8bcd1b522d748541c051438cca1bd44ff911d0e8e1b0c36287ab114202044ac85d30dbe1d0a4acc1fd03f6039a405c6650dea27fc88e87ab0e7a1d0c405869f13d624742ac836706de25640c288f4834f23d43a180850112020c33e869d1442268c43188610aea1ebc4048451034e128c88bc1eb0ba53e6e42f8743144319f47cd46658cca1bd44ff87ab223a445c90d8a211345)))) (q (q (ReplayFast.packedGroup 6 0x1bec37b85710d064dc24a1c96112be039c1b591291746256405185d306163e9426684ed1b9601da37cc5470e2a1c7c38d91df0a4216843ef82e306e20dd463a894312823eac62385250d9a1b1c61680e70df20dac1b68b8d160e028c96b8959038e070c62f85d30e86499426681110d4630ec21c82b9078a0eac20f832322051be62a391df05c61c7c1b8894306ea250438d8c750d9a039c38a85210b421f7c4d48b0725ae25644ee85d30df2133461d49a98a8e1c5438f871b23be14842d087df06e2311c171894306ea250463a86cd01ce1bec2b986f9187613342e981eb14d623ee09a838109fa20643f546f9a3be3eac35486f70df21a0c9d1889110b24e723efc6a90ac215f42bf85770fbe0dc47d58b071876317c1b693a28fbf1aa46688c9b197244a436393a319a914861b283510a8e477c17185a10e361c7c6e785211f560de44d48a1f1436384c36487df11f62dd23efc54723be0b8c38d89a9143e1c7c2908fab06f2286c70986c901ce373c6f487df0b421bf437d86f70e2a05b41ab87dd0fc21f8c40c882f0e7e151433e841d144a369c4d589c71add289638d86fb0afa369c4d58d6e9353151c38f871b23be14847d583791b9e1f7c1a886fd0df61bdc38a86cd0d8e37b44d48b7902da0d5c3ee87e10fc62064417873f0a8a28942be8dab135635ca512c41d0cfa477c1718a25144e039c2d086fb1b5626ac6b989c7899a174c75591669357111427d49a9a3be0b8c36686c7144a289c2d088fb8afe256490d85d28a43373c3ef83510a8e477c17186a90e3e1bf437b871525fe23ec62f8b8d274630ec2be837b03c2076c53589a90a422c1a4d4c16d03de1f641ab48fb9b9e1f7c2a391df0d521c5447d857d0afe271c88b48fb8a8e0de437e87150dee1f7c97f8dcf23be1aa42d0871b11f6034c24a86cd0936174c6048de9274607fc6b780ad0d4a459a47dc5470dfa1c5437b87df25fe373c8ef86a911f624944fa93a322ba26aa47dc5470b42477c1718dcf0cae0de43688ff30dfa1c5437b87df25fe0d4435488fb222e26a493e85d312b2271a93ec54723be0b8c38a86a91352445c90d89c6935326a49d189f2a437039c4ac81051f49445e6c793a31a813e960e186af0242064a4e3c7150a8e477c3549117138e3e9288bcacb27462a9a4e3c715138e07bc93e4fa596ba4e8c59c49c78df61bdc40b884509fa1a0c09a8b3891f70d4488b84cd01ce005401089c7124627cc0c9914b0ba204fc47d88d502da07bc7d251178df61bdc2e9911722ce11bc33e86a5074a225c9b68bd8a22f3aac0808923229607fa7f9c43d230217a427790530a45373e1a885470b421bf42bb924702d60d5c3ed87e91b9d3eae63a86c718f1373e2a385770b42491c0f08dcf23e11f7e2a391df0b421c6c38f86fd0df21ce42b089dd0a72491c0b583570fbe1f6c42f87e9273a373e6e791170701373e2a38fab09da168492391df00ee126c29281e105c6373c291921500da0e6436380e7099a10da6e7c54723be126c17183471fe613346e5c71318a7126c33583a1086d277617189dd0ace15942b48d41188e27244e38da716920de43668959272e133407349dd85c6317c6f489f31b1e27d41bc86cd0ae615c40738b5d274e355a2a3c71b0e3a1c7c62989db13ba372c2a38db90b3a1d1c1bb837906e21aa436686c7195e039c6e783652436360c2b985712751486e2bb871d0dfa1bdc393871525fe2f9490d867d0d021a0c6e28d4b099a029c23b83bd0a65486e37e86f70df21cfc44887e310b20d5c32e816b083a156a2a3c71b0e3a372c38f8c530dfa1bec37b871506ee0de41b88caf06ca4cdc2c285a30e8a151c2f3921b275619f439f88910fc6209c1aa853f04ca107433d53ab8bce1bf437d87730cea1074132853f235a0d5290dc5610ace486c6a5454793ba276c0738caf1b9e151c8a38d4b0d4a2f9499385651b054cde4ee89db0e8e1aa436686c701ce4cdc2b385692753352c5a993a7899a4e964ac9396a66f373c37e86f70df24bfc5f293a31a961a9499b53a38dee1be420f8683273f21f442f865c8a8f373c8a38d4b099a4e7c1ab87e1105e15042a38569083a2d4c0529166a743217c4165337899a373c29c939f266e2f94053883722cd4e7e0b5816d23362d4a9ced1df0d5231d462f86c700ee31e420e865c91df26ec09a88eea71702541b7938aa7371af43a35399809201f29cbc57f0ba548562768557242a148a9cac1db251d13e638284f90bf94e4e3a081c30382013c0594475886211d28fcc5df0c0d226e304860700b247e2435c56d113621aa9c8c6ab0bb619729c7c6a5015a0af29c6c3b9078200ca9c5c1a90f521402959c091011e4aca9c4d32f14294e1e396817512b94e1635e86e6a70720549c0c8210a194dfe2b9813524994df639185db10e94dee304870f06494de609984fca67f1a0c99f53778bae1c5c43a53758da21d1a7a5d3751e9e11047a553758886111c815537385961dda9b8c3ab26114dbe94a85ba9f4b04d47d2520f8afa483a9adc091011e004c045802b002e1a5c9ad41758d2605d23a9c75326db207427d536b8ae23f2a9b4c69b0e854d9e20f9122a6cb160423953238d224c8a9b1c62f13d94d862f386c70cf54d7e38a8fcaa6bb024404684e509d2157448a520f8d3a483a9adc47508e613141e5491b8122) (q (ReplayFast.packedGroup 6 0x3a7c74353b98b6a4dc29dac3f10a6d4cde46c863b1196191c99b53af8bbe18229d3c021002a452409f53a387ea3c2a820c0db019a081a7aecf5d208206747b84f5d8342065c7ae539d8c0648ea9b8c3f1066214da9b3c6a5015a11da977c025002a1a7434d83c89fef037c01289d49e3f07449774ebd81b600848a4818c9cef399c73c8e63033239da733ce671cd206747514e678342065c73349d58d3a1a4c21b43319e3e036c066806b00d24d9c10383310a523af44b9939d12d246dc2b5883f102e4dc47fb85a712de4d040ad89d4a6e34e744b980db019a081c036806b00ce4ebc7578eb70c2e4e8c4bf4ebd81b603341038405277a4efc0ac8e9f1d7a01b403383f91df93af6191806d00d6019c1fc8ec904aa3b6a74fc06d00ce0fe474143319d3e4d9c75e81450662056c0ae8f1f094601b4033852f08360e949b893a7276624ba9d3c4e709fe205c41f91b6a6e34ecc49a51b78ad616ea75ec33126ce3a7c0ad815d276a3c7c251806d00ce25b44e9841b13620e942b585bb236e140a74fc331276a036c0669367040e3c7c251806d00ce3a7c75e939d02be106c85183a526e24e0e39284e7270613fa75ec06b00d2275274fc33101b603349b3820700d601a49d389d584b63fa2198d3b501b603349b382071e3e128c036806900ce0cc4745939d26e2106c1d293a700d2019c0368e9900d63a3c30b8e9f065e1c944ea4331a76a036c0669367040e3c7c251806d00d6019c75e832f028a25b44e9937108364ebc7578eb7074a185c19889d5a746275275ec0db019a081c03393b91d7a019c0368eb700d63abc30b93a3276624e29dcd367274f4ecc9d353b5a6ce3c7c036806b27724e8c9da53bf80da01a403383f91d314ed606d80cd040e01cc9de81f727694ef6036806707f23ada9dac63f13f94d9e78f9367276a4d4c31f88caa6cf3c7c251806d00ce230c4588529083622f445c83a509ce15ac27d8815102e209c41f85bb03e6229403680670946106c9b383bd118e4adc9ddc64511a94d9e2518025002a22d41e684ad11aa1a6c37387430af61adc45f936711a13f4e34d8606880301b49dd83fb08023f4a9ddc06d00ce3a0c1f98e80a75701a403393aaa2030fec2009100a1071a1c9b749d5927226fc4fe89d50ad6139c0a29082a77301b403383f9080a3c529dbc6a30e854ed646184af11a94ece1a68ff2a76324d411f89fca5634ac445553af81b6033403381f7040e3af29d5cfa1275639fc0348067275b056474a53ab80d23e840338eb29f434eac0ae815f1f414eae7de815b1fdd1e3e120878f029523ce8a488f2a7533a740ac8e86a113037c06684db205e46ca835c15d211140be06f80cd09c21a7426d4ff79fee05748354ff780da01a48178ff707fa4e729d3c1f712694e8e3a28628a73b25cc0fb88b09f4705740af8fa2a6e307dc4e9535380da01ac90dc6bd0c513c7e78f921aa5ff3eac1e552b1847e232a90dc0df019a486c95888c303e6229497f88b126a64346036806b07fa096c868535380da01ac0338f131dbe185c325934791964cde7d588c6a56301b4035806703ee07bc4b988eb00e64cdc78992b11dbd4cde06f80cd25ff138495b84daa437036c066820724364bfc461521b8b7a211c3f8921aa5ff01b4035806712e601cc75b8eaf2563185c32589fd1f5627ea90dc06b00ce486c75782590709486e13183849e3f1cac78f8529069a486c12e92b0a437037c06e80db24361d1a958c06b2562096c131874521894ac603580670e8a3b8412c8ef8a43716cc90d837aa5034a0475782591d61097606e80cd04b94a0612d826320c5486e06d80cd040e037c0108015061a486c195813f0af606143a19281038541ae035806720d6096c75e521b81be0374066806d00d61d14314921b0e8615342bc84df06c61ba493ec2a905f5486e00a802324361c4c2a88363055e08e434a9188a437009400a80230c0208e434c85f0a34315ec3a150ff80d6019c9a350c39cfa096c7e34f1f8a5201b4033841b069a3c7a851c8b903ee26da841c50d234213ea78fc0dd019a420c78f90a30d361bbc11982faa1470094010801500460f3434e8743063a1b9c2bc86b70d7a13dc0ec4f1f9e3e3eac036806b00d2019c8518f131d3a3b7c30b89d51196051449c50a381ba0334035826304b60c0c8614f1fa106037c06e80db019a019c012801500460f3411c86a506061d0c2bc85b31e3e098c87f508380d6019c8418ecda146096c766508380d6019c12a82611dbd407e036806900ce407c77e815d2105476646588b107a622f288bc6a3046647641924ff380d601a4185834a9fc31a8c3074fab80da01ac6e7c5df0c4d372e410883c9973006c12340078ece1ff41fd83d5000e01d262fc66f0ce2188a589d1b90701289638687110449286e02692b093bb45cc1f449c78bce19ea4d5c0e301a6081a4d4c3930869257e2a881929287474412347df8a7a05e208dc1d10236052a3e3c4ef0df30e8438945478596090228fc05707990bd6095851f02ad0bae0e8811b032e05647f042718112196c10882eb04e21f1c8fd87e5245e0bd435642eb85da0bac9a986ac8a431c6c38f86fb0e2a151c8ef85a105c614843ef86f919a225844af8c19194e1b34363837901ce33542928c8f128626a464d84cd0ba607ac4ac8b13150223ee2b988fa9353) (ReplayFast.packedGroup 6 0x47b23e2c26f0f8a4bda763c81709f53a7e27b87129d1304cc0338e67037e2292738c38711d716fc473c8430fdd1ed61fc81428efb118406f80cd08c6136c0bb87428ee30ff40a1474d804a005423483c683eb142445e414387e2050c0fa84a7080a4342334c2f106d60e1a253c0df01b603349e285d1040211668a484da8557100c9dc41f5828607d4035806d04b6419a0fac2ab03ea43440a142ab880a050a128c45911d507d60fa81cd028601a4036806b04b6401a0fac14303ea096c06f80cd07e2136c0a1806d04e201ac1288f7b08c6100c864425180d201b40359007022e037c06684db087e40bc0af80f3007206843be876f0ee247bc3da887103f2141429683310b0e1d0c844858111cd07d60fa83f10b963fda0fac14304e2057c09986af114a036c0ca802100da09c40a181f51eba06342bb81a107e21d0c23084031f2507d60ca80cd002a02c42be83f11fed050e036806704e20fc40348e99022e050c3348eb702b207340a491ef0f6609440fa8f130b960aac07690b68557172c2da806700da01a474c81cd02b207e40d090b683eb16d4033806d00d23a640e6811702b205248f787b301b6033400a80fb03f206540d081971ce23aa405880af03ea4572128c06700da01a474c8271028619a475b81cd022e05640a491ef0f661e2c1f882ab1e2603ec22c81f9032a06841288e7088b316dc9b8425180ce01b40668015015e0a3c22c82511dd5116607d806700da01a474c81cd022e05640a491ef0f661e2c8fd806b1db6036c0108087059608448f6826f094e0d440fc818b032e3aa2155c06700da3adc06f80cd09b63a24155803d008a39c42318f06855710fc3b6806700da01a474c811700d63b6c02e877d1ce2118c783845904a23c44775838d0e9909460668015015e01ac03680671db63a7c1558ec904a23bca3bec1a10ef93a7e0668015055a02ba744c43f0f0a1db4033806d00d23a6475b8159022e06547448e7108c64a8c783474d810e08443a64e89807a1df607680988cd341042e886690afe3bf2334c0db019a07fa0bbc025002a44020a1c06700da3b1c7898e8304e201a474c811707e2009400a8e9f028a05640a18eb70b9a171c78a874302ee1a9435183c91d1105de23f806b00da019c76d80dd019a4bbc33482c7059e3bcc0bb8f168cd34d1c035806d00ce3b6c06e805d00461df43bd91e50f6e3f6c7758285050e0d443348f110fbe0d84754534781ba01b40338023010e02247758f110cd20a1a977c0dd019a01b4033801501e203f47388ef301661a741804fdb84220b2c31f82409dfb0fc477e4fd9a6e61daa74fcec71d060fc474f857d1dfb3f6c74447b183421ec2763ce8300ce01b40348e9904e2174475b81591d3e132c46a86370c864d1a74fc8b907e201b40338025002a22d41e383ab1e0d3a0e1f885050a5d09c61f880df019a01b40338fd925de09c474f84db205e3b1c9d38e829d8f0fc481780df019a136c03383f5274e3a0274fcfd925de3a26036806708034e8c7448f0684e34bbc7ec806d00ce09c42008f071d6e1744744c3ff1e25100603383f51d6a17449d14271a5de3f64036806704e23a7c77e4271a7924bbc7ec8e8900da019c2008ec71e0e01b403383f107fe3c4c13890b79ce23fde85b874284e3019c03683ff1e26073c1f880ed00821d0c06e806d00ce017401193d30dca1a4c34f86df1fee3bcc1438f171e220b1c775848d0c2a09c29e9c0df01ba0334036806700ba008c26e843f0d4a1a5c22b82871e223bac24282cb11320a5417f8ef2a16f037c0668467216e1372763cfd925de019c76383f51d013b1e9e492ef1fb2019c19183f504aa3b1a9e8c06d00d6189a200c021002a172c2bf813f08014f3e03480671d2e0fcc74e53a387f24e8a4ddc3f11375100603384011d0d4f36034806727970fd474b53c9a5de3f64036806b00ce3b6c1fa8ed8a5df100c97753c78b961d0a9e2c5d1205d4ee62029110a5df01b47ec83fd00d6096c86450d38c76193432388cb11aa231c866c69b23f13f667ec83f1004a00541e34fd987e243347ec413982721ff27ecd0d31fb20fc41fe806727723a1a869c3f91fb301b403392ef21a63f642028e82a1a70fc4012801521a54f0e1349124a78301b403493bd8e1a148a977c3f1277a172c97753bd87e2037c06684db2773117c977c74308c3037c066846125de13729dac2f1145944062be83c6a16f005490290b38d3e1d0a78cc9db05e22442744d3711d120fc40368067004a00548598f190b8a3c541fa90d31e193c6674490b3220242da73acf19088e39d24ddc99f13260eb44dd510187e2019c012801507f20fd48698f0aa19b44249d350b7a1663a241f8806d00ce009400a8f1307fe434c78350b58aca4d02859c40326e23a2485b85c507e201b401280152166434c8809104a1673a249b890b70b8a17041f8806d00d60c8c3a19109216a0fec8648253216542d603590cd04a642d2884c025002a0f2c35083c6a1a70f2c1e386a1274d42de036806b07fa4424869832304a642da7edc025002a0f2c93b83c69d3f0fd477d4e8980da019c7448e831d3e10147ec4e9f9d124ee40368fdb07e2037c06685c506622814270863b26a627f2744c3fd277a3a2429383309d13019c74480671d3e4ed29dec0671d120fc49de83310a694ef60338e9f8b8a))) (q (ReplayFast.packedGroup 6 0x1c3c8c4545d8fe2488a984c7192611516e04982a6a8b3132c2e9545789961b9aa2ac4c70dcd40460f99011052a0e0a9cfc6a9273d514e02880b690130ec43418719112e21ec9e78809109a114c14c91e4a77315ec9dc46f9873e1be2a24c681289150de07280d3286d514626886e6a89f21348f2544d85ca128c377544ba8961a3c3468bc6a89730043488d66a8931a143418bc2a88f139427e543785f650daa22d445288e2cac2b68b40a88f15bc2ba8d38a88b15c42b585731661510e02880b0a8832d2c2ba8d42a87f07cc91c543d8f5e1fc40f9836d06c605ac808838301260b9415e543b8d061a046b55439903a140a915c1f3245550de247849b0dd550d627a81890ab150ce2478436a863024c16054078d06501a8bdd17b0a050e661cc8497086d50be27484e71b6550b639685d90d024e7aa13c0cf284d50ae0f981ef159d50a60f98a44a84f0634069802f087950960f993eaa847050c4c74985828626121add1ad06b55086071814e9f971c747e5541f85a20a32a0ec8e7070d268e41489a2a837042c03d4ec79d8e1fa2a0cc4c901cd505e2778032a45748ac8da4f998d023e62a0ac3a108790a962c088831112205c42182a4a827275c3755411903a2142a07c3a10726181aa06c223042a18220efc3bd23f1049e0ef81270319502e08784e09fa33f4427e47c78f8e10f2a04c1f30351501e2ed8f62a80b04441815403a2d21c4aa00c4f10e2546ae2748ef5235613ea9ffc81f27fb1fc41bf53fb89e2053429153f9a2c2106a9fbc82710794fd609a8728a7e74a1c1c153f18bb63c729f7c85510ba198a9f6c05908ed4fae8b5912ca7d3131c1de841a9ec71cb47b153e78fb644929f2c1f31ef54f8e33f8e10a7c30b4418153df85ba1bb29eec14311c14f6e0a18968a7b307cc0d253d78e3a3f7a9eac2dd0dd14f4e10d82d905194f462068628840b075c10253cf8e5a1a042ec8f62a79b38643438e0ea71715cc9c54fa58afe3e923d8c0ed0f61001e07b80068f8307543e04273893e09ca8f2c68123c9464638e91909f270da47c947df83a61f7a23ac57908e94bc624592f0a5bb18bc96e52e985aa4ba29a2c4e726891e8601e87a0a4d71a74935488f81f6223a446c06511191d9601b8764a78b15ec9e24e8988f63a229b3c58126cd4d6e2be935aa5ab1a0496a53918cfe4e42956c2e125594f2e2b5924ca5af15ec96b40b9824e02e2858c69b2161282634a8a0892bf078c4af491b8d22246a9c3c731270d02ee0f180baa54b013c95251998cda466289ec2d922794f269d393c90165260621c843700620e7c4c0828aa793006c00e828701ca10da9e2c1850ab54efe3a093b9830a15643888362a74f03440698287006210da9d1c49d0a2e221a9b9c4ad0b711d6e3ad9132a6e31cac312862305be0cfc24e8517110e182c9a3c213048d4cde03783a508354bfe169824ca5ef084c12552ef8bc21a5430452c1a58219d296dc71106950f661c583d8a55f126c16e866f0da1151e1088546a547169c9234b0f86ca2c3a94ac81709f92cbe2b28b2ea3cb0ec496a51d9a3b2479434486871acd47968ec8e0d0d1a35ca8ecc67f0d061a046b451c997ae1a2c6d5519189ce143a597c5730ae22cba884cadd154e0ec455a51018c8618dc3268e0aa1a7177c31150d18c9e18e469650c982120c0a85bc36305524622844c6510c9e349a833cda9076235c2817c62d0c86190469650079a4e4b6c690495f825e257a7fbc21504713f6e0f192349f2715a48e44f138e260e5c786c5eb00653a2e1c892ae9d130e3422084208ee3086c8c84535824e481a253c6970bda10bc339446185f61a7c18143f7821a07fc10382fb060609c62bf90b284a3014c057417780fe01f4069801d07cd050e034806702ee050c1f8825107fa3a2c253853484a3050c1fe846102ee050c1f880df019a009400a825109b60f1c1fb425184e205dc03480670ee239940d081eb08c2050c09983f10efa094474e902f0e86117c9e5477d8b02071a3b8c06702ee01a40a1877107f23a723b8c06700d20fc43be93ca88c3050c1fe877102ee050c9e383f108c24f323b8c06900ce05dc3b88535a77e3a721fbc069279e0fdc1fd902a83eb17043a141778ee209c40a1817703ea056429a49bf835a02c229ac3f100ce4e8c2538f1283eb05dc0a183f1137e07d429b83310a6a16149e0453587e2019c9d193d1205e232c3038631118d07d60fa8534937f05dc0a18067137e236429393a3117a171428483f51e1926fe0bb90d291e71a8489b47b591061c4c40b84e509f51d362b284e909f505de3da83f1028609c40bb874d02b6009400a83cb078e44247d5806b00ce23cc30b8edf094e3aba479c9bf026a23ca0fac1f506611d3699b81770f6a0fc41d2814300da01a40128015079622e47d591d90a4e230c198856b0b0a148c27284fb102e20fc2df417784e2056499b81770b6a09c40ac81eb07e2050c0368069004a005419885850a1222f429183c7221213b475e87430e9a1dc4744417784e205640a183f1004a005446181770a4e4bfc8ec417784e2056446183f1004a005446c83cb02ee1c6c7d588ca82ef0fc4138815911b214cc45c8025002a0f2c0bb83a5236a220c40b806d00d216847d58523242a139445f856509f51ec601e87b09ef74a542df4f1387ea3ad277ec1cd01f2) (q (ReplayFast.packedGroup 6 0x239e8918dcb11ce2eeca78841f14a20bf40fb82f320f24a1cab0c10f040e038c26f48e79b96448ca8b88e70e5e35cca788a9905fa388e176841f06d6396c8a748e79b96448c397830d2aa6545c4738d4305e2107c2568d7305fa558491348e79ae6545ca7882fd05da388c294956d1a6a161c473556d8e5e107c2568e5b28c1388e17684d900fa4a1c66d8073095e388cabc4dcba24635cca8b8dcb2ada2984527841f089e12b45268529299e294aab6d1230e321cbc6b995172585268e397841f095a268c2c287470d524c926e5d123061a554ca7c95171b9655f45e5892703ee107c256950f0b7e533c41f8be7102e55b277bc71322a20dc41a74dcb861a554c1b894f12af60bf42748ef70a5255fc5c08bbd03ee161c8cb8dcb236d55fe20f82f303ee0dd494391ff20f13bde17e84d900fa55fc5d38073095e0bcc77b557f85e64a1aabdcd732a2e55eaabec7190e5e35cc913557b8e3255e63979226aaef1fa49115287883e12b487e51238e5e35cca8b91231a822f6489394f1083e2ad417e81f705d2488c72d9286a2471cbc6b991232ae63042891c4e91ae60dc4abb8bc914be2e3420f844f176e14a48918be4aaef35ccabac72f2ae5448e2c39122aae70ba4ab45571905e51aaab7c143131155b638984e509e213bc27e914d02660caa992c2f106d64c925dfcbbf244e2a72ab5cbf1244e2b2aab4c7192acf0dac8a755658e322fecab1c36b292d268e2b189a30a7d558672d955b1cb9489e1b581f728ba1cfa18cc30d29f2554ca87869b06323f4c913860891cf2eec54c81f70b76239c911555f893210e2913c181244d55762778712aab7123c21c5559861a1a84a8a81812aa653e4a8786070c120eec8a65557869a470aaaac8270a81554e09e8237065555469b4869b0366288419587130bc64532aa7c36b17b9448ea5d9122aa4f20ac40c874c919b2ab4a938d8f05e22f3a382c4eb0b0e465a2a1c41f226a150c3828585119a1972aa6c3a52611552e1e0860a88a70a64229554985da2f02aa3cd970ae2357aaa2cd992a8715c46b055418426189aa9fc227054d54f624c8436aa774fdc269545f8bbe54ba18cc69b2a2a517c18c831b271954e636184c10dcd54de31386232a6b0b841235533842a5352a98c5df0c1554be1f18622aa5b1a6c9d7552b8d36183aa94c3e30c4d549e0fb8386aa2f51a4a8b444f89d2107c1d584a9089e13ea62bc4e916fe2e2c1d584a9083e315c227c44f100e206aa92c5852735463e8c791b4aa47548c348868317ad548e69f86851775548627484d2aa3f07040e281010165547620f91aaaa3713a489a5519803600c41e3550d902e211439787010e5a543427d4dd98e5e1cb46ec5517aa2e15b42b18d36aa2f34e42b38d86aa2b540c8c48608aa27336c2b68cf0a98f531c3418685177d5446a8886830d0a2f02a88cd5f0d222fe2a87c5e50bc653b2a86cd5507563442a85c5a725ad54260a1896ea393472433f868517b1315e3a684fb0ad6315aa83c72f0e5a3632a82c71f0e36310aa81c70f0bca5292a80c56b0aca3772a7fc2e906fd4c4e04580910196036498954fd89ce4c22458c143116146ae2b291aaa9f7158c6c854f9811a00a4a5251cb821e472aa7bc56329e553d63028742a9e748942c389a2a9e310e4a32c49928c9037e033806d019a037c26f841aa9df53740ed81c0a9db539401994eb83025292a74c0d30b65539e2c38dd2a9cb0c6418d8032807f023401f54e38bca0892a70c207038550868c084392842148aa6fc72f1122209c9128545157e107c54d54dd838207140808206a9b71cbc3968deea9b31cbc3968c5ca1d3222c87454d785e20dfaa6ac2d1050d534e07285b2a9a322444139134a99f161c4d191229ae735cc34186850cfe2f22a66d4cd1bda1a145f854cd8cfe1a2c5f754bda97a1a1433f8c10a997532c34186851795532e60786911ae9532655284ad15cd531e5f786911aa9517e303945f0c1d531633f868517f5530e31386252983127c1f341df8d42077aa36c72f28d952fe38d871f18e552f670c868b181d52e62b585631b1935cea5c8d730d223032a5dc82b104a465aa5cc6890d162f1aa5bc825105552d6a5a868b0d0e3002a5ace0d0d1e3032a59c14f0a454f662b793d8a9632db43478af8a95f15b42b18d508d831b0431494ad85a61ba2a55c5eb0e2552a60278103015d529ea538ddd0ad22da2a53c5630ade2d7aa30c36b28c152961b182db050d528e1328f6289c7138c8da54a1874a4b52a4fd39b1a315276340868515e9526ea4d8b3b0ada2da2a4dc5750ade358aa4cc49b0dd9525e174914ea92b362c2b38d3ca9271a6c37354918d061a0469d548f86261c4aa46c4eb1799522ea4585630ad22d02a45cd870ade2cfaa44c2e50dd5521e3478844a8ff1594a3f536da6da2142a42c57f031a0d8aa41c4e92903139c6dd4b578ae62d5a8e5c581239551fe1d891aaa8fb15942b88d50a8f720e43ff547987620ebc6735437a86e10e22fbc5f710e951de2b2856b1bb151d6346947387624c225abc5650ad62d5aa38c059079551be0b5826506c551b62749308a8d70dac44b54698aca15c42b58d4ea8cf134437653bf8e824efc4c0946589361d1aa31c2651f3150e6a1c8850923b1bb431485eb24210f0e307860907862472916d22d0ddd51860fb8f7aa8bf) (ReplayFast.packedGroup 6 0x2ad425694f29b97372c2569127238d372e0fb85be8a87209c42c854287531a9c3a18e2305fa06bc0b5857b0ac2476438c83a91aaa372c6f68ac917de12b40fb82f31c7a51826e5c72f1b9612b429494f30c8a370a6aacd550e5e55e21d4c719061a1a9c3a18e2303660cac113857b0ac2476439683a9177e14a477b89a393462b1277bc72d0e320ec48f28851109e207443e84fb09ce553a4d1d22717d50ea638c86a70e86388c0da81af02d615eca78856123b213a477b9135083e20a48d5883f074a0ec41d481f715ba268c52c43a9875216fa77bd575179219145e14e29902a2074413922509562ef2711c6a70e8615ec4f1c30d294a46241b1803104420cac2949168933b367c5eb8333156524366c48bcf06662ab2412ca99177634ec199c717244d0a8e1d28fd285370514174823f20050a4e170894282c30a6c412830d052606148c4832b155e04cc1b182651b2e2f44342857b06e24a8c9b48c3f1af636640a2836b05e20dfc3f487eb0f961e543ea82a305420ccc04981c303d6094c0b04825861a0a4c0c2918922ea0dc41a7829b052615ec9b491c9030a4a8c1b8830d23120cac8ba923106c60b6c3b88265294a008caa994f92a060bf43a58713130213942c2874518761fdc48688250e5a36aa3fbd2050fee070a486c2fd104a2f6455a8da7188e360c6a08145047e15b47149226904b20945dd8a5117062f34256814505e6406a412c36b05da0dfc3f487eb0fde1f2c41288430546024c0e181eb0b7615b454c8d35232e30c214dc293030a0c344868293030a540c186918906561c4c272829b026626744f18e0117f2551c178836b27fe13f24f1c293030a540c186836323120cac4c0871309ca1d142bd92a306e20a6c0999175246226741a7858518760bf45ef85712a8a2a7c6a38c331aba55244f14bdf8e3213f440a881d104212ac52b8b87232e2f7a4f1c1450d5640724cec293030a0c34a5280232ab226724c0c57b0ab626049e493a701c653824cec30d0526061414d899d2a0606141869189065604cc2b5857b0e261d0c27289a509fa161440b883f0b7216ec0fb94c8933b0a4c0c29503061a46241958133133a0a6c2b587190af61c4c3a184e5134a13f42c2881d102e12ac41f85b90b7607dc52784ad14bd26962bd8185277e156a4cec293030a0c34486d4a500465562255c72d0d0a51aa149c74b05250c6607184da8527545c1498dd92a220c646cb957317f10c662558293121a26dc18c490d89560a4c6ec9517121a278c18c490d861a4da414d81b3065606040b5890d133a2f045fe951b105622148968371170d267638c9511061a554ca7c89a51ac62674a87914d06d63f2caae8d46934b1c64ab8951a921b5444186829b02d6554ca7c8e23133a0c62149c4ab2a2e0a4ca83890c85270a4c25589a513de0c624d2d51709560a4c38c872f0632247c46889a518af1a4491342938956545c149872d121b548c1869369053606bc18c80cd01ba22e448690a305f60ba471d9226852712ac14986830d0a242418c4293aa2e12ac396871905260c6445f922712250a4e39684ab2a2e0a4c186829b02d6554ca7c869b18ae0c641b5890886330c3414d818129f20c64aa84c578e322244a368827074a548491286070b0a543c9e08996852712aca8b829309560c34a7c9553053605ac711951b10562214a8b8c570632249c1b8912d1205315ea8d882b110a113c5dc912d06e2315a711d51b105a217c20f869b23560e9430385d52a1e197448b833085371a6ca8a4293883e1c64396830d2aa653e434d936929e254540b581b52356546c1d2882d105e181c42f88970baa543c33180cd01ba0a4c14d82fb1f1130ee2ef9370922f1aa4473c5850e8d12ae47384ab122e193c700491791ce12ac48b864f1b31245e47384ab122e193c6ed4917aa2e12ac4738dd90c9e245a491c4ef2299245e38a830d1ae635845fd836b1122209ca8d816b06e24624633832b0e3e04cc39448e78956239c32787151ae6545c6f68c0d0e5e4b2c1b88c7891cf12ac327872d09561c546b995172ad61cb425587151ae6545c4738bc925960dc461d48e78956545c20f88e714be0c34a7c95531246543c39381f725f63bdc5f248e791ce545c6b984ab0e5a1c54965837114d5239e255872d0e2a35cca8b92268957239c6ec8d732a2e245c2558d9717f2559470044ab9bb235cca8b84ab17d2361cab28dda922f37646b995171c0a2ff4ab28d9a895737646b9951729e20bf494384ab17a2388c69c44ab9ae64a1c38c84ab17825524ab344ab8e3235cc94384ab2586295a255c41f1ae60c3494382fd06e2554ca7c9569122e543c17987132ac214a426c8baf095643f2ab0cb872ac22f7aab4cd73250e55961769568aac30514abd9018a50f55946cc48e7aa2e239c9438d5517de37b42568ac911d707dc4759222a50f1cb44738d732a2e0bf4ab69287179e34dcab08aaca50f35cca8b8719177e1c64a8b8d732ada4a1c9618a54a50f545c6b9956d095a4a1aabdc12b02a555b6ab587191b1d239ea8b88e72ad9518638c9460aadb1cbc6b982fd1b9655b45eb8d3f1566558617684ad03ee489c71d95611cb955b63978d730e3255b42569579978e489c552556d8e321cbc6b9928725862972943c1f705e6448e2df884720f31fc41c24dcb9b5630345738719244d))))) (q (q (q (ReplayFast.packedGroup 6 0x3c4c3168d8a88bb26cc4ed444f8992158c2b5873d061a53e403991490d3a19f41b88161294a0d8c01182650442113c5e78d8f1b120bb446682290fd21f2c150444f8b020c34a77813306ea0d8c1b991492a1611745588bd3188235f40a281f7089e488a22ec9db04ca1a7433e85810bb211742c2891908d6070c0f583810fd21fac3f7885b0f2a210c32f85bd0daa360c55a91af188d1176132867d0b021d1c2ad86a908ba197c0e1886303d648da264c37102c2134c7168185099214a4486c16b156231046c48bef1af920b6a5b850c899314a438b8e2d02fa06040c2816b09a60dcc18694f90e5a01cc8a4869d0cfa058425c83b7077e132419889b30b0e26c2264c4f70e2e0c34a7c872d1e2624342649225105e225c25591270c5a2f52264caab244e2f3225cc4c90e8e16cc06984b9093a126471044c98d5238a441684c91c66276c2c383309c5b134c1b9830d29f21cb403991490d3a19f42c0837102c252941b1918929de0dd4011822122ea48c417e85290fce47245588bd3188236846be814505da38b491351c993b61cb434e867d0b021c5c8e48585123211ac0e181eb0b764dbc4238e47224d47262ec87170d3a19f42c087470ab61aa420e845d0cba50b40e18863224e07ac723c7f105e60e1248cc5810b56153c0738661814a11ba269c373061a53e43968073229219f40b0866102d606140be84d30a52391c48c8ac5235738a43a38ef5893216ca48cc4a313b6231ca3089189c8f1c648a4869d0cfa0e9472384e709f64c2440a8827244a3b1e1b58bea9c8f2f849618dc4958b1604416846f0e8e02942d9849d1c41134e330817d030206141b9830d29f201cc8a4869d0cfa05842948ac50e8e134c38c872d0c8a55aa719c4a313b627cc99289129c53126c37c843c93b712e4a0c44d38d5217640b587190e5a134c2c384c91222107441683a50bb21d34a36881b109e217c96a865f052e19145f249119dea23ae9d0865c8993128c25c84c901ce276c9928910905b160423780a51c4201b494144d389d2134c416885f0cba107427484d3105220fc41588190b0223ac27e85b9074a04cc251846f065602ac11c9171158f00c427b4ac580e6452433e869d061a53e4330816b030a05f41b881810a521c64396858102c216142d9833101a612e424e8499040e2b1471083a508d60edc1df81c709ee04cc789956b0a061c643968815103a208444b954f0c5a49742739197158d38862c0846f01564fe2562c4e909a620ac40c84e909fa1d3409983a506561df402893f88cc30dcc18694f900e6452433e8581294a0d8ca77837500460994110813309ca278c56287470ab61aa420e8fd10cc12b1627285810b0a16ac2a780e7014a13240e1846f03d60e94280881725f123aea939520889f058c3ca87ea8753513c43d407387520584039844f177e3434a578ac517d6354425488ea889f01cc1d4844f177e192c688444f80e605841d487f70e5a113c7108bbf0ada2432710cbbf1b97192c66f4bbfaa1614ba412c18529dd113e396871700e605841d487f70ad614bca85864b175a489c545407382c20ea4039844f1b3e1c5c0b083a900e6113c2b1872f0fee2f5c32592271525113e2b1872f0fee1c645df856328f251b41b5864b176901ce29c94f1075205843fb844f104a107c6e58072932f0daca7f4073956233cc4cb807303ee3884723810700fd372e41281610752113c2b1830d0fee150c1b5864b1751150e38b841f0e5e22449e7946f0a8520960b083a9089e158c39787f71049265e2b1872f17a6489c558444f8ac61cbc18687f7132e113c6e58d55883e0ec43a691ab103605ac42f946306c5265e38c89970c9635526e5d573176135562b1872f1542489c5e149978ac61cbc5d39227150920f61d894fc8fef5124a2543a986e2058418683a90a521fdca7887e702d649b44cb95172a0e548c412890d133a107c2a1883d1aaa0dac44887171c66310455881451af935565288bcd03ee161c2dd4bef89d638a24cbc30d02c20ea429487f70fce05ac38c856b132e512c6aa8dcb1bc22b245f78db7076207dc91184e71d8d372e2b587190e5e268c1d88bbf98022e169138ada934715ac3a6946d102a0dac413922517c5265e2b58719061a05841d485290fee1f9c0b583710e5a51244cb8bbf13460ec477b8227065604cc281881f103a1e6444b954f09562e141308a55028a05924d1c56b0e32268a5dfc56b0e32107ca8d8543235620bc41e83b1177e12ac52c4bbf8ad61c640fb91b70956161c5f047e7a94a0d8c01687e6932f0584a24872d0ad61c641d485290fee265c5df47f7861a53e40b081850af652941b1837506e6006c011803104461dc44c083cd0b561d143fb928f0c4a1bb408490a30835265e0b094490e5a15ac38c852909d2265c6e594ef02d64724527836b29bd47260fb91c90b0e48949fb91b6a39315ac38c9227177938a62c394bb2449388e41388489b9713a429c856b0e320c34099813b09fa38a40b58dca932f14e42b5871902c20ea4294830d0e8254e4711832b231205ac0be8e290b660dcc3a6939b074a428c87e84a309aa53cc4cb92d0a1fb1bbc933841aa147027c1f74e23861a04ec0d98dcba94a0d8c3f3c03109ee08821d4c6a723b21d0c2b0857b1c4605ac1d49507104a24344ce85430fce20f42948dcb1556) (q (ReplayFast.packedGroup 6 0x207498a8c6c98b30c340c2950b23122f5c6e14c4d8ad605841b887150e5a1a141b584ab105e207443d92cb061a313462c84e909fa04cc195918902d6546c61a92b7258631ba626d50b27ae31324edcbd313b615b469d8371188244b444587f106d64adca6b8da093b72f4c6cf86850e2a276a6a3c66100e605846d1816100e6301470786850e5a37e42b5957297af0cac09993ca8cc3192433049a58e2e453a330cbd700e6366c4d2950b00e6380c340950117fa376438b866125864adc7024bd7934a351c5eb4e338d7a4e6c37492b90dcd38b634784fd09f604cc2fd945b0ef9388e41395209a8f19246a34ded87620ea46f68502977f0c348c48363065609940998bbe9a8f0c34a8580731a8e303c5f9864518224adc6decd551795353e2d787469a8f01cc347950b29b615ac38b956298cb37c495b8d5897af19245eb47c5858a1f125ebc9a500e6542c6c8856317b6541c5eb8717244e2ada1d4c7170e5a0ea25ebc68f0d022f5a330ce031bba2ff46b1836b0cc12fa61b5883c970f0d3c1934ac589d226de392846a934b01cc298482d869e45d23cace2325a911ae0a2846a8ee30ec41d78ce8897350448f2444f8762113a235c82d0a81113e1d78ce080e70dc4227807302c2318c6c9844f00e605845fa8df508d63754174877088d701cc0b0844f1bea1cb438c8bf506d61a142358d5b0ae22244410857b09721d0c4d285851b7a139c3929195159d11ae0398161089e2fd46fa8581258a37dc178846b1baa364c3b8c36b0d0a1cb438c92d888d70dc4227807302c2318c25c8dbd030a2fd42c092c51bee0bc41b5830d23120d8ca778acf1c661dc4099814506fe1fac17e87951ffa400c1298164889f11ac0398bf906d61a3c38b8d97136e4adc6af9547076208a4174844f1bb2453a227c37118ca2b4c1868161030a15ec25c918929de113c6df8e33027a13cc0a283cd1ffd26de23580730c8a3802404c41f12211986396880888d72e1c330846b061a01cc4db8ac5061a545c340852917d20dac2a1864b19c12fa63258d0a979f0f8c3144b8788d61604962866100e62e1c5f48bcf1a8e15943228d989a8f19146cc82290e2e1cb4340887d109e4b541d785291a392fa6039846b0b024b141b58bcf97f6190c2948bae970f376c32185291a15260601694ea88d701cc330846b13020d7c2c089b70ac21a0438b8ac513b70dac396949688d71d0c4c0816b0cc201cc0b0830d08d6545c35389b713b62b165f48d551781276e340871706d612ac41789db09d2150c2a085850c664e6c6ae49db8d02353c1148ef6936f545c3408d87224e150c69c446b80e64b14297846b1a8d134e055877c88d701cc330898102fa0c348d592c5158a0dc417e846b09a615943228dda89a74b140be83730d021cb438b887d109e191450089db04525282235d2c502fa0c348d5874306e649b44db8d7b187e2abc6cc82ed09a6276c0a282292026034c2358ffd040e0c8c0e34ac586d6351a4edc08d13b62b124c0c661061a1f9a330c1850cc2260225cc4ed030a12e24c0cbcf030a1a0403991c91c5a15c41b8818500e60c341b994a5089e008c2728b871302295c8d78a9e970f30cc8d78b86930315ec039898117824b146a3c64517f526060c2830d2312113c2728363294a088c011877106e60dc47198073235e26046a38745045205143128ff9047e35728d7c57b030a53bc099836304ca0dd422e92d1014a070c0f5810f235e3e6420e846f074a0e043f4881709fd46bea2e88629c5b2f448d7830d0fd20d8c3e58265045238b28e4cbcf0d021cb438b8073108a1fa48d7872d0e2e1a0443d88190af6061418694ef089e04cca2351afa9fe2f425e7c18500e60c348c49175069a2f3c8934bdf828a4e0a5e7c185089e13942bd94ef02661cf40398bcf0e8e16145ef4bcf8af6061434086a9179d449e1b58bd09fa319f48a4944a9e2705ac0e04e33a4da054c016831b294938b617482a09c430ebc9844809883e20226f6c1332425378602a9260981b12b47bd4bcfa9de0d8c227813304ca13945dfcfd11231278ea5a867f0d0a1a0460149198bb2197a330c4ed09730c34227d2fd294901ce25c807286670ebca364073889e01cc8a4869d0cfa058419986611231268e9138a94923324644cec72f0e5a37b248cc56b0e32246456e9227180524662b595730c962eda330c33300e64524227867d02c215ac38c86450cc24b0c486c72f0e5a3782330c65117610cce227807322921a740b0867d2a0e0ccc2b18cef0ca2363a199c6611b422ad41998bd88cc319143288cf28b7b041c0e344b9977e113e227807322920584186837329f216f4486817d0a521a7433e86612972246438c816b0e5e268c1d284b8923337843228dec921b16f44f148cd8a5213da330d4b92a0e26722dec30d00e6452434e858106e20614a85845d294a0d8c8c494ef06ea008c110928f22ea04cc91884e5014a070c0f585bd0ad613f440f87f124460e141798c0c8b7b0bf40b08d811b3e36ac5eb8c4515660bcc11481451ff9134e0be81852356060404691490d3a132426983b7077e13dc78944d382fa02342c089db0cc24b42264c5b326e911762d5842b0ab5113e03991490d3a0dc40b0830d29f20dcc264856b0ac6113c0c2818102fa1174294890d0ac615ac8d58ac5076e0efc4d98d8f09ee) (ReplayFast.packedGroup 6 0x3e92632c4f50ab12fa612c82631dad2f9e38a936a97c7028c15e4bdf93d64f145e6c4f3086d10a62149166906f11cc214c83708521eea5dfc4e90aca26da483c143120d2e0e0c2855c8f2b1e5489a4ac98dbe1d1a261c4c309ae4b424f7c5d90cb918c63188e16938713a42738db8934b0ec42b8946c835b19240d6491f869e0c920d6c30d0359244e1d8891288a716849cd43338b3a27aa0d6c161035a26943fb89c313de114c1998c0f1bde13a44f794db1302247a199c1ad134a270c0b089ef08a626040b0852502c227bca6d87f7159235545e5833319d52b2638b8ef71ab221ec40c8dec88a706b44d289c302c21fdc5ed8d431b5a27bc4c089ef1b22107c2ec872d0e2e0dac2928cfb075a21f47b1884f100e114c96a49ef8b324b5a4e1c52702c126960d694f902c21684a85837506e6149429389db29b6270c4d28c0f1bde34c41b5856509d238824d2c16129f216841ba83730a4a149c4e181610a4e1494a85843f134a159463286431a29269695b950b02c216841b8852729b6276c1ba94f906e6477c354843f0e2e26942748bbf13de4e5c25184bb124e4c9451649ef83fa06ac95e8326934b319477b8bf305e226924e1c9cb228612ec6d78f99205d26deaaa889093271314299480f8aca139c3928145136e14340b588230382205c9bc47e782c211ae2bf874288bb200c407433386d60cca215d4f902c20614a52919b0046039c215859b278906b622e846b035a1f9c4c0c9810aca159c6a149819b2215c46ac47e788ba058429587e70aca159c3258cda8fcf058429587e70ae2372a3f3c1610a564b2a0d6c46b13de06b2266c6451b5d06b60d6856513960dd422e8161130253e43f384cd256e1c4c6d78373250e4a3c5f341ad88ba27dc1ba8161130253e41b88e2d0fce1334389899306e64a1c2c285a329da50548b881ad06560e9409989c293df11740b0898129f21f9c26692830a5654242b293da938736446dd8c6117be2b324c9c37309764e5c0d58b8692270ebc675454387624be2235c91313de11ac2a18bdb1b7a303a2a1c9ef122611ac562872f0fee150c48fcdad1aea0daca39454393de244c2358ac50fee11740b094f90e2e15fc2a18d55135a12ac3a187e7105e1a9c0b5817d1591150e5628d4306d646bc3f3446b82c215fc3a186a70a560dc422e87e724da05f40b594f90a8627cc4c9891f17162f8c8a1872514ba16142354993878a0dc422e94f1132635543258ba693272e0c5e68ba917760eb420f8a51028a40a22a1c45d0fce05f40b594f90a86264c27484eb1b01264e0b0857f0e861a9c29583710e5e1fdc97e8d81138631148a187250b0a11ac55945438fee264c27484eb1a6a0dac2a1499382c215fc3a186a70a5611743f3817d02d61cbc3fb94f90e2e264c1b584ab261220bc4cf8ac98a8216148a14993959216148a1899306d6449a564c541105e12aa4f7c9130fee11744f78ef729b636446dd883d1ab127be22e816113de192c2958bac93df1fdc22e8ac913de26644d989cf0e5a2fa2564c45d0fce05f40b0857f0e861a9ca7c91430b0a11740b0852b159246546db84e71b19465622e87f70e2e0dac25592cb103a139c6f68d449593058429583710fee117438b92fb0e6e1bdc396950729b254346db8ac91046465297dc7f708ba4bec6c692fda8f20dac98452fb8e2e12ac40e836b0fee11749658ded26124be61d78cdea597192c67751438afe450c3a349f389d25232489c9f312254a3e0b0817d097617aca7680ab1f32168c4ac94150efa015c0d64f998e8e4e5c366895897cf18b46d44ac589d213ac6c249f382c2452433e92b70e5e11744c094f90e2e1f9c26689f3158a249c9da836b13492b160b094f9130211743f384cd06e60dc4716871302fa05ac8a4867d256e1cbc25d928729da0864195813303564e5c2c285a3282a06b456283a51f322f6c5c78be717be2982562cdaf18fa2bac5628dd2a50f0e5c1d081ac9f331c5c9614e2d827a2e1a4f9c161229219f495b92830a56050cab792c3120d244e22e92b71f321c5c71689ef122627cc39692c29c5b0584a7c898108ba1c5c7cc87e7099a10fc9418ef729b637bc6328d9117e636ec25582f110fa139c40e93f30f9a07ac71652838e2605f422e94f902c20dcc941832b22e208e400e8059035a519421e5283897604f40d593970b4614aca0a90af035913360be84f7004a0e5c1cf8373035b15fc25d846f035a02949cb85a301cd12ee26684bb01cd11760b094f90afe06142ce94a506ea4f143a1837300464efc8cd845d01cd49763278df6a4274e8489a51c98a460f8c29b51af82d6449a8d5d55f2841449e396856729a13ffe3898f0d8bd23c327e8d4ab00653e66a6692b7298d3bde1b58bf29a8f107429f4c598f961fa2626c3b1287247925ebc4ef24e5276e3478681181d19869d08f9882c305843308d4713b6364c0b08bf51bea1cb43428bd71baa15945f5c7152ac52f5e1b5830d13f61c540c2857b06e20d8c631837525964fac2b881eb1ab6070c22e80a5251d2e1627e84e50e25276e6a3866102c2276c5c2816106e20c34600856b171244b4441881710522f5c5f584e909fa04cc195918902d644d45e192b70c9e300a5ebc30d030a542c8c48bd717c12e166a381610cc2276c2b5871502c231347e88c59121a2e1262ccc5906e2))) (q (ReplayFast.packedGroup 6 0x1b4034893589da169c29148c393fa28149d989fb13fa28140a189730a52274c1988585126a1cac82088c3028a36049cd93b09b0301ac03480671d1e3fa4130815f1ff20c8c7ce49fd93fa36026ddc50900052806184833493fb4d4c4fdca0113fa19144fd49fd9f56280431c89fc98cb1a648564c5d8946106a628c621232931161b693d8800f056400343a78b0a0e9a61cc57b28c5305e34994ba970702b46dd49ef8d0227ba5abc57b170524663408918960b2d5ca4544758d2e11d23d0c0ed0f4124fe2bb8fa090e315ec632422d8d4608b22cac72d26f911c638b908288df01848f5414983ca47da007c4710e8211ba003c1cd0291000e0ae800707f645dc438800f0006165249ec0851e3d20ae02591bc8c6f1c5ca43450b8e6215ac38c836522f506a6285873d0c6e305c4188c5d035231ec49f8b050afe4e5c2c285a118a21c742758c451fbe20ac2a0816b127924fe1b6850b8a1631142b08a69035231ec31b8c1710623174274857f160a04d427e881d0afa30e4a6c871527ea225c38e94bf0d1231442298c788a1718dc60b883118ba174c2d08c51035231ec38e94d90e2a31142b28fdf0a1524f60e081330eb613f241bc56710f520c62bb95028a1720c443d41a98a5630ac84681a906d61d0c5c590b30d4631e43218c6c835329a42858b0503de06a2285c50b188a305c31b908d0ba6167462e852b185624fc2d2893d0b46039c41b8c3907561d0c2b2867d28d920dea6c8c5d0b0a1c6405288370cfa466c0b58bbe8353311460b8637211a174c2ce8c5d0aca53642c2852718a2139c38c852b14d204d427e8815103e206441387af0a7e06a4049908f106e19f443d508f988a30ac61c83ab088602548478b8b276e0f12846c52718a23114273852b1856305c53486370ac215dc2bf857d0b8245e462e8b05187253c440f813503de0db41d587af034a06a484b853d1f86423484cc057231604fa84bd0990886425a285d5270d9e31cc94885a118a2167462e84eb0b0a305c2958c2b188a4884411850aaa4f4a442d08c510b3a3174275858501ca305c16f852b1856311491088230a1631cc31486252a3717a41f3551583de542260bcc171872132c63c84c52a35305e60b85251856545463c864d0a4e31ea60bcc172a2b134461595150d7a18fc639550d809201ea60bd51518f23144a93852b18f654343678c16aa4f31e4a8dc6511855305e344893f127a14ac25f8c7b0e3a0dd460b873106ca2f9c62255158b8a1d1aa89c4950e8d5446179914eaa1f1a6c71952a180ae0f1a910c637102e20a48bc85d30b0a167462e85650e9a14fc1d283ab075e107461c92a118d945e62b0857d09f60eac61c46378c6e29a247dc10f241118de9108c7b0b8e149c6288c4509ce1d1c17181eb127e24f431b8959160a0db447d4637a44231ec2e3852b185645e463c87470d9a18dc6395221aa1e4884582550fa2f231e42e3874705c624fc49e89590d9a5432910d17918f20db40f583810fd622148998c510c9a149461551798b8e31142e681eb127e24f43a3905b27360b8c4ac8b0514d204d42b9836d22f231ec29390b318a22e2c926881f0fe248828bcd4bf22f1543631a8c7290171b0c40555098ad213a409a84fd0f523e4aa83c2d725cd540e2ce85d2a9ff07cc2b785baa9f353e470c86891ae953e633f86831aed53ce026807ca93302340459498a9db46bca0054eb81fe02ca4cdc5650ae2266aa70c56528d9537e0af81591d25536ea89856b0ae23382116c5e5045a1822a06d40d0519535e0eb8192a9a3076c0df54cf8bca5202a66c2bf05820bdc1465371846e4dc2a5ac1c7038604eca5a54c9861649ca9d6c26905413e862cc92469cff3e8475993ad1cfd531e2b194cea9771ad433a54b7a8b61bb2a5ac08d006552be046808f06c55286a508d9b0ada350aa50c56b0ae2358aa4cc0cb01aa5382a23c091288d52360c0813b0389520634d8608a8e712f4a4c546f8ad616faa35c0cb01ae0beaa31c13b03060712632c18318c951861688288a8bb13b4389545b81ca516a18cc0cf063136e61888db8a3b703848ed545b81a60beaa27c2150515512e1868326a89307840c95447872600caa1cc43b0bc60e4c3064485847e36520a4c11702910e9e24283a6a8430b6c1465419873e10d2a08c34b279f07940a84923a742500449153c989ee049419353bf85be09229dac5091e3d4b5e2f0869b141219e410a92d6a74f15ac99353a186161c4a6dbc57b09ea060c6db953d0ab936de2bd8db70ab210dc0c19172a7072b14a408d90a6eb05fc2ac526d8dde49b43745371a29a4a3c9b2536ba35e1c4a9b2c13b064d4c5601c8074a5fb216432f52fb86964be60958712a5af19e435d8284a597182438785e30bca0cac95ec13b00654a3e1878311006546be18a91aea50f1454389528389da36da936c49509b546be18b8032a18b42fc28490029df33be486282631dc13be612c825b1df146561708248a26b1bec27d4dbd9b7a53727ccc32d06560c2c1a74db189f61d342738db09def0d949f54eef82f606fa716c4f1062e1c4a710c233058137b605693649b97015c1e3830b072d048e09181250e252fa65f490bd04b63bba6dec1dd038136ee2c080be9b73064c0df4db78af6155a6c6c207037d360631e89fc9aab4adc3a1857b086934d64ac80e70146) (q (ReplayFast.packedGroup 6 0x3c5c311865b0bce28aa783c9af2b563c1aad8c09101164d544fc841f135e13148b355af8e563a661a680d70052091c313870f01ae023404780d506c60dea49bce992b5a18cc39580d70052092476d823f069a24daad6c633142956ae0158017079956a6015801709a2483cad3c3cd08353c1e1d88f06ab4b13b42af55a38ab63c544fc4e999446282c06a80270c96260c294815113b2233c74c814523a624ea1e1c6a107854fa62ef85e30d4214a493583ef27d1568635086069f3f1cb4341857510893a1601784f31d0a3e7c2ab559f969615ac5b4559d8ade15ac5a1559b811e02440095599857e040c05855978b4e1d1aacac36f0ade2112ac9d2430c491fd644a8ad08ea31d443fa446388c621faac8c5af20b5563e26a86eeab1b1a642f38674ab1709fc1418238ab0f1a4c35b95870dcd562634d94932b0f55643745585978e4bfc374540fa8ca503c21b55838bce56063638674aaff0bccabec73106ca453aabdc55f0232148aabcc2df23ae091c10e8324aaeb0b7c4a15573824600ca7edce851fb6155a9d6c367275954fe2d39566a3a31c4c1a2c62b23a20d1244ac89515aa54fc3228aceaae309ec1b14ad78d8e188a1a2c2df068a091a54fc04f016d225644a957115ad2256ab985e90e1a1af49cd872b153e55d444a8628aaeb0b7c19f8942953f230c4628e330d3e295c34e8a9f2ae6179c569953f159e14a45578abb0ae20ec48c6881b109e08a496a5573a736161435e953f159e2314461957115ae1cac3118e330c4a145c19f83d10d3a2aec5338a9f0e4a2abc2b883b1234555c6a9f8649159d54fe46188c52a1e2b54a9f81df2ae154fea9f8ad711862314a87864f15a955b61878324aa7f55ccab688c3118a543c56a8a9f0d12177c2948c3b15761aa43638aaf09ce2b4c2b8872d2aea55ac52b836b0ae21c64984887d074a112c3e6953f0c1555d638c86dd10da205c27d83a523f21a8c9928a56aae7230c462950f15aa55c63288a8caadf55ac17e556d91862314a878ad505da295cab5c6a304664ebaab4c6a30c1130ee61d8746a9db53b401955078942541aab3c6c70e8d559621893c4aac31b1c312555f89da506202fc05f00c2019474c5559a5721d1a9f4c3bd27d2499c30754eb8aee15fc0c64047808e53aaaaac0512409468e8c684e723454d262759348982f179c60b55518d42183a2acc121024a1562aa7c6b50ee53d560d081971ea9552616e828ca07f1c8c11f8a009f8312441f6475f8ebe44927dbc7190ae621127adcf5b033a065c7b74f5b9eb6068481f4faf9f5e3cca7d4cfa91e513eb67d681991f7d3ebe7e081991f5d3ea67d481991f6d5516aa295478c7a19243278e08aa8b551470886391c15551631986451c2d549e3258e10aa07474412454fd84420a12a6fc1e106c20032781c53d1e053c5678a853d1e21536624c89a8a97f08848c94e8b880e3a2aa5dc38f09060f5aa45c68b0d0e2ec2a43c0cf01c61372a36c30906ad3e7e0f1818a83cf079c0aa4e7d9f3e537c73e5463955235340a28c3c8373042c0dc54478d3211aa16ccb6303ee290a10dc21b05b2091a9ecd34700964ece0689160a70b041c103534b83ee07cc51e43dd8c260f74a3d86aca04b1a5481250798aee16742ac4bc785c209325dec1e502a92e4e2b9935e9703161c89d490b8d7a188a484c47b09691b062b7936e80e724244858b9300e62f2c324864f1786543c5e440738e562e4c3608bc90c9e19143288bcb17862e9c2ef852b17820bcc5c086090c1619f434a83a50a522f1c0398bbb177a1cb42b594fc9703293c117831d177614ac5e081f70bbe1c642b58b8123f219f434a934a970315ac0fb890912160e949c69401177a46343dad079103d1b065c993b317021b045e586490ca62f0c5d385df2a5a433434d831d074a2eec3da8bc109a24e123dac56b0f6a44b2360cb932766293c9ec8bc30e2e192c5d3852b17822eec0fb856b0d8219f4349934b978e1cb491c807386da0d9403946c1a70a135420686c105f64d2a9ecc5df2a5a433434d823727b24d2c8ea862707220f1a9ecc69b219a54b42ef841308121bbc8ea862697274ecc5c0890912162f1431e863f0c6618e4391823f17962e9c5e18bc90a521a6c5de872b149e05142958bc1177607dc38c84e70ad64f6438685d50bc2420c5e3872d288e128c2df883f102e21dc9e58309026a01ce5c9807315e1511e377922d23b6469c0aa8fe8a7b31a6c3048fd325ee08bc18e938d08261bbc9168713234e04ac7f453b3a7b218f45e293b3177a511c5e491d3179619245e190cd0d360e945dd905d0eb64632a23c64f27b14ece9d993d9a3a62f2a9d9c30b1212242c31e86490c9e2f145e18bc90bbe248ca9653b18a26106a9bec70d0ab215741d0953ca6e71d1c2d39283893210d2929c4330aad48861b48844a3ef0164a2351eb8b4e4a0a8d6d1ad0a81471639881f106d23dea8bcc06f17d142b6707908f8d1a35d2140c28104ee0582846c1d70315420e8e8824aa0fb042c03381e924a541ae241838f07a90a261448285044619ca7cfc15f02ba3e7a820d07d20ee14247f650258bc219d27efd1c50dd53e8635b86e89e3f1adc33a4c658b0a16ea502c5e718c921ae344886a93fb40948358f02904b15ec41249fb8ada4dca4e9d0b302c10ce643b87d30671138e2b584e292e7) (ReplayFast.packedGroup 6 0x244045808d0f7e3ec24d0c06f0c9226824adc08b011e4afa4a8d34d00dd246e991891b00e502fe06a80cb040e07fc2bf895b26d202fc06a80cb03fe081c2bf803f02662544398806f06ca19244ee495b817e0354065820703fe15fc01f813312a21cc4037895b06ca277432089f51392148439449dd8e2a279c4de84e90aca13f43a1881d0cfa225a4adc0bf01aa032c0ff82070afe49dc4cd895a92c313a41b388f492b702fc06a80cb040e07fc2bf803f026625441b2959b265e4c7439881eb00de1c5439f87f112b62724334890e92b71cc41b2931d0e2a21ec40c895b0e620d9438a873f0fe219a4290935e92b74d7427e49519dd601bc38a894d12a6159439784e90e5213f43a1871d0e36207433e895112b6225c8ef836b0d7a2414997806f12ae19044b049c786ca4fca4cdc99b136a159c4ca42ffab36032c00b916101ae0bfc037808f0c9e289c773826321b5260e3278a108bf7192403740bfa6aa0354065820680df01bc05f89830bf6271c4fc4991803e022c0158027002e00a44c8813e938f024404685310a26145c2af49918af652d22fdc9830bf6240405f88339dd6258c50385630e5e0354065808b011a081ca4c8365037e160409989cd135e1c6485a881d112e246c34693888bf7260c419898311b602fc50381f101aa032c0ca8201132201bc045808f0052023420f89af0bf640e432d90471dd6258c13489290d4a0af415f92671d4631449834991812202342fd9042906720cc51548eb883e1a0c475853e91ef1a74a2a4833930623da2fdc16d0bf5198612d82631f8d14ee1d8850a817f01bc06c802b017e149c29583e6817f01bc4ee80bf0a7624a44c88eeb241e26bc419808f182e28ac4b1826926aa27e420f939b049e477c2c2869b13c24d243308a14932302fc35e89dc906715c44e6453b817e2774037869f049f036401586bd23be1b9c26883e6817f277441989c7145628bc06b80cb0122023c12789630a763a641b2935513f2277403780bf135e159c4c883e313c213ac51187470b0a451c38b938894470d94354932f142a101e38b942c817f01bc048808b0afa1a9405f9167080e264229dd35513f220cc127896313ba271c5158a2f083e26bc2be853b1d22264229dc3650e5a28bc51180d7003e032c045802b002e023c014808d12520c0417882691caa413c0b6853b12021cfc3f8866903d652d274cc92906020bc413490de938f1b1c4e34e91ab62107c35289ae932319444c849dd80de036401583ef002e00a4013852513b9271e048808f138d399638786228f934eb413492fd0f91288e343867f142a566c5154a1f8d164b0a50cd20122490aae1fe82aa80df260c0374a0ba6a23e9a4eccf65206a06747da4983a3a620ca49dc08b011a06fc06a80cb040e15fc01f415784b6098c130909c80df035c06a806f1dd60dea037c06f11ee28ac0ab826304b6022c047824f12c624ec4c189d926ae0ae499e917893b3035c065846108d645244e694a1135e1c64341957c930701bc0ab825b04c623dc51580d7049e258c49d802906ca1cb4065824913060c0c23086bd08d6434c8a489cd294250ec94b49838116023c999493b81ae032c04782fb125209a485c833f21b501be2fd890111ee28ac0ab826104c624ec03747078cbe1c1c1aa493ba65e035c065808f011a0bec49482692152436c82783231efd01be47b8a2b02ae098c0378a150e2e192c3228681132228bcad48a07126f15bc1b4873103e64fca47bc08f2b36285431986451446305c51748f192a609a44f8486584d2254c20f894a8f7b06747b3415782ae20cc3de80d70196219417d47bd8f7a4cbcacd808f23a63bac5158963125209a41748ee490cb4cbc0ab48359eba3eba419ceeb07b917ee7758962884315bc9f243dd81ae03541bd43c99e4e17ec79842cd91ee18cc47841578f7a055a127c08f011a4b1a0abc1571d32093c8e995ac849f474c51141579d3224dc06b8029049e024404783c902ae3b4c76e8f031dc6120c1c78613059a1acc5058a1910ca0a743fd8a1f0c860f5a0abc0d50122009c04786171416288c49d83dd0a0a055c32588cf028a3a4474d8ea10596120c1c7865b0d6651ec93843dd8c2e282c048802b002e023c4ec852913060f2c1fa86431dd23c2478782cb09060e3c32d83dc87930f2430b8a0b144620cc4ec8529084120ce30b893b01aa024404580270a0a055c32588cf028a399474d8483071e0f5c3fd88110c8a096450f8e9302ea06ec74e80f1088612d2210c64b13050f2606b8029049e0f249878e8e8793035c014824f07921d1477043c9811a3a940e880911dba0e3c241802b002e142429e8597106a20cc3fd880307aa10841f883f5087e0f2476c4f039da6196c7714eff80ca03c48f94ea98ff60f5a74ccad71d321cac5158091011e3b9c77f8ea90cb63c12754ce9901223bfc0468ea70e5628543a286bd145e190c4c88ea91e0627e2775c08f011a4a6a74cce991dd53c1e446924f0fbd289e4928a2704d22582775ca151dd61af499c4ea981220234754855a9dd7035c01491e70c512b5e2f38ad69d530364065802b002e15dc2bc84df2b4d24de048808f011a3c447758ea9126e56bc50a95a30e824acc515865b1e2e1d1478a89f90af23c1c4e655a3ab461d14ad555a3811a3aa404895a2ab57023c77580911e22)))) (q (q (ReplayFast.packedGroup 6 0xcfc65c916280130024005878e8b333cec07280d10902122c24684871e6e3ccc79c8f3507ca0f8c73d85e7182e4b042cc84e09cf7169c8c04e7184be3cb2736c509196f1d1479c412982524be2628c0670212039a513c6d305f9288e16382cb1e5a492c795440f813e103a50ac39724f503f607e83f310221b6c484421f87e63cc402683f100f9087600d8031043e0874208829507ce034c03d49f5891227d479c407980f20b5c42bc1db07ed01e603c8f310716283479d89e70c2649c436a8f2d0ffe499c42b83c90caa1c9c7cc4a1181fa1b6c25b4a0d87f60fcc73180791e61281e1a18f2e94070cfc79749f5890611f479a8f37012241f24f8c2591e51279e12c825f13cb3cbc79491e91e4d27763a28f3a939309549338f26938b028c0e349bd8d3a4e4a4dac0e71016416c24986ea92c31cb44b049a7864a470c4d0c055027d26565508b331aa234eca8a8c96852b144c3894291852a0a641488f46852b3d0414a8ffc930715ec9ba49618e5e1cc465b495d8b0211b24abd2cf1fad254e4a98fdd088e3cda4a9c44b08823cd24a8c38b24e1253624f8c510c4200c41f7494ba0ce382a492c01d07d124862d1905a923701641e649098882242248ad21d0969243e1b6856f1ce110861b68420920b241412d82551d89241684f82611dad23f60f0836291f323e473682591cd523e612d82631ef123c60f1854d031d23b60dc815691d3095412d8ed091cb233c471d05f04b63ab2467c26104aa3aba330c66121852326096818a8cc3198412c8e7a82af233c0ab88c9119e055c76148df8216543246ec68f229d233e12f826104aa3b52464c2591d7d23163468ba6918307dca0e85ba91770dac1b68aee914f013403d4865821201fa401c69302ea1adcac387470dce16142e283308f7f15cc2ba8d3c8bf71a0c893424f8d36177c35e824f0c450bfe38a914e852f0d94184931a817f1c745f340818e1a242a037c4ad0b7d007e3df8351003e17ec04080bf00de022c0138017011a0a5c4c882ff13ea18d44f693af267604fa14bc5fb265e1efc1a8959b010202fc14b806e803f007c3dfc08100de3bac986401f817e007c1a885fb2b360204037932f052f193c14b465986ce09a4178875e803f1cbc2fd959b010202fc037801f011600ac00b8029026619643df88fd265e52d498e89250afe27241b387ab14051efe327806e8ccb0d9ca7042ff8bf64cbc040832305fd19660138017032a04fa2fdc5fb0102260c037458b89d212c609a84fc852f022c04681bf11fa289c7b44081817e01bc045808f011a02040df8991052e12c44f8959b182e4d8c4f344b180de020400b80bf011600a400f802b296a0a5c2c08eeb270e02340df8133119e1c54258959b265e25744e2891b12c22482258c29700de023c4a88c170c92283214bc4b10102005c05f808b0052007c01594b50b02233c03789a1011602340df813313223bac00b8029003e00aca5a857f0b020a5c1b293870d06162c341808b011a06fc09989911dd6005c014801f005652d42c0829706ca005c0458029003e00aca5a857f1dd64e1c04681bf0e2a211444b87e9103a196445d91c7137119660999340852f005c01583cd270e0244047894d12a6252c4ab84e907621a34626841f21ca4c24113829712b62412258c081017e022c04681bf1dd6264409988cf00de1c5499784b1129a254c48290b5103a12aa258c081002e02fc0458029003e00aca5a8581265e246c7759387011a06fc4c88133119e01bc38a84b1122a243c85a881d06ca225a258c081002e02fc0458029003e00aca5a8581265e246c2bf8eeb270e02340df89910266233c037871506ce162c258930b1329162e4da87ab13c912c613483670102005c05f808b0052007c01594b50b024cbc48d8eeb270e233c03787150cca02fc048808f083e022c04080170052007c01594b50b024cbc48d808d037e4cec33185d524ea1822040c08100de1c9c9aa93210a610b3689691a92249020604082cd09623bac03789a11f7202fc0378649012202344f38957119228340b681ef083e410a211c269084512c60478c1712a1108e048808b011e023404a8f831eae107c0b6895c859b566c05f8027002e04fc775932f059a23a448a88f11ed10b3605f8081002e009c09f8eeb0196024404782cd114e237c47188f911ba107c1348fcd20e2057c8b08eec859b3bac05f808b011a3da43df88c1059a27144d3895d124204d404a816d1e450b367758865083e01ca040c09101162394007920f11da0ef403780810c92279a040c0910116003c1de83f1002e009c34e813f0dce0e947759387241e10fc05f88cf0da601bc393808d059a3da43df84090a6220d42828483071e41ac3fc87fb10062044211865906da020446289b9096204d45034081817e01bc38a808b0102023442294e1107e22ec4a689bd239e07c48e2816d04d618bc2c58eff1ea10b3635e82cc91db01bc393853691cb01bc2638727241e14da467c01f011600ac00b80290ac2239446794b511d2159c2b188ec91cb022c0468991037e23942b985750ade265490789b891cb23942b8856b11db238c90788ec919f15bc2b49359241e2792460c06f011e230445b841f11a6566c46747bf8122022c04687bf13ba410c0d08f5e919f232460b862f119d281e045808d1f8a3ecc0cc8f3693bb) (q (ReplayFast.packedGroup 6 0xb5c0638179240608041978f25021a0dec0c081fe82f30304791802f005a021c0448f2b02f23cd2100c2591e5a0b5c06380c31e4207540008f330a1200ec08a91ed02ba3a8c731407980f201f20bcc49b0cde0a340c4843c818308040bc8f3b01863c8404280011e6600ec010802700c60b5c06380c101ce314408681111cc63c9479b815d08fa4ed465b40c182f23cec0618f2103a202140008f3300c200ec23c849b094212543c08f351e723cdc40080c0840305e479d80c31e42074404280011e66018401d8f2d01ea11bc3c088010402126c25084951e6a3ce479b80c1871e142406083d484033cb407a80c31e42074401d808500c211bc3c0883b245e47ec161832f040205e479d87451e72123479580751e5208440008f3301863c8428481d1007600bc03185970a7214f479a843d0cae490413a448d80023ccc0618f2102f23cec79687451e72142407a81d100760214030846f0f0220ec01785970a7214f479a866f087911be0bc8f3b00023ccc2448cb685873cb410080751e520004799846f13ea0b0a237cf2d01ea05e479d80c31e42074404280011e6600ec08a8e6d240508060bc82e31e7505e603a8f290f1e0b540008f3300ea3ca430c80c31e420454010802700c608040bc80e901f6039c79b8493091e3ce479a92411e0d05e603a8f290f1e030c79080751e520004799848b03a200ec04280610f0220043bf8839245e1e741008619022a00bc031837b06a21ac435981790da6195c29c90c91cc60c0ca0280d31e6e10f491e8f3484030004799848b00ea3ca430c80c31e420744042806100760454010802700c60cbc0a3877f0f02480c3aa88010a1209641208f391e5a004492a83d707f23cda0a3c0011e66030c79081150042009c03180e901f6039c79b8493091e3ce43e08f348273124c2e285b280eb00b416f8a03048d00060008f2900ea04e2000c0751cc60004197802d24223a4203ac411003201f2004c021004e4ae2000c0c31e42018401d8115005e000423c849d092e124424f8f391e6a3cdc79d81d5011203ec3c092031026141400483eb07e2102479886d512110026000849d1e72030c790847903aa124479b80fb0076125c79a808900c21dfc41c849f1e76184436a86b08003006403a80091e6e0004a0d8e628003000479680091e6e00bc03a83e709e214141f480c31e42018c28b8f39028e0574792833b0ba2138426d92b70401051e07a80c31e4200ec12b8f29018a18840968f3b1e46123449e400180123cdc017807507d20f9c010802700c6000408888791d4249242cc4009805e01d41f380090a2e3ce2004c0fb005e01d41f4861107ce13c428280c31e4200ec08a81d508fe480c04280091e463ca409680c480eb104473180751e523a44016806300020b4c2c84075882204e2000c2d501863c8401d81150042009c03180e710f23144074810d1e6e398c792815d039a051c237917700021d9c03a45919d5e3cec3108248884f095c8b08e628187030c2138f2d05a63ca44e48138884f3a6406180d11ca110962f395608187009c21280c3059e3ca2212c0d301863ca412d8e631ca63cba167c06304b2096c7968c511cc50b1e79682c384ae398a095c66b0e25031e010802700c603a407d80e7092a3cda061ca070185031630f8712818700b4123403b80760b0c0168247140600ea060c3fb043e398a05ec61d0e2500ee161802f0032008401380631e520b1c1658f2d1e5600ec6288e63017a53941b080c1216e094c79340c19e520b3c79d8cb71e520b2c79582cf1e7619bc79a8657017a0d847918351058e3cb4013803b00424ba47928a231e6e031c06281150b6e14f43ef87a3100a20ec21384250b220e3c9678505110e3cca05ecf29058e3cb40318027058600ec6288e6300424ba47928a231e6e0b2c79582cf1e76031c05e802f005a0a34336837b062e50043a28ee50d8e3ce40958cb91e4236ec799403b9e520b3c79d849b1e6a127c799838f09423ce40108a231e6e0b2c79582c71e5a031c06280c301820b0c08a802d0d920a1c14682a906a20d847938f23041a14f43ef879f0f461d3c41d803b0b26398c2db8ea494470b3c79d8063092a288a772c66d0e253b6624d866b25d93b1632d8f2a9d87090c3124eaf8902122c2438f371e663cd4048887880eb101403a4ead9e66184c799838b08fa0fc41eb87fb10221b544474c5d8122018c24c8c5d05aa3142751c2e300ce018c084801f06061b0c0734ea185ae482274dc25504b23c9c8ac8f2c80c73a8473180631e66104475140fb81ee03ec74d4ea580163c9209cc25b1cc5018e03181e51e41018e031850903d23ce203cc3f1082e4a3479840639d4a3cdc0ed8f2501f611f403c8f2900c6072406780031cc6078479180851d5a04e43bd87fb07b60fc403f41399d5a3a9479b81db1e4a07a479c85b708fa01e479481c9058e3cb475783f102720f6a757cea51e6e076c792847d01f6000c4328e629d5b01e430b8f289d4b3a8473184191d42398c751c0cf00fd3a8603c825b1e511d7e1b2875e9d3b088414640f581f203d474dcf250016398a03cca03019e0384123801b0426458403c8e629d33098c7314e9184c63cb273dc32f048d32e624f83ee80f30984793400b80163ca403c878f84b23cb203cc107037201fc79b841100f23cca005cf2f05be) (ReplayFast.packedGroup 6 0x8e2213c04b00f91056398836926bd0feea75874287af1a7489b43d5846e435a1e4c693216201643c1438f91d23b8c13090a6871b0e34471838f0b6e3b321c7d0a504b63b3a1c6c8cf04c2095477085b71dbd0b3e09e82ce871304f486b433da63e182a19dc5df2a950b0e0f783810fe215d439f41fd83fa477c38e871f18960dc41bb87470b4a168c38d8db51af20cec5a6857305862f7419e86491b650cf618585df265a4364119821d02460e5427b42c383fa477c38e871f18960dc465589d10e3636d44e786f70e2a0b0a19dccab13a2273c38a857f1a6a1d0c5ee867d05d21924abe8db30ae21a846a242c385d2287cabe82c30d1e543c6d9430187c6373a167c23121ad0b1e2b982ce83fb0b1c38e871b0e3e1bf438a801f0c9e0b0c35e86c50d86316c6eb89e91b6a379c2d083711b160de465a80e706ca135c0fe931b17da0be434f86ee859f04d447a42c78e3a1c6c38f86f70e2a1b1c35b86cb0d9227b46f48c5b1bae27a46da85a106e2362c1bc8cb501ce0d9416381fd2a2219f434491371aa507f62b085730ba607f45ad42c78e3627a44f684bf0c9a343a161c5211bb508262628208855b078c77a427583c6064a137c0e1049109060fb913a843f1a7c35284dc843b1a8c306421183020d8c15681be841b139c1d8857109f508161b586368403105493386ee834f006409d951e82f310c43e14147ab3e15cc2b78d9a825703348e5810f23ee11ca07ed50129f6366a057c105015d03ee3978719177d03d63528dec818f1a2c35585db0f91030e0f094d081830b5c371830080f70e349554079801e1a948c0857908ed018e80392dd205e34ca026c5d30a6100ee18e8a1480230b4493e400b8436475415f40018002398c12d826113c900060058611000200440268f2c8023030c000800b0c220044799807b1e76007c033806308fa0fe44f882e101ce126c01d8f3510220e3c7544001801618440088f3300f63cec00f806700020344084810b1e5a3cdc23e83f900f23ca412f8f271e5e012c9a38213067a00cc05e8a1507120e7c79883d71e6a1fec07e407981a6034400f82ce8017007c0608f290016034406982ce8017004479980c11e52185c03d8f3b003e002c792806700c6031c4f88f2d00060b5c03c8f3701ce3cd423e83f909420e3c79c83d722aa223a063c0111e6603047948617009a3cb436d80c2809b0044799807b1e76007c0058f2500ce018c00182d700f23cdc0738f3501f611f41fc84a1071e3ce41eb85b70ff6204425992cf009a4582060c07b1e760b848ca92f500363c9c8b081091ce101ee06086131e661854794861100f6034410e824880f7030430886131e661854794841100f649bc49240c18182030e0dc8f368183279c796886500223ccc4f38f2d07f21b5407d800b1e4a105c79880751d5a1fec79c881118ba242479a40118182034c24884971e6e3cd40088f2d01860f848ac88a71e62003c967953107920ffc67140c38182104474d926f1e51004606082e501a6039412c825f1e523c9c00883e124bd030600f806700020304796825904be3ca47938f2f0096084c019839b073a48ea060c01f00c6042492189c91e5101e624d82d718a101d623e83f3251500ee0058f2508fa128479c821f0b6e2842008cf2d0492084c12f8f2680131784306400382223a82000c02f00023ccc0608f23025a04bc0018479091612242418f3b1e723cd42a9812b0879000e0608f2301863c8401d81150042009c03180c71e72002400880f51e7605e425080e700063cdc19d926302163c947968e6302ba3bf2001c0f51e7601d479480c71e72008401380031e4a002ca8382c68007004407a8f3b02f2031c79c8147001201d479480011e66030c7908061007600640e680030ef6398c3fd807881eb031c79c8011028e00240608f2300023ccc0618f210032008407a8f2d24c63cdc0d38f250006461473141a78022031c79c802101823c8c07a8f2d24c63cdc00480751e5200ec0008f330c32009c00592e7021a2834731849928b60c0c97882531e6a1b4c3ff8f2710720aa476286ac81eb01d44f8401180ea069c7944009818e3ce400880fb01ea3cdc0048f2c8023030c790850500ea3ca40638f3901823c8c010802700220734792800b0b8e398c10082571e5a26ac97342018b8e0344072916503060812008c0751e5200440d3c2d50f1d00460088179034e3cea008c0c31e4201d47948011065e000479980c71e72030479180610076018c3c0922f0fca47ec100823d04b23cb43a28f3b24ca0dec795835104de1ac41478a26840318644ee4011818e3ce44ee820100ea3ca40638f3901823c8c0008f3301863c84030803b004218640d3877b0ff61edc12c82411e5a0044106926307ae3c9c79b83fb24ce398a0d3c0011e6601d479486190d52031c79c80c11e4600bc0438089034e3cac79a84990aa610f4338862a8403080479680d100ea3ca400c8426840301d479480011e66030c790806100760b5c1688f3b1e56186404391dd0a8d051e010802700c603a407d80e709263cda063c02d018e3ca416f8e7b018e3ca416f80c31e4207540008f330a120304791812f025a00ec08a81472406021c0448f2b1e6a0d849e986710e25051e01681470c220922063c8e704b23cb40618f2103aa0004799850901823c8c01d811500c6))) (q (ReplayFast.packedGroup 6 0x72e225903080cb012c8b080d125ea042c07480d301961de49339259082e0fc4033848d1cca188c03283270bce17a478689510276072a4a8c43f1e9610dc814844b1e9912369ec804b22c2034497a80cb0426019c30f83df235e3c5c19341cb8096458406892f5021603a4069877924ce496420b83f121a6188c93085e70bd201940e586a508ed072e7f786ed086e072c2da848d154207bc599448d8c8a192474240659e9e020c03241cb8dda3fbc23e84b310221fec0e586db154e07bc59c41cba03a405c4a8901480cb3fd4819901b205a3f9c81582c900ca072c2464f398d4a082279bc7a310892cb659785751a812cae5958b3b165a2cbc6bc447d88fa120423d91189e6b120436c84b69e674ecc1244f31823e48340a8434386864f62797d0d30bbe027c78b4473a80a039423946dd8d1212b436e86a90e8e16144fd4f2d8ace176c35588ea90ff11a443f443388665392795c4d70dd53ca659381f31a393c9e0e6904483a307440e690469e4b09fc90f49bf937e174a791c189119313d4098435f83c20d7c4644f2199ca34f41d78d649e3f033c07184e09e2f019c02495729e2b15d42b88b189e2751042b9857116753c461068b529e1f4d146e9477b89ea04fa2cdc5770b36156a0a7c1e5029d0b1604382c50ef511ce08884e084a315f426586ef08e6040c12842358d4608d4116938c988b09fc81249c1988a15bc4e04f0b8e1e1892128c47304a211b24edc9db180a1a147074f0989d605b44674f078d122242782c585228d21de43b838083e307c4a844f0383e605b43ec4eff82da51b277ec79b207d3bd6589903e9ddb51b4774d319207d049e0c8818f024e04bc01780e307d2148a0f1c1e3031d1f663ec946c9dcf0e4472983e89dc70ef43c14ee190861ece2c294fe85d71b1c3b941f9aa424fdca7f41cf8c7a2c8a07cc0931bd1001e184912d27d64c5c441888b02b2073c08b80070fb61fc48f7912528da0dfc3d98087058a065c17580f91dfa16240fc446388c60b0276fc1db252508d611a86069db31c3c386814d026108d637a82350c1d3b5e2b9816d09d246b4a3642df85be4b6a767c56f287d3b360988f0c9d8b0c0c15c4eaf9cf2098c7dd46d79d5e41ec36b909a9d5f1b6c36a907e9d5b23248cf818a9d5307cc3604ea589961bba750cea115ba1a045734ea383c24a4a750c6870cfe2b6a74dcaa10d0e2a9a74ccbed16ca07bc5694e9195aa07cc5234e859c0a07cc5be4e7b98a6155a738d2150233146408c92469cdb1adcacb444d888a11242268f969cc71c4474e4e538b5e4aea728c6c725811e3e3c7855c825b04b40c8467b8bce19ea2c5c5650b15289e0548a269bdb0e8476c4cb5885a3a122e4c685275907760ee85c88be700b465a41ad8be606b26f4c56f204107f62da81fc9bcf1a948d940c1822203026edc08b248936ee3498f1e91bf106446f47838d2a1e0a6dbc6932a9d118e08284629b170dbc808482b80ce20aa6bcc7191f951d4e38c8752862f0c5c97d4d558d3e53326a2c9d51aa90ea634683a8996f1c5487445358d164c920a4c535029132d600c8db6989b15c46264caba6a638ca4dfc577290911462b684508aa704044df42ad8aa60ab262ec055237925461fa895098b70b7c1264c4b8eaa4e6a5f6c1f728512f763178d28977f19246cf4637912e538441786370a7d2bb6384835692bb16e429f84a3083a2572151c4e50e1a0a8c27d490f83e6243a037c56d00dd274e2bd89d2944f452c0b04a238b4e4a8c29a921494234804a364a0d84924c042f28608940f1a6cac745ab8b56416a501d0d31b9e4ebc170934693ff07dc8db49f5848608924f8c309236123d638c88f493db15a40b689b68a8313a49a0854102663c4a163c719058d27a61b695108eb715cc09a875b2499279e2be945893cb0ec4273813527150f2e2ce874680a70f141e5805322cd16a62d489828cf71b1c3b9867b0d3244f24eec7170e3233ca4e8d55f0e2527262f385eb051926f629884d10a6524f61198f98924b0ef47e9447588623f6c27a813f00ae013c23a429f80ae0f2a148c29f05223d12491c10d040d24261a582df2a0523a6832900502ba3b5a471c34d20b11e960b6836903de3e4c3d2946c919f107c909865c834720bc4148897107e068c2dd48a78616248a43cc56b0e321cc44e34877a3720cd2004c695001121965eb803290771cc418488768fbf169c27689fe8ee31dc467c83ad1a81079e28c81e6862b1c3c18b8315271a3f4a385c5d70e421c2a3e4c5a30f831b343a347b7877a55423d1c36b06ca2bb23cfc36f06d22e923cec71922f51e3e0c5819103c6155a03dc48700f51e0678584431e111dfe7a59028853f024c1488ffb053e40323b3c09f07cd1d5e00d802d027d1d5616f92c88e9f00b4018951907860f2a359c13d02763c32356c057215d193639892208c8f44d48da447788ee15e421e800e8c7707dc643448f891e10d231bc441088a2bea318c05500a2071230cc125282d185632f933506a917be34c87428b3f0c2ca648fd08b3304840c64597a12a111c7ba4593809e02c22c8c09f07d5151e91d872a893f13d4279914c80c7018c880849f0c8e18ec704449fa202127c70844a18b3e260a24fc5f3220218c224bc031050a0a2c16e84a6892317bc0bc448d92a2122c3ab44798d3e26f2237c02d0032) (q (ReplayFast.packedGroup 6 0x19c03480f313fa01740108015275604fc09984330e56037406d8ff306f61204292950b1186289ca34884113fd120629884810b3a46d439489cf110224cc2738145270103ce0108015036e4eac09f872b01e614c42c2805d026610cc035939709a21314243830b2821121e06e80db090246d43948883102e121c244833306f512264e789990ae24932243c0db00da01ac01280210e1a13dc94987470c4e4f1495793b881e7161402e81b7275604cc0348067203e01ac474843300da14949e088c30ad603cc29184e509fa2074444912d0c2e189c49c40f380da01ac03492db0a4501760db93ab026601a4033806b11d21cac4e5848b0642017446185310ad607dc75980f30b0a4f0438984e509fa207c197c7f103db095c1c240f3a75604cc4ff883f102e42d44b989f680bb06dc39589cb086601742b2857113ee26b4262883080bb1cac4e581b7275604cc219852513be493440d884f0042005409f857f0916089c3a1805d145a0f5c90b9369135a28a48f28a1280bb1cac4e581b7275604cc219852513be493440d87cd0042005409f857f09160c84035848703860174a08894480bb1cac4e581b7275604cc926881f0f32205441084e70e32228c0108015027e06540348067203e01ac474805d065e1c940a292651c5e3a540b18f490a1a403c50f80f303da00dc04b84891fb1122e06e80db20b245d41bd4487812619f411382b7124e0dac17882a6836f10cc39580db019a081c0db84870a4a277a243c72b036e272c2458133090e07ac035806900ce3a5480281630f261e5c40b87ef249a1cf412b8386836f036c06681ff091606ac09982070afe07ac06e81b70e3e12343a191b509322224445830d22ea0d8c3cb87f1055e41a40b183850d26051478c44998e3e46d4444879702c6051477b894e891b036c06682070a4a10ca0dbc0db019a081c219852501b603340ff848b036e04cc10381eb08663fcc2408931125e46d427388831116205c3f8924d09fe15c41d2892d1e720f5c48186691281122e06d80cd040e512c8e185c72525121e0a28ff3128910ce395843327b6121c0999423028614cc246848b110512360a1912d1fe624aa245c817216a122a219c48d0e56508c06d80cd040e07fc0f581431fe624ac219890706d64faa219c3a5222e10cc35285cf26cd12367f9872b2846050c495871f236a220c40b93db0a661d34245c97312dd121e03480671cfe22c2219c99f137625a2141c185050628742198b5685071c441a1828306c5120638e871f126111f61b3836915f90f6e1ed8e0b0c9634b21edc63f0c66349a149c70f0e22189c1498e6485bb19cc33c82dd29f90f6616d8e62876b0ed463f84ad191d0ed625484af19350b263638c3a858b04bca8f41d18bca084c30441cd86e61b9c374874706ea49520a5c14b141506660e6819d03323f120e6c001032e3dd20a5c9d90342065c7a9411b8f9e1722044c0890c9242243298d2481130224a938d32811319148444085837e05840c9407b806a109a03ac7832b1501963278cf88083112c02083f3071601d43a883b4809b153c24c9418806b012c109841710ca44849ec916101a24bd419083230822499c032804d24c20a3c07480d3019648343bc841907e201ec2da8f39091a052c08d86a90c4617a421b81d1010a02243ba90eb006a3e12044c48110261b5425b408589020b2479a880d00c202140e680892109021675c8777010a415a0e8c06121de0b24843910d220a3e3c0e684870dc102268408f6d0112421a0a5c0670bce3c941a4814b1e2d046e4328213082e012c8b080d125ea0c8c9ec807b22420c842089267009a49843bc8f39051e034c065920d07e2019c08d861d06923c5c1b8814b9a6a4b7a08dc6110c4617a421b910f221652ec3fc876d220e43c43b08f9080f7012c109841710ca44849ec916101a24bd419083230822499c02692610ef201ec15e8ad706e24f4a03dc04b0426105c432912127b2458406892f506420c8c208926700ca0134930828f0c2203a406980cb065e1de420c83f100ce0abc35286990e56123499d92df1e2e00cc21b861d022a14c428281d100f6046c3c587910eda20040a590f91f2a44543b091108297122c1ed411b82363c9c0a5407b890201ec1ed87fd0ffe45dc41c811b02960b140e6903a80f701ec3c8811b20a901ee40287e5058a3e1c86e90f321ee112c03d42c589020b2436c86b083a301840e8814b0f2247bc40083d908fa0f6c87d82c521cd0f6688d83d922250136065841900ce47e42ef8f2f0e823cc43a2872b00992196109886500963cca432d1e910c93d1e20f947e89670ba41798c1081371c5c38c8da28113010423d84430966487404d4087810e020c0448f829e8b2cbc596cb2d16913d0609a8c4c9e771a7c9424f31aaba53b2432c2130096019c193830b048e035c1708e6507be4a3a1a4c713068713d4279803280cb01949ec83490686012c8b080d125ea032c1098067064e047c4328f3080cb4f648e991e900c93b361cf94c892a319246b4477f8e1a3b320e5cf4b0efe072c7a6406580ca12369ec830b0096458406892f50196019c2468f0d02420c9a246c04b22c24f6406780cb04261c4c193812f1e2e13cc1b8819280cb4f64025916101a24bd4065877924b2084c03380650c3a0c2c05e83270246186409f91a50a61) (ReplayFast.packedGroup 6 0x1e6a257c0070e5e1cb46888971076a12bc68986b70d261d1c1ba8fc90dcd12be397872d1a22190431a8d0d1a1e1a54ab386c715ae1dcc2d0916e895317b494144998c721914690448d8d263e82245c533248e02e490a4489a736322a243c69723650ed6398872d191a1cbc64283b51922121c2bd8743242e1a5464786411911121e3988b0b090e07bc53744878e6e1cd439883b519221ccc240d237196d0ed63988c810e6229bc2408c870e5a32343978c85090e15ec86583b4890f1cc453784810c762c2c10181351c8238941918e372732098470d44818e621cb4646872f190a15dc24085ef17211206398872f190a0f2c2938c830e5a323435b8c8f0e061cdc178837f0fd61f548d891d318250ed63988c890b6a1cb464692170e861a5c63f83b509b20f141d88e6088931a4c375443393064a4a198d1c10b7d0cbe00393b913d609ec1a1429b8e8e1aa4383425da9ae071a0a1c36d0ad226da094c59d1519037e397914481bb001c09e92bc81b704349f040cd823e0542036c12902a101ae3c08e6e80d31c0494a406789ce23d2012c2330d464dea011c4e9058d008609a8f9c802b15dc90b4007802a019c06680dd00420bec035800702ae0c8c330832f00d24a0473e815904b2360200ac025004201ac03380cd01ba0bec0ab8023002a08e422480db00da47fc2e694f5083500960128067019a037401082fb00d6008c00381570646005411c832f0286036c034898f120e0ba473e92810c9e47fc1e78988804b008c00a802100d6019c06680dd05f6055c11c8449065e001c0a180690a4e0d347d5852b125625fc483829b12d9008619780dd0866036c1fb84870916123487f848104660084477864911fe04d44e5402180420cc42c28007069a037421980db01be0fdc243848b091a08cc18e848121fe0334008869f00da009400a848904ba4fe41e68de71d7a0d8c949425d84ba1d1a240c02101ba10cc06d80df07ee121c245848d019a089c172814300da009400a925109020cc42c28233079a0e143a386b70fd21b8c42593f927b625944bc91e5130912361918006891701ac03388e489030084461848701ba10cc06d80df07ee0b9434f806d00ce009400a9251127a1d0c2b083cd0a6e106c25191228043037c34f846b01be10cc1eb869f090e037406d83f700da019c0128021002a04fc87f93c709021226197814311c204d49ed4487865e07dc46181ef01be1a7c0368067004a008400a846b07ae04fc9ee84d1090314ac20d893d079910ce06f869f065e050c035806708924a1437785cf250207bc23588e081bf037c2198a0f09021924516448181ba03341818449028614ac4c441a1a502068447c4449865e036c066806b00ce230c10381f7250110ce035806701ba0334181843281bf037c179806b00ce0374066830302ae0cbc00380db00d20c8c73e9281040e11ac0ff40df82861a8c352844912f2283c06f864f14251126003806b00ce0374066830302ae0c8c0a1844905e6262432480df1459112603380dd019a0c0c035832f0286036c0348e7d2502081c3228649131214ac516432f81ba03340358067002a008c19788c7089211840ab82390d3e4eea06fc025002a14ac06f444988920cbc46388b101b6033401280150a5222f424088c3040e0cc42c38743117e15842bd857911720f3445288b509ce0ec41b681f30d1a390c9844481916214ac224c32f118e192446c432f9162112429488d9065e08cc35193af0c7a232a197c00711621124294834f06e222b446c8715065e230c4b988bf0ac61cbc06e80cd11520bec174957d143e19f434288d51f422342224c32f1186001c06e80db019a01b40358069117a12042c388bf089223647d5834d06f64ac424388a905f60ba48624487861a008400a90d90d46468409f4449917a001c03580670e4e1122240c32f117a001c035806706622364224c34f22660dc444588ad0fe20d944cb837f11520b94219c23302ad0cbe4588021002a149429588bd11b222e438e91b51106205c1978133027e49342bf857124ee22d2197c8b10a56236429288bd0e3a46d444587f1127a265c45442418e5e20da0f6c0ad0d4a0b0206fc3cd01bd06de12d900280bb17dc984400780ba001c45c40f386ca51b2003c05d0e56236402e8433000e06dc46180db00d6019c01080150a4a22f489980f31106222c40b87f103da04fc452944b06da15cc0c5837f249a065c7538257209507b64618525117a44cc4418829102e15fc0f685d309a2193c46a41ed8afe16142ce88bf0aca15020dbc05d000e230c21981eb01e6149445e40f3a266222c3f880f3070204cc1b2944b115903ce89988831116205c3f891bf2499001e7f980070b6a017406d80cd00d6019c10388ab20ca3acc896832f1115001e0db805d03e622f445288ab0e3e44b4441881703da04cca2588ad06ca001c07941ed80ba42d44b988be836f14142da872b0a6103ce2b5918f236a220c44488171052210c4b988bf0e5e13a43a6935f074a112433e895d11690176219872b036e017407981ed1fe624ba0f6c06900ce01ac474912d11161fc412084810a4a230c0fb81ed1d65120680f806900d6019c47489b10a12096c74a424180d2019c896888910862204410871f13fa090429889b10b3a05144d984eb0a1909062928973118609044d940f3836e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x13a41b2830727360ecc2c291471a450c1e64483651a1a13a42b88d21060e348c2ed83551e0a1d1a1aac41f0d060d94094939e860f348464483651a1a1adc3a385850952099498183070dfa1c841aa8d010fc2477c4218a8f13fe345a183c6b70e8e16140f4869319120d9427481290bf60c1c2a183550baa1f84339882f1a8d0c1e2c284e9060e0d341a581410a3234042868823102e13f409991c289530a742548dba8bf732241b28129184e0dec18482db0a8617546dd417182e217ea2eec5dd19d517ee671864919d50ece35e85e7076636da2eec62f19c9150e42a90cf0fba10741aa8265053911463178cf4868b19241ed426d8c7a34820b8c17113ba04a41368d0d19de34542a1868d0ae20d9443d88851032191a136c17100c627742b3826d0d1a0d142288cf712d633ec20f85d906ca3d8c1348ba90c5e1a7c6558cf48b130ec4346836529c114fe354840688a31a3409486668767454c3b091d0868b018c14dc0070d261adc373848d02ea5562136c56702e2018c4ee812919e6349c274836504da348c341841f0bf6451c2c2939b1a421c6c2ed9299280d09b6693863d0ed23482135c0072ab105c60318c891922321464083b10d1a53844a4836b17221a7c3178cab191503be3b0871280c7018c671864519d1018e07780630c8a344a031c0ef00c605bc3228cf882df107c2b383b109d21d3440d881510be209c4f789170a7d018e07780630c8a34ba077c06323b219a44ee8cf31a460d94686841f09d2159c692897b12ee04a4783887d112e17ec8a3920110b2201c3ac884302da05bc0b8858527222c843a38d210d520a6c1a2865d04da09ac68b85dd10d6162422886dd076603bc8f0466999121914647466789d20ec42b8836526110d16003897d0e8e1f2417193a512b2521c26e81051f49018e1a2870d0ec2018c332c6c70cf61892031c9dd00c6337c63f8ce919b6338c2b2879080c7018c37086650cce33d467c856113ba1e0439546678e0e1ccc334877706ca1b82332c3450ec219942f786670e8e464c288876d805a2b1a031c0630ed32b5c21291530cf51d86a0c804d0ed10d161a287410eda1d823c8c3650d0e1e2e09495108f030d940948f070fa240fc1a68c1e8eef0ec41da94e08ee70d34613476d8bce1b1c175863ba2a647421a2c63b22a6519421a83a10ec21c4c36383448ec31c1c24c87338c6634aa370cc890dc2323a36ad1df19b918ee31d93610cca33943198ce28ccb4d842f786d526c2277439986650ea318cc67a46658ace0ed41d88751191e19945db475182521d3440c862d19162ecc1b3887a8e674d84383c4991a491b863168c8a8ccf199c3a146d59a1a344c334c62d1a1d18ee16d87430d3253f2243d2011e0d0ed6344868d1a4907d6027805121ad04a639b872d0c76121c68d83b503ea04a44e98b2503e60e043f788430cd21ecc3a34669876a1cb431d84871a360dc461581f5025216ac38186f70e6e1d1435e8d290cd22c94358c1f30cd708fc43b4669a56e2f7a243c72d0c760ed41b88c2b06ea04a467b848703ea16742bb94350a4e05446828a9326d24b140a28d23078a51e4718463b890e200c09444878e5a121c0fa81290c7634a435e83cb2b2e14b231dc72d090e18f469845cf844e04cc86b454f99f6244c693448783ea121c0948e6d0a5912de003834324a600ca252c5770b3a1c342ab866b0795121e0fa8577242e04a21fdc62f17650cde11d8712866b07cc546423b800e1292094c4b7076a0c340fa81290e4e08ec36385e707961c4c276852c8477001c09484b7076a3bac18681f52a8e1784977822f046e0d22094c4b7076a0dc438186f70e6e04a46178d3305e60dfc3f587d5066a08ec11f84251a5904a625b83b503ea121c09483370d8e30ec5028d2505fa2edc3b882e9078a396219bc3b506e230b425b830d06ea1c0c37b87371a5608fc19a88770fa61f5454a87a70fd607dc4cb83fb176d04a60fa84b7076a121c1b887030dee1cdc19b8a63150a0bcc1bf87eb0fda1fbc3ea875910860cd436e823f0252559c548433783ea0ed4243830d06e21cdc179837f0fd61f542a78337184a1674ab3863918510cde0fa87030dee0cd419b91b1047e05042e78cff1a0617de2ce95668b9f13b42d395970a461c4c364861a8a9f1cdc179837f0fde210c3f687590fd61f541da837103ea1c0c37b86dd03ee307443b91b1047e3374a9f8ce487f707d41da87350e6e1a6450e816b030a06241fd8b1f19e207bc09a81a48a831b1c50244b78e5a34bc1da8371185612dc0fa4505859e0cba25bc3b5061a1cb438186f70e6e2a4c179837f0fd61f5419a91b1047e34143228d2909da4cb469141f58e5e1cb468881f51a261a4c39a87330e6e3e8440182e51a2a12be9fe8cb683eb1cbc2578505175a0bc40fa8d0b0e6a1cdc3a38585096e0dfc36a889f0fdd1416397872d1a220ed45028c451a1e18b468644b7895e1b4c14782f105fa397a257c72f0e5a344435b85051a2507d6397872d1a220ed41b981f50b461da20fac1f50e5e12dc68984af1a2a1cb468887370d2a1a5c34c8d0d19be2eb4178852719fa33bc9ff820c83eb1cbc25b8d1303ea1cbc3968d110a0b1b1c31c8d0e83eb07d43a344b7800e1cbc3968d1112e20ed438186f70e6e1adc3498e3306e20dd46878c2301ce08fc795833505ca) (q (ReplayFast.packedGroup 6 0x15ec90b81d38cce122421f820f00a6277409483650766115c30a85f51316261c6928d1d1e522c9c6f38bb70d1e5654448873f0fd248043d78f7b10f24dbc17782e708fe48cc0e98d8b06b117d61d984570bea18562b9856b163d17d633486870766083c4ee86150be919a622b83b3041e277468b8b210c2a522c5d882f1126d18560298de70911115e1d9848913ba452c22b8d251a3a2edc3478a950bf715ac094922688af277424483b30c8a115a2fac129143e2ebc2b5957e88af452ca4581291a2e2ec42b592c287670224395808900a61224293820f07662a5468385f508ae2c9a2fac573026a493440a834d0fa227c461643b38112014c244820f0c8a0eca2cac2690c2912961a08bbc88af001c2ce929126aa15e48a4834d2526038c0f093a508ae156a1d9c52706ca04a46928d01151e0ecc27382c71642452c5d882f10e560dfc3f587d513e21dca006c00d0ab51226044820f00a627740948489094a33e46748771076a15c41b285951a3a21ec4268819041a341c2fa850b261204cc27c834d044e0ca22fac5a709da04a42198f292471165667485271a0e2a5410688150fa227c48e98c2c8b13001c07194872749129632284898112083c4ee8cf30252338c2b88365076a349443d8819108a21b441f8f070fa2122468b82f30db9122667185710a4e340454784e70a8627c4613405d80ba17d42fc8752880f1aa4203441da24a0dfc13282e505e24e3c5d74407883a101a218d3090df64d7a03bc3cb0a6613b403b8c5327410ece2ce85790cfe522c6918431094a156c0bc914b29bd083e3348c8900a6083c29786330b4e1222107c59d27361622031c69d2365014e03185fb00a633cc003869d12d638cc3a841f98b0e07e2029c3b30d2e014c03185fb0d3a277433d836523a61c1c1078b1d1a16343c61181f31de9083e2ca820f0dc11c1e00383dd1c651b8668c8c291e062c8a107c4e90252175c107816d0dc230940f88a628dc30c243918f1d28d9083e0948aff06121c8c107903e8cf7001c34e8949191238cc2c4c6331915129e76f89e688a31c3c18791931b75050e3178cab1645014e03185fb0d3a2774094805319de32046798cfb094e16245d4868f22922c642288569112248040b6939b0b0a2bb40a1458980c617ec0298c8122962c64677856919f6129c67989dd0cf633c40f983070d020a6c67b430782524dbc2c280f98c5e4e6c67a40538bf6018c0298697060e0ecc582836513ba04a407c8d0d1a2a2eb46858b1d0d1e07cc37040f993ba162407c868f08da2bbc5d786b702da239c0fc458986ca04a45d88d17164205b40fc8585273634843a386a90d6e4cac69143b380c64adc2fd43078d2e014c2fd80630b120a3c4ee812921660d942b0829b060e345468583b31a2207cc34086e1a6de1614317939b1a1d0c1e4ee869d229203e43408d1b164a34c40b681f90b0a4e6c5ee40f989d20d9434e9149025203e45948d1f02da1084a7088910e7e128c1d288270f5e15141838de881f30d94274869d229204a4a708897074a210c31780f909461b844f684210b0a527a370cb1f164654942dc40f982521cfc3d787f11122209c34e91490dc205b44f685450b0a10749cd800f01f23462370cb230d7a3f7a2c4cd0d1a2e1a748a4858916411a5e2fd83d700c511b634786811769014e03185fb0d3a27746448c910d2e2e441b5868f00a6321c8a48b0b03e61b82029cc8900c617ec34b8b91190a159427484cb0afa014c642856502520dac34784e90d3a4b34984862f18260e94645846d27363b343dd405399121a3c1b58c850bf6018c4ee81290d6e014c9668c128d2f321433d8c870d3a4524585869714dd1b8609486c10b0a18bc244469783e615949fa81350e3621046459525236d19ee2be90b283471a5cac0419f82da162c50b946c8337161c0cf90b5237620540cd8e22833f067c0d195208bf717ec333ccf90c8a33ca2fdc08900c62774334872b025217ec1a686671a2634945db8c2d152a159434782970c66489c6978d2b1a3a1a5c1758ad70a4e45ba333c645025234345d88565143d17ee14786a5226e199c6868d130766342c34385fa8ccf1a9489b914b0b2a199c5938d1d03e22a52333c6a50e8615843c845fb83e60bcc43c45959642345c2c4c1f1151d150e9bc95568a3305b450844a786ce0da45d4914b16310ece5d6914b16390c1e049841d001d05c635280ad057d037e13293e680a7001c25386970afa4d6c3a3837706f2161425d80df083a014c236406382e2018c4ee830719be336c67184e90aca0ecc67386810a86474c28c411b8236214a28ccc7f183a146467286bd18963c2c314849d0a2e1d9a2a1d39b0a7f18cc672451986ca0c242ca43b3800e31fc1b28cdf0aca259c35b86930e8e07a425482db06f60a241aa8ce1076656444eb8a850dd607dc25183308767001c4b386b70d261d1c0f484a905b60a241aa85b301a626d497188e286ab001c4908fc928250a2616d82890ec252fa183c17100c627741838cef19e6200c67b8c81076613ac676841f06ca1a342b38129150e0d542d08cf103ee48e21d9c3651e0a107c1b2856706ab14fc3a34307800e05c403189dd0ae20c1c1d8880306aa16244b88d110c66343c719869f175a0ecc27d8709264d0ece40d884f045247921aacc8502de3232183cd0d1912) (ReplayFast.packedGroup 6 0xcbc29382ee889f343c0b78d28876b2c5c1da8b1c85df001c4908eeb06e60dd407384d7061a1d9c1fd844f000e2484775837306ea039c26b830d0ece0fec1eb82ef085612642c2837108ae4d143198c2889330c343a386a90d6e14fc1b683b108ae04d40f7918d1036207c42f87af034a05ac1b18265123218cc69444578c662a42215c63316450fee35e862323a624721a3c05300de050c1978b210ae62a3c09a81ef068e149c6804347a49a207c3cc8163028a10aa197c283000e149c680897d06e60dd45479143094e10aa183c3590bba1adc00a827f09521d1a0e9c0070b3a0dd48a1414380de014c1eb81d305060bbc77589dd0252050c54b8a37150a0db4346887b27ae2a24229862f1521050e0e9806f02860c1c346835919d62c5c35b875b0da90c1e17789dd0252225c43d87ad103a2214183854f165204d40f78501034a1394274816b20f23452183c2ef0252191c9af83b10df60b1c58b414391760db434f814316510a0e2bf8271242e06b20e9c0531a4e074c5908a8f06da07bc1b8845683a7349c0378053000e15fc4be8129242e42cc95b83750fee2ec4671836b017e34042d0914280df199c037832f0c2a014c4ee82831a4a2c9c68e8f29152a0db41868135068e0fec33e81d3060e379c13f8d13287a207c2c543fb826a0db4186812913821b04163816b0b0a139427483630e8e1c4c6898de723310d1e09483470ee21e72141c64500de0cbc30a805313ba345c59083fb151e0c3414181350cfa522c33f8de71a46343413f90b5287a207a197c06f0112014c1978a95164e12642938d06893304d40f78573249a207c3cc816306e20514616432f80de191419743b582de2c92197cb21151e0a0c33e83b5226e338a141c36d02523edc3f482f300ef0db40f7838680df014c4ee8077144e01bc1418d1d068e2a5419785fb176d0cbe003830d19d2263416780ef1a5e05bc68981850af64df41b1827b06910a0e03b864500dd05562f6955c829f346c0b78d0a81df001c1678eeb061a1a6413f8a1d0506060411d80ef0cf101be0298a271a4a345c6718a8f03ee01bc723884680ef014c044857f02aa053c19787710afe053c67485710a4e341c273846b152a463440a882100ee1a9c1b88c2d0e4a051428783d115ae1cca03bc57f029e33a44c68076865f0cbc0444077a88e0b3c697816f00ee344a197c64502ab014c2938d2502aa3404029832f08570dc4613432f80a62a3c186837506e611ac33e89dd094e1e2c2b285711a1a338cab28de708550556692836b17620bcc2938371000e3404a238d2308d61a946718a8f06ea0b3c1b9897d184e05540a284a70e8e0cbca788d0d0932107c3e4901900064e92253c00712fa15fc2c2859d0b4634344ac880e894315e495142c386da0b0a244c34f28950fee0948d251a2e2c8467181f306da0ed460643478d1a1a1c67443078d021a1c69741d38d1e1a1c5db414fa2ba02a40d640f98aca15c466f40778b3a0cba029c07703a6014c2d580f90af20fec27685a71cda565c9cd83070abe37b41cc843713a2148c0178347029d0fee02980f90aee14ba07cc07703a6014c07c805303a601dc33483fb0a5d113e3198d0288670ec43198f20880f18cc68c43fb800e16ac2ce935527360c1c107869d0996279c97486ee860f07840c584f51d59083e2ce9079179a156a08dc68d1d9d01de0e98053041e277403b8cf30af642cc5d4868f060e04a420392b729b61cfc3e7921719ee08a417485c880ef074c03b80530af6083c4ee8407089e19a495b8407091215ec859811b09da169cacb91eb273610cc62990532429046e2368365094215ac094887b1122206490083fb19ba046c68243fb8ad6139c106854307f6339a250c5dd0ad604a45d3883d175512262bd90b3175e0d1468d800712ea18cc08d8d1919c21a74719411b84520ba408d91e4889f42cc0948d17176215ac90b8d230d0a489c5474407800e15ec2d5859d26aa00548a1929105ce078425093a5094e156c279943281f3169c9cd8e7080ef014c0e9806303a6083c02989dd00ee03e4679430786ce1d0c34f8ba881f3336c3468cfb06ca101c58c8f1501f233c40f98306880f33ec1b28cdb0d1a04a41a28cf701f2536c43d8885089e565c20391ea889f33ec8998cec81f3167407c441586121d4a1d9c36726bd0d162bd921680ef074c107805313ba01dc1d984150cd2113c2d3939b068911fe1cc855e889f0d64177812906ca211441f887b10321224317847f273616142fa83b1089e53fc58b46698536074a2fac12910f64c2440c86fb26be12222eec68f11891226675820d1a1111fe672820d1a05105617781291a4e338c68b8b2103e6105468085a71cda4e6c6918e710d06271c3a0944d0841105638e829b1a461a0c20a4457a7d6309a1d9c07703a6014c2ce8577273639c429943598d1a1a0467342ef8ae615c458b407780a601dc27685a72b2e47ac4c18c5327424a4a03bc0770a590b9e0038379228501de17781d300a616749cd82e70af6083c4ee807721661fdc22b83590ae217721acc36506b204a443d8891103248041d9445789da12848f843b387660fee1349125183a083461043b399ce0834682435987f62ee2177c2e7041e27740948ce31a4615c41b2868311224804029857b03a6083c03b90b3184e4f0c5d842e780a6))) (q (ReplayFast.packedGroup 6 0x1c5444188850e5245fc5df8b0f1f3e090459f4729965e200479b45898d3a515a271d491177d0b1e3a086e883030f84314416986da3aa20a0c72d26bd0466324811880bb15cc273805c82331c9c04481190a4a193c6e28add02822dbc1b6913303de45aa0b3c4e7058d05063939545003e04641bb87c90a86193c6e2871d0afe1c9c04481411bc6368439785650e5204cc185832b0e861abc33e82b726be0dac601414190620de424c4119a4ba1c9caa2864f023205046d0856b0e4e02241f18add06161c5400f8ad717ae05a4271832b02ce08ac11883650f5a00cc66581811db1138e185801f027a1acc3ff82430c4d059e706872d15ba0c2c19581670df608ac11887ad00663b649fd816b030616146f1953b13fd05a6706872d1806278c913416783ee15ac271935f0b0a278c9fd85888283193c08c8dc506e244cc665888911161e5c42187f115ba0c2c00f836503ee2e041c392231bc6098c601816902ce04cc0a0832b104620a60c188c8904f1b3c36680e6904708c4115859e901f15b42b58d3a82330dc408c480da366378a2cfc3430b3d046639381190111202e9fd8792900b1cb46644317862e50420fcc16d03f1046640281190e4e551c56b83e30a61201eace857316c10466406880b2a8e201c3278ccb023237dc4078de2823315e4750875b1b8a169c1f184ed0232148a407c1f115b920368ec880ba4ba201c3278ccb22521cc43d5813515b9201e3278b6e900b193c6d0480186da3eda3ffc6190e251ff627787908fcb048409f46158c2a1f9458c47f996460dbc5d947ed8d3a3a923f2c6150ade33c21adc26906b51f86110828a8f83107c80442898d6e1a4c14445cf8b9e4e6a3a8c5b325251c2635b874703d20dec16d84a88cc709a49f7454582da13ac331435b883e13ac0b6835b0a89198e909933e85130a2425445dda32e1c248d845cf83d2534c1bd4589846208ac019453f8ba6521c949446d85260c9a227c6d1088f034c07181fe886716bc073441d883a10cc22184411f1510ce881844b1f1901ae035842b9cea11042258e72883b3e3c88684472209101e2d787c084bb09740e243fb8d920c1a1e6c1f7162627c21dac88b0fe2220c3ed8c871a3a107461243838d8e44fa1acc2690ebd0d260619292868f040c181432f86ca0dac5c843078f36150c07381050d5d053e1cb83cc8287035407080e303c2076c2c4879b08ce4cea077c757065501be0c6859908de435a029c0ef00a633cc4b5806f13ba053c34e8142829f33c4a6d8cdb0d1a25ac0948a87244e2ea434f814399561d42029c14301de33cc037814f00a50a0e08180b4829f24841b9896b061a0dd407384d7124218cc2938cf50ece0fea0a1c53700a601bc0778cf319f627740a1888302520f5c1418cdb060e2c6478a8f9a828744b41b88c1e81df014c037837302863bac1ba80ef144e4b142bc83492b22039c19788bb00a60dd496285791dd60dcc073832f099e289c30a869d19560c344ee812906b20d1c236873f0fe2101c21581f307060ba40a74347944e1a7409486b70dd60b941da834711ba2bba1dac12911ba2eba1acc05306ea4b142bc8eeb06e6039c1978a270c2a0c344ee81291a2e2c845d881f305d20d1c691868527e50d1e0f986b7068e1d1c77087ee865f133c34e8eeb061a162c05386eb05823c947148231215e003a0a7c1291d9e2bba077c14329b601bc1978053061a277409483490cc603bc1ac85dd117621ec426844f029e169c276939b0e261754219879d0b9e17f20a7d4db02520ed4a1f814e889f39b42c1921686b356441ba8eeb061a1a7c859858b1956160c2d38e6d09da565c1b88713233a314cad28361057608ac2f8809f296503beac8950b01de200c0b040ef81de0d641ba8eeb06e6039c34f80ef0b16028c65582c1057a089c132814f0a7e0ec422785d70bfa21244288859103a210c3a68d111516197c48b89fe829f053c6704663a9b627740948d1719c6198c590836d03e61f842c187430cfa48e23f0c9dd025239b469187b38d0648e2331cce32b22014c4ee81292a162a3c68686630f66315c5d847b399c6014c1ba8eeb06e6039c4ee869f01de162c0518cab1a460af46908683083e176ca5146639a1a2a3c0fb8ce306ea3bac1b980e70e760dac5d8869f01de162c0518cab1a4653c415e8d21083e176c13293030cc6217443083711032210c613874d0b7e08fc2258f7c8693050c2974007800e0d221a1c0070685073600381cc8eff001c3bf47ad800e3cc23d3c00718b908d60038234862b001c18a449f800e127a3a7c0070e9d186600386188f37001c9d24793800e3c323c8c0071ffd1ace00386b28b3f001c2cf478b800e285201dc00700751e0600391f68007001c0014777800e4daa37ac0070de91dce003950e8ee3001cac44769800e23ea3acc00710151cce00392ca8e0f001ca5a46e1800e4dc236ac007114d1b0600391428d2f001c94744bb800e12ea261c007098519ee00391ae8cd3001c69a43c3800e0f0a333c007271917ee00393948beb001c96845a3800e4ba22c5c00713ad153e0038eaa8a87001c4ac4501800e4ae225fc0072299129e003915081cf001c0734499800e12fa019c0070065115e003912e868f001c34e83730d6e0dd49688383099e5222197c1430a6d0bbe34f8caa82870d1c029806f0286) (q (ReplayFast.packedGroup 6 0xc2c01a833f07be4f2237ec6fd11dd230e812801310971b2421a48378e1a182c1dc91691f312026091813e8e771c9c0e885308dfb0c2c996956b124e0dc441b467b8c7a369a1c8cb2f072111360288055038d0e463278b2c86af2cbc21843158bbe373c1c894c285ff074408c8727003e1a6c3b9829b06ee0c54361830b21460d5c119832906f20dc435f87450dde0b9490c8c510b46230c298841b05ce20c42e986030f4625842b0871305fe0dfca9187e9102e0a8a1abc01f02321a6c18a86c305360744393952b074a0ca43db83c10e660de41b886bf0e8a1bbc0fe82e50b461e8c29888310ba625842b08f9902660d5c281952305fd0d5e3d193fe865307444254315803e1b9c13586e883a3046400f832912160c54226830b0466133c36a892b09e223540a681d10a4a0c8c483813102d60dc43238357095f18f42574357890232dc28d87e3105225849af86fd0e360d5c3278cd08c8f0dac1b2864f174512be4988902889b007c194890b062a04649778525120e11341e083b90cf61edc4978371095e17fc399851b0902193c894451b8c7a22fa257d2ef003e55a43d6905922da089619f8224889b046430787b70c161d040b986a30bca178c977892f003e149438a837112c20cf406e87a326be48e438d88be862b0ca408c801f118e251408c83290d360ddc485801f06f211843778a0d053656440fe80e70206230c46386e70d52042417283150c0e106c38685d518a6133c48885250a360c8c1b887b3026205ac226873b0f4630e41b5836500e62e545cc880917411136257952306fe1fa43f587db102e22148da86470dfa1c6c22683571931231e34d801f06ee0de423086e7290254ac463870d029a1d14204852292170ca408c801f0bbe0f8c7168dcf0486199c36a95308653046400f832912160ca44a088fb003e046439389452b221a6c303870d0bc60fa44a44329928223ec08c8727003e54aca40894f029a0d0437a80570651253ea40870d2a563b9c4a4c5230b4214da4a2c6030da9250608c8727003e177c71684cf11dd24be31e892e91871a6c49283bd0bc6230a497c92f1c261a0c6b7417382e6314cacb49398b42174a0b9c5a702e524ce3978a1e926319fc3458c06925f19fc3448d6c925b24b46cc856d1a8124b62b595429257180436a49278bbe007ca98833b06560e5c0039168923b1d3427d85711aad246632786531a5e323c1348bb6824304848c449178d463882489c63d1811047e387870d1212047c9e749118616007c1a5890b829a133a483c64f0c7a369c2b58dfc9207384c3428c0891ff034407284de91f7194c39390d10c7a34aa01ac0350c1523be2ef86092a621a846e58f9891d3111c2e948e78c7a3392470cd290d0a2eca46ec72d108a3e7c342807287f320d41fe83f91cce3a1a231c4630c1d23660bd846091ab178471648d1850e0b449ef48c5803e199c37a86068f67231431e87b2918b23142b8863d1ab9232e65c86e6919309248ca94ac918f1a6c00f860f299e199a462c63d1b29102e31e8d7e80f7102c03d8dce9187003c23b945b28e522fe16c81ef03e62b4245ed4430579074638781d09173007c45ac6f50f163f4a458c42729e6183a267c4bf0bc61b520e8c1d1069512f626784bd01cd07460e893be915b1fdc5ff836b1b82381c6b28d9d0e5a02fa455d19d024522a61b5836d15e922965208aa1012a296244fc4e728e921b62b88b348f6715ac2b68d3c8eb74674716411986e204620fec01f114904660fe826d0232227c3d986b70c9221b431e8cc71c0e0d94398875b10c21a0c2928dc1017e36723adc69d0a4a37046ce875b22922daa453c683083e05b448847b3913e07f408c87150d6e1b0c324886d10ba18f46638e0703ee0d9439888a710c215b43d948a783fa18f408c826d0e2a007c93583790b1636745ff856b0d0a489a452c69f1147162c377489f83fa09b408c8715113e1344a2886ed0cfa1a4c17287470b3a2584324863d198e377c6ce836525b1227e0fe826d02321c5444f86ed05ca23dc373867d0c922174430856d0c7a55f4663489f83fa09b408c801f0d7d21e6018801d047121de85a93d71b692016398880490db18f456c486b8c7a2ffa432c5711b25218631e8d6490bb18f46f945a989da16a2136c6490ca609b22aec78f02421572429c567167d20de2f588368d6b1a4c35a86e6906f090c761913f04491afe1bc837708c100d601a841a88c3130426a80e6818b0f7c27b80c483fb20e408c801f03fa039406984c10d7e1bb42308caa83fb07f43938531061620e41f181191216217442988370232007c38685e90c3a1bb419f81e920b20c9c2c5846f0f4d217641c8853048a046400f84d510b30de4073485383fa1c9c298811910720f8c90d47298a3e106a2adc36b173507f608c86bd03f913ce27984f5086e42342ad4241803a4b7a0fec1191072514434f830b03fa0cfc1938de120b107f641c811928a21d04268801f11ee1bb434f945b0b461a4c172867d0c5218941ef85eb06e20ddc1e5846102061ca44b08241236a07f43d1896105fe19242b3899490971c9c29945c38e82170c37348418c52189424e951a907b1b9c06984608f470db43d148398ca6014a41bd39b023120be2b2856b1965208e36f93c684831fdc12044298d3a1fb408184288e5303740e342418e4e) (ReplayFast.packedGroup 6 0x8140e981ad00e651f469d85671b1101ce43b80650ca60f042928429040a06b4456801f03a601b438e890d0fee01b48da935f11062204763885b10420dac0398b8914b230045f089f3028a176c20f850f0c261972102c06d0e3a164c10291b511061f6c2d986630ae201cc61a82cd1acd16ce6518571192d081647787f70409164e3fb806d0c5e164c2d9857112d116ce477820580da1c7410243c190ee194c0b088ef256e1fdc324806d10ca1ecc2d9836710d508168da888326be0f043178365040a2e7a4b4cca51b4a310c1668bd48b5316a42d3929292cb1ecc37d48ef8e621cb490588d48cc731046cf93c317a5194e43b806d0e4e198c21487f7069e194c432830d0ff1238610a80ee8ca723bc3294885803e1bbc91691db18a1198e43b885d12ba198c3fb8885196e1bec3f8872d117a07cc1c046538e621bec1b486528df701b42d9d35f0df61c7c38d95050b6651d4635466390ee2174032806d003e1a7426388f724d654e4ac2922d0cc60c348ed91a70e8631442bc806f23121d141c6466380ca49ac172887710ba257403687a312ca198ca1288e092cb2194398885d00da1c549af8649126e1c7c581495d8c92567238ec71b0e392566387830f0622253e3338fd290cb192431e8cc6901f203c4328d5a91df1c9c47749498f7e2d124a2c30d046e08bc8c481891189250618d8f228def1bdc2c9493d86be078491a832690bb192442e4931926230cc2b88c3e926315b42b58c3090e316a42768871296524ae1d88752924f0c94196813d0d2d246606e832a9223037434b8326921708bc25f80dd1ddd23be32488ef22fe15d45a148ef8ae615c45994877803e1dcc43b48e782da5472470c8e117121a045c548e18d0a1a3c636487780da1c9c1a78876917b19245b648a985aa1bb2442c649115121de032806d003e1af4abc8f0b0c521894192832707be17ac23780550065201e35e86248ff30c94193846f1341198ea4e94b08ca70d9c3248af481df0c3c0774615aa82115a2d9c06d0c9230d2200c3e10b650ece23086ec839f56744038d9280cb019447d8065039e22f40e7865300ca242c0b0805326d2158430a840110ee18f438f812917660ecc64546158b024da402945898612198a0e7c63d0ca623bc2c4806510ee073c473890b0ff215d438f88c68b13221434d91370c2910a62c486c50fda132c8d382fb13ce20c4214461580da019448586530c7a18540948c2911c21fe4895490b80da1c9c1368903869e009246ac7310e5a333a38ec71d0e3e313a218c59308621bde3488683180d164e6b688d5186d10c62c98883236a1bdc21895048b27205c38a88450b261cb46d248ef80ca18f469441418e3e050246ec5670ada375a46acbc5059a3262463c715236a237444148bd8afe4da413641198aee046245dc8bd05752216032826c90ef01b431e8c28907355ac029440188022e9c3418bb488031a143488ce685570aac20045ff820a510a240cb590ace2cca1dac5691aa1019641c956b09020ed43298064876b120441c85df0ca622142ff8227076a191c03688f30c9e04a46168bb719d215c496643b580da058448c8161065e191c0948715076a536c422873f26be220c3e7871f10ee219c5bf43b582c20cbc3238129087e56841da83a50ad610c22ffc8850902194c323883900da54c49d783a50d4222ec19785ff0ae22e9c6738c1d059a31fa45dc30d07120472442c4810ca6191c45d864f02521c545db8b270ae6525a43bd12d185920dea24817f0b3a4a4a3b0c36506d62e8a39dc4f1097d0ed60b08c2519c20ed489646fd8e621cb466a45938b2610c2323c6471a5e1a145db46478cfe1a2c5da45ff825210c22cdc5730ae22ce22c9c70109f5120641c801f0ee5118e184835a881715dc3c743c186ca0dac5ce42cd84d20b321ddc01f05dd0e463c986248653113490281c685ff118c1e741d18b3a0f2c2bb83431e36155a08cc70d0b3a39ec1e540b7997241343a3407187765682036c119003e0bfc18580b711f601b42f092ef0f061c4c119822f046e0ef41a183710ec2464c009406d87820bfc05b801f02321cec47d807103a20ca48da888b0fe208cc1b88647095e08dc117837906161d0435086010e2601b40038377277e0d2c4b0838109320c8c9af81eb0722174c4af951e87830bfc05b81190e7601c411983710c8e12bc19488a112c241749af43298c9e1482038c2ff016e23ec00f81190e4e1edc1b880710d4608b4ab4893d0e1a178c06e83771d3a0c1e15f82bb0206164a038c0b705fe046447d87b7125e07441b8801f0e760c2c39387150c8e0c1c1d283c100e220dc4b087130bfe1ccc1c8887b110a0d5c899840a80e316741e585770826174c1bb86d10936166c0388f98860f02dc17f811911f61edc49781d106e2007c39d83790e2a182c19e870d0bc6179409980dd246a41e44b0839110f64d7c40c871d0e3621dc20540b78e76074408c87c9016e1a541758ad70d8e1e0c8b783cb077a26a205bc3710232074439d87270dfa0ca41bc801f06ee1264ab587c901ce0bfc17e823703be0c1c302807b1ae61d0c2b0857f016e044c0f58480860f04642ef873b06f20744ab58377003e1f2417f87270dfa0ca40ef84991ae60c2c996849f0c0e1d041b888c70c4a0c5c3a283230ba60c1c0f5839109031e8c24048c78bbe)))) (q (q (ReplayFast.packedGroup 6 0xdd41b985f4835b167476f883080e70c8c333953080d3193c4894065835a01b4393834f004a01cc034836700da1c9c1a781ad00ca007c3278761061a20b4a2591892aa61b8409d81850dea0a941b58912854b01c41dc848107be0a941d143678c9e21a2162c7410e26048c1624035893200d219dc36d169106b6393807300d2193c036954509c60edc290873d069e198c31a91b51106220440b8821035a19040a2924d232204cc1e8846c835b01b41db80730c9e1484034872700ca0db42d691b511060dacaa284e3003e0d9c19d81ad18050cee167830d06750ede03983b70c9e138a257c36506da2c421dbc0730e4e5514039864f0cc60edc32480730c5e44b444088210c821c143e88069003e378c4f88ccb06da12c42d643b780ca01cc034864f225a220c1b3806d07c60a4c00f872706da12bc2d643678c920f8c036871f0e2a332c1b38369180616b46d084ff076e378a27fc293102e42d4274813310760cac2ea822b2a6d12c60b085050b0a1772257c161059e0cee1a7891f064e08ac19d43b78b4e21c21cdca5906ce29ea19dc6b30ffd0a962ef955b087200d424d862882cb08bc0774141860254d4a2f40698c9e01a205fc59d0f921d1c367879a80d301a4039806500da007c39381410c6a551427186130e3e1cb405f862f0ad644b40b2935f0cfa278c32480ad054a139427384e90c82378c1f18c3905261c4c3c886b304620caa05fc07300ca02fc292864082cb184c396807309c61c7c8ec8be712a102fe039866309c6019489688890f2e22044108883102e1c7c393954500da139c0a2850f07a20a4c05f84c5069e0c9c09984ff266e059205fc6130e5a01cc8ec80bf12a10c161588304828301b4032814100d2007c393833b0a360e6a0a0c0730cf60edc0a0871f0e5a12bc258890726bd12c60a0872d00e60edc38f84af26be15c44798212890304bc1ab84be8737177c3898357069e1b8448f435780620e6c22b42138c7a35ba0a0c0730c7a384a034c503095e01cc03281410a4201a45bc84810e5a077c1ab935e80d301cc0a085210a0612bc10984b10cf615cc09a8b9300d246d2258c2130282140c257806503be55ac03983570a4201948da8cb7118e220c3f88dab0a4a205c9bf86528427140c257807300ca01b45738ab50b661cb42b98d7915820c04a2f82e1048e084c07741418a0612bc039806d0b3612c4583814116f112c628184af00e601b42588c67188e31e4535872d026a1eaa257c07300ca1bdc49784af04661eda37bc1df2ad635ca258c71f00e6166c258867b0b6644b409a935f00d301a444144b18e3e01cc2cd850300ca077cab586f7225a231c9af88831b561c0440b84b08def1c7c03988c715cd19063248dc48bf300bc21b450380e619042d686350cc601cc271871f026a01cc89693f51106205c27e85030e024d7c33e91d90bf22032320c0730c81198e3248adc8ca7265c5f246418b5a15cc31ac6491b41146e00f851a867708dc19d462f8c9237da309c0730c92383228dc29307be1a5a240c64f0a350ed62408575076916ce31e8ae28b5b19245b7455f965e157c2ba85691a6d166e0398065288a166c21881df0c82073a2cdc4310c6a166c2b5857316c5166e6ca856f1689164e4a487bf10d9157e39a873d165e214c59543578b360d5a28dc63d16e90ede03683b689c701b43248c6e8927124ca89443188622d242b78d98886315ac2b98b6687df270c48e43c1a092477a1dbc63d18e90d5e6a085751691042618683c080e70424032835700e6131c9b383bf076e01b4393801f0d2e247c115834f122104261ab807300ca138c08483ef0862219447783650a3609c44b244318d3e54e4218410980ca134427187b300e60fbc084886511de0d9437d851b8c922184341863d1c0d04260328073098213541ba810889c70eec039443186ea07f2214c5b10e8d0d5e039806506ae033c06984d503f9028611880a105810fbe036872712050d5e039869f00ca54e4039806d0e4e240c1ab8073021210a41ba80730d3e007c655886506ca019479d82e500da1c741f7442980e61a7c00f8cab00da1c7442e8375236a2224421895d00e61a7c032886511de0d949af842905ca49ac377864909c6128c430946f0d0607cc45e442986ca0fbe8da93fd11150f062c582a911f90d5e039869f00ca01b400f8cab0a4a04241ba835710ca192428d836527d618f46354357803e08d49b481d3005e10dc0c3858282131a7c00f858b0eb21ba2039c0730d36042423580730d36019408484d1245a4a140368727003e476c8d38831069e25641ab944b22ea16648c443578c7a01b403281090a4a01cc34d92852a72134443b8885245a469c41889610f461c9c1a781d32b0a1bdc4828237045e231401783ef21fa0e941e0835729290426039869b021201940368727003e0d3c4ac937b064e554c117813b11710f06036871d0c7a0f02084c06500e61a6ca9c81d310ee01b4393834f0a62157c06784d5140e0424218917508524da2218c7270a625114032806d0f464a4c28b841b074a18f4218455f8d36007c94e83cf0dd243d4209840d0e8a4ef47e94429928a160a0c3c4f50b5a061c2af43c191aa1bdc9af42cd906a185c102cfa91eaa1ef481b41d38d36131c3db83bd124a49ac8fe85e308ed01ce43b8065003e194c1e085250852) (q (ReplayFast.packedGroup 6 0x8ec01986f90ce619e43658284936f07dc4db41d1a6aa0742477c8ef0ae615945ae400d86f216741e5857706ee3c6c0064b218eaa559a144c6b705121d1a58fc56b19792c76661856b194d2c662b88ca0896f16742bb89f7096d2bce36385e723be500a0d2c1ef034926de0f78af2922324444db4b1395be31c466683cd1b8d2c360fb8330961750ec847431b89d20c6a2ccd4a50b32038414388fc8047008c6054af98ae251d2281d3d30a052bc602b841a82cf383c7088adf1b46371c5b8867f06da059a20bc1ef15f908268fa841704112bb64a9806b02b6072a563ca1f1c212a8615582950a652a5e178875e833f33645be8c7d15d636bc0cf8df0951f2b7c6d18de5199a54545b849ed93da2baa509c36b14252a269728fc10dcd29ae120829e8abb1564a9e855c94b323a41f6491192221a1c52c4a49999a09a46024a05940a3272516c09f22e6428a059c25d016628a60678192942f36bc0338dd2942b36bc2b28df094270d945d24a05987a2f2c9e18d74923b36b448e8ca88bdb0d9466c44f993de2814708449790fa1e74984884f09f110be2f68497085d20ce41989f894230d94a3a4a0f857e06f43a14a0d89ca23d2505cd9b1b5e12b46a14a058d0e1a346bb49ffab320aea489c9131b2215a45a549fd82da2d2a44fcdad1aea227c6e8447f8a2e11fa0cec19d16f927de2bb943493e71c5c38c8ab090cf369c4338bd493df1a243438d6a93db31f40a28dd293d73a6c344868d15b9279e59d8c9d187a1e946ac49d3861a1a5c24b89d28a8b2ba45248ac3159a2a0c56f8aa90a8a29824efd48311e927763648d4e93b331a45b48ed71bb9275e39787311975274e387842f0d2d27465a58d911952350c7848d84939f36bc5758b7d1be2542466c49cb9b5e31f45be8df11dae33624e3cdaf18fa3c3c5be47c3a5e6106a217c42f0f850dbe38b87191b41008e5bb8ae51b5237ac1b7802293830ec46d749bb93761a2c3448687178526ee4dd8c030d2235a24ddc68d0d1e2f22316cacf0c5a2b424dbc91114bd259e5be8daf1be2336457581f11c092446345868f15b910769cc832a81230244045841d12cd1e7e493822b0462244223ec47d0f3e2c5230fc30b1012241c30f49b5827604f418f86f50e2526ce119870a936346ac017843a935b436411989a78e1e55a2169c2d31285052e0a58e768e771c4caae873a9343477c24a83c0933f179c3fe41a1834219824ccc22f0bbe1ff24abc6930ddd1ff6a0087fd0065254e4a989571fa9263e94481569317145c9cd49898a2e0aaa4c3c29512b9261630d8294828707a40a1411f8bbe047a148c60b067a17942f180dc84a70514148414b8296094c1024983846602224bfc1cb167632745e58d5904d205b47f1497da9821bb214ccff920020a647a1497b89b20aaa33bc6750cee024411d4979847e08124bbc6c7204925d602b880892e71d0465546e58dca4f1a4b8c05522e21c4c3d385e3047125be89890b692db015c3f2496b82660c7c5c249699dd60c340034965a78e12ec353495d8556014a4a8c2a92a65252614c8e6a8cb73b2c768865b1d81185638686148c5f18bc20283ff1df5251693492e50e8d24be0a28c70923b09a45ed49138ae615945af490d801e1a9a483c325064e01548af461f8c3e0d2a482c2d70da1067e1b4819e92072b8463981451b9118be780840322090cb688b82330c5e0cb236cd02720461b6480942e78b420b9a477cd8f0ad22d2246ec8dd1aa6158c6ae48eb86f215dc1b8859d0796003424d8437041e00bc0c54777a4e61e4c3bb48d583da05c41688e9c8b53542c2d448cf9062119c23547ab8f5615c42b58d5e918f023c45ec08b266122b6047808b057d156e1b2855a8abf1ce42af48ab862220da444c5df000d0e861ec834316ae001c1d08032910b15c45e048838ada324a382c72d0e090f0e1b188fd0b3101c603884bf078521de0b08ca090db0db41b58a3090d70db457948658d021a0c55048618aee42ca42ec0551fed214e13385228df707bc37d480d845e247a06dc1ed01b605c2400c2bf283e0b023dfcd3b095a364a0b2c165061a45d4a2594a5046e1f923dec23f20c91ece34f80d105f2398c15d47ab9a7e15b46cb44cb8afa132c2d08edf12711e5e455813e8e9f015c92b4735a3be0f0424a844712711c7686b8e63065510ce2d884328e174cbc35186090e1e554c39947058d0a565237dc1f716cd186e729861a817f4d5405f43cd86ca0f321edc3651dd909b613683da803700a400d43c380e20f0a37bc57b21a90e561ca9168849f093c3b945f38af232d20eec10f03b90f6601785f280e3178c038409b8e2a026a1aec35d07b11b86396932882570294095456f8ade50f223ac57908e919ee18589a68cc74fa4492431b8d06233a108c31b0421194e38b870a8037006c3a746498ace23aa1d4c5710751190637089268c7b3a643408635a85629040fb8b608c5f015c95a461386d60d945ca45dd86da0d9451a45b387c6106a2d6c36b06ca2e822cdc36b06da2bc2290c36b06da2be228dc36d06ca2c32287c36d16711416388835f20f1140eaa48628875f0e5c28f43ad875e0eb454c44ff8976174a271cc670ad6311a258cda110022dba240d31109da1e42236cc410ad6318a1dbcbf50ad62f4a1b3d47706cd0e8e64f856319410d9ea5c8d96854b) (ReplayFast.packedGroup 6 0xd3c3fc455998422d2a279cba3181240fc5c641a991e60d3c5c38133153e310c279869b114201944f38b7f286e06a4174890125fe51842ac826918562c522accf810ab24382480d0ed1f0a156620f847c89e72a7c0998a0526aa167408c857709e624042ac85d30482104c25f860a940b0bf40328b9329961e8c4f38b9f16fe0bcc7c28e5708fa159c5024c438bc20d3c5c3832500aa2022620c63318152e265c48de5199a05b45b84c379bf207cc5b849f9813624de49b82968baf08a461b85d688fb2d7c04a8d58876b11f41da89f8987308fc20f80951ef930de319894a88c711f42314c35828a08fc14c4c238bc225d4004493780ca2e4c4ed8359126e308a619c1d30a5907e60fc8c60985f30bc66c8c7d1b5e0c2438c8b38985f52f40a382fd05e630a472b890e926f0ba46178937186318cc6694c238f462bf47678bfc929f1bd44a7435995fa0ba41ac43db98d237fc1ed8cc4977f18cc5df490f80ca2e4ca5e8baf13d23a12326cb6d05e6308c0f9890f070e282c25687e90e32193464e4c2397fa31a46ff8c231ac530be6ff86331bf12b1635b848d0dce044494e41d38d3654e40e94359962a2c241ac8b7a91cf32ec6588cc50b0e3aa22c4cc3119ad0d6e34d94cf2872092c1ad43ab93ae2d7c59d8b55162a2ddc5848b7b158a107c390858886b72e941748c2118560eac1848c3127863ba41ad43ab985e30f46308c7b0756239a618cdef183e3852615ccd3183632ec64e8cd7047e107c04a90c105063df24e5cdf11396539c7024c2996962c54613c7192af92e965c78c0b174a2bf460f8bf2984b37c470b8cd918fa307c5be4c23847e02547bc4c219b2231246d48ca9183f05b41ed454b8a961d1a609c6331c29303657e85c9162926be4d78dac8b13176c2c4492b92562b7a603c63916ed301620f86391ae1008611f814500412db65b68bcb0d123042601c6331bf92ffe0328bd5297a1c6428c4853a3be16844294b9981fa275c5cc4a97927e07848f84a2b9c2230145158ccd152e31c20a1c46b0a4a050a3d2c9930a332e4c4898a05139d06a666b81a915d22dec3d28dee895f12bc28c4b958d8e5634ab382791729279e4f38aa897eb335c0d48ae913e23742107c7c9041d28565638c048cb32f5450a856518c2196465d4ba997522aa24e0cdaf13820c245f3c72517c3139c2ec875297bf2c84212420f8b3a15dc751820e97bb3a6435588be83832e8441b81c097b715f439a47a9a79a1a049f141a596fa2bac6e98daf026a06943d4937e938f271c5754993932606b232ccbf30cb237ba5eacca918922f6c6d7891d152d2ce666c8c111c0a4e9c70c475d8eba194a595c9d701fa277a4dfc9bf156d1eee12087571655094634e87bb04a122464ed809b1726051c6548c49123a22423ddc7bb20b610f24e8c9d7013633347058da318e2274470794830e460c249f849fd967218321e9c719195236a46c28d9119f60f4c4fe8e34939f2df457581ef139d2f36172943097932dec66b8def1b5a54545744bc59e7a038a50cd16d05b62f02502c7a3082d1e6e8ef85a12b221b1436f83dd0f351f8ea6589810fc6520c27e881b102a213c90089d114322812455c57f064e22aca8f435b86b6334a231ccd316ee37346f58c771ae2118c6054bc18d6e2d625dfcdcd1b5208346b84bb99b8e368c9e58df89493334c5bb8deb1dfe31da4e0c9c11aed14664eb8d6b199a38445b88c711bca146478342979c1e33346388297180928ae5248e0e94330ec42eb49d193a231c24fccd6b1c1e33345b88c711bca30142318dc686b72ddc6e68deb1ae20d6c60549d19c1e33349e18c04935f36a42ed89d08cf319e433986cb25c124062bb859d1771108e515890112c624a44d7842313f10e4e4618393002522465c58a1911212ee65d0853e976b04649aa8006909719dc4258678934b2a840294871873221c2198cd6b15be37e46668e11095a07dc1b283308bdb35dc2f68daf134a37c25cccde5199a368c2748b9897671d5c2cc466d8e1a477c2d0866d0292148c292861a976313c48cf4baf942648e223fc5a709da4a4c29181e108fd2eb60f3929280033d6c7d6800095874bbc3858160925724ac53649bf9892361465483cd1b3524ae541830912551f8e4eb8c491b2236146d48da3195226fc56283090fc6194a4dfcc491b5a2f6c9e18ca88baf17f496a85d71c2924ae5368aa915ca2b0c55b87230bae139c49545f99f464ea22abc4c3137d123e24786e6802b005427989bd106113ce2ce8577088e13cc10785570bf242325d5c0011cd2056c79f4ba99ac6327461e83cd1a992e862e38ede882b1c8c2738414925f24bc6e34b9f9c3235dc63e8dd318222df47a28df108c633625ced0b30d3e06f41604b9986ca23d25cac5a506f52e4e398872d19ad2e465418aeb14c229b432c8ae881c70f042d080e297170db41b28b14882f287c20b9238971337e46f28dc715be2fbc6384b8599b22bac63e8dd3079a38125bfcba514c22e3c57e87a517e52c4e5898df896eb07840c74417882e29825b6c6910d1635da5acd2c90e8d2d2673e8fbb1d62056c7f6468d9bee1a346b04b4582b23a5a59cc3971d3d2cce38882dd0726141421a94d901c7038c949455d824a15dc2ae4b2f937a106a596d411233a0c5a595c5f128052ca694187468be717cc2f8945c964b))) (q (ReplayFast.packedGroup 6 0x107c13490ba82db080c0f9903d20da38fc0b683531bde4c9c5f9435b99a6306c58a81f30f790886110942085d70d6410181f31c7e3b3a171cad7033f01940cf40238c72008a0cdc19b18d1067e4b385750c8a067c5b842138a3e246c19541f18bce19920cfcdf91bca368c0f88ade833731840f88a6c828f37ac5728da916ee07c46ff40fb8c7237fa071c4ed0b4e565c17186d11ca6126cabd406980d2051c894805d01f631f466c8b7d01c638141e9816b02da12846f840e3952e067a034c147225201a402e80e317be01945c987a91c3233645be8d771c221c5c2ec8ecf1c0a477c54b86a91b5e229c6f840e3828e44a4034805d01c601945c994f916fa066c7028ecf0e3236ba0cdc14700ba01a4071806523be2a5cab58b7505fa44fc1da40e38bbe1b1c5908a0901c618aa0a3c21301f6066c0348bdf0f522e4c175809b028e1aaa175cb8b00ba2a5c04d91391226105a109c19b01f627bc02e806917be2e4c109949b01361aaa109ca971e26026c32284ae833703ec0cd82f305d6084c196890e84272e2c02e8a97122644e4a5e821285d70bcc07d819b29f201a45c58f132ad6084e5c9914f0e322f520cdcbdf00d103ee33c806881c70f94363937280d319ac02e806901c60d6a034c7a300d203ec0cd8e1718fa33647428ef4833701a407d805d05d61f7c5d282ed294e066c1098c2885d701a407d82f300ba066ca4d8c2905fa1e8c10984ed21061934a29804702ad084e1d5855913ae07cc38c8bae83372db434587df174903ee034864f0f4603ec63a8b8d160e319c38d82e9245503ee38f91b51102222c3e887f1132e13ca034c05d152e01a4612805d152e156438c89d712262f1431c848680d3017407d8731152e1e8c32788ef178a066c38a873f0fe2265c034419b80d21a4410940fb8c9e45f202ec05d033603ec9cd86bd216607a41bd869f01a20bdc16d88bb057a119437540fb8336017433a80fb2ad615d41b48b7d0c8a2dc207dc6750ad2051c07d819b00ba55ac6f382eb172615d42a5840f1c2231f44e08dd2881f191427c840e8a97227c70742eb8d321b1c2a582ea8d6319145be40fb8ad219d40cd805d01f61ac41b48b7d2ad619145c446b180ba066c33a856913ae529c4e5956b01362e2434386ab85e627a461440fbaad603ea2b4c19b00ba44e431d820f00ba066c89c863b2ad619d42ba85690c8a37c45be8daf1c3235dc0b68f468aeb33643228ccc8ad301745ba819b0c761f2489c84392ad619d47078b711bca35ac0b6841f177a2b7c4978fe48acf15a45af8567167515a62ba85691ab1152e2a587428a5b14b459e84eb167d18ee89c85e70d321b1cab382eb1142013431d46758336017403285e70d321b1c33a821b0849103e0a38da316e2371c56f813500cd0b1e387877e83f316144e386451b462dc46388dc7268a2b7a0cdc05d03364e6c35e8a1907ba07a43aa8c170ee60dec16a81f90b9e210447b82c70dda18943148f0b0732103c386815708de1e3a0fcd39b03d20dec16a87550d7a519c420419b80ba07e433c819b121d19e65ef806483f307e402e45199726287a1dacc1119b22df470c8df104d205b4174904e83f32f7c03294bd17aa1c643d2820f0a31066e5ef805c832353e46d48daf0d5626ba02ec19b0322019433c90b30ac21ac402e8c4918aa306c6348b09076a379c0fc43b580ca312462a84e717262e2c1968c3d28ea31c202ec191033619e4358806517262e2c02e8de70ab20eac2c4872117121a043ae830907691d7638c8b8b11ce2c52390c191033619e43588c3300bb01945c5832d00ba118a358c065172621842ac93830b120cb4228811b0bb21c640d48b8b18620c2435888550fba2922358c7190bb620ec3e9903e8cf30644335c32d2a89121e5c58d71090e385a196c34f065911462288ccc8b27092c97b956c88e331c408dc63318ed01760d4809b061211c439881a90612046c3198b7700ba373208dcd431b36046c5a544719c1630dc335419b83220a6c1ed954481f7275c04d8b05162a32ec6588ccd198a32a466c85870d0e066c5958471032e03ea296c4e909ce2d32243c4871491118e6698633199909e63878bc104f236ea1edc23325dd0ed60d483b51e060f6a228cde516e2382c60f8c7087570eac6624423a16655121edcb5516ee13ac3ae903e87a707cc3ec43b5861237ac3588b5e875737745b4816d07b506a60d48c550e4231da0d4c7230e4a37320c8c191075601940d4809b028e24da0d4c1a907ae0ed20d4c19103520eac032949b13f10ed60c89544835306440d48505075601941da85890c66164c23143ab835206442289544832306a40c883ab063a08dc47983d300ca30cc61743d3ab36274a1d5c6a10e1e18220c8c1a903220eac18e83d3084614b41ee89588847019461743d3875606a4188830f0e1e1a5433c87810c0d0eae0c881a90e1e4bbca40835b80ca243a0c8c1a90a0a0644032842317fe25642994191832208dc0d48311061e1c3c34a89010cf106460d483110a0a06443d18b3300ca2e1ca65842312b224845d283ed13020d6c1e983aa970f06a4599850517fd2cce3878695166600225bfc09b112e20745df8bb8942f52f44b089df142e281631c8da893cf08bc4a7490f828e2f541ac8719121d16260328c7b0b122dea480c8c5113506a629881a90ff3) (q (ReplayFast.packedGroup 6 0xd6c1e1418180ea23cc29841438d9a060203ac025061a3bac03a814307560f0c13b81f921664e6c1ba83550b0507e6012830d07560f0c0a1835900aa01d42a0806527060f4c10d82650ace202409f85d529f204cc125827303f21d1a125c6290d52066c27e881b10be197c1258e0e87a71a8c11985df024627f21d5c48900490d6e42e8359905a00921aac69f0e8a0d521a9c30311750d16605823f171d0ce64cb838115fa07cc5fe4331a5de5512190c7191cb636b46c88c051b5d0c16186836311fa01ba136c2ab0836014a03ac025061a3bac1a7917528960f0c1828075046609dc15782a90dde0dd4230826c80eb00941a79175061a512c1e1821500aa3fdc2cc869b0d6e282403a84550dcd0c16012834f22ea050c16dc2332a89050e012834f22ea0c34a2583c3042a01547fb85990bc2202202ed16117d1010e36c82ed28c643ac7c2844b21dd00960a1802500ba0b6c8f5842d0fbe4c8495b8a97069e1e7c320809b00ca2f540218a2a83b345c40ec42db828600944c98530834f18c4a8f41838af6060c0d342538d961b2407341a9861e20320a1c02500ba050c12982db035214c2175c30907622f9a107c22b04620c7400341a98286094c012820f03520174012857b0846050a129c05d004a1a648d041a980ba00942bd93b70287009402e81430352169cab382da8353050c012825303510a5e39291a284a72f7c0a141a9841e14c20a1c05d004a094c14b82eb060a2e4c16d94a108c624ac0a1847103520c241908e0b129637345f08da8864318cc11f85db0136368c6e3892f09ce0ce2182c2eb00ba00941a2954485d70174012857b0e86094c34a82db0a610b762b6856b17750b6e8f585a710e10a5e02e80250af6019490b954504f31a548d04253804a2a5c1a78593035a14cc26881b905fa2fa2125c6451c31066e2668da28287304c707414190b6211438c86f31b5a247432f411b8e760caa07ecd911b5e36a46a18f2d1b5903ee0288304816b1a343448d5a80d31d1ca97862303d21002021c64519b231f41848b38804b01741a780b500ca009407d883300864e6c2e785b106f603441038cab08f2064c93f9364808702d402e8065004a4adc021814101f60d3c4b0859301fa564421c83e506ca026c4c0884510f61f4c40c8143023640fc0348da912961d320a1cc71207e382a0a0d43b215903f64c08961137e118c5d48b132706284207dc05d004a11ac3cd80fb27361af42d2837b05aa519c29940fb804a01741388043016a019407e80fb0052023c00b808b261e278446d894728d624a411c825281fb02d402e8065069e009495b804304e22744a658593006221e41458c411242175c1148439109242ac1f287d104d22fd207dc0b500ba01941a78025256e010c1388927044e11bc07d81330fc503ee2bf88ab00a20972021c05d069e009405a80650d3611ac4198641006200bc00e894f0a6d009605a896100ba01941a7802501f616040a0809b008620cc07e819b049602b43cf802f17ae13bc0a1825c84971ea45c88297049607dc5d7424b8c8a38120cdc0650495050e19088d48087017405a802501f6050489c814300ca19645ea87a912c2284c04d834f13be2ebc09981eb1f32134c021414180ba16041a781df11e61a84989814081f7017401280b500ca25841a794f9130203ec04d819b106605b43cf8a150bda1914198424b970a1914589419b816a019407d809b130253e40cd8a2f2afe258a0cdc0b5004a03ec02e846b0d4e0d3c3cf816d8bd20d5c389829307be022207dc05d004a02d4032834f01f620cc0a0c6410a6200c40a0853681f7017405a806529f225842bf8143276e2f540b68133142626044ef4025aa8a02d40328961069e009432c8bd5297a2e4438c819b11e62ebc0fb80fb1c09066e05a805d069e01940128bd50e322e44a5e86590b2625840cd81431066129c3f089b107ca2ebc0fb8352833714c41a780b5004a05b409980651426196450b416d869e01747cc8237115502d602e80b5256e1c2205acbdf2a8a017405a814302da20cc1a785e1094e1a54012864103360b74018802f003a24020a1c14323e102d61a7805d016a4adc0ba86930d6e0a243cf8279005e007448f86770552123205acbdf016a14c20cdc3db085e19020b6d54500ba0d3cacd86950c8200c4017801d118a23ea05ac05d08d61a54aa24069a07e37aa02ec06900ba02d4acb86c50b4e39b41a7837b127a0794975847e816b017403480b508a61af40b688f70a6d05b602e8069016a114c1ee8773273616c41bd82db182e01945478b8b12c2026c2c28583161642cc1b4889102da276205ac06900ba0d3c1e9896100ca2e2c4898559016a132c10183ab0496051c0b6832d0b2611440cd8b5f16122dec27483090e461a049bb419b84060d3c0f987bd033505b60328913069e2dd450c816d06b1092e1a78a83162a0d6c0f9813504961d5c7de40b587a601945c58961069e01a405a83ab0b0642cca6582ea816b0f4c02e80692b2210e4032834f23be16848f88bc7019e0f9405a832d0d3e103c45d86e30a4a014c1e2807f0c5d103e4709420816b01945ba8a19016a16245d2826921c241447c090e30a7a11f21f2cc9d19a6306c65d8cd7047e107c86343d380d22f0416a848c86d32e2c58a8ecf19890d4e6348dff1ac637747018bfd047e) (ReplayFast.packedGroup 6 0x90409985310aba01320cec01303360d6c091419baa8a004c120813f00ae00246b980250f4604cc29888eb009906461da8519067101364b0855f00ca277c026417983de07cc44a416d811e022c06580d71d890026acd84bf0011059e014802b0be1053e00f86f4802700941b88012828f009c01584f681fb1a8430440a18c66051a026c1911b59004e00985308087559c02693608027004c012830b0086436431d913911d609da021c0130f9200941bb83791f32028438680430f4603f443c846f029e14cc27b84c502f20f2c41886bd234e153c92c91c3067e01b45c9819b02da15cc358816682db278c04d83390cc223e45638645033a06920a7cf9901fa11bc43c80130142009427b85f711d503f600980fd03be14ca07ec043002625dc012824f05fa1e8c47589611ae6157c03689cf0966105c38c891d1ca9004e2988f99004a0c2c00980fd046244e4299954512421a7c4de90a3029e43f207ec02501fa05b410483d7001908267cc801308de21e427b80a082db03f40128f99002611bc43c80a111d613da07ec01301421c340218dbb2a89004e01280a10e1a3e641138043061643644799453002623ac5ba80fd06ee1a6c7e99369137a1bbc37392f50abe286c2e682e50d5201b4a658bc9135e0a8c40d87cd181a39dc12d820481fb010c0508f99004a0c2c86c870d06f223cc00988eb12c2514c2728d7306ee21bc00f85330abe1264104874104921614036816d139e03f438c89e884931d1c22785d28413009418590d905fa181c3a18a1b0b9a0684036816c8027566c812878300261b2424f89a883671c34185831705be09220b2c8eb041105463bc827a814305440d980250a620de429980a106161c4c89c84c502ca179ca5587c9065611bc11c818b00a241e4a0a800e82cb44e4012830b06563cf443c81d882a306cc29880a1004a0c2c38981191f3245c40b285e724e61f2421b815104ef082485985c127350546298837706f214cca29846f0472054400b804b093201b42a28aed22fe2cec6ac9515193905960128f9922e214c4185871302320de4050827702ca24844de81fc84f7499c15e427790f217c41449544841301b44e78645151d074e1cb8212836714c429980a1036644e41df929f1f3106ce012830b072e028410941ab819e53a20cbc8ff280905960509544824302f48ca40a18a62009418587130bc24cb405088eb001a074c29940a1804a0c2c38985e3265a3e6430186010a6602844de9451197243f2050c0251f320c2c389860106ee14cc11b8379031e178c2f090d9265a010c17e80a10ef249641049161037210ec06986d100da273c5e4816d0dae12cc7e78165032e3d62050c02506163e6438986010c0614cc11b8379031e17949968327094a4f1c0988a2d0835010e0128371004a0c2c195821528420094185804321b20cac15485310c761234aa24043804a0dc47cc821523250096021802501420c3477583ab02420d8c48f834f036606ac119879f21662f5caa241ab804a02841868121123e0eac1b181b3069e04ec021950b1dd625c438684ef094e06ac0b0921713ba3944aa241ab804a04841a78eeb00860eac050813b061a247c4b884a706e60d8c0d583750b4214942ab80888243048405080251dd6010c13b83ab027a09ec30c830d0f72037404f85230b4214dc1cb955d0bc62f5c1ba891f055e551423090fc8143010c012830d04fe13b42d380a106c606241868eeb069e02e48ba944b0a46027c3d3427f804a0c341ac80a187560094199827704fe010c775832d06ea564434f858b01ce02841a79175046632ac3cb432d804a0eac3dc833304f6086c19680431dd60d3c8ba823304621864aa291c90e8a2f3c04443c38a3a18aa08dc5e102350e86389835b8bc25512199c025061a04841b1834f22ea512c02a87e48243010c012834f061a3bac8ba944b00aa085430c8ff70e2625c42f08120865b0ccc02180251dd60c341a78907065a45d4a25822b046218643f2813f10a628745d843338666010c01285a1061a15dc27685250e261fe42ef848a86670094186833306b30f0c2444333804a010c1868eeb23be4664389834f094e1fe20b2c1650c7235dc04a8c1082cb35c404a8c0a808700941868eeb0086059448f81850af60d8c10b8631000e0d0c1998b570ce2289c1d0416582ca14c21aac36d1d9d0a864a0803282cb009477582a106b208c4021822b0686059418688610b3a27dc3c89544868b1f5c15f80a706050ce66078afd18221cb44f442a182ca009418687f883f31fa419c41b185d241020d4c4b9041905b66038b7c82cb05b41ac8233004a0d3c0b2416d804a0d6411b822f00863bac25b853080eb0bf40ab40438a62010c012830d00ea247c775816d04e206a20b6c02500ea15fc021830d123e3bac0d882cf04564a9ca46803302da55120d8c02500ea010c186891f1dd606a643c83ab01ba45a48b84043804a0c3403a891f0466010c34d8ac50fcd010e03a874b004a0c3403a955303523bac1d5813b01ba1bd40fc8531004a0c3403a891f07560c8c1ba927904660bf4aa981a923ae3bac23586950c0a0194a5281b106e62fa4259807d22c242f4809849901a60d144f686d1008509ce1b582a118b2265a0c0c7191416397203ac0750302092e35291370a6107e61ab871283030604012830d0756))))) (q (q (q (ReplayFast.packedGroup 6 0x182a04dc7f7013621f442785d71881010e2f381a30085008e996929e80271a5400940178dea001a009d59b164900360128371004a0c2c00b8013001a0cfc011811b0d3e0c94118813f004e32aa006c0250616003400b811b01c608c401183230142202409f861f120e1c349fd88530b4e0b8a08dc0170026008c0508de101c7009410480128143177c4048975046e54c2011c013004a0cfc8e14013801a005c08d8023004a0c2c0718023014208c400b800d004a0c2c09283e3002651742d393211015004e0068017024a0f8c01280a1004608ac1188233084a004c17141258142260c011401386162f5c1bc85a106ee1f2489c840f11d6004c04580cb060607fc1a993570ba6149410f40a1801a005c050811b88a61af45e785368143008c0068017014211bc012811b0cf604940a4c4ed0b4e0d048e44125884a067a08dc0a1001a005c21289e30046513c237802506f2062c49f8190814300941858023002e003411b801f1331008e00b800d004a0284077802306f20ddcac8845327361af485985a700d6160c2f389c90fae046c6aa4023804a028482c8f99002e00342128149004613b42d3812480470094006801701423e64011842502920594044414982da4164077830b06ee103c91888530c32013c15f82b90e82215ca0289388143005c00680a10d7a2f3c00684530a6d02867cc8757002e003401284250516028427685a720b20524092d23123910286050870d001a005c01184251f321d5c1458149024a05961f182e28293009400b800d0616214c0a4905881433e6400b800d2a520492035c3c32741008e00b85df1f3225d4a984017802e21bc00b8f990eae4efa00bc025061601ac071800d00465644012837706f201ac0508757051a005c34f82bf034a046e045858a802f01ac3ab824101420094011800d02361e5c2f880170092015c9d081650a6e1afc9d84165801a0094011837906ee564403580a102361e5c00b80e700ae01243ab82410be20c2c26b85251349046e03580a100461a6c08d87b7236614dc1208250823701ac12080a1001a00940118379246a564421b811b26d24c142c1411b848200343a7952a81430a6c011c02305b6551401180a100d6003408d85370f6e1a8c3ab8141a8420c1a092c2fd023f4e640ab402380d60094185802301c70c8c483834a80475514050800d01c601ac050800d023614dc3db89611ae601940118966823714945ed873521321d0430740a180d6308caa2406b801a009418580a121b20cac118822b023601ac859811f17620504a2e85f30249050629b959106f2160c26381fc823f05540ba8e6d002700cc00987ac82370284012830b065608c486c800d23be046c859869f0d6e103c0a880250616149408f85cb00a642bc04f82aa823700948e1800d06160cac86c8231004a0c2c292842700a642bc08d83c11342394c155411b8a4a1a6433693c715410286012806b1f320034185811b013621e408f829b03b213b44b0806d13b6028208fd59123be1494213805328e20fa441182aa82373e64006806b004a1e8c34d811f023639b48d99597288a1aa403694cb172605040fc411f80d61a6c450811e81432a3c05083688237046c012406b80d65512092c5a72b2e0de4629818b2b4901ae012800d061601ac071811f804a3e6408dc00d003e133c00986d480d7566c08d4015846e009418585a10a4a04743c183c101b2394c9fd84ce80273b641bc818e801b00941b88013004a0c2c006801500aa0c8c09f8809120e009c092811f253e0bbc4844015804a0c2c8f18531001a05940cd869f00260034120802512420c2c1bc80cd02ca0f5c00a91690e260ddc4e48af3086a48d4a968a9f0482147c9cd86bd002a14cc4de85c728ce03240328545151e2f244bf88e502ba01ac32d82291795066e35e939b0b861d0a0b2c025001a004c185837907ae0054490837702ca1eec0ba848d05120be40734165801a0094009830b07ae005412091690e2617840ce93690baa1a6c00a855f0b821d1c30786a9074a0194a659383179226bc27d881b10be197432f816504d229845f9951515f9059664e841f1975029e155804d8b8a2b22006c013004a00340268055027e202409285e70bbe4a7c12581650a6101360068013004a0c2c02680a7048a09249e9819b0d4a0d120cdc531014e01340068013004a0de491a819b06f209143ab824107964d5483c877b0a6618743108f1709762bc20cdc013004a0de491a804d06160034124819b13c6029c9e9819083371a840cd42498482179c23a9402814f0134012800d00261d5c212942104921a943eb82bf014e0ddc18142498a620034012801306f2013489b86a10cfa48d42be83770eae1094a10819126aa167427f8013224201d20c8c09b05fa0194489819084130cfc82c404d804a0c2c8f1804c8087179c02187128337177c4ba860c809b0094006801306161094298824111d645a49968164801b004c012830b001a0154191813f120e0494484400d804a0134009819b0a620c2c00691370d421eea0cdc04d004a004c120830b08ea45a41d0404d804a0134009830b0336067429841a585760ae4351804f0f2d06763ab88eb28421eec3518306833700940b6801304820c2c34c853106f21d0c45085c122d21d1c77282530576040c15f404d8026066c0ce8d730f46) (q (ReplayFast.packedGroup 6 0x246c367803500a206fc0ed87690096004c02ec5b3011100fe133826c806b004c01380251f32133c3c99261005354a404440278a6200560128371004a0c2c0149139006a08c41158bb50052003423580350afe4a9c89c801500261f24012837706f20c2c3348fa5004e00ac065803f2242084c191805d0a4a014c10f862e80bb13dca0880bd0b8e1d1a01ac00d005209c400987c9004a0ddc1bc857f06160cac0b6813b027a150c3348831090212642994029802a004c3e4802506ee0de4006803500ba11bc014808d032612ec05f40298afe18c48cd82390052039a02ec025001a11ac009830b064a0cac09d813d00ba4d543c980d880bb0094006837906160cac09d8013002a00d43e483772892466c00f80e6806b11ac2bf8035014221e423786a72736114c2ce84f7289218c494f403588d615fc1858325065604f401a86a727360cfc40385eb0d6617a404585c70e0d00d61bb85e70d8e010c38991df07961db4142401580261f24006846b0afe009418595530bbe1a8c12788f3058a0054117860501c60c8c02e80350ffe032c8b0852509ba0a541558090806b4cb41bb8379282200d4299405da6aa222201ac5df028e031401a4015801a11ac34a80250d4645b4479830b2aa6004c2ef82c5265a0c9419589f5002a01cca989355072a0cfc1804015801a0094185832b026611ac34a86a322da004c2ef89f511e6554c162932d09ca19f42bf853309021ffc4b0899b00ca284c47a89cc802700941b880150026003495b9544802b004c3a5800c8027004c04d8025001a0c2c00a837725ea046c09d8323069650441bc959100ba031c11590b3284206f49ab858b02ce4a1a063c11b001a0094185805d01360ddc97a8323027650441a5813d0a2a4a7a02ec02501360ddc97a811b0646003409e813b0466031c065946b00b9046e012800d0136004c00a813f029e046c3ad853082370094006809b0026005409f837702361d042bd81550456508429883792b2251240b9858b17c6039a0b9c08b019636320aac00d023615ec3a0814f004a026c0098015027e0ddc185887903b2084c27b837902aa14dc230851321f905963bc93850109046e0a78025001a026c0098015027e0c2c85980b310f2046c0ec414f801a009404d8013002a04fc1bb823326d21a6c2b0857b286e053c013837902ca38b40a695910c063b64073816b036a05cc2139267140d05ce2ea869b0a6e118450386e705ca1aa403294cb02e62bb464e8c271a8505ce55b8acd15520c6c5744165804a003404d8015002604fc298414f801a00549b4857b013608cc0128013027e053c06a8154829f009404d8015001a08bc1859553116904fe1bb92f5061615fc1bc827126d221e423781d9027e04f41918239165a00a4173413f8afe00fc0d380b30aa21b0200ac0152a8903360c994dc802b026c012800d002a04ec00f80c7864608bc119830b099e25c4a08826f01990056012809b04660054009800d0616554c113814f0e8215842bd8165027e38b476c814d035e031c8b0810b02e60194509417392c235cc17e8065096606048a740c780ca0bf42598b4915ca29845418aeb018e2ba20b2c02500260de4006809b046608bc185955302aa1bd43c5860682ab022c06582070109053e0068025013608cc00a8013045e0c2caa980e3005e0f6421d951712c235cc17e806d142612cc190914e827f14c400ac09b045e08cc00680250616554c2bf846b06f2180438982c501c60c8c00a80cd819a06ca071c0b3007e005a009c02506e2026c0068013256e485c35b857b0e8e123497184a880270034012809b00265512059c1a704ba0144059401381420c2caa98233045e1784acd8013000e1c4c017813b025e464c1bc94dd0b02230a050c30b08d63cf434c869508de028409e832324c24a7c1a58515282102861bc857f007e069ca24859d07961b2c1fd409b804a0dc4006802506160cac04d80e301420ddc5ce895b21661a7c50782f90af65084110876d2b222162050c0a12a89038e04d800d004a0c2c195813d02761a6407192b712b61adc8d0823b01fb19cc389839f1651038e006809b0d3211ac012830b065604f409d816d0476038ca2e853081c70034012830b065604ec09e809b02da08ec34c846b0a6205543d6827d02e2212a050c09b0e16003204dc00d004a0c2c19581330142038c07e92b7027e053c0b2809b0af605cc298409ba942532c5c98a1301362e620b2c00d01fa4adc012830b0656028409f814f2942038ca658b93142604cc0b2945d16fd0596050813f001a038c8b68833004a0c2c006832b027a0c9429882250f59053e006802506160cac09e813b0d3652048d088330de904fe071806481fb03f4aa2412597f615ac5ec40fd804a0284006830b06560c9407e857b293226d408dc4ed0a6103f6012800d06160cac09e813b029e03f4012830b0142545c0718d730e2613944b0832b0266019450988f5140a36ba071c00d06624adc90b857b0511028600f80a1001a0094185832b01c64adc1d7857f06ee24841bc813b05ce1b042a190a30b3a064c0e185330ef22cba071c0a12a8903661e5800722820892050c00d08d60094185832b0e961a6c34a80a10a4a0f046e580d90521028600f8025001a11ac34d869506160cac09d8377027a45b4192833f29c607444da86f5072a) (ReplayFast.packedGroup 6 0x29041d68a3f0f2a291206bc05305564f1c2e585c50b6a14fc949843f08ce072408488f925021ec433040b18d7a475c314406b81220034035817705260caa035c00d012205c429780d70526053404880d7001a0c3c0c7806b05fa263a035c00d012205c402980d7031e060486b83110a5e1c44149916f081604b40a9830f22721f24035942107ce00744ff87410a7e17140c882b9016203440c9c24702ad064615a921102960644523864314810646576864b1329063e86b86bd27361d547854181a1ae2e842974175888e17440b9c767055505c619e83150036091c17080e5110e434a0a6c3c52746221c745857d11d104ae174827281af024419540bf8eaa1d1a048c00d063e024409d852f08d615fc0b8821b01ae1c4c1ab9169017e0f2c2ce85d10d7a4ee429f88cf025504460a6811081af1c3435980d7128505c60aa801f0d6505563898357298504ae41b933b03f607749494091864600340958a6b273203bc120852f00a60244088898e829f422c1fe8eb4822304741f382ab02224f1a048c52f048229ac9cc814d012217149cd409192fa02420a6c6e505560f9ca6080e5107904ae191812b2a61044617e94050222055208ec0e5247d041e06b80cb28d6256c181400d803e003418e814d00424b4c2c884270a5e05cc02940a78dc609aa03ec6f92865013652a8a4f083e2972006c52f0042053400692b7023a053c2358271009a0fb49728fc1296d01361e280a6801b053c010817521ae003403f810b020e05dc3bc94f300fa0064067818b000218fc3258b6a801b14bc0b8814f029a00841eb83c5001a1d0c02682ab24d22962006c7410b9600341554171829e05340b8852f029a1a7c859802122720f142e58a89055505d6297814d029e0084535824107d64e640b9c2ab0b8a2b249e341718d3e1de403f82f90581059e23585d102ce0adc357416788d6174435784672aa9059649180e122ad0556072821e823b4e643bc807f023a435c19580cf020e15ec6dc414f8042014a0a6c0210293014c09fc6510c7e192c704412f9356502a095d09911e614ba010cc5b004104763bc85bd00fd046e06880cf06f503e686c82330e1e0872060cb271a5630b46478c1f1a25008606087830076008429785c50b961d1c9b4849501c503361018108818300ec010852f0b8a172c3a393b70182055c30293c680774e6421394f30679008601d852f00420c8c307952b0d4601d2010c945055604a43c184a5067a08dc1178233063a23cc010846b0afe547c34d860105fa001ca7880f902362a1c52680cd1529046e576855302132d24330928104c609640ac8e8e81f304a466d8ba719d2033638c80f9143d0086066945329e200845318a91150a2a2c5268a3718722a4a010caed183a2c5c66d8ce50042337201dc03b0a5d015e7e28ebb02b63fd201dc4a5128a015c08d8ba1035a23cca8c918b289200ec977811d2842042434d9493079e5204916846b0d5248a48ed85d525261614095814b15fe28dc5918b1b186a2bba095c3f90a5a18fc5ad8b730c922cd2084c8f30256015e18f8057021104aea8c918b007601d408ec9a721b1046e1ea830d021323cc08e40f582620cda006cfc107da4b9400640e3a0921d1a000c001106a0fcc06dc199208a06647b08fb281b3161c32440cd8232141400340c78bb61922062d22527ee2e0204dc243013502ce4f184911375022638b8088815b21bca0840ab956615ac56940a18e621cb453f409b8e1a1c4418b40918fda0f141554089892e1bfc380936d0bf901ce16e888517a101be2c080ab27d901ae2a08b9480cb1a1c346405d8d8e477a01ac0d5121500a6037818e804f3bac084402585aa215a011c6b720490056393800880271c3c2f185e512310036a2d86ea801300941b88015001a00242c09499001a00242c092b7002600941858023015a009c09d813d0f2200d406d81ed02e200a40e182d106061204514403582760c2c11580dd0f163b345c14029815a160406d81ed02e2070c168940526ce03d42aa8394804f00240068023015a1a942c080151f3249440e2822b03ae081c068812b021a04bc9c780a91d39008e0068009256e0094009830b004e2f5c0118035027a1acc06e879104860174267802880bb00940098243144a0e0c3124035804e008c0098025001a00242c08015238605241bc80cc8013002400983bb001200540068035011e52643a088bc806b009c009800d006a1acc01280092ad60c2c5eb80dd048600a201ac027004a0034185801300123e64118822b0ffa00545eb803309e205348e485af1db205ec4cf956b042614dc28b8503006a106c3bc926724b24d5c3834035832e47fc26f89c501464d5a004c00d0012060c013800d0af6005400980250616120427685a7027a47241a091c28013002400a8025061600344198013011e010c032400980260034012830b004e2f5c011800927361af401a86b301ba090c03540358026009c0118009001a3e644b980b280470094009800d0616006409d84f100463e62004c02500260c2c0138bd7001a00d435980dd048600a4121830b17ae12fc18089f51b9600248b64035802a0094009830b004e2f5c00691c31f32133c48d8407289210d40f88035085205941bb833f01ce18943c98051037e043c02e40358026009c012800d1f32133c1858bd72892))) (q (ReplayFast.packedGroup 6 0x24e004807305d2545c0b9873d0126089c114880f11c624c41bf87e90fb609e40c7409380e60a3c0b98739012605843d5817d04d204aa049c07305d2545c14781730ac21ce439e81832932026c498837f02561fa413287cb0fb60a9c049911d02fa03cc0b581c3015b046c2c7409b869a0c2c82c91c300aa026c19b84ed0159063e039828f02e605843d593c302f906166fa856b1b3d05d66d5856b1c01049658f8ca280e706140ba812502e601cc3a58645076d026e1a6830b0eee167c240809a830b05d40b9914b0ac224b49db8645101d06060c2830d2ae225a20bec17d163232520bec56b110505d62b090b302e905de41783a282eb05cc95b807282e751142b0817324ee073a0b9c1730c8a10c20b9d4450ac24b12060c38f0182055a0aac6fb1d21043e0f9836d0fe21ebc1c38bcd281103e63bc815681c323b4055c323021100164698529000a043c07086bd0d8a1b0c07c8adb079e1a6c62880ab074a106c0a6839d1fa502ae070852b156614a455f80ab02a903e607086bd0c662b82070cab311a614a455f852b015623dc3b880f901c22a92087cab311a614a455f852b0156131c26a8aa50eb21dc407c80e1841a2b6a002c52b15661c642948abf09ce02ac07080cf03b605cc0f481e106ea0de43a3939b14fe02845348ae106121c940ba84190826131c36f8aa515f22b6ca95810f1fa650349a385d5000a1d4c222887482eb1c94184871909ce05540ba83a50fd21fc441d86530baa3f4c56d417587020dfc74c82e508f21bba0b9c36506ea29fa0aac6bd15c2463440f87f1102a1f440aa837506f229fc81f8a6882ab1af457086c311a61d640aa8a070c662b6a0aac8d305ca162c1bf836b14b903e62958ad3102e20fc3a385850b7203e4251869f0dcd03e63a3858515a6205c41f881f0fe216e42dd84a30dda0b9474c81610b5a0dfa06fc70d0e1e04c206cc295016d01c627580d880bb00244c6805300ba323c18680df0e56177c1a6800d2aba500439d8071006a4a84a9840df8e5601746478373061a014c4c68129069a003462d8a9501be1d1c293803b1a3a33e42b5871901f208cc39d8bb70bc2191c91340f9a5de055c08e86d081bf0d3400685a11a3a169c6898563152a07dc2c280530b7633e441f884709d2205c3f884fb216a488c1d2813301f22eda060c11d120901761a880df164e474c61681551a3a2a540f780c1176e0ba41c287e90fd61f6c3ea93c3207e34bc695805d02a503060298233276e1a8c2bb93af0181055606f91d3185a2c9c1b2805303e605541c08bb70fd608cc35187d5275e05ca0aac2e906ca1d7c77e82691a5634bc363815481bf014c0a985271a3a037c9db8175176d037e0a985271a3a014c1b2874102ea2edc11988e3275e30b46958efd207e0b943e980df057505d60298cf90e9633a42b8871902521a444d14173a07e34aa0a9c153001105c6395800882cf1a142ca4153a3a6054a0aacc3b00a5054e006872a829f053c13182591db5053e779825b217d043e0878fd30bc61784a19841a821f1e341cc410d8c8a18d206ec741057e0b0416890c880f700ec03d91f881872dbc0f98df6806b435c1958293006a023e208811b00fd00d6195870f21ae0c3c14980350c4a1af4037c09102ad00d695680be8043007c34b401d91be03243774011842a004400e869d098e01bc7fb89250bc2234200ec0351fee012c02c801d0022085401084d111a21ad434985250299008601a8ff700aa014408686f70022043c140801d0d26012c02c808f01ba14a40108db7029a030c230414d9196106a06ec035021a03740a7831305023fdc02580590022469c4d585fb09aa14c420d814d0dd9053e0868313021e1a4c14080351fee015402886f700b20074008808f037e00840be8db708c243f43738cb9029b466414a40dd869e00d47fb80552896043201ac69b08d60044047810f0f060ee406e955509aa13040a6828108c217ec01a414d81ba00440478215021e1e0c33392d70306115206ec10f00221a6c04782150f060ee492d86e70d721bbc07d85a301ba06fa087c161289d0046008800880431a4c337848e8023023c008869b021a4adc3f385e10f060f24510948f11360f1c6db830d2aba0084395410d842a0a14971944f0d761a4c37440e5829e0fd42018eb680233fdc028805501ca043c00880d120d24b844ab810d0299004610a801102a60a14a2786bb0891054e4ab8160821f15fc90b918681cb3fdc02a8051021e039435781fb23fd0396008821502a60a14a2780e50d2611620a9c161256e1a4c936410f9fee015402880d1021e4b840a6c361037d042e085845d1d1104b602892a7047104860f28bac821711ec220889281ff042c07f800e82331db48b840d785e60ba452f40b7813e02da058d34b15750246954806b85aa033c181400d869e0034048806b0bbe035c0b8406b812201ac00680b1084e0c74969852f02ce014c3e4817282230acc17e40b1812201ac195831121ae14bc2bf81c080d70d3c006806b01ae177c05840d7863a151c0aa8615268e03943b340b180d60c74969852f00d60c7400680b10f921d9a058c52f00d60c7421382270122003430a871322e217a42f380b100a62ef43e482ab02ea04442e287472522048406b94af06ea0a9425d8965020a046411882c702d60684084852d1472) (q (ReplayFast.packedGroup 6 0x89c0e28b49039e07340e8801516022d3c5b28b310e620baa0e8c1d1076207dc0adcff11d6a056c7df41d18a362c320e7c0090a5601cc0c28b0f161907361318e76838b1c5c26384a30a5600142ee80a110ca18cc3fa81c10752108451d41c186aa28e2072c171063a00241a6800d084e149c0d681c102e20c741918009069a04840dd864b0c6a03920ddc69b045e08dc0dd41c1801205c418e8323069a014c34d822f046e04840ddc60701be22e20d6c00902e20d340069591013e262c1f441a58d3e0bdc36286e8830700245398719034a02840d68a7b03062a040dd86510c72011453e81df0a5655ac5388015149612b429a86a9187506ee0d68a7b14e615c42b2857314e229dc51a86a12341060e0dd8a73035a29ec0798073034a29fc050871900120704022807714e2060c53e85db0d0603cc00a869b115e1dc4354807114ee468451a85dd287d060e0c18008838303cc74181bb835a29ec00488af14ea14a40d98045150218fc3b98a7c836714a43288044835b06b43228a80835b00240d28a7f0d02028453987190c9618cc0228a7d0a5601cc1dd9563149506960d28a7b0c8a192c3198a81008a29f460b8db70d6a103462f41a5801206944018a80834b002431c82c914f904963198ace81531a7c3a3815f21661d040e6406d8e821184a9c88a2808b00240228a9300da200c02e406d801201145498053059202a2022c009008a017433f8129149a0bb4395819b151a2a1c09287192afa01b4537419f8466238a094c04500ba20e4054c6391521011602286a911661dc40294045808a014a036ca4d0cae16d40b08a3701521c14abb40458d3622c407988b30ee60114526822d277e01b411989b301522392022c19f025201120cfc719150d04a60798072808b0dac0798685051e22cc3b98a910bb61a6c32b812924721b8405482690fce29ba021c4250436010a01cc0390089049e0f18126833b08dc4f3419b869a14ac293800c82bf1d140f492a90dd10506749825f04b23a349a38e8e80ef14a403b87b681fb178435b80fc816b02dc87e406580ca02d200ac19b013630540a08cbd002a33140d28529036632b464a87250c6632fc53c8023041a05142738815104254942864141801205045cd819d05d2156c039809b182a066c4aa81ad0a5232fc0118cad0c7208fc2738cc30d3606bcac28c9514f205145de88030ee201b4a9c940f1c56400c3628fe911ea4c248ed80a718a20bec081815f085505060cd86a3046626cc11689ad25de1edc0a0419d83361a143488cc11dc632520cdc19d033e06ec0cd8cbe833f067c64341bb8c7e321a0d9c69d12aa32ac3198cbe835f23dc93582d702360bea0d6c19b19860bcc1648cc12ad6156c33f872d004601cc94b41a58c8a330a0d1c72f06da4fca0cfc65119850676643864b1979066e4aa877280ef0ef40ef84c700ed011601e80451cdd054e24984de81e703cc004852702a506667bb8f710a123cfa0c8c25b04c22324850418f8e8a14043744167850e53549ea407bab4a160a03bc3cf24ce1a6c7e990fd073a0532036c1db124647fc1e740238012474c4dc802317a201dc6cc869f19563654036802317a208cc03b8d9900462f4434f93af2b0a008c5e8952b13662abc50d8b41040607bc47240778c8a364c0118bd10d4608cc9d7807a80db18cc6c9402382ce01dc65080730e6201b46c987170046558a0b3c02300ee3284398807317d6366a036c06d187e01dc650873106d601cc17481671b32287c3af837f0de2099413487eb1b2e1f5434a9583090a28020b3c06d187e01dc650830906d626e440187730ee2365c6ca86a90bb6059a011c68b1b321a146cb868f1b2601dc03682e9187e32843af8265004501de00480771b32063c34d89b9030a32ac678863f1b29063e03b8d991b26192c0c28cf080ef01dc3978d870e0601b461f836b031e565c6bd91cd0fd61f548d88aae831f1cb46cb86c700f718e46ca407780e601b4369828f05fa0bc403b818f143e1c5c7248d9323ae18e434a8e4d1b2a096c03d8e1c831f089c11492ef1b2501de039836b0d161b4c14782fd05e205845a08aaf040601dc0f787e91c762112036d1d300da366a0c2c9b90a52200c3958d7b030a365435e82ef273623dc25281e9031e474c61f418f9a722f445578d97137205140c38ca110ee0dcc5a0820308c207bc04a86ed05063cfa0c3c9f126324f0a0c2c8030c66364c34d95390cc6503c69c89b90ee21b143088aaf1b2e14a46bd872b030a2f4411a822d1192063c1bc8187187e12946c38485028a1f020c7c4610b160f3a0c2c5291af61a6c21f828f13721cac5578183281e1dc436291d3187e56142528145090a40241749003037648a480584431e85060e34d90cd0812474c501417d9956316a0bbd4c517f21a2c7004175889a4a7a0b9c0d105ae564a079c52b0011030e3198639018502a619a8a36813303c448a80988027004ca404093955e07cc51d407382ee01cc049826901e60ba43af4093824a02a4049817306ce05f40ba4177824a05cc039828f015205840498177163a05f634e91a0824b05cc039828f01520584049817d0e961914092417d81e602a4049807302e60bc43af82690e9619140c240a9812602a40b940f3813603cc271817d0c8a11b20bec1730e96024a079c173256e024a04dd1d30011) (ReplayFast.packedGroup 6 0xbc01b88110fe6018420f816f03221954631823f1db900a60fb8023005e00dc01480619bea18cc6fd40379aba18cc6ad402f9baa18cc6eb402989d2031c0b78df2800b00140c189f310ca55f2013c00902e2163c1a68007001a014c2198027071a0182013c3c511ca00462fc840507fe2d147404007801205c41a68323000e4adc49d8029001a56442938027014e136c44e8105038e06fc3a0801124ca0af2008c0270052001c95b800902e20d3400685272b22136c082889d063216a41918011005e21e42378d45053a0212017c007001205c4191802700524adc1a6800d0a4e564426d8105113a071c3a085a9063a03f40b0811a804f00240038171069a00a4006852700e616a418e81ad084e009c19192b700f60aac17280fb008a014c34d823301fa503c0b0834902420cbc2c28aed11823382014c027001205c4191800712764adc18e834d100614ac0148037005e1d0434f816110f2069c0f0929312be07640ba86bd12461bb201bc0090a56001c95b8171064613542c780370e821a7c1944037800e05c400491a110061354191893b014e1ba43ac837512c21b141a6817d195614ac20692b70832128c0148529044e00dc002814f00c2002443289f306ea060c1a68bbd00e60d9457d887b109a1f548a7806d15362af48f28aaa80db14242c385070282299412b8a0080c30494568403789aa00240b88323000e24ec053834d02fa14ac2c784190a522ef40704029801205c41a68529177a009c191800712761a6c3038771033a00bc36288d901bd009e00392b702e20c74004834d072e01b429488030a56104c48d94930d3608cc1e786c3234205848ed8750800f05c418e8009069a00a41cb8007258a117c013800d28e208cc1e7860328d61cea013c00902e200a400392c50af2116c22f869d226e080c0398201087e018402c831d072e0e941918227069a1b4c1f88529100649ac03b840911ee54e49168bbd023248444a886bd00be08e404381d9051e0be401384e5028e039c5ba8961039207a4046808100fa00dc04a80db106a081425a82cb102241c48398feb0ff60b3444640958a520fc43698057000a060c5208a3d146628ec52185d90829015e03e8bab013a1dd440984b500ad023640180730c6a3a6431e85d90bfa214440e84fb030a07dc049407d80fa03dc0788e6880fb3aec0758f74806f48cc03e8ebb006e3dd2040c08108f64242040d0930906425203ed23311323dd2003c059063a0e5c036852b0826246c119822f0c064da43a086ef0b0651ac003406d80b20f1a030c02902e20c741cb808b00c2510ca2980d1019e42cc119806d28e1018623492c480530184014807d0bfe1194962407d80c200a43bc91fd011601ec935802f0d3e514a03dc171063a06b415583cf00a501860798202805300240b8834d00f6023403e802909aa0784230875906e61dc4054846f031500a603d81e100f6023403e802f0d3e1a6c237818b00f6023403e802f0d3e19f400480290b5614ac401852902e20d3405c8323044e0d441b991d70312018c073819d01d221e48348437016a106c0259267105608e404080bb04160394085872d00c218d404a89530396056405881a9012502560f786331545018603981350e2e056c0e5811300c2425c04a81d5074e071483a87c520dd056e2cd9238826b04d46a481b1178504d64a98113114a025409a8bd282273dbc7ba84411ee5042e34f867d0a523a64002810b0226370c6008d67012a0662089c71706aa008c6df8bf913ca357a085ce271c8a38e430b890281cb1a7c33e80090a5601cc401852902161c5c0728b4716ca2fb459b85210762390c91c410b8c6a2d440d88af481cb1cb407287170d3e19f4004852b00e618cc5b1922715ed03965208633148502d6004837300f601f4401808d005e1a7c0148171069a018c2d58189033a21e421b867d0a7214ac039852901720c7419183d1016e10449cd86bd0766161417280e5021602d451e8a33052e28ea085c52b1006042c00289f3112a1cb41aa410b83de056a072d39b0b0a14ac03980e502262bb42cd810b11820612085c13503de230473c8fc502163f0a089d39b0b0a14ac401800513e62254396816881cb01cc05a8a4114760ec451c40b595da2cc42cd88c0805f00242948171063a32ac05a4029801214ac4018b7506ea063401780290e8654e423b858280531a6c34f802880fb00240b8834d01720c740068427035a564449a852700fa200c15587c700a6003c2c1936880fb02345ba837306ea12f40c691310b0600648599369253d01ee072811306ea00241b98eeb097a05c418e84c3069a0d8c10b81bb001a200ca52807d0d3e42cc0c7807a822705c418e837500120dcc1a68eeb06c6085c0dd800d2b2217d42138113100642da0ddc00910061184468806d216503960b8831d00120d340728529037602dc20686bd11522d620ddc00902e20d3407281bb0372012c08d93f8838b07142cb41cd8c6a18cc16c41c5889611047c482591ef906ee0048171069a0394090831d0646106c0dd800901ca200c0b884c7069a048429585290646007c05381c50c6a20140e6800513e62904567886506a907365a481cf039a2d0a0e7c1d1039e2c0c5a883cd162107465b081cf826a3aba0e2c00902e20c8c072834d0242131c401801f014e128c29580730a52)))) (q (q (ReplayFast.packedGroup 6 0x23744998dd680c7000400786330c8a37f2024c2f305d22fea017c00100121c3406c826d119a1362007c371061a010c1b8889506e60dd41868001005e003c3868049270a080c4d5854f23fe289c0b082cf03a60604a788063006a185417a8aed1ab619146b040638e1a0b3c0c08a2700c90126007870d005e0dc40248a2702c20b3c0c0806300cb00241b8830d03a61c34000835722d214a414a8053273225ea031c2cf1dd600d4108822b06ae00ca02ac70d00120d5c8b48529130d0126007870d005e0dc444a83730002012417e90c900c620243ab8055048e00fa031c70d1dd60dd4186944b006a083c4b740498e1a0dc41b98375009200d49a3861506ae189428994c105ea1044084404990121d5c02a80490325003e01783711dd60dcc18680010e26250c0b8800f06461acc101803f0192013c010403f8406013c472400f80120dc4011802f061a1c4c0b8803f0a522ef41b98943028617a40398eeb000200d403182e502ca0bf4a028347022208c43a187911282084421e8583001e0e9402787b51b61018e1b8803500122254017830d0e2605c401f8529177a0dcc4a181430bd20194031841104ce04243a38203104a4592032c91b1436289c066406386e60dc44a18009112a008c017830d0e2605c401a822706ea3bac01f814301ce14a45de85e90e320004031801d1056037c23789410422509c6ec80ff00ca01b46ad82c316c101b63228b671c023d046b04063883647fc084403f86e60dc44a1830d0e26000400680530c3618a401f8035084e4b4c030c2ab09b204bc2398a2700b74a04027c10d02a900fe00086ad06464e6401f847302ad00be000956b05fa05840bb802b0046009e03987192ac621ac013402b84061cb47008e9905e638f2013c0730e32453c0089238803b076c9c24013838e06fc1a4857b04e900460aa82ed0051001e4f98ab114762ab434381a2800b37cc5b0897918c500060138005000e00240b8834d1006066c008820300024e6c35e803501de079c9448133063e4d0c1208629195612740d6869d13aa00749e8841111a2239431a8e99005208a432d81790026096c0174013947231340494001801205c41a68c5b0022200c002800701de0004009830d21ae52940fa87e4803b2a7ca54926a80271de400880070026055a000c00902e20d3462d80050336080c0088803004e001c00e92c5005600340298a23078a013c009812700b6055c0dc808f00020734010405b800e047a027c30d1766435a015c009003a4b14002800701de004440180270a5200ac1b9830d06ea3bac86b94a508c202dc0e987e50092106a015c00902e20d3462d80050336080c0088027000e004c010806d117d00a64db80608043008412a825f20c50086830825920bd00760028007001205c407780110336200c1a6874102ce00a4027801d035e160a00ec741002200244018005000e05c4077816700520d34a9c8c5b0336080c013801d06560d7c01086ef245a51ac8ed8c5111ca052c0e64021800e06e4209805b004200ac0538156803b009c0048803002215e4002874102ce00a40b8834d0a52316c0cd8203000e0c7c4c8801d04820ebc0a680a711d9013e00485290022009c002800706e60c341ba8eeb21ae0c1405b8461003a09040318728805300440138005000e00240b8834d001a00a418690d7060a06b49188934805300240b8834d0e8200a40af9292805300240b8834d18b6004400380cf23b601fc0ab40118012200c002800702e20d3434f90b3115a02a436186c50052162c1ba801101de2002008c69f0012001c4568cab1006009c0028011009e03bc12085f11011004600280092166001c40181710d3e22b41a68027195602a4362802905f221fc3bc86c30b160dd409081db014e05f4472801100da2b64570864b025214ac45f406d8c6618fc31a852b00a5004600880530a56011e31a8633117d00a634f86ef05820aec952871c804f0014003869b004e0bfc01380070d3622b43b886c3216652042f2860f2162001417c858b10fe0dd44004027801205c4003869b0c1e286c1a6952d18b652042f2870f0baa001407982032162059c01382e528d6476c3b887590d52040c014812125264e8c4728e99008e060c030868504d2197c43187cf0b9209549a7404791ca22fc02382550c2e096c7644061946207cc52b4047936e00be14c815d1da6252475f4029a1ae25b41b14027801205c41a680070d36183ca968c5b1436055a002c005003e009a002c0f3000a001c0048171069a1d043498161005200bc19580378236447a017c005256e011c0798171063e0c44a77825d038e05fc9c24029800e00140098157001205c41a68c4b18b5004e0048171069a004a013c027001205c41a6817d000e00a447686ee8053001c19590d72342001405391db245a49fc1fb9229037d009e0048171069a05f42358005000e200c00e816102ae004e8ed92a8800b4adc00381710d3e42cc45691a10026001418f81bd075e283c5ce80a701920be40b8831f000e1a7c45680091956200c373875906ea35541108031044645a406c852912b9001600480070d3e22b400990b30ac205c41a6817d1956468495b81a504e2435c1958bc116b20c3c188835d0f661aa440092070576163c3bc82e5014e009c1f8800529e21b4c39388e50bf200a42db888f0046) (q (ReplayFast.packedGroup 6 0x4a043be804e800700240b8800d083600548f48323013614a45de83f100020a3c007801b004e1a948ae84650056231c001402b80be008c0a74027801205c404d800d0a522ef4191841b002a003c00d828f00be47a41f88001032e053c011810502a5008e940866111f2068401c80830eca1e847498ef11daa1dac3c48117071608f43a4401b80022d2400f800384d601ac001400f801a106c007801583b647fa007c2e502e247a41138009013600342948bbd00e6000494080e105e6055456e8ab522960df44f59109011100360b8809b0002003400782e500360c748f48427130a005402992d304da136409780272296008a013d1e905ca000406b846f240e038200ac09b02e2003400d831d130a109c8f4800f000208cc00a802705ca0aac26c812f0e960044940402785e6017200dc00f05ca026c0b8801b063e00d462d80270076055a013c09b02e2006c18f80350002052200dc02b00a6006c00782e5083a05c404d815700aa316a00dc00f05ca026c0b8800d061a435c3dc8985126a006c9778ac3176609049db8fe1122e11a4950401ba1ae4e6404d8171001a0c344c28373001e0b9400080530d5a0aac01784d8801f026c0b8800d0002003c00d8027061a0dcc86b8985273200b413684d908e600be51380ef0325009e00d800f013605c40068001004e186c4c2860b063e014c01a813e804f026c000802d00a6009c149813e805b006c015c00f0136000401d8fe12a620bf462d8156804f006c20e80530036003c04d8171001a000413680271e3e4a4c288915b01a2250c476401b801e026c0b8800d00020c748f484270036014c4c2826d00563c7c09784732526456c08292810032055432186348057006c0298171084e47a4007800100c1008e940865102a9006e0b8842723d20c74191800f01360034004800121b208bc3c182fd003652940b080b904062d2494081b302a9006e0b88001063a0c8c86c82fd001e109c04d800d0242006c386861b0a4616c41bd80d10b1e456c5a482ab0089006e1ee873a801f026c0b8800d001e0c7496980158c061cec38980d51dd61444949400f813605c4006800f18b6286c0008015072e0cac95086ad0e964bbc10180c111ca2f740aa4015813605c4006800f18b6286c000870f02920004ab48074801f0024007861b052a144c2a3831f0069003e1498bd7001e373c99691e90036115a007d471053e00d2002c0010012003c002801505fa067c048401581360014007801506ca000400481210046316c016872b00560124017815706462d243fa8efd14cd00be50d8037067a08dc034402d801e02b2011c009001e04840028015112a1cac0398023005e373c016808f03b6081c0ab929301960c7411782370a2e22240d5402f801230ec3678001059255ac0bb85df06ca1cc49a389430c161394aa6402d80121cac6e7808f0156055a002c00f000200240b8834d024200fc018802f005a0014025806982364582002d1e9064600241a68001003e042417e811d00d604448fe92930e8623c4034807b18060012034c23104560c741918009069a0b1c3fe820f0ea100be007800902e20d34056402d801205c401f8323127600040078031063a0d340908019005a1de4028802f0e864a9c0889261021100c644a862d15a900be2bd858103a601a4018811922e2086414a8615005d01a60288001047200cc051809f02a609b2016c00f02e200fc00c8779063a0c8c004834d02420004016846f105204b48a582b1014606d40e9815301be04c413684f101b214bc44a8069129a042200cc31d064600241a68001038e0d243be8013037e15ec0e9801902f6011c036826d0a2e12743a8406d89b214a409c4047884e458429481aa807f00240b8834d001e00fc023806d0ef2007403e801306220caa03ec00902e20d3401f8c5b00da0074007806f0042000445f863902a901be000809080db00241a68c5b001e00040374047801205c41a6803f18b6003c18f8047001a014c9cc86ad004e055a023c171063e00241a6803f18b6003c0008529016e011c01b806382ae0bf408e914b03a61f0a023c20302e200241a6803f18b6000402388e5018622fa023c203001205c41a6803f18b603240238020807f00240b8834d001e00d401b817100120d3401a831f0266008c039800f002a0d94398805500a614a4031800902e2003c02a80530a520d3401a831f000200fc0ab8143020e04ec09e86b302ca01ac0b9879125261d441a385510a92070a031c0bf0d9e187405e8247024613941ab84f701de468433e88f480ab00241a68035063e00041f8800d0d5a101c01381572aea046c27684e100a9009e1f88009069a0004035847313124a4a007c0090e560dcc1b8800f049a0004031802700da01f40b290c900fe26cc11980c117ba239203fc00f00f601b203ec06d004e0dcc0078371049a00ac03dc6390c8a37ca036c00106e60dc4007824d004e37f4036800f000237f41b8802706e609340b290c900ee18cc6fb4077936608cc0aa88e480db18cc6fb802b922e08cc07c40278046000403182fd02c205dc015802680c7003c1b88eeb061a000403186950f0617849778743074a286c389832304661cec24f856100460bf40248bbd0a5e1c646d88ee300da207c3f883851cfa18e456a4063801e00040318df70c7237ca036cdfd17ee) (ReplayFast.packedGroup 6 0x6c439402386d6211c00dc7f123990046004809b02e200342948bbd06460c74001822f046e003c49d80170e96001c000823305fa47a40398005002207ac0848aa7156a2b045658a5f0d221c64273836b0e5e161c31b40118002002404d8171001a14a45de8323063a000c1178237001e24ec00b874b000e08cc17e91e9044e4a040ed89ab0ea205843c1839304ca0044553802314bd00460008005013600240b8800d0a522ef4191831d23d2000c11982fd000e003c94081db040e00444d5822f046e24ec00b875102c21d2c3c1839304ca089c00d8d4b00471a4409540179052005a00dc001000a026c0048171001a14a419191e9000608cc17e8007001e4a040ed82070022198408088f9007a1d2c0ca83f100e60dac174922311821fa43f785850b1a161c40b8843252616fc41280991b1e112c1f74011971a2f941e68ba3104a06ac5f885871df1003e00381710002000c11982fd23d2080c00781552501003e00481710406001c000800304660bf48f4809b001a14a45de928104660bf411b822f064601cc00880291cfa024c38c800f0f063a643968a1e801f0ef43028743273a160c27a88c4800f000c11b822f02e247a418e83230012026c0068529177a000450d841122c21e0c6e780cb01a2033c069837b0992250400b400382e247a4004800d0a52000400181b914361de400e92670822012c003800f10f211bc94f82391fee13dc059801900e600040aa836f10d248e471c82591c79003e003800314360034208800902e2012c0dc93f901a6033c0659267003a1de418e8323013614a45de8073000a0004115800f1bce083c1a1801b23b200640aa836f004625043c9802718ca038a013c83f108e205c3f883810e6e143c19d836d1e2212c2011c00122521bf491c401b9e4a17bc07a854d25250066086801585e6191483b907520f63dac31c8040801f001c0018a1b001a10440048171009606e49fc80d3019e03440659267003a1de48f4831d0646026c2948bbd000a00043a880471e4a1d1c26486a91c52185431380ff0f2204c42ea91d902d6003c38c80150032013c1798645208236ca00cc0070012000c50d800d082205c402581b927f2033c29480470e8e1aa418e8e2901fe47a406980d10002132431385d523b2001404d801d24ce2ef406586150f220c8c098816b001e1c6400a872f0002001404d8009001a14a4007871923b22ef41aa804f003219145a84019a9ee1b6c8204015801200342948073000a00040aa899d24720d542878b5d16a601c45bc400f801e005455a400f801e0064a7b86451af9006632287be801f19146c44007800600340048171009600743bc83230a52026c0df81c70e8215ec08c823924ca0542001c171063a0c8c004800d0a52026c001839703a60164003914b0b02289c237929f29de13dc0bf85512525001e007800902e20c7400181d30036379c101809b001a14a45de8323000e47a400280010212047403582a90ea20d8c0b580150c8a35f431a80c51b1100566c78c4717de360a007c003001205c418e81d30036457422d84691bce1a941478203013600342948bbd0646001c21f841308120e948f483f100e60014000810905ca047403582a90ea2003c32281551386020427d80570ade207a007c635285e1ed427d400782e2080c00183a523d2089c0398001000e0bf4488886d250218d40448092800f00240b8831d0006074c1d2800d0a5201cc00280011bce001c00a8817001d00568c6874d1571001e0398093156a0bcc003400f8fd220fc00a82f30c8a003a00ac15515822e04565400f8c6a0e12001c171063a0c8c1138009013600342948bbd000a000400180b707be010c007822b0462006400a8de723b2008c0138eeb0541009e4f98073014217740e092391d3218d41d48092804700240b88203046208ac006831d0a5202dc1ef91e90646026c5de8001003e00cc4a080910211005600481710032003c04d831d001a14a400180b7008610348f48001004601e48fe8014804700240b880190406003c04d831d001a14a400180b7008647a41918bbd0002160c3a192a70222042494081a1148a28fc51c863502de024a00cc00f046208ac004817101360c740068529000602dc02183df07c247a41918bbd00e6000449d914b006647644148023042200644b08751056205ec09884e50212060c4f9957d06ca0bcc56e8ab515f22a9a011c171063a0c8c004809b001a14a45de800f0456000c05b83df046224ec0198829022a010c8a58399032a0a3c20691e9000a00040ed8165040e460c07481010cc223e401c80970ede1e1c09b8aed1df2008c6ab85871a95008e3228ef91aa2161c6a4400f801205c404d831d001a14a400180b7008610341f083230002003c00d81610032076c3a89293234215ec6de82ad1219006e0b8800105fa47a400a400f801205c418e800d0a5202dc000846f05fa0f7c8f4808b00a21e4427b800f002b080c02d400f80a211bc0b891e901160e4404d831d00860c8c00091a10af61a9ca7780a502fe209a001c00902e2000400182fd001a106c00a809b0a522ef402f91e906460fc403980e1029e198494089f301ae003caaa88f90342008c01c80ed0036387c7788a1f2211006e98a87630f0a04dc08b81b6801f05c4000801505fa47a4191800f00a202bc2339148801f))) (q (ReplayFast.packedGroup 5 0xd940a28c188027002c001800902e200342948073013600140008ab51582235c38c8013006a04cc18f93cb00862074573872d0956297cab58ea1112e0d941b68183148e289c1c486b302760072009c01300160004571809b18b6009417e800f00ee18cc56e40138136002c0008ae318b6235c0018157000e286c0aa863305222b72005c003001205c400685290136000400c8013002e26cc00d831f0016316c05b80630ef2003c06e82b924ca070a005c00b02e201cc00c8013229626cc4f9800113d60bccabe8183003604ec09e831f000605b4359801d8f220604032401b8016006400989b322960bcc00089eb13e6000c03990d72afa060a009c0190006026c00082fd003600d486b832b18b60c440ab8779003a004a00dc0190016000c000813d003619f43448911229222dc399401b82e20c7c09980090016000406b8019000a000c006852900e6007c32280210306008c3db8291074a142c528801b1531008e0c1873115622af41cd80668043002c31c86450032000c04d81611586010c56c4019801600140018009001a14a4039809b00020054010800f000e4d2c04984e7004604cc00c80d710da00a434588f51c960954727401981360084007800d08221de450d81b90406000c7f080188047000c04d80150042003c0038a1b067a0432010c09b000600540ab82d5004200240b8800d0a520014101800b0006026c00a88e52696024c27387190002055c08e82fd05ca01cca028303071a16140d58de70046435c4d6818313d655f2011c133063e13f4851881f102e106c41f81d313f61a8c0878a388043080c001809b002a239400081572ade043200acc5b006a1d5c94440118006026c3bc800f0572086c003400f80020042005c00503ee000c004800d0a52026c0008015002e003c00588e5002301bc1b990c8801700040358c5b001600d2007c2f30006003c008400b8436000408e82d32422376c3ab876d0016447499d895f2525005e001809b0002076c9c28165040e055c080821b05710056179800503ee000c0048171001a14a4039809b00020bf40038c5b006a04cc18f800f0022076c101804302c24a4c2c288c106d6184c1b291bb172d004683082611d61003e00681b914361de400e84110029001e0ab801d0041000e004809b02e200342948bbd00e60014000822706460c748f48003046608bc11b82fd000e003c3a5893b002e004401181f702120bcc0ed89ab0ea218e40b082c90bc21e0c1c28713074a0e4c3f484e504ca1f2c40b84fb10cd008e000800901ae008c52a8a4f14a612b4a638639009a0b2452d402380362a6454e87191265006e1b580230dba) (q (ReplayFast.packedGroup 3 0xc00282fd03ee001a004c00f002600040058003001205c4006852900e6026c01a8133063e010c00c956b0f6e2b0ca988d730dfa1d841d2879d17b2311c6c18dab030e329a007c0010016000c04d8203002a0554472800f000d0066000800902e2002c1b7809b000600d418f80430266004c006852900e6001409e813b003205844f186fd0ec2006c00e8581293228343c8401d82c21d8437e89e302661a9c8d089c311e9006e9138bd8803300d409d813d063e010c000816d22961acc3c884e506ae45a40c08019188e360c1e68ca680334764099896b103e1e6400c8caf1b8a14ec6a540198dfa47640fb88f502c6) (ReplayFast.packedGroup 1 0xf3000a026c00180130012316c000801703ee004447240018136002462d80130002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41188 : (runProg 6 (evenMask 217) (s41188,get4 s41188 0) p41188).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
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
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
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
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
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
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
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
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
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
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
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
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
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
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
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
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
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
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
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
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 55] [2] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4489 := (m.poolC true [35, 49] [2] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4501 := (m.poolC true [35, 55] [2] 0 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4522 := (m.poolC true [37, 44] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4538 := (m.poolC true [37, 52] [2] 1 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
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
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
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
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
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
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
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
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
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
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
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
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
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
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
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
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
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
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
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
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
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
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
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
  have Z5985 := (m.poolC false [3, 23] [57] 0 0 (by decide))
  have Z5987 := (m.poolC false [3, 23] [60] 0 0 (by decide))
  have Z6005 := (m.poolC false [3, 36] [57] 0 0 (by decide))
  have Z6009 := (m.poolC false [3, 39] [57] 0 0 (by decide))
  have Z6111 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6175 := (m.poolC false [10, 15] [60] 0 0 (by decide))
  have Z6181 := (m.poolC false [10, 18] [57] 0 0 (by decide))
  have Z6183 := (m.poolC false [10, 18] [60] 0 0 (by decide))
  have Z6189 := (m.poolC false [10, 23] [57] 0 0 (by decide))
  have Z6195 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6203 := (m.poolC false [10, 33] [60] 0 0 (by decide))
  have Z6209 := (m.poolC false [10, 36] [57] 0 0 (by decide))
  have Z6265 := (m.poolC false [12, 34] [57] 0 0 (by decide))
  have Z6295 := (m.poolC false [15, 17] [60] 0 0 (by decide))
  have Z6299 := (m.poolC false [15, 18] [60] 0 0 (by decide))
  have Z6305 := (m.poolC false [15, 23] [57] 0 0 (by decide))
  have Z6307 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6309 := (m.poolC false [15, 27] [57] 0 0 (by decide))
  have Z6311 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6319 := (m.poolC false [15, 33] [60] 0 0 (by decide))
  have Z6323 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6325 := (m.poolC false [15, 36] [57] 0 0 (by decide))
  have Z6357 := (m.poolC false [17, 23] [57] 0 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6405 := (m.poolC false [18, 23] [57] 0 0 (by decide))
  have Z6407 := (m.poolC false [18, 23] [60] 0 0 (by decide))
  have Z6425 := (m.poolC false [18, 36] [57] 0 0 (by decide))
  have Z6427 := (m.poolC false [18, 36] [60] 0 0 (by decide))
  have Z6449 := (m.poolC false [20, 23] [57] 0 0 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6503 := (m.poolC false [23, 33] [60] 0 0 (by decide))
  have Z6509 := (m.poolC false [23, 36] [57] 0 0 (by decide))
  have Z6513 := (m.poolC false [23, 39] [57] 0 0 (by decide))
  have Z6531 := (m.poolC false [23, 54] [60] 0 0 (by decide))
  have Z6611 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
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
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  intro h20 h28 h32 h52 h64 h76 h84 h90 h94 h95 h96 h106 h108 h123 h127 h128
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u31 := (R u95 Z1553 95)
  have u44 := (R u108 Z2242 108)
  have u116 := (R u52 Z2666 52)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s41188 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3651,Z7215,(R u1 Z4 1)⟩,⟨(R Z806 u76 76),Z4662,(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1831,Z5299,Z1831,Z1831⟩,⟨Z2593,Z5847,Z2593,Z2593⟩⟩,⟨⟨Z194,Z3858,(R Z7445 u28 28),Z194⟩,⟨Z1064,(R Z4823 u76 76),Z1064,Z1064⟩,⟨(R u7 Z1987 7),(R Z5522 u106 106),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u62 Z2777 62),Z6740,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u71 Z362 71),Z4116,(R Z7741 u28 28),(R u71 Z362 71)⟩,⟨(R Z1232 u96 96),Z4959,(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨Z2161,Z5674,Z2161,Z2161⟩,⟨(R u57 Z2943 57),(R Z6843 u28 28),(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨Z631,Z4495,Z631,Z631⟩,⟨(R (R u32 (R (R Z1629 u28 28) u31 31) 32) u64 64),Z5211,(R (R u32 (R (R Z1629 u28 28) u31 31) 32) u64 64),(R (R u32 (R (R Z1629 u28 28) u31 31) 32) u64 64)⟩,⟨(R u126 Z2394 126),(R Z5757 u106 106),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3390,(R Z6972 u28 28),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3716,(R Z7251 u28 28),(R u65 Z25 65)⟩,⟨(R u65 Z854 65),Z4703,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1893,Z5445,Z1893,Z1893⟩,⟨Z2658,Z6005,Z2658,Z2658⟩⟩,⟨⟨Z285,Z3955,Z7495,Z285⟩,⟨Z1098,(R Z4853 u76 76),Z1098,Z1098⟩,⟨(R u71 Z2023 71),(R Z5544 u106 106),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u126 Z2815 126),Z6763,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u65 Z418 65),Z4240,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u90 Z1322 90),Z4996,(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨Z2233,Z5693,Z2233,Z2233⟩,⟨(R u57 Z3032 57),Z6884,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z663,Z4532,Z663,Z663⟩,⟨(R u65 Z1704 65),Z5231,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u127 Z2433 127),(R Z5776 u106 106),(R u127 Z2433 127),(R u127 Z2433 127)⟩,⟨Z3446,(R Z7043 u28 28),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3760,Z7300,(R u1 Z42 1)⟩,⟨Z943,(R Z4745 u76 76),Z943,Z943⟩,⟨Z1925,(R Z5467 u106 106),Z1925,Z1925⟩,⟨(R u52 Z2677 52),(R Z6311 u28 28),(R u52 Z2677 52),(R u52 Z2677 52)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4020 u76 76),Z7582,(R u7 Z309 7)⟩,⟨(R Z1128 u94 94),(R Z4873 u76 76),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2062,Z5568,Z2062,Z2062⟩,⟨Z2858,Z6794,Z2858,Z2858⟩⟩,⟨⟨Z493,Z4358,Z493,Z493⟩,⟨(R u95 Z1373 95),(R Z5014 u106 106),(R u95 Z1373 95),(R u95 Z1373 95)⟩,⟨Z2318,(R Z5714 u106 106),Z2318,Z2318⟩,⟨(R u126 Z3207 126),Z6903,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R Z701 u94 94),(R Z4571 u106 106),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1754,Z5261,Z1754,Z1754⟩,⟨(R u108 Z2481 108),Z5802,(R u108 Z2481 108),(R u108 Z2481 108)⟩,⟨Z3521,Z7075,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3808,Z7400,(R u7 (R u1 Z99 1) 7)⟩,⟨(R u52 (R u20 Z986 20) 52),(R Z4782 u76 76),(R u52 (R u20 Z986 20) 52),(R u52 (R u20 Z986 20) 52)⟩,⟨Z1962,Z5486,Z1962,Z1962⟩,⟨Z2743,Z6611,Z2743,Z2743⟩⟩,⟨⟨(R u71 Z330 71),Z4074,(R Z7646 u28 28),(R u71 Z330 71)⟩,⟨(R u71 Z1174 71),(R Z4894 u76 76),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2081,Z5656,Z2081,Z2081⟩,⟨Z2908,Z6815,Z2908,Z2908⟩⟩,⟨⟨(R Z567 u28 28),Z4412,(R Z567 u28 28),(R Z567 u28 28)⟩,⟨(R u95 Z1487 95),Z5036,(R u95 Z1487 95),(R u95 Z1487 95)⟩,⟨Z2348,Z5735,Z2348,Z2348⟩,⟨Z3351,Z6927,Z3351,Z3351⟩⟩,⟨⟨(R u95 (R u71 Z745 71) 95),Z4616,(R u95 (R u71 Z745 71) 95),(R u95 (R u71 Z745 71) 95)⟩,⟨Z1797,Z5279,Z1797,Z1797⟩,⟨(R u121 Z2538 121),Z5824,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3595,Z7162,Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3677,Z7221,(R u1 Z12 1)⟩,⟨(R (R Z810 u76 76) u96 96),Z4675,(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,⟨(R u108 Z1846 108),Z5304,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R (R Z2608 u116 116) u122 122),Z5854,(R (R Z2608 u116 116) u122 122),(R (R Z2608 u116 116) u122 122)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3863,(R Z7450 u28 28),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1073,(R Z4840 u76 76),Z1073,Z1073⟩,⟨(R u7 Z1995 7),Z5526,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u62 Z2786 62),Z6745,(R u62 Z2786 62),(R u62 Z2786 62)⟩⟩,⟨⟨(R u71 Z366 71),Z4210,(R Z7751 u28 28),(R u71 Z366 71)⟩,⟨(R u57 Z1248 57),Z4964,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2207,Z5678,Z2207,Z2207⟩,⟨(R u57 Z2947 57),Z6857,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z644,Z4502,Z644,Z644⟩,⟨Z1659,Z5216,Z1659,Z1659⟩,⟨Z2403,(R Z5762 u106 106),Z2403,Z2403⟩,⟨Z3422,Z6986,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3735,Z7266,(R u65 Z29 65)⟩,⟨(R u20 Z877 20),Z4714,(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z1898,Z5449,Z1898,Z1898⟩,⟨(R (R Z2664 u116 116) u123 123),Z6181,(R (R Z2664 u116 116) u123 123),(R (R Z2664 u116 116) u123 123)⟩⟩,⟨⟨Z290,(R Z3982 u76 76),Z7501,Z290⟩,⟨Z1103,(R Z4857 u76 76),Z1103,Z1103⟩,⟨Z2041,(R Z5549 u106 106),Z2041,Z2041⟩,⟨Z2825,Z6772,Z2825,Z2825⟩⟩,⟨⟨(R u65 Z427 65),Z4248,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R u90 Z1338 90) u122 122),Z5000,(R (R u90 Z1338 90) u122 122),(R (R u90 Z1338 90) u122 122)⟩,⟨(R u108 Z2276 108),Z5698,(R u108 Z2276 108),(R u108 Z2276 108)⟩,⟨(R (R (R Z3094 u28 28) u44 44) u64 64),Z6888,(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z3094 u28 28) u44 44) u64 64)⟩⟩,⟨⟨Z678,Z4542,Z678,Z678⟩,⟨Z1718,(R Z5248 u106 106),Z1718,Z1718⟩,⟨Z2440,(R Z5781 u106 106),Z2440,Z2440⟩,⟨Z3454,Z7055,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3775,Z7314,(R u65 Z63 65)⟩,⟨(R Z966 u84 84),(R Z4749 u76 76),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1936,(R Z5471 u106 106),Z1936,Z1936⟩,⟨(R u52 (R u20 Z2681 20) 52),Z6357,(R u52 (R u20 Z2681 20) 52),(R u52 (R u20 Z2681 20) 52)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4028 u76 76),Z7605,(R u7 Z317 7)⟩,⟨(R u7 Z1139 7),(R Z4879 u76 76),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2069,Z5573,Z2069,Z2069⟩,⟨(R u127 Z2865 127),Z6799,(R u127 Z2865 127),(R u127 Z2865 127)⟩⟩,⟨⟨Z515,Z4376,Z515,Z515⟩,⟨Z1381,(R Z5018 u106 106),Z1381,Z1381⟩,⟨Z2322,Z5719,Z2322,Z2322⟩,⟨Z3317,(R Z6907 u28 28),Z3317,Z3317⟩⟩,⟨⟨Z705,(R Z4580 u106 106),Z705,Z705⟩,⟨Z1761,Z5265,Z1761,Z1761⟩,⟨Z2489,Z5807,Z2489,Z2489⟩,⟨Z3527,Z7101,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3824,Z7417,(R u71 (R u65 Z125 65) 71)⟩,⟨Z1032,(R Z4809 u76 76),Z1032,Z1032⟩,⟨Z1968,Z5492,Z1968,Z1968⟩,⟨Z2755,Z6716,Z2755,Z2755⟩⟩,⟨⟨Z334,Z4092,Z7673,Z334⟩,⟨(R u32 (R u20 Z1193 20) 32),(R Z4899 u76 76),(R u32 (R u20 Z1193 20) 32),(R u32 (R u20 Z1193 20) 32)⟩,⟨(R u57 Z2089 57),Z5660,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R Z2926 u116 116) u128 128),Z6821,(R (R Z2926 u116 116) u128 128),(R (R Z2926 u116 116) u128 128)⟩⟩,⟨⟨(R (R Z572 u28 28) u44 44),(R Z4474 u106 106),(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨(R u62 Z1510 62),Z5040,(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R u62 Z2358 62),Z5740,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3359,Z6934,Z3359,Z3359⟩⟩,⟨⟨(R u95 (R u71 Z751 71) 95),Z4630,(R u95 (R u71 Z751 71) 95),(R u95 (R u71 Z751 71) 95)⟩,⟨Z1814,Z5285,Z1814,Z1814⟩,⟨(R u121 Z2547 121),Z5829,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3615,Z7189,Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3691,Z7232,(R u1 Z17 1)⟩,⟨(R u1 Z823 1),Z4684,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u108 Z1853 108),Z5310,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨Z2613,Z5860,Z2613,Z2613⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3873,Z7468,(R u71 (R u65 Z233 65) 71)⟩,⟨Z1077,(R Z4844 u76 76),Z1077,Z1077⟩,⟨(R u71 Z2010 71),Z5530,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u62 Z2792 62),Z6752,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u71 Z370 71),Z4218,Z7798,(R u71 Z370 71)⟩,⟨(R u121 (R u90 Z1271 90) 121),Z4973,(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨(R u108 Z2216 108),Z5683,(R u108 Z2216 108),(R u108 Z2216 108)⟩,⟨(R u121 Z2963 121),Z6863,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z650,Z4508,Z650,Z650⟩,⟨(R u65 Z1689 65),Z5223,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2423,(R Z5766 u106 106),Z2423,Z2423⟩,⟨Z3430,(R Z7000 u28 28),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3741,Z7278,(R u65 Z33 65)⟩,⟨(R u90 Z907 90),(R Z4734 u76 76),(R u90 Z907 90),(R u90 Z907 90)⟩,⟨Z1905,(R Z5454 u106 106),Z1905,Z1905⟩,⟨(R u52 Z2669 52),Z6203,(R u52 Z2669 52),(R u52 Z2669 52)⟩⟩,⟨⟨Z295,(R Z4002 u76 76),(R Z7525 u28 28),Z295⟩,⟨Z1114,(R (R Z4862 u76 76) u106 106),Z1114,Z1114⟩,⟨Z2051,Z5557,Z2051,Z2051⟩,⟨(R Z2850 u63 63),Z6782,(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨Z436,Z4334,Z436,Z436⟩,⟨Z1361,Z5005,Z1361,Z1361⟩,⟨(R u108 (R (R Z2291 u76 76) u106 106) 108),Z5703,(R u108 (R (R Z2291 u76 76) u106 106) 108),(R u108 (R (R Z2291 u76 76) u106 106) 108)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z6893,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨Z683,(R Z4554 u106 106),Z683,Z683⟩,⟨Z1729,Z5252,Z1729,Z1729⟩,⟨(R u127 Z2446 127),Z5789,(R u127 Z2446 127),(R u127 Z2446 127)⟩,⟨Z3470,Z7062,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3782,(R Z7333 u28 28),(R u65 Z67 65)⟩,⟨(R u20 Z971 20),(R (R Z4774 u76 76) u106 106),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z1948,Z5477,Z1948,Z1948⟩,⟨(R u52 (R u20 Z2685 20) 52),Z6425,(R u52 (R u20 Z2685 20) 52),(R u52 (R u20 Z2685 20) 52)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4034 u76 76),Z7613,(R u71 Z321 71)⟩,⟨(R u71 Z1158 71),(R Z4884 u76 76),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2073,Z5578,Z2073,Z2073⟩,⟨Z2874,Z6805,Z2874,Z2874⟩⟩,⟨⟨(R Z541 u76 76),Z4388,(R Z541 u76 76),(R Z541 u76 76)⟩,⟨Z1447,Z5023,Z1447,Z1447⟩,⟨Z2334,Z5726,Z2334,Z2334⟩,⟨Z3322,Z6917,Z3322,Z3322⟩⟩,⟨⟨(R u7 Z716 7),Z4592,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1765,(R Z5270 u106 106),Z1765,Z1765⟩,⟨(R u108 Z2498 108),Z5812,(R u108 Z2498 108),(R u108 Z2498 108)⟩,⟨Z3572,Z7127,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u20 Z158 20),Z3830,Z7428,(R u20 Z158 20)⟩,⟨Z1046,(R Z4815 u76 76),Z1046,Z1046⟩,⟨Z1973,Z5497,Z1973,Z1973⟩,⟨Z2764,Z6724,Z2764,Z2764⟩⟩,⟨⟨(R u7 Z338 7),Z4100,(R Z7696 u28 28),(R u7 Z338 7)⟩,⟨(R u32 Z1197 32),Z4926,(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨(R u121 Z2125 121),(R Z5665 u106 106),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2933 57),Z6831,(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨Z618,Z4484,Z618,Z618⟩,⟨(R u127 (R u95 Z1592 95) 127),Z5045,(R u127 (R u95 Z1592 95) 127),(R u127 (R u95 Z1592 95) 127)⟩,⟨(R u62 Z2365 62),Z5745,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3376,Z6939,Z3376,Z3376⟩⟩,⟨⟨Z771,Z4636,Z771,Z771⟩,⟨Z1818,Z5289,Z1818,Z1818⟩,⟨Z2556,Z5835,Z2556,Z2556⟩,⟨Z3619,Z7194,Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3710,Z7242,(R u65 Z21 65)⟩,⟨(R u65 Z847 65),Z4696,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u108 Z1862 108),Z5428,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨Z2632,Z5869,Z2632,Z2632⟩⟩,⟨⟨Z269,Z3877,Z7480,Z269⟩,⟨Z1082,(R (R Z4849 u76 76) u106 106),Z1082,Z1082⟩,⟨(R u71 Z2018 71),Z5537,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 Z2807 126),Z6757,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u1 Z392 1),Z4230,Z7822,(R u1 Z392 1)⟩,⟨(R u121 Z1279 121),(R Z4992 u106 106),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u108 Z2222 108),Z5688,(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6869,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z654,Z4522,Z654,Z654⟩,⟨(R u65 Z1698 65),Z5227,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2428,(R Z5771 u106 106),Z2428,Z2428⟩,⟨Z3439,Z7024,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3756,Z7295,(R u1 Z37 1)⟩,⟨(R Z913 u84 84),(R Z4740 u76 76),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1921,Z5460,Z1921,Z1921⟩,⟨(R u52 (R u20 Z2673 20) 52),Z6299,(R u52 (R u20 Z2673 20) 52),(R u52 (R u20 Z2673 20) 52)⟩⟩,⟨⟨(R u7 Z302 7),(R (R Z4010 u76 76) u106 106),Z7567,(R u7 Z302 7)⟩,⟨(R Z1123 u94 94),(R Z4868 u76 76),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2057,Z5563,Z2057,Z2057⟩,⟨Z2854,Z6787,Z2854,Z2854⟩⟩,⟨⟨Z462,Z4350,Z462,Z462⟩,⟨(R Z1365 u28 28),Z5009,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2295,(R Z5710 u106 106),Z2295,Z2295⟩,⟨(R u62 Z3191 62),Z6898,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨Z691,(R Z4564 u106 106),Z691,Z691⟩,⟨Z1741,Z5256,Z1741,Z1741⟩,⟨(R (R Z2475 u44 44) u64 64),Z5793,(R (R Z2475 u44 44) u64 64),(R (R Z2475 u44 44) u64 64)⟩,⟨Z3503,Z7070,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3801,Z7383,(R u65 Z71 65)⟩,⟨(R u52 (R u20 Z977 20) 52),(R Z4778 u76 76),(R u52 (R u20 Z977 20) 52),(R u52 (R u20 Z977 20) 52)⟩,⟨Z1954,Z5482,Z1954,Z1954⟩,⟨Z2729,Z6503,Z2729,Z2729⟩⟩,⟨⟨(R u71 Z326 71),(R Z4042 u76 76),Z7622,(R u71 Z326 71)⟩,⟨(R u71 Z1167 71),(R Z4889 u76 76),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2077,Z5584,Z2077,Z2077⟩,⟨Z2888,Z6810,Z2888,Z2888⟩⟩,⟨⟨Z547,Z4403,Z547,Z547⟩,⟨(R Z1471 u31 31),Z5030,(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨(R Z2344 u125 125),Z5730,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3335,Z6921,Z3335,Z3335⟩⟩,⟨⟨(R u71 Z736 71),Z4604,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1789,(R Z5274 u106 106),Z1789,Z1789⟩,⟨(R u57 Z2512 57),Z5819,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3589,Z7153,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),Z3837,Z7438,(R Z189 u76 76)⟩,⟨Z1053,(R Z4819 u76 76),Z1053,Z1053⟩,⟨Z1977,Z5503,Z1977,Z1977⟩,⟨(R Z2770 u125 125),Z6733,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R u7 Z342 7),Z4108,Z7713,(R u7 Z342 7)⟩,⟨Z1224,Z4933,Z1224,Z1224⟩,⟨Z2145,(R Z5669 u106 106),Z2145,Z2145⟩,⟨(R u57 Z2939 57),Z6836,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z625,Z4490,Z625,Z625⟩,⟨(R u127 (R u95 Z1598 95) 127),Z5051,(R u127 (R u95 Z1598 95) 127),(R u127 (R u95 Z1598 95) 127)⟩,⟨(R u126 Z2382 126),(R Z5753 u106 106),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3384,Z6960,Z3384,Z3384⟩⟩,⟨⟨Z780,Z4644,Z780,Z780⟩,⟨(R u52 Z1824 52),Z5294,(R u52 Z1824 52),(R u52 Z1824 52)⟩,⟨(R u52 Z2572 52),Z5841,(R u52 Z2572 52),(R u52 Z2572 52)⟩,⟨Z3644,Z7202,Z3644,Z3644⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3663,Z7216,(R u1 Z5 1)⟩,⟨(R (R Z807 u76 76) u96 96),Z4664,(R (R Z807 u76 76) u96 96),(R (R Z807 u76 76) u96 96)⟩,⟨(R u52 Z1834 52),Z5300,(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨Z2596,Z5848,Z2596,Z2596⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3859,(R Z7446 u28 28),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1067,(R Z4824 u76 76),Z1067,Z1067⟩,⟨(R u7 Z1990 7),Z5523,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u62 Z2780 62),Z6741,(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨(R u71 Z363 71),Z4194,(R Z7742 u28 28),(R u71 Z363 71)⟩,⟨(R (R Z1233 u84 84) u96 96),Z4960,(R (R Z1233 u84 84) u96 96),(R (R Z1233 u84 84) u96 96)⟩,⟨(R Z2162 u44 44),Z5675,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R u57 Z2944 57),(R Z6845 u28 28),(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨Z632,Z4496,Z632,Z632⟩,⟨(R (R u32 (R Z1630 u31 31) 32) u64 64),(R Z5212 u106 106),(R (R u32 (R Z1630 u31 31) 32) u64 64),(R (R u32 (R Z1630 u31 31) 32) u64 64)⟩,⟨(R Z2396 u106 106),(R Z5758 u106 106),(R Z2396 u106 106),(R Z2396 u106 106)⟩,⟨Z3412,Z6976,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3718,(R Z7252 u28 28),(R u65 Z26 65)⟩,⟨(R u65 Z856 65),Z4704,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1894,Z5446,Z1894,Z1894⟩,⟨(R (R Z2660 u116 116) u123 123),Z6009,(R (R Z2660 u116 116) u123 123),(R (R Z2660 u116 116) u123 123)⟩⟩,⟨⟨Z287,Z3967,Z7496,Z287⟩,⟨Z1100,(R Z4854 u76 76),Z1100,Z1100⟩,⟨Z2030,(R Z5545 u106 106),Z2030,Z2030⟩,⟨(R u126 Z2816 126),Z6764,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u65 Z421 65),Z4242,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u90 Z1328 90),Z4997,(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨(R Z2241 u123 123),Z5694,(R Z2241 u123 123),(R Z2241 u123 123)⟩,⟨(R u57 Z3033 57),Z6885,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z664,Z4535,Z664,Z664⟩,⟨Z1706,Z5232,Z1706,Z1706⟩,⟨(R u127 Z2435 127),(R Z5777 u106 106),(R u127 Z2435 127),(R u127 Z2435 127)⟩,⟨Z3449,Z7048,Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3762,Z7301,(R u1 Z43 1)⟩,⟨Z958,(R Z4746 u76 76),Z958,Z958⟩,⟨Z1928,(R Z5468 u106 106),Z1928,Z1928⟩,⟨(R u52 Z2678 52),Z6319,(R u52 Z2678 52),(R u52 Z2678 52)⟩⟩,⟨⟨(R u7 Z312 7),(R Z4022 u76 76),Z7583,(R u7 Z312 7)⟩,⟨Z1129,(R Z4874 u76 76),Z1129,Z1129⟩,⟨Z2064,Z5569,Z2064,Z2064⟩,⟨(R u127 Z2859 127),Z6795,(R u127 Z2859 127),(R u127 Z2859 127)⟩⟩,⟨⟨Z500,Z4360,Z500,Z500⟩,⟨Z1375,(R Z5015 u106 106),Z1375,Z1375⟩,⟨Z2319,(R Z5715 u106 106),Z2319,Z2319⟩,⟨(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128),Z6904,(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128),(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128)⟩⟩,⟨⟨(R Z702 u94 94),(R Z4574 u106 106),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1757,Z5262,Z1757,Z1757⟩,⟨Z2482,Z5803,Z2482,Z2482⟩,⟨Z3522,Z7076,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3809,Z7412,(R u7 (R u1 Z100 1) 7)⟩,⟨(R u52 (R u20 Z989 20) 52),(R Z4801 u76 76),(R u52 (R u20 Z989 20) 52),(R u52 (R u20 Z989 20) 52)⟩,⟨Z1963,Z5488,Z1963,Z1963⟩,⟨Z2744,Z6713,Z2744,Z2744⟩⟩,⟨⟨(R u71 Z331 71),Z4080,(R Z7649 u28 28),(R u71 Z331 71)⟩,⟨(R u95 (R u71 Z1175 71) 95),(R Z4895 u76 76),(R u95 (R u71 Z1175 71) 95),(R u95 (R u71 Z1175 71) 95)⟩,⟨Z2082,Z5657,Z2082,Z2082⟩,⟨Z2914,Z6817,Z2914,Z2914⟩⟩,⟨⟨(R (R Z569 u28 28) u44 44),Z4416,(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨(R (R Z1498 u94 94) u125 125),Z5037,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R u62 Z2351 62),Z5736,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3352,Z6929,Z3352,Z3352⟩⟩,⟨⟨(R u71 Z746 71),Z4622,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1799,Z5281,Z1799,Z1799⟩,⟨(R u121 Z2541 121),Z5825,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3596,Z7176,Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3679,Z7222,(R u1 Z13 1)⟩,⟨Z811,Z4676,Z811,Z811⟩,⟨Z1848,Z5305,Z1848,Z1848⟩,⟨(R (R Z2610 u116 116) u122 122),Z5855,(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3864,Z7461,(R u71 (R u65 Z221 65) 71)⟩,⟨Z1074,(R Z4841 u76 76),Z1074,Z1074⟩,⟨(R u7 Z1996 7),Z5527,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u62 Z2787 62),Z6749,(R u62 Z2787 62),(R u62 Z2787 62)⟩⟩,⟨⟨(R u71 Z367 71),Z4212,(R Z7753 u28 28),(R u71 Z367 71)⟩,⟨(R u121 (R u90 Z1265 90) 121),Z4967,(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨(R Z2210 u44 44),Z5680,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u57 Z2948 57),Z6858,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z646,Z4503,Z646,Z646⟩,⟨(R u1 Z1663 1),Z5218,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2405,(R Z5763 u106 106),Z2405,Z2405⟩,⟨Z3424,(R Z6993 u28 28),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3737,Z7267,(R u65 Z30 65)⟩,⟨(R u90 Z895 90),Z4716,(R u90 Z895 90),(R u90 Z895 90)⟩,⟨Z1899,Z5450,Z1899,Z1899⟩,⟨(R Z2665 u123 123),Z6183,(R Z2665 u123 123),(R Z2665 u123 123)⟩⟩,⟨⟨Z291,(R Z3990 u76 76),(R Z7502 u28 28),Z291⟩,⟨Z1105,(R (R Z4859 u76 76) u106 106),Z1105,Z1105⟩,⟨Z2042,Z5551,Z2042,Z2042⟩,⟨Z2826,Z6773,Z2826,Z2826⟩⟩,⟨⟨(R u65 Z428 65),Z4322,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R (R u90 Z1339 90) u94 94) u122 122),(R Z5002 u106 106),(R (R (R u90 Z1339 90) u94 94) u122 122),(R (R (R u90 Z1339 90) u94 94) u122 122)⟩,⟨(R u108 Z2285 108),Z5699,(R u108 Z2285 108),(R u108 Z2285 108)⟩,⟨(R (R (R (R Z3119 u116 116) u122 122) u123 123) u128 128),Z6889,(R (R (R (R Z3119 u116 116) u122 122) u123 123) u128 128),(R (R (R (R Z3119 u116 116) u122 122) u123 123) u128 128)⟩⟩,⟨⟨Z679,Z4544,Z679,Z679⟩,⟨Z1723,Z5249,Z1723,Z1723⟩,⟨(R u127 Z2441 127),(R Z5783 u106 106),(R u127 Z2441 127),(R u127 Z2441 127)⟩,⟨Z3455,Z7056,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3776,(R Z7322 u28 28),(R u65 Z64 65)⟩,⟨(R Z967 u84 84),(R Z4770 u76 76),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1937,Z5473,Z1937,Z1937⟩,⟨(R u52 (R u20 Z2682 20) 52),Z6359,(R u52 (R u20 Z2682 20) 52),(R u52 (R u20 Z2682 20) 52)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4030 u76 76),Z7606,(R u71 Z318 71)⟩,⟨(R u7 Z1141 7),(R Z4880 u76 76),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2070,Z5574,Z2070,Z2070⟩,⟨(R u127 Z2866 127),Z6800,(R u127 Z2866 127),(R u127 Z2866 127)⟩⟩,⟨⟨Z519,Z4380,Z519,Z519⟩,⟨(R Z1391 u123 123),(R Z5019 u106 106),(R Z1391 u123 123),(R Z1391 u123 123)⟩,⟨Z2323,Z5722,Z2323,Z2323⟩,⟨Z3318,Z6909,Z3318,Z3318⟩⟩,⟨⟨(R u7 Z707 7),(R Z4582 u106 106),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1762 u106 106),Z5266,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u108 Z2491 108),Z5808,(R u108 Z2491 108),(R u108 Z2491 108)⟩,⟨Z3528,Z7107,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3825,Z7420,(R u71 (R u65 Z126 65) 71)⟩,⟨Z1038,(R Z4810 u76 76),Z1038,Z1038⟩,⟨Z1969,Z5494,Z1969,Z1969⟩,⟨Z2757,Z6718,Z2757,Z2757⟩⟩,⟨⟨(R u7 Z335 7),Z4094,(R Z7689 u28 28),(R u7 Z335 7)⟩,⟨(R u20 Z1194 20),(R Z4901 u76 76),(R u20 Z1194 20),(R u20 Z1194 20)⟩,⟨(R u57 Z2095 57),Z5661,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R Z2928 u128 128),Z6822,(R Z2928 u128 128),(R Z2928 u128 128)⟩⟩,⟨⟨Z599,(R Z4476 u106 106),Z599,Z599⟩,⟨(R u62 (R u32 Z1515 32) 62),Z5042,(R u62 (R u32 Z1515 32) 62),(R u62 (R u32 Z1515 32) 62)⟩,⟨(R u62 Z2360 62),Z5741,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3372,Z6935,Z3372,Z3372⟩⟩,⟨⟨Z758,Z4631,Z758,Z758⟩,⟨Z1815,Z5286,Z1815,Z1815⟩,⟨(R u121 Z2548 121),Z5830,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3616,Z7190,Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3696,(R Z7238 u28 28),(R u1 Z18 1)⟩,⟨(R u65 Z840 65),Z4686,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u108 Z1855 108),Z5419,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R u52 Z2619 52),Z5863,(R u52 Z2619 52),(R u52 Z2619 52)⟩⟩,⟨⟨Z247,Z3874,Z7469,Z247⟩,⟨Z1078,(R Z4845 u76 76),Z1078,Z1078⟩,⟨(R u71 Z2012 71),(R Z5532 u106 106),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u126 Z2800 126),Z6753,(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨Z386,Z4222,Z7811,Z386⟩,⟨(R u121 Z1274 121),Z4976,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u108 Z2217 108),Z5684,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R (R (R (R u121 Z2964 121) u122 122) u123 123) u125 125),Z6864,(R (R (R (R u121 Z2964 121) u122 122) u123 123) u125 125),(R (R (R (R u121 Z2964 121) u122 122) u123 123) u125 125)⟩⟩,⟨⟨Z651,(R Z4514 u106 106),Z651,Z651⟩,⟨(R u65 Z1692 65),Z5224,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2425 u63 63),(R Z5768 u106 106),(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨Z3433,Z7009,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3752,Z7286,(R u65 Z34 65)⟩,⟨(R u90 Z908 90),(R Z4736 u76 76),(R u90 Z908 90),(R u90 Z908 90)⟩,⟨Z1914,Z5457,Z1914,Z1914⟩,⟨(R u52 (R u20 Z2670 20) 52),Z6209,(R u52 (R u20 Z2670 20) 52),(R u52 (R u20 Z2670 20) 52)⟩⟩,⟨⟨Z296,(R Z4004 u76 76),Z7539,Z296⟩,⟨Z1115,(R (R Z4864 u76 76) u106 106),Z1115,Z1115⟩,⟨Z2052,Z5559,Z2052,Z2052⟩,⟨(R Z2851 u63 63),(R Z6783 u28 28),(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨Z440,Z4338,Z440,Z440⟩,⟨(R (R Z1362 u28 28) u31 31),Z5006,(R (R Z1362 u28 28) u31 31),(R (R Z1362 u28 28) u31 31)⟩,⟨(R u108 (R (R Z2292 u76 76) u106 106) 108),Z5705,(R u108 (R (R Z2292 u76 76) u106 106) 108),(R u108 (R (R Z2292 u76 76) u106 106) 108)⟩,⟨(R u62 Z3181 62),Z6894,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨Z685,(R Z4558 u106 106),Z685,Z685⟩,⟨Z1730,Z5253,Z1730,Z1730⟩,⟨Z2449,Z5790,Z2449,Z2449⟩,⟨Z3471,Z7063,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3783,Z7347,(R u65 Z68 65)⟩,⟨(R u20 Z973 20),(R Z4775 u76 76),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z1949,Z5478,Z1949,Z1949⟩,⟨(R u52 (R u20 Z2686 20) 52),Z6427,(R u52 (R u20 Z2686 20) 52),(R u52 (R u20 Z2686 20) 52)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4036 u76 76),Z7615,(R u71 Z322 71)⟩,⟨(R u71 Z1161 71),(R Z4885 u76 76),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2074,Z5579,Z2074,Z2074⟩,⟨Z2878,Z6806,Z2878,Z2878⟩⟩,⟨⟨(R Z543 u76 76),Z4392,(R Z543 u76 76),(R Z543 u76 76)⟩,⟨Z1464,Z5026,Z1464,Z1464⟩,⟨Z2336,Z5727,Z2336,Z2336⟩,⟨Z3325,Z6918,Z3325,Z3325⟩⟩,⟨⟨(R u7 Z720 7),Z4594,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1773,(R Z5271 u106 106),Z1773,Z1773⟩,⟨(R Z2504 u128 128),Z5814,(R Z2504 u128 128),(R Z2504 u128 128)⟩,⟨Z3574,Z7145,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u20 Z161 20),Z3832,Z7431,(R u20 Z161 20)⟩,⟨Z1047,(R (R Z4816 u76 76) u106 106),Z1047,Z1047⟩,⟨Z1974,Z5499,Z1974,Z1974⟩,⟨(R Z2766 u125 125),Z6725,(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨(R u7 Z339 7),Z4102,Z7705,(R u7 Z339 7)⟩,⟨(R u32 (R u20 Z1200 20) 32),Z4930,(R u32 (R u20 Z1200 20) 32),(R u32 (R u20 Z1200 20) 32)⟩,⟨(R u121 Z2126 121),(R Z5666 u106 106),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z2935 57),Z6832,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨Z620,Z4486,Z620,Z620⟩,⟨(R u127 (R u95 Z1594 95) 127),Z5047,(R u127 (R u95 Z1594 95) 127),(R u127 (R u95 Z1594 95) 127)⟩,⟨(R u62 Z2367 62),Z5747,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3378,Z6940,Z3378,Z3378⟩⟩,⟨⟨(R u32 Z774 32),Z4638,(R u32 Z774 32),(R u32 Z774 32)⟩,⟨Z1819,Z5290,Z1819,Z1819⟩,⟨Z2560,Z5838,Z2560,Z2560⟩,⟨Z3620,Z7196,Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3712,Z7243,(R u65 Z22 65)⟩,⟨(R u65 Z849 65),Z4698,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1867 u116 116),Z5429,(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨Z2651,Z5971,Z2651,Z2651⟩⟩,⟨⟨Z270,Z3878,Z7482,Z270⟩,⟨Z1084,(R Z4850 u76 76),Z1084,Z1084⟩,⟨(R u71 Z2019 71),Z5539,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 Z2809 126),Z6758,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u1 Z398 1),Z4232,Z7826,(R u1 Z398 1)⟩,⟨(R u121 Z1280 121),Z4993,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u108 Z2224 108),Z5689,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u57 Z3020 57),Z6871,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z655,Z4524,Z655,Z655⟩,⟨(R u65 Z1700 65),Z5228,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2429,(R Z5772 u106 106),Z2429,Z2429⟩,⟨Z3441,Z7026,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3757,Z7296,(R u1 Z38 1)⟩,⟨Z917,(R (R Z4741 u76 76) u106 106),Z917,Z917⟩,⟨Z1922,Z5461,Z1922,Z1922⟩,⟨(R u52 Z2674 52),Z6305,(R u52 Z2674 52),(R u52 Z2674 52)⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4012 u76 76) u106 106),Z7572,(R u7 Z304 7)⟩,⟨(R Z1124 u94 94),(R Z4869 u76 76),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2058,Z5564,Z2058,Z2058⟩,⟨Z2855,Z6788,Z2855,Z2855⟩⟩,⟨⟨(R u90 Z472 90),Z4352,(R u90 Z472 90),(R u90 Z472 90)⟩,⟨(R (R Z1366 u28 28) u31 31),Z5010,(R (R Z1366 u28 28) u31 31),(R (R Z1366 u28 28) u31 31)⟩,⟨Z2304,(R Z5711 u106 106),Z2304,Z2304⟩,⟨(R u62 Z3192 62),Z6900,(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨Z693,(R Z4566 u106 106),Z693,Z693⟩,⟨Z1744,(R Z5258 u106 106),Z1744,Z1744⟩,⟨(R (R Z2477 u44 44) u64 64),Z5794,(R (R Z2477 u44 44) u64 64),(R (R Z2477 u44 44) u64 64)⟩,⟨Z3505,Z7071,Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z87,Z3803,Z7385,Z87⟩,⟨(R u52 (R u20 Z980 20) 52),(R Z4779 u76 76),(R u52 (R u20 Z980 20) 52),(R u52 (R u20 Z980 20) 52)⟩,⟨Z1955,Z5483,Z1955,Z1955⟩,⟨Z2735,Z6509,Z2735,Z2735⟩⟩,⟨⟨(R u71 Z327 71),(R Z4044 u76 76),(R Z7633 u28 28),(R u71 Z327 71)⟩,⟨(R u95 (R u71 Z1169 71) 95),(R Z4890 u76 76),(R u95 (R u71 Z1169 71) 95),(R u95 (R u71 Z1169 71) 95)⟩,⟨Z2078,(R Z5653 u106 106),Z2078,Z2078⟩,⟨(R u52 Z2897 52),Z6811,(R u52 Z2897 52),(R u52 Z2897 52)⟩⟩,⟨⟨Z548,Z4404,Z548,Z548⟩,⟨Z1472,Z5031,Z1472,Z1472⟩,⟨(R Z2345 u125 125),Z5732,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3337,Z6924,Z3337,Z3337⟩⟩,⟨⟨(R u95 (R u71 Z739 71) 95),Z4610,(R u95 (R u71 Z739 71) 95),(R u95 (R u71 Z739 71) 95)⟩,⟨Z1790,(R Z5275 u106 106),Z1790,Z1790⟩,⟨(R u57 Z2518 57),Z5820,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3591,Z7155,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),Z3840,Z7439,(R Z190 u84 84)⟩,⟨Z1054,(R Z4820 u76 76),Z1054,Z1054⟩,⟨(R u7 Z1981 7),Z5504,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R Z2771 u125 125),Z6735,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u7 Z343 7),Z4110,Z7717,(R u7 Z343 7)⟩,⟨(R (R Z1229 u84 84) u96 96),Z4934,(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,⟨(R Z2157 u44 44),(R Z5670 u106 106),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u57 Z2940 57),(R Z6840 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z626,Z4491,Z626,Z626⟩,⟨(R (R u95 Z1600 95) u96 96),Z5052,(R (R u95 Z1600 95) u96 96),(R (R u95 Z1600 95) u96 96)⟩,⟨(R u126 Z2384 126),(R Z5754 u106 106),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3385,Z6964,Z3385,Z3385⟩⟩,⟨⟨Z788,Z4650,Z788,Z788⟩,⟨Z1825,Z5295,Z1825,Z1825⟩,⟨(R u52 Z2576 52),Z5843,(R u52 Z2576 52),(R u52 Z2576 52)⟩,⟨Z3645,Z7203,Z3645,Z3645⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3670,(R Z7217 u28 28),(R u1 Z6 1)⟩,⟨(R Z808 u96 96),Z4666,(R Z808 u96 96),(R Z808 u96 96)⟩,⟨(R u52 Z1837 52),Z5301,(R u52 Z1837 52),(R u52 Z1837 52)⟩,⟨Z2605,Z5850,Z2605,Z2605⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3860,(R Z7447 u28 28),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1070,(R Z4838 u76 76),Z1070,Z1070⟩,⟨(R u7 Z1992 7),Z5524,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u62 Z2781 62),Z6742,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u71 Z364 71),Z4200,(R Z7743 u28 28),(R u71 Z364 71)⟩,⟨(R (R Z1234 u84 84) u96 96),Z4962,(R (R Z1234 u84 84) u96 96),(R (R Z1234 u84 84) u96 96)⟩,⟨Z2189,Z5676,Z2189,Z2189⟩,⟨(R u57 Z2945 57),(R Z6847 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z635,Z4498,Z635,Z635⟩,⟨(R (R u32 (R (R Z1631 u28 28) u31 31) 32) u64 64),Z5214,(R (R u32 (R (R Z1631 u28 28) u31 31) 32) u64 64),(R (R u32 (R (R Z1631 u28 28) u31 31) 32) u64 64)⟩,⟨Z2401,(R Z5759 u106 106),Z2401,Z2401⟩,⟨Z3413,(R Z6982 u28 28),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3719,(R Z7254 u28 28),(R u65 Z27 65)⟩,⟨Z859,Z4710,Z859,Z859⟩,⟨Z1895,Z5447,Z1895,Z1895⟩,⟨(R (R Z2661 u116 116) u123 123),Z6111,(R (R Z2661 u116 116) u123 123),(R (R Z2661 u116 116) u123 123)⟩⟩,⟨⟨Z288,(R Z3974 u76 76),Z7498,Z288⟩,⟨Z1101,(R Z4855 u76 76),Z1101,Z1101⟩,⟨Z2032,(R Z5546 u106 106),Z2032,Z2032⟩,⟨(R u126 Z2818 126),Z6766,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u65 Z422 65),Z4244,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),Z4998,(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨(R u108 Z2273 108),Z5695,(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨(R u57 Z3034 57),Z6886,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z675,Z4538,Z675,Z675⟩,⟨Z1712,Z5233,Z1712,Z1712⟩,⟨(R u127 Z2437 127),(R Z5779 u106 106),(R u127 Z2437 127),(R u127 Z2437 127)⟩,⟨Z3451,Z7053,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3763,Z7302,(R u1 Z44 1)⟩,⟨Z961,(R Z4747 u76 76),Z961,Z961⟩,⟨Z1930,(R Z5469 u106 106),Z1930,Z1930⟩,⟨(R u52 (R u20 Z2679 20) 52),Z6323,(R u52 (R u20 Z2679 20) 52),(R u52 (R u20 Z2679 20) 52)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4024 u76 76),Z7585,(R u7 Z314 7)⟩,⟨(R u7 Z1132 7),(R Z4877 u76 76),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2067,Z5570,Z2067,Z2067⟩,⟨(R u127 Z2860 127),(R Z6796 u28 28),(R u127 Z2860 127),(R u127 Z2860 127)⟩⟩,⟨⟨Z503,Z4362,Z503,Z503⟩,⟨(R u95 Z1378 95),(R Z5016 u106 106),(R u95 Z1378 95),(R u95 Z1378 95)⟩,⟨Z2320,Z5717,Z2320,Z2320⟩,⟨(R u127 (R u95 Z3257 95) 127),Z6905,(R u127 (R u95 Z3257 95) 127),(R u127 (R u95 Z3257 95) 127)⟩⟩,⟨⟨(R Z703 u94 94),(R Z4576 u106 106),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R Z1759 u106 106),Z5263,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u108 Z2485 108),Z5804,(R u108 Z2485 108),(R u108 Z2485 108)⟩,⟨Z3524,Z7077,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3821,(R Z7413 u28 28),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1023,(R Z4805 u76 76),Z1023,Z1023⟩,⟨Z1965,Z5490,Z1965,Z1965⟩,⟨Z2748,Z6714,Z2748,Z2748⟩⟩,⟨⟨(R u71 Z332 71),(R Z4084 u106 106),Z7661,(R u71 Z332 71)⟩,⟨Z1182,(R Z4896 u76 76),Z1182,Z1182⟩,⟨Z2083,Z5658,Z2083,Z2083⟩,⟨Z2920,Z6818,Z2920,Z2920⟩⟩,⟨⟨(R (R Z570 u28 28) u44 44),Z4470,(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,⟨(R u62 (R u32 Z1504 32) 62),Z5038,(R u62 (R u32 Z1504 32) 62),(R u62 (R u32 Z1504 32) 62)⟩,⟨(R u62 Z2354 62),Z5738,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3353,Z6932,Z3353,Z3353⟩⟩,⟨⟨(R u95 (R u71 Z748 71) 95),Z4624,(R u95 (R u71 Z748 71) 95),(R u95 (R u71 Z748 71) 95)⟩,⟨Z1805,Z5282,Z1805,Z1805⟩,⟨(R u121 Z2542 121),Z5826,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3613,Z7182,Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3689,Z7227,(R u1 Z15 1)⟩,⟨(R u1 Z814 1),Z4680,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u108 Z1849 108),Z5307,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R Z2611 u122 122),Z5857,(R Z2611 u122 122),(R Z2611 u122 122)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3866,Z7462,(R u71 (R u65 Z231 65) 71)⟩,⟨Z1075,(R Z4842 u76 76),Z1075,Z1075⟩,⟨(R u7 Z1997 7),Z5528,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u62 Z2789 62),Z6750,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4214 u106 106),(R Z7754 u28 28),(R u71 Z368 71)⟩,⟨(R u121 (R u90 Z1268 90) 121),Z4968,(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨(R Z2212 u44 44),Z5681,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u121 Z2961 121),Z6860,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z647,Z4504,Z647,Z647⟩,⟨(R u1 Z1666 1),Z5219,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2406,(R Z5764 u106 106),Z2406,Z2406⟩,⟨Z3425,(R Z6995 u28 28),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3738,Z7273,(R u65 Z31 65)⟩,⟨Z897,Z4722,Z897,Z897⟩,⟨Z1902,Z5451,Z1902,Z1902⟩,⟨(R u52 Z2667 52),Z6189,(R u52 Z2667 52),(R u52 Z2667 52)⟩⟩,⟨⟨Z293,(R Z3994 u76 76),Z7506,Z293⟩,⟨Z1108,(R (R Z4860 u76 76) u106 106),Z1108,Z1108⟩,⟨Z2044,Z5552,Z2044,Z2044⟩,⟨Z2848,Z6779,Z2848,Z2848⟩⟩,⟨⟨(R u65 Z430 65),Z4326,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R (R u90 Z1340 90) u94 94) u122 122),Z5003,(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R (R u90 Z1340 90) u94 94) u122 122)⟩,⟨(R u108 (R Z2289 u106 106) 108),Z5700,(R u108 (R Z2289 u106 106) 108),(R u108 (R Z2289 u106 106) 108)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z6890,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨Z680,Z4546,Z680,Z680⟩,⟨Z1724,Z5250,Z1724,Z1724⟩,⟨(R u127 Z2443 127),(R Z5784 u106 106),(R u127 Z2443 127),(R u127 Z2443 127)⟩,⟨Z3456,Z7060,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3778,Z7326,(R u65 Z65 65)⟩,⟨(R Z968 u84 84),(R Z4772 u76 76),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1943,Z5475,Z1943,Z1943⟩,⟨(R u52 Z2683 52),Z6405,(R u52 Z2683 52),(R u52 Z2683 52)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4031 u76 76),Z7607,(R u71 Z319 71)⟩,⟨(R u7 Z1145 7),(R Z4881 u76 76),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2071,Z5575,Z2071,Z2071⟩,⟨(R u127 Z2868 127),Z6801,(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨Z535,(R Z4384 u106 106),Z535,Z535⟩,⟨(R u90 Z1424 90),Z5021,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2325,Z5723,Z2325,Z2325⟩,⟨Z3319,Z6911,Z3319,Z3319⟩⟩,⟨⟨(R u7 Z710 7),(R Z4584 u106 106),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1763 u106 106),(R Z5268 u106 106),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u108 Z2493 108),Z5809,(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨Z3531,Z7112,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3827,(R Z7424 u28 28),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1041,(R Z4811 u76 76),Z1041,Z1041⟩,⟨Z1971,Z5495,Z1971,Z1971⟩,⟨Z2758,Z6720,Z2758,Z2758⟩⟩,⟨⟨(R u7 Z336 7),Z4096,(R Z7691 u28 28),(R u7 Z336 7)⟩,⟨(R u20 Z1195 20),Z4923,(R u20 Z1195 20),(R u20 Z1195 20)⟩,⟨(R u121 Z2121 121),(R Z5663 u106 106),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R (R Z2929 u116 116) u128 128),Z6823,(R (R Z2929 u116 116) u128 128),(R (R Z2929 u116 116) u128 128)⟩⟩,⟨⟨Z609,Z4478,Z609,Z609⟩,⟨(R u62 (R u32 Z1516 32) 62),Z5043,(R u62 (R u32 Z1516 32) 62),(R u62 (R u32 Z1516 32) 62)⟩,⟨(R u62 Z2362 62),Z5743,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3373,(R Z6936 u28 28),Z3373,Z3373⟩⟩,⟨⟨(R u32 Z764 32),Z4632,(R u32 Z764 32),(R u32 Z764 32)⟩,⟨Z1816,Z5287,Z1816,Z1816⟩,⟨(R u121 Z2550 121),Z5832,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3617,Z7191,Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3707,Z7240,(R u65 Z19 65)⟩,⟨(R u65 Z843 65),Z4688,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1857,Z5424,Z1857,Z1857⟩,⟨(R u52 Z2620 52),Z5864,(R u52 Z2620 52),(R u52 Z2620 52)⟩⟩,⟨⟨Z267,Z3875,Z7474,Z267⟩,⟨Z1079,(R Z4846 u76 76),Z1079,Z1079⟩,⟨(R u71 Z2013 71),Z5535,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u126 Z2803 126),(R Z6754 u28 28),(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨Z387,Z4224,Z7818,Z387⟩,⟨(R u121 Z1276 121),Z4977,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u108 Z2219 108),Z5685,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6866,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z652,(R Z4516 u106 106),Z652,Z652⟩,⟨(R u65 Z1694 65),(R Z5225 u106 106),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2426 u63 63),(R Z5769 u106 106),(R Z2426 u63 63),(R Z2426 u63 63)⟩,⟨Z3434,Z7017,Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z35,Z3753,Z7293,Z35⟩,⟨Z909,(R Z4737 u76 76),Z909,Z909⟩,⟨Z1919,Z5458,Z1919,Z1919⟩,⟨(R u52 Z2671 52),Z6265,(R u52 Z2671 52),(R u52 Z2671 52)⟩⟩,⟨⟨Z297,(R Z4006 u76 76),Z7541,Z297⟩,⟨Z1118,(R (R Z4865 u76 76) u106 106),Z1118,Z1118⟩,⟨Z2053,Z5561,Z2053,Z2053⟩,⟨Z2852,Z6785,Z2852,Z2852⟩⟩,⟨⟨Z453,Z4342,Z453,Z453⟩,⟨(R (R Z1363 u28 28) u31 31),Z5007,(R (R Z1363 u28 28) u31 31),(R (R Z1363 u28 28) u31 31)⟩,⟨(R u108 (R Z2293 u76 76) 108),(R Z5708 u106 106),(R u108 (R Z2293 u76 76) 108),(R u108 (R Z2293 u76 76) 108)⟩,⟨(R u62 Z3182 62),Z6895,(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨Z687,(R Z4560 u106 106),Z687,Z687⟩,⟨Z1735,Z5254,Z1735,Z1735⟩,⟨Z2454,Z5791,Z2454,Z2454⟩,⟨Z3472,Z7068,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3795,(R Z7355 u28 28),(R u65 Z69 65)⟩,⟨(R u52 (R u20 Z974 20) 52),(R Z4776 u76 76),(R u52 (R u20 Z974 20) 52),(R u52 (R u20 Z974 20) 52)⟩,⟨Z1951,Z5479,Z1951,Z1951⟩,⟨(R u52 Z2687 52),Z6449,(R u52 Z2687 52),(R u52 Z2687 52)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4038 u76 76),Z7618,(R u71 Z324 71)⟩,⟨(R u95 (R u71 Z1163 71) 95),(R Z4886 u76 76),(R u95 (R u71 Z1163 71) 95),(R u95 (R u71 Z1163 71) 95)⟩,⟨Z2075,Z5581,Z2075,Z2075⟩,⟨(R u52 Z2884 52),Z6807,(R u52 Z2884 52),(R u52 Z2884 52)⟩⟩,⟨⟨(R Z544 u76 76),Z4396,(R Z544 u76 76),(R Z544 u76 76)⟩,⟨(R Z1469 u31 31),Z5027,(R Z1469 u31 31),(R Z1469 u31 31)⟩,⟨Z2339,Z5728,Z2339,Z2339⟩,⟨Z3326,Z6919,Z3326,Z3326⟩⟩,⟨⟨(R u7 Z723 7),Z4602,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1787,(R Z5272 u106 106),Z1787,Z1787⟩,⟨Z2507,Z5817,Z2507,Z2507⟩,⟨Z3575,Z7146,Z3575,Z3575⟩⟩⟩,⟨⟨⟨Z163,Z3833,Z7436,Z163⟩,⟨Z1049,(R Z4817 u76 76),Z1049,Z1049⟩,⟨Z1975,Z5500,Z1975,Z1975⟩,⟨(R Z2767 u125 125),Z6726,(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨(R u7 Z340 7),Z4103,Z7706,(R u7 Z340 7)⟩,⟨(R u20 Z1201 20),Z4931,(R u20 Z1201 20),(R u20 Z1201 20)⟩,⟨(R u121 Z2128 121),(R Z5667 u106 106),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z2936 57),Z6833,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨Z621,Z4488,Z621,Z621⟩,⟨(R u127 (R u95 Z1595 95) 127),Z5048,(R u127 (R u95 Z1595 95) 127),(R u127 (R u95 Z1595 95) 127)⟩,⟨(R u62 Z2368 62),Z5748,(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3380,Z6941,Z3380,Z3380⟩⟩,⟨⟨(R u32 Z775 32),Z4640,(R u32 Z775 32),(R u32 Z775 32)⟩,⟨(R u52 Z1821 52),Z5292,(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨(R u52 Z2561 52),Z5839,(R u52 Z2561 52),(R u52 Z2561 52)⟩,⟨Z3632,Z7197,Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3713,Z7247,(R u65 Z23 65)⟩,⟨(R u65 Z851 65),Z4699,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1871,Z5443,Z1871,Z1871⟩,⟨Z2652,Z5985,Z2652,Z2652⟩⟩,⟨⟨Z271,Z3879,Z7490,Z271⟩,⟨Z1086,(R Z4851 u76 76),Z1086,Z1086⟩,⟨(R u71 Z2021 71),Z5540,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u126 Z2812 126),Z6759,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u1 Z405 1),Z4235,Z7834,(R u1 Z405 1)⟩,⟨(R u90 Z1316 90),Z4994,(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨Z2226,Z5690,Z2226,Z2226⟩,⟨(R u57 Z3021 57),Z6873,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z657,Z4526,Z657,Z657⟩,⟨(R u65 Z1701 65),Z5229,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u127 Z2430 127),(R Z5774 u106 106),(R u127 Z2430 127),(R u127 Z2430 127)⟩,⟨Z3443,Z7040,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3758,(R Z7297 u28 28),(R u1 Z40 1)⟩,⟨(R u20 Z919 20),(R Z4742 u76 76),(R u20 Z919 20),(R u20 Z919 20)⟩,⟨Z1923,Z5462,Z1923,Z1923⟩,⟨(R u52 (R u20 Z2675 20) 52),Z6307,(R u52 (R u20 Z2675 20) 52),(R u52 (R u20 Z2675 20) 52)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4014 u76 76),(R Z7578 u28 28),(R u7 Z305 7)⟩,⟨(R Z1126 u94 94),(R Z4870 u76 76),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2059,Z5566,Z2059,Z2059⟩,⟨(R u127 Z2856 127),Z6790,(R u127 Z2856 127),(R u127 Z2856 127)⟩⟩,⟨⟨(R u90 Z483 90),Z4354,(R u90 Z483 90),(R u90 Z483 90)⟩,⟨Z1369,(R Z5012 u106 106),Z1369,Z1369⟩,⟨Z2310,(R Z5712 u106 106),Z2310,Z2310⟩,⟨(R u62 Z3193 62),Z6901,(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨Z696,(R Z4568 u106 106),Z696,Z696⟩,⟨Z1750,Z5259,Z1750,Z1750⟩,⟨(R (R Z2479 u44 44) u64 64),Z5796,(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,⟨Z3517,(R Z7072 u28 28),Z3517,Z3517⟩⟩⟩,⟨⟨⟨Z88,Z3805,Z7387,Z88⟩,⟨(R u20 Z982 20),(R Z4780 u76 76),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨Z1960,Z5484,Z1960,Z1960⟩,⟨Z2740,Z6513,Z2740,Z2740⟩⟩,⟨⟨(R u71 Z328 71),Z4056,Z7636,(R u71 Z328 71)⟩,⟨(R u71 Z1171 71),(R Z4891 u76 76),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2079,Z5654,Z2079,Z2079⟩,⟨(R Z2902 u64 64),Z6812,(R Z2902 u64 64),(R Z2902 u64 64)⟩⟩,⟨⟨Z551,Z4408,Z551,Z551⟩,⟨(R u95 Z1484 95),Z5033,(R u95 Z1484 95),(R u95 Z1484 95)⟩,⟨(R Z2346 u125 125),Z5733,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3339,Z6925,Z3339,Z3339⟩⟩,⟨⟨(R u71 Z740 71),Z4612,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1791,Z5277,Z1791,Z1791⟩,⟨(R u57 Z2524 57),Z5821,(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3593,Z7158,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),Z3841,Z7441,(R (R Z191 u76 76) u84 84)⟩,⟨Z1056,(R Z4821 u76 76),Z1056,Z1056⟩,⟨(R u7 Z1984 7),Z5506,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2772,Z6737,Z2772,Z2772⟩⟩,⟨⟨(R u7 Z344 7),Z4112,Z7718,(R u7 Z344 7)⟩,⟨(R (R Z1230 u84 84) u96 96),Z4935,(R (R Z1230 u84 84) u96 96),(R (R Z1230 u84 84) u96 96)⟩,⟨(R Z2159 u44 44),Z5672,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u57 Z2941 57),(R Z6841 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z628,Z4492,Z628,Z628⟩,⟨(R u32 Z1620 32),Z5054,(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨(R u126 Z2388 126),(R Z5755 u106 106),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3386,Z6965,Z3386,Z3386⟩⟩,⟨⟨Z799,Z4654,Z799,Z799⟩,⟨(R u52 Z1828 52),Z5296,(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨Z2585,Z5844,Z2585,Z2585⟩,⟨Z3647,Z7204,Z3647,Z3647⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3675,Z7220,(R u1 Z7 1)⟩,⟨(R (R Z809 u76 76) u96 96),Z4668,(R (R Z809 u76 76) u96 96),(R (R Z809 u76 76) u96 96)⟩,⟨Z1845,Z5303,Z1845,Z1845⟩,⟨(R (R Z2607 u116 116) u122 122),Z5853,(R (R Z2607 u116 116) u122 122),(R (R Z2607 u116 116) u122 122)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3861,(R Z7448 u28 28),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1072,(R (R Z4839 u76 76) u106 106),Z1072,Z1072⟩,⟨(R u7 Z1993 7),Z5525,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u62 Z2783 62),Z6743,(R u62 Z2783 62),(R u62 Z2783 62)⟩⟩,⟨⟨(R u71 Z365 71),Z4206,(R Z7747 u28 28),(R u71 Z365 71)⟩,⟨Z1235,Z4963,Z1235,Z1235⟩,⟨Z2206,Z5677,Z2206,Z2206⟩,⟨(R u57 Z2946 57),Z6856,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z638,Z4501,Z638,Z638⟩,⟨(R (R u32 (R Z1632 u28 28) 32) u64 64),Z5215,(R (R u32 (R Z1632 u28 28) 32) u64 64),(R (R u32 (R Z1632 u28 28) 32) u64 64)⟩,⟨Z2402,(R Z5761 u106 106),Z2402,Z2402⟩,⟨Z3415,Z6985,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3733,(R Z7256 u28 28),(R u65 Z28 65)⟩,⟨Z864,Z4712,Z864,Z864⟩,⟨Z1897,Z5448,Z1897,Z1897⟩,⟨(R (R Z2663 u116 116) u123 123),Z6175,(R (R Z2663 u116 116) u123 123),(R (R Z2663 u116 116) u123 123)⟩⟩,⟨⟨Z289,(R Z3976 u76 76),Z7500,Z289⟩,⟨Z1102,(R Z4856 u76 76),Z1102,Z1102⟩,⟨Z2035,(R Z5548 u106 106),Z2035,Z2035⟩,⟨Z2821,(R Z6769 u28 28),Z2821,Z2821⟩⟩,⟨⟨(R u65 Z424 65),Z4246,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),Z4999,(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨(R u108 Z2274 108),Z5696,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3071,Z6887,Z3071,Z3071⟩⟩,⟨⟨Z676,Z4540,Z676,Z676⟩,⟨Z1717,Z5247,Z1717,Z1717⟩,⟨(R u127 Z2439 127),(R Z5780 u106 106),(R u127 Z2439 127),(R u127 Z2439 127)⟩,⟨Z3452,Z7054,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3764,Z7306,(R u65 Z62 65)⟩,⟨(R Z964 u84 84),(R Z4748 u76 76),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1931,(R Z5470 u106 106),Z1931,Z1931⟩,⟨(R u52 Z2680 52),Z6325,(R u52 Z2680 52),(R u52 Z2680 52)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4026 u76 76),(R Z7591 u28 28),(R u7 Z316 7)⟩,⟨(R u7 Z1135 7),(R Z4878 u76 76),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2068,Z5572,Z2068,Z2068⟩,⟨(R u127 Z2862 127),Z6798,(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩,⟨⟨Z514,Z4364,Z514,Z514⟩,⟨(R u95 Z1379 95),(R Z5017 u106 106),(R u95 Z1379 95),(R u95 Z1379 95)⟩,⟨Z2321,Z5718,Z2321,Z2321⟩,⟨(R (R u127 (R (R Z3258 u123 123) u125 125) 127) u128 128),Z6906,(R (R u127 (R (R Z3258 u123 123) u125 125) 127) u128 128),(R (R u127 (R (R Z3258 u123 123) u125 125) 127) u128 128)⟩⟩,⟨⟨(R Z704 u94 94),(R Z4578 u106 106),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R Z1760 u106 106),Z5264,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u108 Z2487 108),Z5805,(R u108 Z2487 108),(R u108 Z2487 108)⟩,⟨Z3525,Z7096,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3823,Z7416,(R u71 (R u65 Z115 65) 71)⟩,⟨Z1025,(R Z4806 u76 76),Z1025,Z1025⟩,⟨Z1966,Z5491,Z1966,Z1966⟩,⟨Z2749,Z6715,Z2749,Z2749⟩⟩,⟨⟨(R u71 Z333 71),Z4090,Z7672,(R u71 Z333 71)⟩,⟨(R u32 Z1184 32),(R Z4898 u76 76),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨(R u57 Z2086 57),Z5659,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R Z2925 u116 116) u128 128),(R Z6819 u28 28),(R (R Z2925 u116 116) u128 128),(R (R Z2925 u116 116) u128 128)⟩⟩,⟨⟨(R (R Z571 u28 28) u44 44),Z4472,(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,⟨(R u62 Z1509 62),Z5039,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R u62 Z2356 62),Z5739,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3355,Z6933,Z3355,Z3355⟩⟩,⟨⟨(R u71 Z749 71),Z4628,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1813,Z5283,Z1813,Z1813⟩,⟨(R u121 Z2544 121),Z5828,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3614,Z7183,Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3690,(R Z7228 u28 28),(R u1 Z16 1)⟩,⟨(R u1 Z817 1),Z4682,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1851,Z5308,Z1851,Z1851⟩,⟨(R (R Z2612 u116 116) u122 122),Z5858,(R (R Z2612 u116 116) u122 122),(R (R Z2612 u116 116) u122 122)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3868,Z7463,(R u71 (R u65 Z232 65) 71)⟩,⟨Z1076,(R Z4843 u76 76),Z1076,Z1076⟩,⟨(R u71 Z2007 71),Z5529,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u62 Z2790 62),Z6751,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4216 u106 106),(R Z7758 u28 28),(R u71 Z369 71)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R Z4969 u106 106),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨(R Z2213 u44 44),Z5682,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨(R u121 Z2962 121),Z6862,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z649,Z4506,Z649,Z649⟩,⟨(R u1 Z1672 1),Z5220,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2412,(R Z5765 u106 106),Z2412,Z2412⟩,⟨Z3427,(R Z6996 u28 28),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3739,Z7275,(R u65 Z32 65)⟩,⟨(R u90 Z899 90),Z4724,(R u90 Z899 90),(R u90 Z899 90)⟩,⟨Z1903,Z5452,Z1903,Z1903⟩,⟨(R u52 Z2668 52),(R Z6195 u28 28),(R u52 Z2668 52),(R u52 Z2668 52)⟩⟩,⟨⟨Z294,(R Z3996 u76 76),Z7516,Z294⟩,⟨Z1109,(R (R Z4861 u76 76) u106 106),Z1109,Z1109⟩,⟨Z2047,Z5556,Z2047,Z2047⟩,⟨(R Z2849 u63 63),Z6780,(R Z2849 u63 63),(R Z2849 u63 63)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4330 u106 106),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1341,Z5004,Z1341,Z1341⟩,⟨(R u108 (R (R Z2290 u76 76) u106 106) 108),Z5702,(R u108 (R (R Z2290 u76 76) u106 106) 108),(R u108 (R (R Z2290 u76 76) u106 106) 108)⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z6891 u28 28),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨Z682,Z4548,Z682,Z682⟩,⟨Z1726,Z5251,Z1726,Z1726⟩,⟨(R u127 Z2444 127),(R Z5786 u106 106),(R u127 Z2444 127),(R u127 Z2444 127)⟩,⟨Z3458,Z7061,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3780,Z7332,(R u65 Z66 65)⟩,⟨Z969,(R Z4773 u76 76),Z969,Z969⟩,⟨Z1945,Z5476,Z1945,Z1945⟩,⟨(R u52 (R u20 Z2684 20) 52),Z6407,(R u52 (R u20 Z2684 20) 52),(R u52 (R u20 Z2684 20) 52)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4032 u76 76),Z7612,(R u71 Z320 71)⟩,⟨(R u7 Z1148 7),(R Z4883 u76 76),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2072,Z5577,Z2072,Z2072⟩,⟨(R u127 Z2869 127),Z6803,(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨(R Z540 u76 76),Z4386,(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u96 96),Z5022,(R (R (R Z1445 u76 76) u84 84) u96 96),(R (R (R Z1445 u76 76) u84 84) u96 96)⟩,⟨Z2332,Z5725,Z2332,Z2332⟩,⟨Z3321,Z6912,Z3321,Z3321⟩⟩,⟨⟨(R u7 Z714 7),Z4590,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1764 u106 106),(R Z5269 u106 106),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2495,Z5811,Z2495,Z2495⟩,⟨Z3534,Z7122,Z3534,Z3534⟩⟩⟩,⟨⟨⟨Z141,Z3829,Z7426,Z141⟩,⟨Z1044,(R Z4814 u76 76),Z1044,Z1044⟩,⟨Z1972,Z5496,Z1972,Z1972⟩,⟨Z2761,Z6723,Z2761,Z2761⟩⟩,⟨⟨(R u7 Z337 7),Z4098,(R Z7692 u28 28),(R u7 Z337 7)⟩,⟨(R u32 Z1196 32),Z4925,(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨(R u121 Z2123 121),(R Z5664 u106 106),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R (R Z2930 u116 116) u128 128),(R Z6829 u28 28),(R (R Z2930 u116 116) u128 128),(R (R Z2930 u116 116) u128 128)⟩⟩,⟨⟨Z615,Z4482,Z615,Z615⟩,⟨(R u62 Z1520 62),Z5044,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R u62 Z2364 62),Z5744,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3375,Z6938,Z3375,Z3375⟩⟩,⟨⟨(R u32 Z770 32),Z4634,(R u32 Z770 32),(R u32 Z770 32)⟩,⟨Z1817,Z5288,Z1817,Z1817⟩,⟨(R u121 Z2551 121),Z5833,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3618,(R Z7192 u28 28),Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3708,Z7241,(R u65 Z20 65)⟩,⟨(R u65 Z845 65),Z4695,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u108 Z1859 108),Z5427,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u52 Z2623 52),Z5866,(R u52 Z2623 52),(R u52 Z2623 52)⟩⟩,⟨⟨Z268,Z3876,Z7476,Z268⟩,⟨Z1081,(R Z4847 u76 76),Z1081,Z1081⟩,⟨(R u71 Z2016 71),Z5536,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u126 Z2806 126),Z6756,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R u1 Z389 1),Z4226,Z7820,(R u1 Z389 1)⟩,⟨(R u121 Z1277 121),Z4991,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u108 Z2220 108),Z5687,(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6868,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z653,Z4518,Z653,Z653⟩,⟨(R u65 Z1695 65),Z5226,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2427 u63 63),(R Z5770 u106 106),(R Z2427 u63 63),(R Z2427 u63 63)⟩,⟨Z3437,Z7022,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3754,Z7294,(R u1 Z36 1)⟩,⟨(R u90 Z910 90),(R Z4739 u76 76),(R u90 Z910 90),(R u90 Z910 90)⟩,⟨Z1920,Z5459,Z1920,Z1920⟩,⟨(R u52 Z2672 52),Z6295,(R u52 Z2672 52),(R u52 Z2672 52)⟩⟩,⟨⟨Z298,(R Z4008 u76 76),Z7549,Z298⟩,⟨Z1121,(R (R Z4866 u76 76) u106 106),Z1121,Z1121⟩,⟨Z2055,Z5562,Z2055,Z2055⟩,⟨(R u127 Z2853 127),Z6786,(R u127 Z2853 127),(R u127 Z2853 127)⟩⟩,⟨⟨(R Z461 u26 26),Z4348,(R Z461 u26 26),(R Z461 u26 26)⟩,⟨(R (R Z1364 u28 28) u31 31),Z5008,(R (R Z1364 u28 28) u31 31),(R (R Z1364 u28 28) u31 31)⟩,⟨(R u108 (R (R Z2294 u76 76) u106 106) 108),(R Z5709 u106 106),(R u108 (R (R Z2294 u76 76) u106 106) 108),(R u108 (R (R Z2294 u76 76) u106 106) 108)⟩,⟨(R u62 Z3183 62),Z6896,(R u62 Z3183 62),(R u62 Z3183 62)⟩⟩,⟨⟨Z689,(R Z4562 u106 106),Z689,Z689⟩,⟨Z1739,Z5255,Z1739,Z1739⟩,⟨Z2463,Z5792,Z2463,Z2463⟩,⟨Z3501,Z7069,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3799,(R Z7356 u28 28),(R u65 Z70 65)⟩,⟨(R u20 Z976 20),(R Z4777 u76 76),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨Z1953,Z5481,Z1953,Z1953⟩,⟨Z2719,(R Z6493 u28 28),Z2719,Z2719⟩⟩,⟨⟨(R u71 Z325 71),(R Z4040 u76 76),Z7620,(R u71 Z325 71)⟩,⟨(R u71 Z1165 71),(R Z4887 u76 76),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2076,Z5582,Z2076,Z2076⟩,⟨(R u52 Z2885 52),(R Z6808 u28 28),(R u52 Z2885 52),(R u52 Z2885 52)⟩⟩,⟨⟨Z545,Z4400,Z545,Z545⟩,⟨(R Z1470 u31 31),Z5029,(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨(R Z2342 u125 125),Z5729,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3328,Z6920,Z3328,Z3328⟩⟩,⟨⟨(R u71 Z733 71),Z4603,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1788,(R Z5273 u106 106),Z1788,Z1788⟩,⟨(R u57 Z2509 57),Z5818,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3579,Z7147,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z3835,Z7437,(R (R Z188 u76 76) u84 84)⟩,⟨Z1051,(R Z4818 u76 76),Z1051,Z1051⟩,⟨Z1976,Z5501,Z1976,Z1976⟩,⟨(R Z2769 u125 125),Z6732,(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨(R u7 Z341 7),Z4104,Z7712,(R u7 Z341 7)⟩,⟨Z1212,Z4932,Z1212,Z1212⟩,⟨(R Z2131 u106 106),(R Z5668 u106 106),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u57 Z2938 57),Z6834,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨Z623,Z4489,Z623,Z623⟩,⟨(R u127 (R u95 Z1597 95) 127),Z5049,(R u127 (R u95 Z1597 95) 127),(R u127 (R u95 Z1597 95) 127)⟩,⟨(R u126 Z2377 126),Z5750,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3382,Z6943,Z3382,Z3382⟩⟩,⟨⟨(R u32 Z777 32),Z4642,(R u32 Z777 32),(R u32 Z777 32)⟩,⟨Z1822,Z5293,Z1822,Z1822⟩,⟨(R u52 Z2563 52),Z5840,(R u52 Z2563 52),(R u52 Z2563 52)⟩,⟨Z3642,Z7199,Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3715,(R Z7250 u28 28),(R u65 Z24 65)⟩,⟨(R u65 Z853 65),Z4700,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1879,(R Z5444 u106 106),Z1879,Z1879⟩,⟨Z2655,Z5987,Z2655,Z2655⟩⟩,⟨⟨Z272,Z3881,(R Z7491 u28 28),Z272⟩,⟨Z1088,(R Z4852 u76 76),Z1088,Z1088⟩,⟨(R u71 Z2022 71),(R Z5543 u106 106),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u126 Z2813 126),Z6761,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u65 Z415 65),Z4238,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u90 Z1317 90),Z4995,(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2230,Z5691,Z2230,Z2230⟩,⟨(R u57 Z3022 57),Z6875,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z658,Z4530,Z658,Z658⟩,⟨(R u65 Z1703 65),Z5230,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2431,(R Z5775 u106 106),Z2431,Z2431⟩,⟨Z3445,Z7042,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3759,Z7299,(R u1 Z41 1)⟩,⟨(R u20 Z926 20),(R Z4743 u76 76),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1924,(R Z5466 u106 106),Z1924,Z1924⟩,⟨(R u52 (R u20 Z2676 20) 52),(R Z6309 u28 28),(R u52 (R u20 Z2676 20) 52),(R u52 (R u20 Z2676 20) 52)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4018 u76 76),Z7581,(R u7 Z306 7)⟩,⟨(R Z1127 u94 94),(R Z4872 u76 76),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2061,Z5567,Z2061,Z2061⟩,⟨Z2857,Z6793,Z2857,Z2857⟩⟩,⟨⟨(R (R Z488 u76 76) u106 106),Z4356,(R (R Z488 u76 76) u106 106),(R (R Z488 u76 76) u106 106)⟩,⟨(R u95 Z1372 95),(R Z5013 u106 106),(R u95 Z1372 95),(R u95 Z1372 95)⟩,⟨Z2316,(R Z5713 u106 106),Z2316,Z2316⟩,⟨(R (R u62 Z3194 62) u64 64),Z6902,(R (R u62 Z3194 62) u64 64),(R (R u62 Z3194 62) u64 64)⟩⟩,⟨⟨(R Z699 u94 94),(R Z4570 u106 106),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1751,Z5260,Z1751,Z1751⟩,⟨(R (R Z2480 u44 44) u64 64),Z5798,(R (R Z2480 u44 44) u64 64),(R (R Z2480 u44 44) u64 64)⟩,⟨Z3519,Z7074,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3806,Z7398,(R u7 (R u1 Z89 1) 7)⟩,⟨(R u52 (R u20 Z983 20) 52),(R Z4781 u76 76),(R u52 (R u20 Z983 20) 52),(R u52 (R u20 Z983 20) 52)⟩,⟨Z1961,Z5485,Z1961,Z1961⟩,⟨Z2741,Z6531,Z2741,Z2741⟩⟩,⟨⟨(R u71 Z329 71),Z4068,Z7637,(R u71 Z329 71)⟩,⟨(R u95 (R u71 Z1172 71) 95),(R Z4892 u76 76),(R u95 (R u71 Z1172 71) 95),(R u95 (R u71 Z1172 71) 95)⟩,⟨Z2080,Z5655,Z2080,Z2080⟩,⟨Z2907,Z6813,Z2907,Z2907⟩⟩,⟨⟨Z557,Z4410,Z557,Z557⟩,⟨(R u95 Z1485 95),Z5034,(R u95 Z1485 95),(R u95 Z1485 95)⟩,⟨(R Z2347 u125 125),Z5734,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3341,Z6926,Z3341,Z3341⟩⟩,⟨⟨(R u71 Z742 71),Z4614,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1794,Z5278,Z1794,Z1794⟩,⟨(R u121 Z2535 121),Z5823,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3594,Z7160,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),Z3854,Z7443,(R (R Z192 u76 76) u84 84)⟩,⟨Z1058,(R Z4822 u76 76),Z1058,Z1058⟩,⟨(R u7 Z1986 7),Z5521,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u62 Z2774 62),(R Z6738 u28 28),(R u62 Z2774 62),(R u62 Z2774 62)⟩⟩,⟨⟨(R u71 Z361 71),Z4114,Z7724,(R u71 Z361 71)⟩,⟨(R Z1231 u84 84),Z4954,(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨(R Z2160 u44 44),Z5673,(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨(R u57 Z2942 57),(R Z6842 u28 28),(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨Z629,Z4494,Z629,Z629⟩,⟨(R (R u32 (R (R Z1628 u28 28) u31 31) 32) u64 64),Z5210,(R (R u32 (R (R Z1628 u28 28) u31 31) 32) u64 64),(R (R u32 (R (R Z1628 u28 28) u31 31) 32) u64 64)⟩,⟨(R u126 Z2390 126),(R Z5756 u106 106),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3388,Z6971,Z3388,Z3388⟩⟩,⟨⟨(R (R Z805 u76 76) u96 96),Z4655,(R (R Z805 u76 76) u96 96),(R (R Z805 u76 76) u96 96)⟩,⟨(R u52 Z1830 52),Z5298,(R u52 Z1830 52),(R u52 Z1830 52)⟩,⟨Z2592,Z5845,Z2592,Z2592⟩,⟨Z3649,Z7207,Z3649,Z3649⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41188 ok41188)
