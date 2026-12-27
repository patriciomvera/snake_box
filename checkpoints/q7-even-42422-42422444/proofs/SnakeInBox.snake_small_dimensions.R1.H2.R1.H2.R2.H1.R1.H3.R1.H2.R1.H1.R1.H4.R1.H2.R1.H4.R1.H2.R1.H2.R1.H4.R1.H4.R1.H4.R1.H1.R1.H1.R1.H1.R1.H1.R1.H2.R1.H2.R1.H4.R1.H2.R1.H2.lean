import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R1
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
private def s42218 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3350935) (lf 8191210137324945391642) (lf 57349)) (node (lf 10805829789) (lf 128657893703691) (lf 10805829789) (lf 10805829789)) (node (lf 11732412989545260630046) (lf 14631403572) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 128108474425509) (lf 5460866824533992112136) (lf 128108474425509) (lf 128108474425509))) (node (node (lf 9740205152082650513412) (lf 3482023) (lf 828755801064947750) (lf 9740205152082650513412)) (node (lf 127005875298467) (lf 1116994972639232058) (lf 127005875298467) (lf 127005875298467)) (node (lf 112713432342723) (lf 981894682412384314) (lf 112713432342723) (lf 112713432342723)) (node (lf 1071986469458690218) (lf 7453232278088559411208) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 139273) (lf 9060401192) (lf 1071961177267748926) (lf 139273)) (node (lf 1433647) (lf 837769590141796392) (lf 1433647) (lf 1433647)) (node (lf 129207314784459) (lf 1117015866312949832) (lf 129207314784459) (lf 129207314784459)) (node (lf 136905775325369) (lf 1044926382410612748) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 828750302433935496) (lf 900822189115768890) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 11437512784544503578646) (lf 8633895976193365557292) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 103367511432038939215151174) (lf 1103478675124649996) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3260687) (lf 8781623037976501747732) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1335429) (lf 3293511) (lf 7969786161343779700768) (lf 1335429)) (node (lf 2617548835) (lf 10469408808) (lf 2617548835) (lf 2617548835)) (node (lf 1581121) (lf 136354475212852) (lf 1581121) (lf 1581121)) (node (lf 13208400238163494748198) (lf 7010429355525432049672) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 9887652990688889487364) (lf 3219847) (lf 7305793449980110340134) (lf 9887652990688889487364)) (node (lf 90067113590792198824411146) (lf 1053952274437324872) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 98530627489893313900199942) (lf 1053965470590124090) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7449927727) (lf 909828288926007304) (lf 7449927727) (lf 7449927727))) (node (node (lf 1812127763) (lf 864785690750451723) (lf 7969876249829001691198) (lf 1812127763)) (node (lf 12819226795) (lf 1026926274868150312) (lf 12819226795) (lf 12819226795)) (node (lf 129756131049612) (lf 15034171478) (lf 129756131049612) (lf 129756131049612)) (node (lf 17249001663) (lf 127555697999884) (lf 17249001663) (lf 17249001663))) (node (node (lf 120409073901723) (lf 119859652853771) (lf 120409073901723) (lf 120409073901723)) (node (lf 135801968320663) (lf 1008916279237083180) (lf 135801968320663) (lf 135801968320663)) (node (lf 122610245001371) (lf 134705744887830) (lf 122610245001371) (lf 122610245001371)) (node (lf 3211553) (lf 6494001593950499291158) (lf 3211553) (lf 3211553)))) (node (node (node (lf 4630585349) (lf 3408215) (lf 8191246169420499304480) (lf 4630585349)) (node (lf 55528894275619) (lf 123156846313516) (lf 55528894275619) (lf 55528894275619)) (node (lf 106115557171361) (lf 981894682143948854) (lf 106115557171361) (lf 106115557171361)) (node (lf 135805189808295) (lf 8191029983444245594120) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 7527046286980775231620) (lf 10469408775) (lf 1044943976610185258) (lf 7527046286980775231620)) (node (lf 8633913990596238000266) (lf 126458468204646) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 40136939708425) (lf 1116998268757917760) (lf 40136939708425) (lf 40136939708425)) (node (lf 2023669) (lf 8191264170624869285896) (lf 2023669) (lf 2023669))) (node (node (lf 85771907383428) (lf 105557411659787) (lf 1044953874362466378) (lf 85771907383428)) (node (lf 91880723694654925561987088) (lf 136347495612456) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 16040714443) (lf 1035953273251348580) (lf 16040714443) (lf 16040714443)) (node (lf 17249018081) (lf 8781370836397368541204) (lf 17249018081) (lf 17249018081))) (node (node (lf 846764701413228692) (lf 123158725222472) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 1414164371814629402) (lf 1026943871886327852) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 1008928926708908190) (lf 1103490771497566246) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3457321) (lf 972878684648833046) (lf 3457321) (lf 3457321)))) (node (node (node (lf 13221798021) (lf 3359079) (lf 7010555471708161441828) (lf 13221798021)) (node (lf 1026915284114751620) (lf 136349911810100) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 6644359235) (lf 1053962171786805302) (lf 6644359235) (lf 6644359235)) (node (lf 136355080077512) (lf 8191075019440519381000) (lf 136355080077512) (lf 136355080077512))) (node (node (lf 1433739) (lf 125354795368459) (lf 7453367408067613327408) (lf 1433739)) (node (lf 95119232770189) (lf 112161729118248) (lf 95119232770189) (lf 95119232770189)) (node (lf 128106595131529) (lf 1026932878649098312) (lf 128106595131529) (lf 128106595131529)) (node (lf 8121147447) (lf 7453151215494289850380) (lf 8121147447) (lf 8121147447))) (node (node (lf 10805764233) (lf 864791193073483830) (lf 10805764233) (lf 10805764233)) (node (lf 12282388643) (lf 819749693805723692) (lf 12282388643) (lf 12282388643)) (node (lf 680005) (lf 1103464381204840456) (lf 680005) (lf 680005)) (node (lf 3383707) (lf 891813891221798932) (lf 3383707) (lf 3383707))) (node (node (lf 10805829783) (lf 126452897726550) (lf 10805829783) (lf 10805829783)) (node (lf 12685107373) (lf 900822184887795764) (lf 12685107373) (lf 12685107373)) (node (lf 15504023779) (lf 134704671424600) (lf 15504023779) (lf 15504023779)) (node (lf 3375413) (lf 8781623039076013375510) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 548869) (lf 3473729) (lf 6493992592248802672672) (lf 548869)) (node (lf 15100813471) (lf 1035953265466703883) (lf 15100813471) (lf 15100813471)) (node (lf 12953575611) (lf 136353133035572) (lf 12953575611) (lf 12953575611)) (node (lf 128108474179749) (lf 6493884492663606050824) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 13490069641) (lf 3473779) (lf 7969786164642314584102) (lf 13490069641)) (node (lf 1035927981061849222) (lf 119859653607488) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 112713432342661) (lf 119860459159610) (lf 112713432342661) (lf 112713432342661)) (node (lf 15906726117) (lf 8781397851398063046664) (lf 15906726117) (lf 15906726117))) (node (node (lf 9731940489) (lf 125353386082344) (lf 1071964475802632260) (lf 9731940489)) (node (lf 7449485359) (lf 1035927976698888232) (lf 7449485359) (lf 7449485359)) (node (lf 129207314768067) (lf 15034056790) (lf 129207314768067) (lf 129207314768067)) (node (lf 9445854497302812360888) (lf 1044928581433901068) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 972878685320429704) (lf 119859250151435) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 101717107957911) (lf 8412553061706957799468) (lf 101717107957911) (lf 101717107957911)) (node (lf 5973401673) (lf 1103512759985618956) (lf 5973401673) (lf 5973401673)) (node (lf 3211543) (lf 8191048005539336503318) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1597575) (lf 3244363) (lf 972878685319921696) (lf 1597575)) (node (lf 11208532131) (lf 13691486248) (lf 11208532131) (lf 11208532131)) (node (lf 1441187619047604256) (lf 7084387493895012302902) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 135805726957799) (lf 7969660047360073564168) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 1206988890263601156) (lf 9060024331) (lf 1044953871946547238) (lf 1206988890263601156)) (node (lf 102816082665643) (lf 15034056860) (lf 102816082665643) (lf 102816082665643)) (node (lf 98531217821735768159698950) (lf 918844288031850560) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16040943823) (lf 1071957875511640072) (lf 16040943823) (lf 16040943823))) (node (node (lf 14161191059) (lf 123156846141484) (lf 1044946176975650878) (lf 14161191059)) (node (lf 16040583343) (lf 112163608395816) (lf 16040583343) (lf 16040583343)) (node (lf 647243) (lf 136354072559702) (lf 647243) (lf 647243)) (node (lf 16577847519) (lf 1044943974596919308) (lf 16577847519) (lf 16577847519))) (node (node (lf 8043618172539944263818) (lf 1026926274868150283) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 9076626847213796245654) (lf 1026932876770050092) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 122060489179290) (lf 1103500666699710496) (lf 122060489179290) (lf 122060489179290)) (node (lf 3326241) (lf 6494019608349008805910) (lf 3326241) (lf 3326241)))) (node (node (node (lf 2483200005) (lf 3162463) (lf 8781623044573571514400) (lf 2483200005)) (node (lf 29139809902597) (lf 1116987276057837612) (lf 29139809902597) (lf 29139809902597)) (node (lf 141300197695649) (lf 119860459126838) (lf 141300197695649) (lf 141300197695649)) (node (lf 9076843046387410583718) (lf 7231817306008113594376) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 253963) (lf 100066028249142) (lf 8781623050071129653290) (lf 253963)) (node (lf 26941055131661) (lf 126458870857830) (lf 26941055131661) (lf 26941055131661)) (node (lf 5973286981) (lf 1053962172457893952) (lf 5973286981) (lf 5973286981)) (node (lf 2023651) (lf 1071984263790706696) (lf 2023651) (lf 2023651))) (node (node (lf 10256632915856606773254) (lf 13691346996) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 105564995961004) (lf 128657491050536) (lf 105564995961004) (lf 105564995961004)) (node (lf 1071978770998051014) (lf 1117021365079048298) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 3187075) (lf 6494001592850987663380) (lf 3187075) (lf 3187075))) (node (node (lf 1302559) (lf 14631403531) (lf 1302559) (lf 1302559)) (node (lf 105016045559979) (lf 8486529189186280128556) (lf 105016045559979) (lf 105016045559979)) (node (lf 140752589668568) (lf 1103512761730449446) (lf 140752589668568) (lf 140752589668568)) (node (lf 3244331) (lf 7969849206241004863510) (lf 3244331) (lf 3244331)))) (node (node (node (lf 188423) (lf 3359083) (lf 8191147092427720228900) (lf 188423)) (node (lf 1368103) (lf 112162401124406) (lf 1368103) (lf 1368103)) (node (lf 15235326147) (lf 1053965470321688630) (lf 15235326147) (lf 15235326147)) (node (lf 58830516477995) (lf 6493992579054663139336) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 1695879) (lf 136349911933048) (lf 7969885249331675054128) (lf 1695879)) (node (lf 97318390243469) (lf 1026915279751708712) (lf 97318390243469) (lf 97318390243469)) (node (lf 1044945627757707400) (lf 123158724788296) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 2040055) (lf 8781316788803793485836) (lf 2040055) (lf 2040055))) (node (node (lf 14563860617) (lf 100064618528822) (lf 14563860617) (lf 14563860617)) (node (lf 837769598262853778) (lf 94563771777068) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 729109) (lf 1103473177297993736) (lf 729109) (lf 729109)) (node (lf 3260681) (lf 7969849205141493235732) (lf 3260681) (lf 3260681))) (node (node (lf 12819095707) (lf 15034171531) (lf 12819095707) (lf 12819095707)) (node (lf 12684992669) (lf 112163071459380) (lf 12684992669) (lf 12684992669)) (node (lf 15772475619) (lf 134705745215550) (lf 15772475619) (lf 15772475619)) (node (lf 3522869) (lf 7010483408616565243930) (lf 3522869) (lf 3522869))))) (node (node (node (node (lf 548875) (lf 3195205) (lf 7305658338692754096160) (lf 548875)) (node (lf 106113677893777) (lf 1117018061242564708) (lf 106113677893777) (lf 106113677893777)) (node (lf 105015911309487) (lf 15034171444) (lf 105015911309487) (lf 105015911309487)) (node (lf 9003056068993060733092) (lf 7969624018563054534664) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 221195) (lf 3375481) (lf 882806693175001126) (lf 221195)) (node (lf 22542605918217) (lf 1053947876390813760) (lf 22542605918217) (lf 22542605918217)) (node (lf 918844288368394372) (lf 119859250380858) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 15906676909) (lf 828759097586614280) (lf 15906676909) (lf 15906676909))) (node (node (lf 11879456905) (lf 128651921014824) (lf 1071965575314260038) (lf 11879456905)) (node (lf 4228243495) (lf 119859250151464) (lf 4228243495) (lf 4228243495)) (node (lf 8634058123378647646346) (lf 128657491853418) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 2105581) (lf 7231916387398939181068) (lf 2105581) (lf 2105581))) (node (node (lf 1270031589404983306) (lf 1053944574500093963) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 135802102669479) (lf 981890283426283564) (lf 135802102669479) (lf 135802102669479)) (node (lf 1549304248486510664) (lf 134702523645972) (lf 1549304248486510664) (lf 1549304248486510664)) (node (lf 3326231) (lf 7010483406417541988374) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1335443) (lf 3244369) (lf 7969849211738563002400) (lf 1335443)) (node (lf 11476983971) (lf 128653330300968) (lf 11476983971) (lf 11476983971)) (node (lf 106115691421873) (lf 918839889314185270) (lf 106115691421873) (lf 106115691421873)) (node (lf 135805324288167) (lf 5903633718300100444168) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 95118293049477) (lf 15033491467) (lf 7231916403891613597738) (lf 95118293049477)) (node (lf 129205167038635) (lf 136353133330552) (lf 129205167038635) (lf 129205167038635)) (node (lf 927851487757353094) (lf 8412616123096857378880) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 1076488969238724782) (lf 7305793433487435923464) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 12013756563) (lf 1035922481355735084) (lf 1044943978355015748) (lf 12013756563)) (node (lf 35737416622121) (lf 14631403560) (lf 35737416622121) (lf 35737416622121)) (node (lf 5302214727) (lf 136354475212886) (lf 5302214727) (lf 5302214727)) (node (lf 140753999085790) (lf 6493929535256949604372) (lf 140753999085790) (lf 140753999085790))) (node (node (lf 103914654638235) (lf 112163608911944) (lf 103914654638235) (lf 103914654638235)) (node (lf 136902151184567) (lf 123156845740076) (lf 136902151184567) (lf 136902151184567)) (node (lf 192420910841886) (lf 1103489671851704356) (lf 192420910841886) (lf 192420910841886)) (node (lf 3309861) (lf 7010555464011580047382) (lf 3309861) (lf 3309861)))) (node (node (node (lf 10000343173) (lf 3318163) (lf 828753601907441700) (lf 10000343173)) (node (lf 55528894341157) (lf 109961632350260) (lf 55528894341157) (lf 55528894341157)) (node (lf 9445602264933595545760) (lf 119858981945398) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 128108608659657) (lf 6051252706886319079432) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 647215) (lf 13691486219) (lf 972878686393663536) (lf 647215)) (node (lf 1351106279510458380) (lf 1053967667600113764) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 119310502125765) (lf 1053965470992777280) (lf 119310502125765) (lf 119310502125765)) (node (lf 1859763) (lf 6051198665889813790732) (lf 1859763) (lf 1859763))) (node (node (lf 84023517546408279781031942) (lf 15032811527) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 105564995944592) (lf 128657893703720) (lf 105564995944592) (lf 105564995944592)) (node (lf 1728595) (lf 1053968771675144294) (lf 1728595) (lf 1728595)) (node (lf 3293443) (lf 1044928581970771988) (lf 3293443) (lf 3293443))) (node (node (lf 6375612447) (lf 136353133158520) (lf 6375612447) (lf 6375612447)) (node (lf 105015911211163) (lf 9150638997438796218412) (lf 105015911211163) (lf 105015911211163)) (node (lf 140752589619360) (lf 1103486374122078256) (lf 140752589619360) (lf 140752589619360)) (node (lf 3375405) (lf 7305793441184017317910) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1237127) (lf 3539307) (lf 972878685588357156) (lf 1237127)) (node (lf 56628540203047) (lf 1026920781068402742) (lf 56628540203047) (lf 56628540203047)) (node (lf 14161633475) (lf 9150620988537844842550) (lf 14161633475) (lf 14161633475)) (node (lf 1630361895557480490) (lf 7969732104954111623176) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 7600842271574581133446) (lf 9060122664) (lf 1044946176036126768) (lf 7600842271574581133446)) (node (lf 103915460010125) (lf 100059182432296) (lf 103915460010125) (lf 103915460010125)) (node (lf 1663051) (lf 1117002666804428872) (lf 1663051) (lf 1663051)) (node (lf 2023607) (lf 1044917586317459468) (lf 2023607) (lf 2023607))) (node (node (lf 14563942549) (lf 123157516566539) (lf 14563942549) (lf 14563942549)) (node (lf 169328347742228) (lf 1035922479140732972) (lf 169328347742228) (lf 169328347742228)) (node (lf 52232775721031) (lf 1103489669972656136) (lf 52232775721031) (lf 52232775721031)) (node (lf 3195149) (lf 7969876226739257507860) (lf 3195149) (lf 3195149))) (node (node (lf 14966841503) (lf 128657491050507) (lf 14966841503) (lf 14966841503)) (node (lf 35738356244527) (lf 1026926274868150324) (lf 35738356244527) (lf 35738356244527)) (node (lf 15772442787) (lf 1103512763743715396) (lf 15772442787) (lf 15772442787)) (node (lf 3391803) (lf 828753601236353050) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3162439) (lf 828759099197227040) (lf 77978150488493595035746308)) (node (lf 15101075617) (lf 1117019160754192486) (lf 15101075617) (lf 15101075617)) (node (lf 12819325087) (lf 136354072559668) (lf 12819325087) (lf 12819325087)) (node (lf 61029808365639) (lf 6051198663690790535176) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 1269899) (lf 3473785) (lf 999900283486847014) (lf 1269899)) (node (lf 1333088032240467976) (lf 119860190478408) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 1026932878649892996) (lf 1053962172055240762) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 7449960551) (lf 1044931879700398088) (lf 7449960551) (lf 7449960551))) (node (node (lf 1543675923) (lf 94561490010123) (lf 1071975470918910040) (lf 1543675923)) (node (lf 11879702695) (lf 1053944574500093992) (lf 11879702695) (lf 11879702695)) (node (lf 130305886871693) (lf 128657894506602) (lf 130305886871693) (lf 130305886871693)) (node (lf 1941693) (lf 8781442889593360089100) (lf 1941693) (lf 1941693))) (node (node (lf 102814874558611) (lf 112163071459339) (lf 102814874558611) (lf 102814874558611)) (node (lf 100617327796375) (lf 9150449846254446313516) (lf 100617327796375) (lf 100617327796375)) (node (lf 16711885001) (lf 1103478675795738646) (lf 16711885001) (lf 16711885001)) (node (lf 3277083) (lf 6125057705276382412822) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1089541) (lf 3391829) (lf 8191237162221244547104) (lf 1089541)) (node (lf 15235113123) (lf 864785696924631084) (lf 15235113123) (lf 15235113123)) (node (lf 106115691323553) (lf 8486367065097252634678) (lf 106115691323553) (lf 106115691323553)) (node (lf 127008828350631) (lf 828744803935240200) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 6346382602072256233604) (lf 10469310475) (lf 855785095679164458) (lf 6346382602072256233604)) (node (lf 129205167022243) (lf 126454307012694) (lf 129205167022243) (lf 129205167022243)) (node (lf 1035941177349128326) (lf 1053954475876499520) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 974899) (lf 7969885227341442498568) (lf 974899) (lf 974899))) (node (node (lf 3556941843) (lf 1116987274916986924) (lf 8781623065464292442182) (lf 3556941843)) (node (lf 3288703017) (lf 136353133035560) (lf 3288703017) (lf 3288703017)) (node (lf 7449731143) (lf 125359359737956) (lf 7449731143) (lf 7449731143)) (node (lf 135255903944894) (lf 7969687075554907602964) (lf 135255903944894) (lf 135255903944894))) (node (node (lf 88521223348365) (lf 109960491614280) (lf 88521223348365) (lf 88521223348365)) (node (lf 1531963) (lf 1026940573351444524) (lf 1531963) (lf 1531963)) (node (lf 15101321423) (lf 1103512761596231716) (lf 15101321423) (lf 15101321423)) (node (lf 3260711) (lf 1044931880639922198) (lf 3260711) (lf 3260711)))) (node (node (node (lf 11074117765) (lf 3391845) (lf 1044926384021225508) (lf 11074117765)) (node (lf 125905692565667) (lf 15033663540) (lf 125905692565667) (lf 125905692565667)) (node (lf 1597507) (lf 1116992771199778870) (lf 1597507) (lf 1597507)) (node (lf 136355080093924) (lf 7010483398720960593928) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 1302673) (lf 14631010443) (lf 7305766433879904206896) (lf 1302673)) (node (lf 103915728511147) (lf 94561490010152) (lf 103915728511147) (lf 103915728511147)) (node (lf 119310502125705) (lf 9150639008433912496192) (lf 119310502125705) (lf 119310502125705)) (node (lf 2007269) (lf 828743704692031500) (lf 2007269) (lf 2007269))) (node (node (lf 10805764245) (lf 126452897726516) (lf 10805764245) (lf 10805764245)) (node (lf 3557187619) (lf 1117018059967332392) (lf 3557187619) (lf 3557187619)) (node (lf 14698569923) (lf 9150639028225121796196) (lf 14698569923) (lf 14698569923)) (node (lf 3449251) (lf 7305703368091958116372) (lf 3449251) (lf 3449251))) (node (node (lf 4228112407) (lf 15033491542) (lf 4228112407) (lf 4228112407)) (node (lf 855787295844155546) (lf 123157516566580) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 6778806307) (lf 1103500667773452336) (lf 6778806307) (lf 6778806307)) (node (lf 3522861) (lf 1044943975268007958) (lf 3522861) (lf 3522861)))) (node (node (node (lf 40134926016521) (lf 3375473) (lf 7969885242734605287460) (lf 40134926016521)) (node (lf 88859811120685952419553286) (lf 112162669559866) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 4899512387) (lf 981890284365807674) (lf 4899512387) (lf 4899512387)) (node (lf 131407411962027) (lf 828753600028393480) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 3288473613) (lf 102263909990440) (lf 1071984266475061296) (lf 3288473613)) (node (lf 8707655931444491223180) (lf 14630158376) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 120410416455883) (lf 1053962172994764872) (lf 120410416455883) (lf 120410416455883)) (node (lf 25233924214) (lf 8781370831999322030092) (lf 25233924214) (lf 25233924214))) (node (node (lf 12416458889) (lf 1035927976698888203) (lf 12416458889) (lf 12416458889)) (node (lf 30239992635415) (lf 819749695953223724) (lf 30239992635415) (lf 30239992635415)) (node (lf 47834326425623) (lf 134705744773128) (lf 47834326425623) (lf 47834326425623)) (node (lf 3326221) (lf 8191246162823429537812) (lf 3326221) (lf 3326221))) (node (node (lf 158333969637406) (lf 126458870685798) (lf 158333969637406) (lf 158333969637406)) (node (lf 34638576148527) (lf 109956934729780) (lf 34638576148527) (lf 34638576148527)) (node (lf 195719848542244) (lf 1103503968992739416) (lf 195719848542244) (lf 195719848542244)) (node (lf 3162431) (lf 7969786158045244817434) (lf 3162431) (lf 3162431)))))) (node (node (node (node (node (lf 90117) (lf 3375425) (lf 1044943975536443418) (lf 90117)) (node (lf 106113677910173) (lf 128657893974122) (lf 106113677910173) (lf 106113677910173)) (node (lf 106115691405495) (lf 15034056756) (lf 106115691405495) (lf 106115691405495)) (node (lf 125909316706469) (lf 5903588682303826657288) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 9740205152083120300038) (lf 3539313) (lf 828759099599880230) (lf 9740205152083120300038)) (node (lf 127005875364007) (lf 900825489059938368) (lf 127005875364007) (lf 127005875364007)) (node (lf 125907571876035) (lf 1008916280176607290) (lf 125907571876035) (lf 125907571876035)) (node (lf 1071986469458493610) (lf 7969741112153366380552) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 3288604689) (lf 5771689995) (lf 891820490707484740) (lf 3288604689)) (node (lf 3288719403) (lf 119858981683240) (lf 3288719403) (lf 3288719403)) (node (lf 120410416439491) (lf 8634112164368642523208) (lf 120410416439491) (lf 120410416439491)) (node (lf 141303956185273) (lf 6494019602851450667020) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 972865490509791368) (lf 900822189384204346) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 11437512780695877238806) (lf 7379535393577343860780) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 103367511432038939215151126) (lf 1103490769752735756) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3293455) (lf 1044957169273520148) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1597573) (lf 3342663) (lf 1044931881311010848) (lf 1597573)) (node (lf 2885984291) (lf 100066027552808) (lf 2885984291) (lf 2885984291)) (node (lf 35738356162593) (lf 1035953265466703924) (lf 35738356162593) (lf 35738356162593)) (node (lf 131407277777123) (lf 7231790284410349322248) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 1206973497100812292) (lf 3416479) (lf 7969885243834116915238) (lf 1206973497100812292)) (node (lf 90068884478223274941366282) (lf 1117002669220626504) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 98531217785703672605851654) (lf 1117015865373425722) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 13503516619794991923246) (lf 972878683709308936) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 10134659219) (lf 900814492534374444) (lf 8781532989073698357310) (lf 10134659219)) (node (lf 16040452267) (lf 1035933474257109032) (lf 16040452267) (lf 16040452267)) (node (lf 1062962225558880396) (lf 125358956118102) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 17248936159) (lf 7969876222341210996748) (lf 17248936159) (lf 17248936159))) (node (node (lf 120409073868947) (lf 123158188318784) (lf 120409073868947) (lf 120409073868947)) (node (lf 7010591510958326464662) (lf 9150485875051465343020) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 120410684874907) (lf 134705744920602) (lf 120410684874907) (lf 120410684874907)) (node (lf 3244321) (lf 828753600967917590) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1409392645) (lf 3490135) (lf 1044943975939096608) (lf 1409392645)) (node (lf 29140078370853) (lf 1026915283510263852) (lf 29140078370853) (lf 29140078370853)) (node (lf 106115557105825) (lf 1008916279908171830) (lf 106115557105825) (lf 106115557105825)) (node (lf 9076870068535266394310) (lf 1044917586049024008) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 253969) (lf 10469408779) (lf 8781541985277836836906) (lf 253969)) (node (lf 8633913991695749628042) (lf 128657491460202) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 5973286983) (lf 123159933616192) (lf 5973286983) (lf 5973286983)) (node (lf 2007267) (lf 8191327221019652587528) (lf 2007267) (lf 2007267))) (node (node (lf 1237015) (lf 109960223064116) (lf 1044957173836922968) (lf 1237015)) (node (lf 106114751783085) (lf 15034171432) (lf 106114751783085) (lf 106114751783085)) (node (lf 14966972615) (lf 1053967671760863332) (lf 14966972615) (lf 14966972615)) (node (lf 17249018049) (lf 6493992585651732906004) (lf 17249018049) (lf 17249018049))) (node (node (lf 846764701413228684) (lf 1026930675263766600) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 1414164371814563866) (lf 1035951071141085228) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 141302345490649) (lf 1103492970520854566) (lf 141302345490649) (lf 141302345490649)) (node (lf 3522857) (lf 127555698081814) (lf 3522857) (lf 3522857)))) (node (node (node (lf 7231862348606289805445) (lf 3408231) (lf 7231916400593078714404) (lf 7231862348606289805445)) (node (lf 125355399856260) (lf 837769596718497846) (lf 125355399856260) (lf 125355399856260)) (node (lf 13356277955) (lf 1117012566570106934) (lf 13356277955) (lf 13356277955)) (node (lf 1925227) (lf 1044923083607244808) (lf 1925227) (lf 1925227))) (node (node (lf 1695883) (lf 126454307283046) (lf 7969876242132420296752) (lf 1695883)) (node (lf 130303739125925) (lf 94563771711528) (lf 130303739125925) (lf 130303739125925)) (node (lf 128107668906121) (lf 1035940077903855688) (lf 128107668906121) (lf 128107668906121)) (node (lf 7986798679) (lf 7969660049559096819724) (lf 7986798679) (lf 7986798679))) (node (node (lf 12416458903) (lf 864791188308672523) (lf 12416458903) (lf 12416458903)) (node (lf 12282388627) (lf 837764092583641132) (lf 12282388627) (lf 12282388627)) (node (lf 679957) (lf 1103466580228128776) (lf 679957) (lf 679957)) (node (lf 3178761) (lf 972878684514615316) (lf 3178761) (lf 3178761))) (node (node (lf 12819112095) (lf 126450683002891) (lf 12819112095) (lf 12819112095)) (node (lf 12685107357) (lf 123157785034804) (lf 12685107357) (lf 12685107357)) (node (lf 15772459235) (lf 16443572408) (lf 15772459235) (lf 15772459235)) (node (lf 3391797) (lf 1044957169407737878) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 548871) (lf 3522881) (lf 7305649331493499338784) (lf 548871)) (node (lf 10805813393) (lf 1053967666190827620) (lf 10805813393) (lf 10805813393)) (node (lf 12953575607) (lf 14630436916) (lf 12953575607) (lf 12953575607)) (node (lf 130307497435301) (lf 828739306377019400) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 900799099506311300) (lf 3506547) (lf 1044931881713664038) (lf 900799099506311300)) (node (lf 1035927981531652230) (lf 123158188490816) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 125907571875973) (lf 123158994042938) (lf 125907571875973) (lf 125907571875973)) (node (lf 15906726093) (lf 6494019600652427411464) (lf 15906726093) (lf 15906726093))) (node (node (lf 10805715085) (lf 125351036780555) (lf 972886383511928902) (lf 10805715085)) (node (lf 3154468903) (lf 900822184887795752) (lf 3154468903) (lf 3154468903)) (node (lf 8043708269824413548682) (lf 15034171596) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 9445854497302812229816) (lf 8781415867995595816972) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 972878685320413320) (lf 123157785665594) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 105015777091751) (lf 8633913990591875072044) (lf 105015777091751) (lf 105015777091751)) (node (lf 8120901719) (lf 1103472078591655956) (lf 8120901719) (lf 8120901719)) (node (lf 3227927) (lf 1044919786011836438) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1204363) (lf 3342667) (lf 127555698163744) (lf 1204363)) (node (lf 11476967587) (lf 14631010344) (lf 11476967587) (lf 11476967587)) (node (lf 1441187619047604256) (lf 981886985562439734) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 131407277777095) (lf 8191020976244990836744) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 95118293082253) (lf 100064618266635) (lf 1071984265803972646) (lf 95118293082253)) (node (lf 129204361732267) (lf 125358017052772) (lf 129204361732267) (lf 129204361732267)) (node (lf 113812943986883) (lf 900825484362317888) (lf 113812943986883) (lf 113812943986883)) (node (lf 16040943791) (lf 7231979435594699227144) (lf 16040943791) (lf 16040943791))) (node (node (lf 10403111059) (lf 123156846174252) (lf 1044953873557159998) (lf 10403111059)) (node (lf 8781505959783715651750) (lf 109956934729768) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 647239) (lf 125359358771286) (lf 647239) (lf 647239)) (node (lf 16577847487) (lf 8781541968785162420236) (lf 16577847487) (lf 16577847487))) (node (node (lf 8043618172539877081226) (lf 1035933476472012864) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 9076653869361651826838) (lf 1035940076024807468) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 120410617757850) (lf 134705744969760) (lf 120410617757850) (lf 120410617757850)) (node (lf 3178789) (lf 1044928582104989718) (lf 3178789) (lf 3178789)))) (node (node (node (lf 4630683653) (lf 3211615) (lf 1044957170078826528) (lf 4630683653)) (node (lf 55528894308389) (lf 100066027552820) (lf 55528894308389) (lf 55528894308389)) (node (lf 141300197630113) (lf 123158994010166) (lf 141300197630113) (lf 141300197630113)) (node (lf 9076870068535266164902) (lf 7305604282303086018568) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 385035) (lf 102265050841099) (lf 882806693846089776) (lf 385035)) (node (lf 24741897609229) (lf 128657894113386) (lf 24741897609229) (lf 24741897609229)) (node (lf 4899512329) (lf 1117012567241195584) (lf 4899512329) (lf 4899512329)) (node (lf 2023635) (lf 5534689831825006821388) (lf 2023635) (lf 2023635))) (node (node (lf 10256777031044682629126) (lf 9060401204) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 97318457409680) (lf 136354072559656) (lf 97318457409680) (lf 97318457409680)) (node (lf 647241) (lf 1035953273654001764) (lf 647241) (lf 647241)) (node (lf 3195139) (lf 828753600833699860) (lf 3195139) (lf 3195139))) (node (node (lf 2214846491) (lf 15034056839) (lf 2214846491) (lf 2214846491)) (node (lf 105016045559963) (lf 8634103141776224976940) (lf 105016045559963) (lf 105016045559963)) (node (lf 123709958062240) (lf 1103478677137915946) (lf 123709958062240) (lf 123709958062240)) (node (lf 3260715) (lf 8191210135125922136086) (lf 3260715) (lf 3260715)))) (node (node (node (lf 319495) (lf 3391851) (lf 1044931881579446308) (lf 319495)) (node (lf 30239321546787) (lf 100066027814966) (lf 30239321546787) (lf 30239321546787)) (node (lf 13624729795) (lf 1117015865104990262) (lf 13624729795) (lf 13624729795)) (node (lf 1630363545429098570) (lf 828752500516749320) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 1433759) (lf 136349911810059) (lf 1044943977012838448) (lf 1433759)) (node (lf 130304007577765) (lf 1035922479140667432) (lf 130304007577765) (lf 130304007577765)) (node (lf 8560262138234951729288) (lf 1026930672914841672) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16712130791) (lf 5903633720499123699724) (lf 16712130791) (lf 16712130791))) (node (node (lf 14564139159) (lf 100061329932299) (lf 14564139159) (lf 14564139159)) (node (lf 169328347856932) (lf 119858310578220) (lf 169328347856932) (lf 169328347856932)) (node (lf 5973254165) (lf 1103475376321282056) (lf 5973254165) (lf 5973254165)) (node (lf 3293449) (lf 1044939577087213588) (lf 3293449) (lf 3293449))) (node (node (lf 14966579355) (lf 125358956118027) (lf 14966579355) (lf 14966579355)) (node (lf 864795044787617948) (lf 105558888153140) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 15504007363) (lf 1103490773510832196) (lf 15504007363) (lf 15504007363)) (node (lf 3359031) (lf 7231844337501482516506) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 286739) (lf 3227973) (lf 6494019613846566944800) (lf 286739)) (node (lf 123705863938193) (lf 1053968763756265483) (lf 123705863938193) (lf 123705863938193)) (node (lf 105015911309471) (lf 125358956118068) (lf 105015911309471) (lf 105015911309471)) (node (lf 9003074083391570215076) (lf 1044912088490803208) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 352267) (lf 3408249) (lf 891813892429758502) (lf 352267)) (node (lf 26940786663433) (lf 1116998271174115392) (lf 26940786663433) (lf 26940786663433)) (node (lf 8412634141899923931268) (lf 123157785264186) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15906480301) (lf 7231916385199915925512) (lf 15906480301) (lf 15906480301))) (node (node (lf 11879587985) (lf 128652189450280) (lf 127556906319946) (lf 11879587985)) (node (lf 7449468967) (lf 123157785034792) (lf 7449468967) (lf 7449468967)) (node (lf 8634058124478159274122) (lf 136354073247864) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 2105533) (lf 7305703363693911605260) (lf 2105533) (lf 2105533))) (node (node (lf 10404224882845061103626) (lf 1116994971229945914) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 135802102669463) (lf 1008911881190506540) (lf 135802102669463) (lf 135802102669463)) (node (lf 136904298930377) (lf 1103490770289606676) (lf 136904298930377) (lf 136904298930377)) (node (lf 3162395) (lf 7305631311597431685142) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1597587) (lf 3260753) (lf 1044939577892519968) (lf 1597587)) (node (lf 12013854883) (lf 136349911810088) (lf 12013854883) (lf 12013854883)) (node (lf 106115691421857) (lf 864791189785149494) (lf 106115691421857) (lf 106115691421857)) (node (lf 128108608413863) (lf 6051207670890045292552) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 112710479093893) (lf 126452897726475) (lf 7305703380186586021930) (lf 112710479093893)) (node (lf 102816082649251) (lf 14631010390) (lf 102816082649251) (lf 102816082649251)) (node (lf 8486430125394151096454) (lf 119860459208768) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 909361) (lf 7969876220142187741192) (lf 909361) (lf 909361))) (node (node (lf 14161240211) (lf 1035922479140667403) (lf 1044953873959813188) (lf 14161240211)) (node (lf 3288719401) (lf 15034056744) (lf 3288719401) (lf 3288719401)) (node (lf 6375989323) (lf 1035953265466703958) (lf 6375989323) (lf 6375989323)) (node (lf 140753999085758) (lf 7010438369321756573716) (lf 140753999085758) (lf 140753999085758))) (node (node (lf 86322065875085) (lf 109956934729735) (lf 86322065875085) (lf 86322065875085)) (node (lf 16711622839) (lf 1026915279752052780) (lf 16711622839) (lf 16711622839)) (node (lf 1576312102153994270) (lf 1103490771363348516) (lf 1576312102153994270) (lf 1576312102153994270)) (node (lf 3162407) (lf 7231916392896497319958) (lf 3162407) (lf 3162407)))) (node (node (node (lf 11074084997) (lf 3342687) (lf 7305658340891777351716) (lf 11074084997)) (node (lf 55528894275589) (lf 13691486260) (lf 55528894275589) (lf 55528894275589)) (node (lf 9445602264933595480224) (lf 123157516828726) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 136904835915977) (lf 6125039683181291503624) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 81605370723245044590002182) (lf 13691486347) (lf 127555698294832) (lf 81605370723245044590002182)) (node (lf 1351104630041640972) (lf 1117018062383415396) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 128106595147973) (lf 1117015865776078912) (lf 128106595147973) (lf 128106595147973)) (node (lf 1728691) (lf 6124985642184786214924) (lf 1728691) (lf 1728691))) (node (node (lf 12282159251) (lf 15033491508) (lf 12282159251) (lf 12282159251)) (node (lf 1466419) (lf 136354475212840) (lf 1466419) (lf 1466419)) (node (lf 712787) (lf 1117019166458445926) (lf 712787) (lf 712787)) (node (lf 3318163) (lf 8781415872393642328084) (lf 3318163) (lf 3318163))) (node (node (lf 2080595991) (lf 136353133191288) (lf 2080595991) (lf 2080595991)) (node (lf 102816351084699) (lf 900819985864507444) (lf 102816351084699) (lf 102816351084699)) (node (lf 1859683) (lf 1103489672657010736) (lf 1859683) (lf 1859683)) (node (lf 3391789) (lf 1044942875756363798) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1368199) (lf 3285391) (lf 127555698196516) (lf 1368199)) (node (lf 88858040197222780681601030) (lf 1035927980323160118) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 15235375299) (lf 9150639002936354357302) (lf 15235375299) (lf 15235375299)) (node (lf 131407546245291) (lf 8191093033839028895752) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 1187857) (lf 100064618266664) (lf 8191327243009885143088) (lf 1187857)) (node (lf 130303739076749) (lf 105557411659816) (lf 130303739076749) (lf 130303739076749)) (node (lf 1486230763019452426) (lf 123159933681736) (lf 1486230763019452426) (lf 1486230763019452426)) (node (lf 16577781943) (lf 8781325796003048243212) (lf 16577781943) (lf 16577781943))) (node (node (lf 12416360585) (lf 1026920779659116598) (lf 12416360585) (lf 12416360585)) (node (lf 1499191) (lf 1116987273641361452) (lf 1499191) (lf 1499191)) (node (lf 52232775720983) (lf 1103490769484300296) (lf 52232775720983) (lf 52232775720983)) (node (lf 3244301) (lf 8781532965983954173972) (lf 3244301) (lf 3244301))) (node (node (lf 1318945) (lf 136354072559627) (lf 1318945) (lf 1318945)) (node (lf 35738356244511) (lf 1035933474257109044) (lf 35738356244511) (lf 35738356244511)) (node (lf 8634112179769926238370) (lf 1103500669249847366) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3440955) (lf 8781415875692177211418) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 1106053) (lf 3211591) (lf 7010555469509138186272) (lf 1106053)) (node (lf 123708011454609) (lf 1117021359509012586) (lf 123708011454609) (lf 123708011454609)) (node (lf 12819292335) (lf 125359358771252) (lf 12819292335) (lf 12819292335)) (node (lf 61029808136231) (lf 6124985639985762959368) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1400971) (lf 3506553) (lf 127555698212902) (lf 1400971)) (node (lf 1333091880732491784) (lf 123158725361736) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 1630279) (lf 1117012566838542394) (lf 1630279) (lf 1630279)) (node (lf 7449960527) (lf 855785093397463048) (lf 7449960527) (lf 7449960527))) (node (node (lf 1812111379) (lf 94567328546860) (lf 127558248497246) (lf 1812111379)) (node (lf 12819243183) (lf 105558888153128) (lf 12819243183) (lf 12819243183)) (node (lf 130305886822541) (lf 136354475901048) (lf 130305886822541) (lf 130305886822541)) (node (lf 140753864851644) (lf 882806691430170636) (lf 140753864851644) (lf 140753864851644))) (node (node (lf 120407060603027) (lf 105562176667712) (lf 120407060603027) (lf 120407060603027)) (node (lf 105015642742935) (lf 918844286689673260) (lf 105015642742935) (lf 105015642742935)) (node (lf 136354476007624) (lf 1103490770423824406) (lf 136354476007624) (lf 136354476007624)) (node (lf 3293467) (lf 6493992586751244533782) (lf 3293467) (lf 3293467)))) (node (node (node (lf 872488965) (lf 3473749) (lf 1044942876427452448) (lf 872488965)) (node (lf 8338730055520019054755) (lf 900814493943660588) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 141300197744817) (lf 8633941017687197483062) (lf 141300197744817) (lf 141300197744817)) (node (lf 135805726941383) (lf 7231799291609604079624) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 7526974222789667537028) (lf 10470121512) (lf 972878685991010346) (lf 7526974222789667537028)) (node (lf 6862972516324592599178) (lf 136349911810134) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1646665) (lf 119859653034048) (lf 1646665) (lf 1646665)) (node (lf 811091) (lf 8191246156226359771144) (lf 811091) (lf 811091))) (node (node (lf 3556941829) (lf 100064618266676) (lf 1044957172628963398) (lf 3556941829)) (node (lf 4362477613) (lf 14630436904) (lf 4362477613) (lf 4362477613)) (node (lf 7449862223) (lf 126458871365734) (lf 7449862223) (lf 7449862223)) (node (lf 2105593) (lf 1044919785877618708) (lf 2105593) (lf 2105593))) (node (node (lf 103914654638221) (lf 119860189790215) (lf 103914654638221) (lf 103914654638221)) (node (lf 34638576115755) (lf 1035947772606201900) (lf 34638576115755) (lf 34638576115755)) (node (lf 15101321375) (lf 1103478676869480486) (lf 15101321375) (lf 15101321375)) (node (lf 3309863) (lf 8781442895090918227990) (lf 3309863) (lf 3309863)))) (node (node (node (lf 13221601413) (lf 3424613) (lf 7969759141945038684196) (lf 13221601413)) (node (lf 125905692565637) (lf 125354795368500) (lf 125905692565637) (lf 125905692565637)) (node (lf 4765294659) (lf 123159933534262) (lf 4765294659) (lf 4765294659)) (node (lf 128108541542600) (lf 7231844327605877866504) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 1433745) (lf 15033663623) (lf 7969849220534656024624) (lf 1433745)) (node (lf 97318390292621) (lf 819749693805658152) (lf 97318390292621) (lf 97318390292621)) (node (lf 128106595147913) (lf 112163608510536) (lf 128106595147913) (lf 128106595147913)) (node (lf 2023543) (lf 7010429357724455305228) (lf 2023543) (lf 2023543))) (node (node (lf 10134659209) (lf 136348502523956) (lf 10134659209) (lf 10134659209)) (node (lf 3557187603) (lf 1053968763756265512) (lf 3557187603) (lf 3557187603)) (node (lf 14698569875) (lf 9150639029324633423974) (lf 14698569875) (lf 14698569875)) (node (lf 3482023) (lf 1044931880505704468) (lf 3482023) (lf 3482023))) (node (node (lf 6375596055) (lf 15033090059) (lf 6375596055) (lf 6375596055)) (node (lf 846779546229620890) (lf 1026920777309929524) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 7181492323) (lf 134705745100848) (lf 7181492323) (lf 7181492323)) (node (lf 3178801) (lf 8781541974282720559126) (lf 3178801) (lf 3178801)))) (node (node (node (lf 9740061023700435124228) (lf 3408241) (lf 1044943976207532068) (lf 9740061023700435124228)) (node (lf 88859811120685952352403462) (lf 119859250954298) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 6778560579) (lf 1008911882130030650) (lf 6778560579) (lf 6778560579)) (node (lf 131407411765419) (lf 7010510420318724866056) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 139277) (lf 105562176487464) (lf 891817192172601406) (lf 139277)) (node (lf 8707709976289488486540) (lf 15032811560) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 129206509478091) (lf 1117012567778066504) (lf 129206509478091) (lf 129206509478091)) (node (lf 206716307161176) (lf 7969732107153134878732) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 14563942537) (lf 1053942377423388726) (lf 14563942537) (lf 14563942537)) (node (lf 34638307581975) (lf 981884785868062764) (lf 34638307581975) (lf 34638307581975)) (node (lf 65427317907527) (lf 1103512759717183496) (lf 65427317907527) (lf 65427317907527)) (node (lf 3162383) (lf 1044943975133790228) (lf 3162383) (lf 3162383))) (node (node (lf 1297071879269629968) (lf 126458870415371) (lf 1297071879269629968) (lf 1297071879269629968)) (node (lf 34638576148511) (lf 119860189790260) (lf 34638576148511) (lf 34638576148511)) (node (lf 1603336999258325028) (lf 134705745428568) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3244351) (lf 891813891624452122) (lf 3244351) (lf 3244351)))))) (node (node (node (node (node (lf 155653) (lf 3408193) (lf 8781541976481743814682) (lf 155653)) (node (lf 123705863954589) (lf 136354475335800) (lf 123705863954589) (lf 123705863954589)) (node (lf 106115691405487) (lf 125358016593972) (lf 106115691405487) (lf 106115691405487)) (node (lf 130307766132933) (lf 6051162634893771505672) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 9731907717) (lf 3359091) (lf 7231916401692590342182) (lf 9731907717)) (node (lf 819750800901554310) (lf 112163072213056) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 125907840311491) (lf 8412616119798322495546) (lf 125907840311491) (lf 125907840311491)) (node (lf 1062978719843958954) (lf 8191102041038283653128) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 270353) (lf 15033491496) (lf 972885284000301124) (lf 270353)) (node (lf 3288719399) (lf 123157516566568) (lf 3288719399) (lf 3288719399)) (node (lf 129206509461699) (lf 9150620998433449492552) (lf 129206509461699) (lf 129206509461699)) (node (lf 136904835801273) (lf 828755799320117260) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 972878685320429716) (lf 112162668757003) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 105015777091763) (lf 981886984891351084) (lf 105015777091763) (lf 105015777091763)) (node (lf 103367511405016791359471638) (lf 1103500665357533196) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3326223) (lf 5903651740395191353366) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1204359) (lf 3162443) (lf 8781442900588476366880) (lf 1204359)) (node (lf 2886000675) (lf 105563585773608) (lf 2886000675) (lf 2886000675)) (node (lf 175926223028272) (lf 1117018059967332404) (lf 175926223028272) (lf 175926223028272)) (node (lf 128108608643271) (lf 7305577260705321746440) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 9887652990688889487364) (lf 3383707) (lf 1044943976341749798) (lf 9887652990688889487364)) (node (lf 90068884532267569981440010) (lf 13691486294) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 98531217821732469624815622) (lf 9150620990736868098106) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16040943847) (lf 999900281473581064) (lf 16040943847) (lf 16040943847))) (node (node (lf 10403094675) (lf 112161729118219) (lf 7969885257028256448574) (lf 10403094675)) (node (lf 12819226791) (lf 1053947873035026472) (lf 12819226791) (lf 12819226791)) (node (lf 129756131000460) (lf 126458467762262) (lf 129756131000460) (lf 129756131000460)) (node (lf 17248936127) (lf 8781532961585907662860) (lf 17248936127) (lf 17248936127))) (node (node (lf 6862900449933387776138) (lf 123158187737099) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 9076653869361651925158) (lf 119860459044908) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 122060489244874) (lf 1103478676466827296) (lf 122060489244874) (lf 122060489244874)) (node (lf 3277089) (lf 7305658333195195957270) (lf 3277089) (lf 3277089)))) (node (node (node (lf 2483134469) (lf 3178841) (lf 8781541979780278698016) (lf 2483134469)) (node (lf 24741763391493) (lf 1035922482765021228) (lf 24741763391493) (lf 24741763391493)) (node (lf 106115288670369) (lf 8486403093894271664182) (lf 106115288670369) (lf 106115288670369)) (node (lf 9076870068535266394278) (lf 5903651732698609958920) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 385041) (lf 10470121524) (lf 1044946175633473578) (lf 385041)) (node (lf 1417261) (lf 136354072854648) (lf 1417261) (lf 1417261)) (node (lf 4899528713) (lf 1026940574693621824) (lf 4899528713) (lf 4899528713)) (node (lf 2007251) (lf 1044953869933281288) (lf 2007251) (lf 2007251))) (node (node (lf 47830836371475) (lf 13691314228) (lf 1071984269159415896) (lf 47830836371475)) (node (lf 106114751766673) (lf 125358956118056) (lf 106114751766673) (lf 106114751766673)) (node (lf 16040714439) (lf 1117018066544164964) (lf 16040714439) (lf 16040714439)) (node (lf 17248821441) (lf 7305649324896429572116) (lf 17248821441) (lf 17248821441))) (node (node (lf 846763051944411276) (lf 1035937874518523976) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1414162721943142426) (lf 1053965469650599980) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 123710025179297) (lf 1103500667102363686) (lf 123710025179297) (lf 123710025179297)) (node (lf 3162411) (lf 1071957876451164182) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1105927) (lf 3424615) (lf 7305703376888051138596) (lf 1105927)) (node (lf 1026915284114751620) (lf 864791194482769974) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 13624713411) (lf 1026943872557416502) (lf 13624713411) (lf 13624713411)) (node (lf 61030076801067) (lf 8781370829800298774536) (lf 61030076801067) (lf 61030076801067))) (node (node (lf 1302663) (lf 128653330300939) (lf 1044942877501194288) (lf 1302663)) (node (lf 103915460059277) (lf 119858310512680) (lf 103915460059277) (lf 103915460059277)) (node (lf 1044953874296258756) (lf 1117004871196672072) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 7986798647) (lf 8191020978444014092300) (lf 7986798647) (lf 7986798647))) (node (node (lf 14563942551) (lf 864791193341919286) (lf 14563942551) (lf 14563942551)) (node (lf 12550824099) (lf 864785690750517292) (lf 12550824099) (lf 12550824099)) (node (lf 5570600981) (lf 1103469878763061256) (lf 5570600981) (lf 5570600981)) (node (lf 3211529) (lf 127555698065428) (lf 3211529) (lf 3211529))) (node (node (lf 14966595743) (lf 126453166162006) (lf 14966595743) (lf 14966595743)) (node (lf 12953559213) (lf 1026922976333217844) (lf 12953559213) (lf 12953559213)) (node (lf 15369789635) (lf 1103490773108179006) (lf 15369789635) (lf 15369789635)) (node (lf 3424565) (lf 1071984264730230806) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 155659) (lf 3547567) (lf 1044925284241145888) (lf 155659)) (node (lf 12953329821) (lf 1053967664244621323) (lf 12953329821) (lf 12953329821)) (node (lf 12953575599) (lf 15033090100) (lf 12953575599) (lf 12953575599)) (node (lf 9003074085041039229124) (lf 7231754255613330292744) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 1138699) (lf 3539315) (lf 8781442903887011250214) (lf 1138699)) (node (lf 8486322024707295297670) (lf 1026926278626541632) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 125907840311429) (lf 1026932877709574202) (lf 125907840311429) (lf 125907840311429)) (node (lf 15906726061) (lf 828755799051681800) (lf 15906726061) (lf 15906726061))) (node (node (lf 11879456909) (lf 126452897726504) (lf 999907981276201030) (lf 11879456909)) (node (lf 4228243499) (lf 112162668757032) (lf 4228243499) (lf 4228243499)) (node (lf 8634004080183119200394) (lf 125358956970084) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 9187586568371679461560) (lf 828759097855049740) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 1269787) (lf 1026922976333217803) (lf 1269787) (lf 1269787)) (node (lf 105015777091735) (lf 918839888643096620) (lf 105015777091735) (lf 105015777091735)) (node (lf 66526426882121) (lf 1103473178103300116) (lf 66526426882121) (lf 66526426882121)) (node (lf 3277079) (lf 6493974572352735019030) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1335435) (lf 3178833) (lf 7231979448788838760480) (lf 1335435)) (node (lf 12013838499) (lf 15033663528) (lf 12013838499) (lf 12013838499)) (node (lf 175926222913568) (lf 1008908583326662710) (lf 175926222913568) (lf 175926222913568)) (node (lf 131407277777063) (lf 1044916486537379848) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 112710479126669) (lf 13691314187) (lf 828759099868315690) (lf 112710479126669)) (node (lf 102815948431523) (lf 126457528680550) (lf 102815948431523) (lf 102815948431523)) (node (lf 127007083520195) (lf 981894682815037504) (lf 127007083520195) (lf 127007083520195)) (node (lf 16040911055) (lf 7305766411889671651336) (lf 16040911055) (lf 16040911055))) (node (node (lf 12013723795) (lf 1026915279751708679) (lf 8781623061066245931070) (lf 12013723795)) (node (lf 1450033) (lf 119860189790248) (lf 1450033) (lf 1450033)) (node (lf 778319) (lf 126458870415446) (lf 778319) (lf 778319)) (node (lf 16577716415) (lf 1044953870201716748) (lf 16577716415) (lf 16577716415))) (node (node (lf 88521223397525) (lf 1035933474257109003) (lf 88521223397525) (lf 88521223397525)) (node (lf 9076653868811560468630) (lf 1117004869317623852) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1826911) (lf 1103473179177041956) (lf 1826911) (lf 1826911)) (node (lf 3195173) (lf 8781415873493153955862) (lf 3195173) (lf 3195173)))) (node (node (node (lf 4630814725) (lf 3244383) (lf 8781650066171335786528) (lf 4630814725)) (node (lf 55528088969221) (lf 102265050841140) (lf 55528088969221) (lf 55528088969221)) (node (lf 7121298999747529801888) (lf 1035940076695896118) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 9076870067985174806694) (lf 7453178234893030866952) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 385055) (lf 105563585773579) (lf 891813893100847152) (lf 385055)) (node (lf 26941055082509) (lf 136354475507832) (lf 26941055082509) (lf 26941055082509)) (node (lf 48933166948361) (lf 1026943873228505152) (lf 48933166948361) (lf 48933166948361)) (node (lf 2023603) (lf 5682263784414951669772) (lf 2023603) (lf 2023603))) (node (node (lf 10256777044238822162438) (lf 9328836660) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 864788446912544912) (lf 125359358771240) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 598033) (lf 1053967672163516516) (lf 598033) (lf 598033)) (node (lf 3227907) (lf 7305658332095684329492) (lf 3227907) (lf 3227907))) (node (node (lf 2214846487) (lf 125358016593931) (lf 2214846487) (lf 2214846487)) (node (lf 105015911276715) (lf 9150611975841031946284) (lf 105015911276715) (lf 105015911276715)) (node (lf 1153045214564909216) (lf 134705745051690) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3309867) (lf 1044939577221431318) (lf 3309867) (lf 3309867)))) (node (node (node (lf 581639) (lf 3441003) (lf 882806693040783396) (lf 581639)) (node (lf 56628003282983) (lf 119858982518838) (lf 56628003282983) (lf 56628003282983)) (node (lf 14161600707) (lf 8486529194683838267446) (lf 14161600707) (lf 14161600707)) (node (lf 1630363545429098538) (lf 7231862342004387381256) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 1695903) (lf 136349911965816) (lf 8781541988576371720240) (lf 1695903)) (node (lf 103915728511117) (lf 1053936877918584872) (lf 103915728511117) (lf 103915728511117)) (node (lf 1044953874296258696) (lf 1035937872303800392) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 16712130743) (lf 6493929530858903093260) (lf 16712130743) (lf 16712130743))) (node (node (lf 10805747849) (lf 123157516566535) (lf 10805747849) (lf 10805747849)) (node (lf 169328347856916) (lf 123156845461548) (lf 169328347856916) (lf 169328347856916)) (node (lf 565269) (lf 1103478674856214536) (lf 565269) (lf 565269)) (node (lf 3326217) (lf 8781505944386189901844) (lf 3326217) (lf 3326217))) (node (node (lf 12819095703) (lf 125358956437604) (lf 12819095703) (lf 12819095703)) (node (lf 1564735) (lf 119859652853812) (lf 1564735) (lf 1564735)) (node (lf 15504007331) (lf 1103500669115629636) (lf 15504007331) (lf 15504007331)) (node (lf 3522871) (lf 7305631313796454940698) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 548883) (lf 3293509) (lf 7305676353091263610912) (lf 548883)) (node (lf 123708011454621) (lf 1117019160485757030) (lf 123708011454621) (lf 123708011454621)) (node (lf 12819325111) (lf 126458467762228) (lf 12819325111) (lf 12819325111)) (node (lf 9003074085041038983332) (lf 5534689829625983565832) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 614411) (lf 3424633) (lf 909828290939273254) (lf 614411)) (node (lf 26940786647049) (lf 112163609083976) (lf 26940786647049) (lf 26940786647049)) (node (lf 1026930679425286276) (lf 123159933567034) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1067481769849749676) (lf 7305703361494888349704) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 792721505079361672) (lf 136348502523944) (lf 999917876880851032) (lf 792721505079361672)) (node (lf 7449600047) (lf 1026922976333217832) (lf 7449600047) (lf 7449600047)) (node (lf 130305886871749) (lf 125359359623268) (lf 130305886871749) (lf 130305886871749)) (node (lf 2007277) (lf 7969786150348663422988) (lf 2007277) (lf 2007277))) (node (node (lf 102815008792731) (lf 900825487650652224) (lf 102815008792731) (lf 102815008792731)) (node (lf 105015642841255) (lf 8412580083304722071596) (lf 105015642841255) (lf 105015642841255)) (node (lf 15101272265) (lf 1103500665894404116) (lf 15101272265) (lf 15101272265)) (node (lf 3195163) (lf 1044923084546768918) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1597603) (lf 3342673) (lf 7305793446681575456800) (lf 1597603)) (node (lf 15235080355) (lf 94568469397548) (lf 15235080355) (lf 15235080355)) (node (lf 106115691389105) (lf 981890284097372214) (lf 106115691389105) (lf 106115691389105)) (node (lf 131407143526599) (lf 6124994647185017716744) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 112711552835717) (lf 136348502523915) (lf 7969786166841337839658) (lf 112711552835717)) (node (lf 129204361715875) (lf 15033663574) (lf 129204361715875) (lf 129204361715875)) (node (lf 1035937878814244998) (lf 123158994092096) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 24696963120) (lf 1044942874816839688) (lf 24696963120) (lf 24696963120))) (node (node (lf 7748434236364146507923) (lf 1053936877918584843) (lf 1044946177512521798) (lf 7748434236364146507923)) (node (lf 4362477615) (lf 125358016593960) (lf 4362477615) (lf 4362477615)) (node (lf 7449731147) (lf 1117018059967332438) (lf 7449731147) (lf 7449731147)) (node (lf 140753998954686) (lf 7305586274501646270484) (lf 140753998954686) (lf 140753998954686))) (node (node (lf 103914386186389) (lf 109960223178824) (lf 103914386186389) (lf 103914386186389)) (node (lf 16711688377) (lf 1116987273641639980) (lf 16711688377) (lf 16711688377)) (node (lf 123710025195727) (lf 1103500666968145956) (lf 123710025195727) (lf 123710025195727)) (node (lf 3211559) (lf 7305703369191469744150) (lf 3211559) (lf 3211559)))) (node (node (node (lf 13221568645) (lf 3514795) (lf 7969741127546529169444) (lf 13221568645)) (node (lf 88253503491431971867082756) (lf 10469687348) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 9445602264933327044768) (lf 1026920777310191670) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 136904835899593) (lf 6493974564656153624584) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 1187979) (lf 10470088790) (lf 1071957878195994672) (lf 1187979)) (node (lf 1351106279510409228) (lf 1117019161895043174) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 110514274869385) (lf 8634103152771341254720) (lf 110514274869385) (lf 110514274869385)) (node (lf 1108019663920054450) (lf 6272559594774731063308) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 100615985488019) (lf 125351036878855) (lf 100615985488019) (lf 100615985488019)) (node (lf 3691421747) (lf 1035953265466703912) (lf 3691421747) (lf 3691421747)) (node (lf 679955) (lf 1117021365481701482) (lf 679955) (lf 679955)) (node (lf 3326211) (lf 7010555462912068419604) (lf 3326211) (lf 3326211))) (node (node (lf 4228112411) (lf 14630838358) (lf 4228112411) (lf 4228112411)) (node (lf 855787295844221098) (lf 100061329932340) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 6913040483) (lf 1103490772168654896) (lf 6913040483) (lf 6913040483)) (node (lf 3440941) (lf 8781532967083465801750) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1630343) (lf 3309935) (lf 7305766427282834440228) (lf 1630343)) (node (lf 88859811084653856798556166) (lf 1053942378832674870) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8338874188302428700867) (lf 7379562422871689527354) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 130307900137643) (lf 1044925282630533128) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 1140957193) (lf 100059182333963) (lf 1044953872617635888) (lf 1140957193)) (node (lf 6936768500368374268044) (lf 13690634280) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 12175328513094792527882) (lf 1026940575230492744) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 2039929) (lf 6493974566855176880140) (lf 2039929) (lf 2039929))) (node (node (lf 14563844233) (lf 1026920777309929483) (lf 14563844233) (lf 14563844233)) (node (lf 34638307680295) (lf 7084369473998944649260) (lf 34638307680295) (lf 34638307680295)) (node (lf 48934106488855) (lf 1103492968507588616) (lf 48934106488855) (lf 48934106488855)) (node (lf 3260685) (lf 7453376399873705295892) (lf 3260685) (lf 3260685))) (node (node (lf 1297071879269629968) (lf 136354072715384) (lf 1297071879269629968) (lf 1297071879269629968)) (node (lf 35738356211759) (lf 1116998268757737524) (lf 35738356211759) (lf 35738356211759)) (node (lf 1876069) (lf 134705745281094) (lf 1876069) (lf 1876069)) (node (lf 3473723) (lf 7231916395095520575514) (lf 3473723) (lf 3473723))))) (node (node (node (node (lf 1138821) (lf 3227975) (lf 7231916398394055458848) (lf 1138821)) (node (lf 8265006124671624773776) (lf 1117021359777448042) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 12819292319) (lf 126458870415412) (lf 12819292319) (lf 12819292319)) (node (lf 13208400242012121219142) (lf 6493920521460625080328) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 1663115) (lf 3539321) (lf 1071957877524906022) (lf 1663115)) (node (lf 1400875) (lf 1026930676673052744) (lf 1400875) (lf 1400875)) (node (lf 47834058006599) (lf 1026943872825851962) (lf 47834058006599) (lf 47834058006599)) (node (lf 7449960495) (lf 882806691161735176) (lf 7449960495) (lf 7449960495))) (node (node (lf 3422724115) (lf 819749693805658123) (lf 130857454469230) (lf 3422724115)) (node (lf 16040468655) (lf 119859652853800) (lf 16040468655) (lf 16040468655)) (node (lf 129756131049668) (lf 1117019165116268646) (lf 129756131049668) (lf 129756131049668)) (node (lf 17249001711) (lf 891813890684928012) (lf 17249001711) (lf 17249001711))) (node (node (lf 120409073885339) (lf 105558888153099) (lf 120409073885339) (lf 120409073885339)) (node (lf 135802505322663) (lf 900814489246040108) (lf 135802505322663) (lf 135802505322663)) (node (lf 122610245066955) (lf 1103500666028621846) (lf 122610245066955) (lf 122610245066955)) (node (lf 3326235) (lf 7305649325995941199894) (lf 3326235) (lf 3326235)))) (node (node (node (lf 1409359877) (lf 3490133) (lf 8781532972581023940640) (lf 1409359877)) (node (lf 1351717) (lf 112161730035756) (lf 1351717) (lf 1351717)) (node (lf 141300197744801) (lf 918844287360761910) (lf 141300197744801) (lf 141300197744801)) (node (lf 135805726941351) (lf 7305586267904576503816) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 7527046280383705464964) (lf 94568469331979) (lf 127555698245674) (lf 7527046280383705464964)) (node (lf 8633859947400709554314) (lf 15034171548) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 4899528773) (lf 123158187917376) (lf 4899528773) (lf 4899528773)) (node (lf 811059) (lf 1044943974328483848) (lf 811059) (lf 811059))) (node (node (lf 10537312403) (lf 102263909990452) (lf 8781650087062056714310) (lf 10537312403)) (node (lf 4362477609) (lf 15033090088) (lf 4362477609) (lf 4362477609)) (node (lf 13893198023) (lf 128657894621290) (lf 13893198023) (lf 13893198023)) (node (lf 2105569) (lf 7231844334202947633172) (lf 2105569) (lf 2105569))) (node (node (lf 103914386137229) (lf 119860190306376) (lf 103914386137229) (lf 103914386137229)) (node (lf 34638576050203) (lf 1053962171115716652) (lf 34638576050203) (lf 34638576050203)) (node (lf 14967070927) (lf 134702523793446) (lf 14967070927) (lf 14967070927)) (node (lf 3326247) (lf 855785094336987158) (lf 3326247) (lf 3326247)))) (node (node (node (lf 11074183301) (lf 3457381) (lf 1044928583044513828) (lf 11074183301)) (node (lf 94569074278532) (lf 126454307012660) (lf 94569074278532) (lf 94569074278532)) (node (lf 5033730115) (lf 1026940574022533174) (lf 5033730115) (lf 5033730115)) (node (lf 1117020816129425608) (lf 7305631303900850290696) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 1695889) (lf 15033663499) (lf 1044939578966261808) (lf 1695889)) (node (lf 130304007577771) (lf 837764092583575592) (lf 130304007577771) (lf 130304007577771)) (node (lf 128107668906181) (lf 119860459274312) (lf 128107668906181) (lf 128107668906181)) (node (lf 8121147495) (lf 7231790286609372577804) (lf 8121147495) (lf 8121147495))) (node (node (lf 12416376981) (lf 136348770959412) (lf 12416376981) (lf 12416376981)) (node (lf 3959873587) (lf 1117019159478976552) (lf 3959873587) (lf 3959873587)) (node (lf 119860928987282) (lf 1103458883646619656) (lf 119860928987282) (lf 119860928987282)) (node (lf 3514795) (lf 8781442893991406600212) (lf 3514795) (lf 3514795))) (node (node (lf 6375858207) (lf 15033524310) (lf 6375858207) (lf 6375858207)) (node (lf 855786745484361882) (lf 1116992771199516724) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 7181459523) (lf 1103512762401538096) (lf 7181459523) (lf 7181459523)) (node (lf 3211569) (lf 1044946174291296278) (lf 3211569) (lf 3211569)))) (node (node (node (lf 9740205138888510980100) (lf 3441009) (lf 1044953871812329508) (lf 9740205138888510980100)) (node (lf 100617059360931) (lf 123157785837626) (lf 100617059360931) (lf 100617059360931)) (node (lf 6778593349) (lf 918844287629197370) (lf 6778593349) (lf 6778593349)) (node (lf 129207851638955) (lf 7231871349203642138632) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 2214731785) (lf 109960223064104) (lf 972881985465417790) (lf 2214731785)) (node (lf 8707709974640019669132) (lf 125351036878888) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 120410282221763) (lf 1026943873765376072) (lf 120410282221763) (lf 120410282221763)) (node (lf 25233924184) (lf 1044925282898968588) (lf 25233924184) (lf 25233924184))) (node (node (lf 14564139169) (lf 1053942377691824182) (lf 14564139169) (lf 14564139169)) (node (lf 65424633159703) (lf 1008906383632285740) (lf 65424633159703) (lf 65424633159703)) (node (lf 52232641372183) (lf 1103463281961631756) (lf 52232641372183) (lf 52232641372183)) (node (lf 3211535) (lf 8781541973183208931348) (lf 3211535) (lf 3211535))) (node (node (lf 1297071879269629968) (lf 128657893703687) (lf 1297071879269629968) (lf 1297071879269629968)) (node (lf 96111964126363120197550110) (lf 123158724673588) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 195719848296484) (lf 1103512765085892696) (lf 195719848296484) (lf 195719848296484)) (node (lf 3277119) (lf 127555698114586) (lf 3277119) (lf 3277119)))))) (node (node (node (node (node (lf 286725) (lf 3440961) (lf 1044953871141240858) (lf 286725)) (node (lf 12953329823) (lf 1035953267681312868) (lf 12953329823) (lf 12953329823)) (node (lf 106115691405471) (lf 126457528238132) (lf 106115691405471) (lf 106115691405471)) (node (lf 130307766132901) (lf 6124949611188743929864) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 13490004101) (lf 3391859) (lf 7305703377987562766374) (lf 13490004101)) (node (lf 1035923583015338118) (lf 105563585953856) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 125907840344261) (lf 9150485882748046737466) (lf 125907840344261) (lf 125907840344261)) (node (lf 1071985919098699946) (lf 1044926382142177288) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 401425) (lf 125351036780551) (lf 127556503666756) (lf 401425)) (node (lf 4228259887) (lf 1026920777309929512) (lf 4228259887) (lf 4228259887)) (node (lf 129207314800843) (lf 14631403606) (lf 129207314800843) (lf 129207314800843)) (node (lf 9445854497302812360920) (lf 7969759128750899150860) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 972878684649324680) (lf 112162669420602) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 101717107957927) (lf 1008908582655574060) (lf 101717107957927) (lf 101717107957927)) (node (lf 1777753) (lf 134705744805900) (lf 1777753) (lf 1777753)) (node (lf 3162391) (lf 7010456384819777716246) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1335431) (lf 3195211) (lf 891813892027105312) (lf 1335431)) (node (lf 6644097059) (lf 109961632350248) (lf 6644097059) (lf 6644097059)) (node (lf 175926223028256) (lf 1117019159478976564) (lf 175926223028256) (lf 175926223028256)) (node (lf 128108608643239) (lf 7453151213295266594824) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 1206988890464952330) (lf 10470088715) (lf 8191327237512327004198) (lf 1206988890464952330)) (node (lf 96218878664867) (lf 14631403676) (lf 96218878664867) (lf 96218878664867)) (node (lf 98531217821735768226848774) (lf 9150639005135377612858) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 131407411994831) (lf 127555697967112) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 12013707411) (lf 119858310512651) (lf 1044943977952362558) (lf 12013707411)) (node (lf 16040452263) (lf 1116998268757737512) (lf 16040452263) (lf 16040452263)) (node (lf 1695823) (lf 128657491050582) (lf 1695823) (lf 1695823)) (node (lf 17248805055) (lf 7969885229540465754124) (lf 17248805055) (lf 17248805055))) (node (node (lf 8043492070650799079562) (lf 1026926277217255488) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 9076653869361651925142) (lf 123158993928236) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 122060489244826) (lf 1103490771094913056) (lf 122060489244826) (lf 122060489244826)) (node (lf 3293473) (lf 1044926383081701398) (lf 3293473) (lf 3293473)))) (node (node (node (lf 4630618117) (lf 3277145) (lf 1044953871543894048) (lf 4630618117)) (node (lf 55528357437477) (lf 1053936881274535980) (lf 55528357437477) (lf 55528357437477)) (node (lf 141300197695665) (lf 112162400550966) (lf 141300197695665) (lf 141300197695665)) (node (lf 8781695141208057757862) (lf 828747002958528520) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 647185) (lf 100066027552775) (lf 1044953872214982698) (lf 647185)) (node (lf 26941055131685) (lf 125359359230052) (lf 26941055131685) (lf 26941055131685)) (node (lf 48933166964745) (lf 1035947773948379200) (lf 48933166964745) (lf 48933166964745)) (node (lf 2007219) (lf 8781623031379431981064) (lf 2007219) (lf 2007219))) (node (node (lf 47832447049751) (lf 13690634251) (lf 47832447049751) (lf 47832447049751)) (node (lf 864788446912544912) (lf 126458467762216) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 16040845519) (lf 1117019166055792742) (lf 16040845519) (lf 16040845519)) (node (lf 3162371) (lf 1044925283435839508) (lf 3162371) (lf 3162371))) (node (node (lf 846764701413179532) (lf 1117002667811340360) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 11584834533905444192282) (lf 1117015864433901612) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 141302345441441) (lf 134705745018918) (lf 141302345441441) (lf 141302345441441)) (node (lf 3195179) (lf 7231979443291280621590) (lf 3195179) (lf 3195179)))) (node (node (node (lf 73735) (lf 3457383) (lf 7969786163542802956324) (lf 73735)) (node (lf 125355869642884) (lf 900819991501799478) (lf 125355869642884) (lf 125355869642884)) (node (lf 14161584323) (lf 1035951071812173878) (lf 14161584323) (lf 14161584323)) (node (lf 61030076604459) (lf 6125057697579801018376) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1433735) (lf 136349911810055) (lf 8781532981377116962864) (lf 1433735)) (node (lf 103915728511141) (lf 123156845396008) (lf 103915728511141) (lf 103915728511141)) (node (lf 972888033719779464) (lf 119860189904968) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 7986667575) (lf 1044916486805815308) (lf 7986667575) (lf 7986667575))) (node (node (lf 12416376969) (lf 900819990092513334) (lf 12416376969) (lf 12416376969)) (node (lf 12550824083) (lf 900814488306352172) (lf 12550824083) (lf 12550824083)) (node (lf 729157) (lf 1103472077786349576) (lf 729157) (lf 729157)) (node (lf 3227913) (lf 7305766418486741418004) (lf 3227913) (lf 3227913))) (node (node (lf 10671579287) (lf 136348502523990) (lf 10671579287) (lf 10671579287)) (node (lf 12953559197) (lf 1035930175722176564) (lf 12953559197) (lf 12953559197)) (node (lf 15369789603) (lf 1103500668712976446) (lf 15369789603) (lf 15369789603)) (node (lf 3473717) (lf 6493974574551758274586) (lf 3473717) (lf 3473717))))) (node (node (node (node (lf 286731) (lf 3178821) (lf 828753601639006240) (lf 286731)) (node (lf 15100813469) (lf 1117018060974129252) (lf 15100813469) (lf 15100813469)) (node (lf 12953575583) (lf 125351037157428) (lf 12953575583) (lf 12953575583)) (node (lf 9003074085041039229092) (lf 7305541231908302716936) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 106507) (lf 3252619) (lf 855785095410728998) (lf 106507)) (node (lf 26940786663461) (lf 1035933477881299008) (lf 26940786663461) (lf 26940786663461)) (node (lf 1026932878649893058) (lf 1053954475473846330) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 15906676941) (lf 7231889363602151653384) (lf 15906676941) (lf 15906676941))) (node (node (lf 10805715081) (lf 126453166161960) (lf 127556637884486) (lf 10805715081)) (node (lf 7449468971) (lf 102260353220648) (lf 7449468971) (lf 7449468971)) (node (lf 8634058124478226456714) (lf 126458468597862) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 2105589) (lf 7010555458514021908492) (lf 2105589) (lf 2105589))) (node (node (lf 10404224882845061103626) (lf 1035930175722176523) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 101717107859607) (lf 864785692227010604) (lf 101717107859607) (lf 101717107859607)) (node (lf 8120901705) (lf 1103478675661520916) (lf 8120901705) (lf 8120901705)) (node (lf 3293463) (lf 828750302432985110) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1597579) (lf 3211601) (lf 7305766425083811184672) (lf 1597579)) (node (lf 15235063971) (lf 125354795368488) (lf 15235063971) (lf 15235063971)) (node (lf 106115691421881) (lf 8412553067204515938358) (lf 106115691421881) (lf 106115691421881)) (node (lf 135805324288199) (lf 8781316786604770230280) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 112711552868493) (lf 9060401163) (lf 7010555475006696325162) (lf 112711552868493)) (node (lf 129204227498147) (lf 128656551936106) (lf 129204227498147) (lf 129204227498147)) (node (lf 127007486189767) (lf 1008916280579260480) (lf 127007486189767) (lf 127007486189767)) (node (lf 16040911023) (lf 7969849198544423469064) (lf 16040911023) (lf 16040911023))) (node (node (lf 14161207443) (lf 1026915279751708683) (lf 7969885260326791331908) (lf 14161207443)) (node (lf 26941189365801) (lf 123158724673576) (lf 26941189365801) (lf 26941189365801)) (node (lf 909391) (lf 128657893703766) (lf 909391) (lf 909391)) (node (lf 16040845503) (lf 1044957168736649228) (lf 16040845503) (lf 16040845503))) (node (node (lf 88521223397517) (lf 1116998269764829248) (lf 88521223397517) (lf 88521223397517)) (node (lf 12953526455) (lf 119858310856748) (lf 12953526455) (lf 12953526455)) (node (lf 1576312102153994270) (lf 1103478676735262756) (lf 1576312102153994270) (lf 1576312102153994270)) (node (lf 3227941) (lf 828759098526138390) (lf 3227941) (lf 3227941)))) (node (node (node (lf 9463472261) (lf 3277151) (lf 6494001601647080685604) (lf 9463472261)) (node (lf 29140078338053) (lf 105563585773620) (lf 29140078338053) (lf 29140078338053)) (node (lf 9445602264933595545776) (lf 1053954475205410870) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 136904835916005) (lf 7969687068957837836296) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 647199) (lf 109961632866376) (lf 909828291610361904) (lf 647199)) (node (lf 1351106279510458404) (lf 1035953269090599012) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 5973286921) (lf 1035951072483262528) (lf 5973286921) (lf 5973286921)) (node (lf 1859795) (lf 5903624713299868942348) (lf 1859795) (lf 1859795))) (node (node (lf 10256777044239291965446) (lf 14630158347) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 105564995960976) (lf 126458870415400) (lf 105564995960976) (lf 105564995960976)) (node (lf 184723188547600) (lf 1117018066946818148) (lf 184723188547600) (lf 184723188547600)) (node (lf 3285391) (lf 6494019607249497178132) (lf 3285391) (lf 3285391))) (node (node (lf 4228128799) (lf 126457528238091) (lf 4228128799) (lf 4228128799)) (node (lf 105015911276699) (lf 9150620983040286703660) (lf 105015911276699) (lf 105015911276699)) (node (lf 140752589668512) (lf 134702523875376) (lf 140752589668512) (lf 140752589668512)) (node (lf 3326251) (lf 8781505945485701529622) (lf 3326251) (lf 3326251)))) (node (node (node (lf 1122439) (lf 3457387) (lf 891813892295540772) (lf 1122439)) (node (lf 56628540153895) (lf 123157517402166) (lf 56628540153895) (lf 56628540153895)) (node (lf 15235342531) (lf 8634112154473037873206) (lf 15235342531) (lf 15235342531)) (node (lf 1630363545428901930) (lf 7305649318299359805448) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 1695919) (lf 94567060045864) (lf 7969903263730184568880) (lf 1695919)) (node (lf 130304007577741) (lf 1116987273641295912) (lf 130304007577741) (lf 130304007577741)) (node (lf 1044953874296242312) (lf 1053952271081717832) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 2023655) (lf 7305586270103599759372) (lf 2023655) (lf 2023655))) (node (node (lf 12416458901) (lf 123157517230134) (lf 12416458901) (lf 12416458901)) (node (lf 1387137825643986964) (lf 1026915279751774252) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1531272257321074708) (lf 134702523547656) (lf 1531272257321074708) (lf 1531272257321074708)) (node (lf 3178765) (lf 7305793440084505690132) (lf 3178765) (lf 3178765))) (node (node (lf 14966579351) (lf 126458467762187) (lf 14966579351) (lf 14966579351)) (node (lf 35738356244535) (lf 123158187737140) (lf 35738356244535) (lf 35738356244535)) (node (lf 15772442819) (lf 134705745264708) (lf 15772442819) (lf 15772442819)) (node (lf 3359035) (lf 8781370839695903424538) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 548899) (lf 3342661) (lf 8781415878990712094752) (lf 548899)) (node (lf 15100813457) (lf 1117019159478976523) (lf 15100813457) (lf 15100813457)) (node (lf 12819325103) (lf 128657491050548) (lf 12819325103) (lf 12819325103)) (node (lf 1892455) (lf 5903624711100845686792) (lf 1892455) (lf 1892455))) (node (node (lf 1155211) (lf 3449251) (lf 972878685722574886) (lf 1155211)) (node (lf 1333091880732508196) (lf 109961632464968) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 1026932878448541828) (lf 1026940574290968634) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1957999) (lf 7969786148149640167432) (lf 1957999) (lf 1957999))) (node (node (lf 1204243) (lf 136348770959400) (lf 127557845844056) (lf 1204243)) (node (lf 11879702699) (lf 1035930175722176552) (lf 11879702699) (lf 11879702699)) (node (lf 112713566560397) (lf 126458871251046) (lf 112713566560397) (lf 112713566560397)) (node (lf 2007229) (lf 1044931879968833548) (lf 2007229) (lf 2007229))) (node (node (lf 120407194837147) (lf 900825483422728203) (lf 120407194837147) (lf 120407194837147)) (node (lf 105015642841239) (lf 8633941012189639344172) (lf 105015642841239) (lf 105015642841239)) (node (lf 16711950553) (lf 134705744871444) (lf 16711950553) (lf 16711950553)) (node (lf 3244315) (lf 8781370837496880168982) (lf 3244315) (lf 3244315)))) (node (node (node (lf 7158066364012550996100) (lf 3375445) (lf 7969876233336327274528) (lf 7158066364012550996100)) (node (lf 12013887651) (lf 819749700650844204) (lf 12013887651) (lf 12013887651)) (node (lf 106115691389089) (lf 1008911881861595190) (lf 106115691389089) (lf 106115691389089)) (node (lf 131407143526567) (lf 6493929528659879837704) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 112711552966797) (lf 10470088744) (lf 1044931881982099498) (lf 112711552966797)) (node (lf 129205167055019) (lf 125354795368534) (lf 129205167055019) (lf 129205167055019)) (node (lf 1035941177416278150) (lf 1026932878112227392) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 974947) (lf 7453376393276635529224) (lf 974947) (lf 974947))) (node (node (lf 1220629) (lf 1116987274648551468) (lf 1044953874094030918) (lf 1220629)) (node (lf 35737416605737) (lf 128656551526440) (lf 35737416605737) (lf 35737416605737)) (node (lf 6375989319) (lf 1117019159478976598) (lf 6375989319) (lf 6375989319)) (node (lf 140753462083774) (lf 1044917586854330388) (lf 140753462083774) (lf 140753462083774))) (node (node (lf 103914386186381) (lf 109956934729739) (lf 103914386186381) (lf 103914386186381)) (node (lf 136352328261814) (lf 123159933452332) (lf 136352328261814) (lf 136352328261814)) (node (lf 15101321435) (lf 134705745002532) (lf 15101321435) (lf 15101321435)) (node (lf 3227943) (lf 7969786155846221561878) (lf 3227943) (lf 3227943)))) (node (node (node (lf 10000375941) (lf 3375461) (lf 8191102056431446442020) (lf 10000375941)) (node (lf 88255274378863047984037892) (lf 14631010356) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 9445602263833815416992) (lf 1035927976699150390) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 1117020816129425608) (lf 828750301493461000) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 1187975) (lf 14631010315) (lf 7231979457584931782704) (lf 1187975)) (node (lf 97318390292645) (lf 1117021360918298730) (lf 97318390292645) (lf 97318390292645)) (node (lf 128107668906183) (lf 9150620994035402981440) (lf 128107668906183) (lf 128107668906183)) (node (lf 2040053) (lf 6493920523659648335884) (lf 2040053) (lf 2040053))) (node (node (lf 819742003734659206) (lf 125351036878859) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 3959857203) (lf 1053967664244621352) (lf 3959857203) (lf 3959857203)) (node (lf 5839151123) (lf 9150621013826612281444) (lf 5839151123) (lf 5839151123)) (node (lf 3350935) (lf 7231916391796985692180) (lf 3350935) (lf 3350935))) (node (node (lf 6375596059) (lf 14630871126) (lf 6375596059) (lf 6375596059)) (node (lf 855787295844221082) (lf 119858981683252) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 7181475939) (lf 1103492971191943216) (lf 7181475939) (lf 7181475939)) (node (lf 3457325) (lf 7969885235038023893014) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1122313) (lf 3342703) (lf 1044942876695887908) (lf 1122313)) (node (lf 88859811120682653817520134) (lf 900822190525055034) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1613893) (lf 918839889582620730) (lf 1613893) (lf 1613893)) (node (lf 131407411962059) (lf 6494001586253917896712) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 2214731789) (lf 102263641554984) (lf 8781623053369664536624) (lf 2214731789)) (node (lf 8707709976289488486564) (lf 5771788328) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 113813212455107) (lf 1035947774485250120) (lf 113813212455107) (lf 113813212455107)) (node (lf 206716307161176) (lf 7305631306099873546252) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 14564139157) (lf 1035927978913873974) (lf 14564139157) (lf 14564139157)) (node (lf 34638307680279) (lf 918834391084875820) (lf 34638307680279) (lf 34638307680279)) (node (lf 52232641470535) (lf 1103500665089097736) (lf 52232641470535) (lf 52232641470535)) (node (lf 3293453) (lf 7969885233938512265236) (lf 3293453) (lf 3293453))) (node (node (lf 158331889238032) (lf 125359359058020) (lf 158331889238032) (lf 158331889238032)) (node (lf 35738356211743) (lf 112163608395828) (lf 35738356211743) (lf 35738356211743)) (node (lf 195719848542276) (lf 134705745313866) (lf 195719848542276) (lf 195719848542276)) (node (lf 3522875) (lf 7305703371390492999706) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 1204357) (lf 3260743) (lf 7305703374689027883040) (lf 1204357)) (node (lf 1335331) (lf 94568469332008) (lf 1335331) (lf 1335331)) (node (lf 7084410014100092207262) (lf 128657893703732) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 13208400242012121219110) (lf 828743704423596040) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 1155085) (lf 3187075) (lf 1044939578295173158) (lf 1155085)) (node (lf 58827831877675) (lf 1035937875927810120) (lf 58827831877675) (lf 58827831877675)) (node (lf 56630687899719) (lf 1035951072080609338) (lf 56630687899719) (lf 56630687899719)) (node (lf 7449927759) (lf 891813890416492552) (lf 7449927759) (lf 7449927759))) (node (node (lf 5570207763) (lf 837764092583575563) (lf 7305793463174249873470) (lf 5570207763)) (node (lf 11745452199) (lf 123158187737128) (lf 11745452199) (lf 11745452199)) (node (lf 112713499443340) (lf 1117021364139524202) (lf 112713499443340) (lf 112713499443340)) (node (lf 17249001695) (lf 972878683977744396) (lf 17249001695) (lf 17249001695))) (node (node (lf 102815008776339) (lf 119859653435456) (lf 102815008776339) (lf 102815008776339)) (node (lf 135802505322647) (lf 981894681472860204) (lf 135802505322647) (lf 135802505322647)) (node (lf 122610245066907) (lf 1103503964563554326) (lf 122610245066907) (lf 122610245066907)) (node (lf 3178785) (lf 1044925283570057238) (lf 3178785) (lf 3178785)))) (node (node (node (lf 2483101701) (lf 3359063) (lf 7969885240535582031904) (lf 2483101701)) (node (lf 55528088969251) (lf 119858311430188) (lf 55528088969251) (lf 55528088969251)) (node (lf 106115557171377) (lf 900819986804178998) (lf 106115557171377) (lf 106115557171377)) (node (lf 131407143297191) (lf 7969669054559328321544) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 7527046286980976582794) (lf 94568470110252) (lf 8781532978078582079530) (lf 7527046286980976582794)) (node (lf 8633913991695816810634) (lf 125358956576868) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 48933166964805) (lf 1026926274868330560) (lf 48933166964805) (lf 48933166964805)) (node (lf 1666396739890462770) (lf 7969903241739952013320) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 10537312389) (lf 105562176487476) (lf 1071984267951456326) (lf 10537312389)) (node (lf 4362477585) (lf 125351037157416) (lf 4362477585) (lf 4362477585)) (node (lf 14966972619) (lf 136354476015736) (lf 14966972619) (lf 14966972619)) (node (lf 2105537) (lf 7305631310497920057364) (lf 2105537) (lf 2105537))) (node (node (lf 720662262378037388) (lf 123158725189704) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1414164371814629418) (lf 1117012565899018284) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 14967070879) (lf 1103489671985922086) (lf 14967070879) (lf 14967070879)) (node (lf 3408169) (lf 891813891356016662) (lf 3408169) (lf 3408169)))) (node (node (node (lf 13221666949) (lf 3539301) (lf 828759099465662500) (lf 13221666949)) (node (lf 125355869642914) (lf 128653330300980) (lf 125355869642914) (lf 125355869642914)) (node (lf 5033746499) (lf 1035947773277290550) (lf 5033746499) (lf 5033746499)) (node (lf 136355080093896) (lf 7453205256490795139080) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 1302667) (lf 15033663627) (lf 7305793455477668479024) (lf 1302667)) (node (lf 103915460059301) (lf 864785690750451752) (lf 103915460059301) (lf 103915460059301)) (node (lf 119310502109321) (lf 123158994157640) (lf 119310502109321) (lf 119310502109321)) (node (lf 8121147479) (lf 7305577262904345001996) (lf 8121147479) (lf 8121147479))) (node (node (lf 14563860629) (lf 837769595577647158) (lf 14563860629) (lf 14563860629)) (node (lf 12550856883) (lf 1117021358502264872) (lf 12550856883) (lf 12550856883)) (node (lf 729171) (lf 1103463281693196296) (lf 729171) (lf 729171)) (node (lf 3547567) (lf 882806691967041556) (lf 3547567) (lf 3547567))) (node (node (lf 10805829787) (lf 125353386082390) (lf 10805829787) (lf 10805829787)) (node (lf 12953559227) (lf 864793387331960884) (lf 12953559227) (lf 12953559227)) (node (lf 7181459491) (lf 134703463465030) (lf 7181459491) (lf 7181459491)) (node (lf 3309873) (lf 1044953870872805398) (lf 3309873) (lf 3309873)))) (node (node (node (lf 79791760605864921497911300) (lf 3457393) (lf 1071984265669754916) (lf 79791760605864921497911300)) (node (lf 127005338427555) (lf 1053944577855930426) (lf 127005338427555) (lf 127005338427555)) (node (lf 11953940559313576148996) (lf 900822185827434554) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1071986469458690250) (lf 7305658325498614562824) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 3288473609) (lf 13691314216) (lf 127556101013566) (lf 3288473609)) (node (lf 8707709976289488437388) (lf 136347495333928) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 129206375243971) (lf 1053965471529648200) (lf 129206375243971) (lf 129206375243971)) (node (lf 141303956300009) (lf 828753600296828940) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 14564139145) (lf 864793387331960843) (lf 14564139145) (lf 14564139145)) (node (lf 11437512784544503578662) (lf 8412535047308448284716) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 65426780905495) (lf 1103473177566429196) (lf 65426780905495) (lf 65426780905495)) (node (lf 3244303) (lf 1044953870738587668) (lf 3244303) (lf 3244303))) (node (node (lf 158333969637392) (lf 128657893941354) (lf 158333969637392) (lf 158333969637392)) (node (lf 11732417495893667069982) (lf 13690912820) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 128108474425541) (lf 134706148212846) (lf 128108474425541) (lf 128108474425541)) (node (lf 3309887) (lf 7969849208440028119066) (lf 3309887) (lf 3309887)))))))
set_option maxRecDepth 524288 in
private def p42218 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2004415523b8ede1e4e44f87928f77006491d87baa58304640a452bf85fa4af6086834ea577044495cc3af069d4ade125915ca56b0c641a552b383c203c2958c22904c548a61148260854b48a4152516181364582957c06f00a6022a956c5430c99034e083852d01a51e063c080d2a55716542e8527b89b6022a3c5c31d069d1dfe03380d300ce1dfc447878b24f60522954c42303e94a9e0499222a54b20643b1475380ce02543a99288a54716542e452a1a49607f293ec45f24f9478e18591e2904f2284413529f81360c5c078450f813a143a94ec06701a61dec44f876300fe001c8f2529b80ce4a6a903c0d3240e052a94dc07d00121282289c09d0a254a66039831901e14a5e265854ea51f0754048928ea52b0374077834aa527108c541529186f647ba947c12106f6488a943d2870a25029601d80a4a51b03741a752898a52019c22f9288a517019c944c4c509454a1694280d2a40b48140505287805203c2942c77f0ece01fa3c2c78501a54a0e162834aa503019c0a5527f81b203ac1a5527d8cce13d293dc373050949e63b38830a4ef1dec06951e5a3ca09d2443c8a3110e1afa93ac067052200fc03d5273a3fe020a938c1c901b203ac1ff920d88420d3a8f7c067241a21443dd82730026001c8f7520d80ce1dac3c7920c8ffb21cc3fe51f181a647c40fe526f858a0d1a936d2090f2d47de00c80d323ee1d2a3e6c8510f99204e4478812a4d708ac17d48239002208a934c435069d481690280d2a4cf01641709265845609723bec77d01a5498e91e842ca4c348940fa525f84521e6292ec06701ea028403e925b8ece1dca92cc12102910a861de82a090ff01cc43f524981d6492292bc0930541495614b92538f8222623f1c8a30fc5494619b842ca49f202c37e880d11391fc645187f0a49b019c07e81cd03ea0524925d2090f45492606c834ea48f0d5c8eb524582260d3a921c83510021de23bbc7cd10a21dda920c319069d486e04b810d05d2486a91fc2190ba148f644a8806a47721443a8523986320a128f0c7e70f8322043e0483d81a6478403e475d8eba20f243fc31910fd1fbe3f788a5100648de19e8424912b225c44a47838f06034a91ac3af08a120e64518838a4670d5c1b651cb884a472c3f75231842a114a917c35706d51ece08487b2a45b08a412e522b854648a606991f70f8d1f1644f87c4a44f089430d827a8f6f223c3db52258f461d9e4478766a43b01ac149921ca44701a4069920702a1488645287eea43f475437c521d807a01ea3f1c7e306d51dc64508770a3d31afc8f48856a437016405c521991421f1a90bc21508ad48460359210a40b1dec44f876e8f67025c02780b88eaf291452e8251159d1d4e41180d30eae1e123a4c7b30f761d243a987631042481290ac77f01a54816902807ea427034c251877f103b223c40e5211844a09d2907c1210e9d483603d800502911f7645087dca417481c069474f8e9e034a904c88f0f15481e3c5888f0efd1d3e3a787808fbf1d4c3ef52058012128a3c3c89f0f0d0936122824d04922dba901c069007e03f4900c07b23ff034c8f0d1e10ec51e66192807307160a123c6c8730f311d3e3a7878d029147ae8f587b2a3fb074c0a451fb8ca2098a8fcc89f0f651e5645087949033227c40c51f791421df28fac79f03ed47ce06991f1a3c21e7a0d4c09903511ee63c688730f7147be0a4807b23db1e1c8f5c89f0ec547a6452888484cf026c1335187813a461a8f3c7530f7521ae451886aa3cb1eec06987530f05099e19082be84bf097c0108266a3c7089413947db8682034c3ed91e1913e1dea8efc073064a21fe11482848eb71d6c43f51dd80ea118c25a51db804600d412e47ed82220d2a0d5c09903551d7e3af87eca38f471c3f74235846608d436a51b387ce46ca3aec75d113547660568524a38347043f751d786da4756449883f91461f8a3acc8950eb2201c2124761907e1d8444886faa3a70cb421251d18dc6127c2c051cf8dda1b5c3a183b10e1547368c58036a3971d8440151c990061fae45287eaa38f22943f051c586aa09bc1bf51c38dd21cca8e0c8a5112146fe10a85d0a37b20dc8ddc8a5107d46e61eb83d906ca0af23f2c8970fc946de0568213038546d611c8323057946ce10880ad038546c63619162a35f0c8415d51ad863e0af28d5c68b0a0214728d4c73b0e11469e00f8033092146961eb83db013608ac19082bca34710241eb516d88d645b28d0c09d0a7a11ac289519f87c20f6a8cec0d901ba17028cdc1ef0b811fe644f87f8a3331cfc8cbc3e50e3546562618ebc896301d42585193903e4646439878ca31f12cc8c6c6250c5e1b52071c0e301d200da8c5c22d045e1b528c4c0750a7a12c28c3c53f0a2546162a380f0a30704a42ae518183ca17028bfc6eb0e1945f601981409093227c424517b81ae039410e51798dae1ba4385517780de0444045517580de13840455173822611141a751718a9e206444f882ca2df1ba43778656a2db027429e850aa2d71d1438d51698d261b148b3c3e90e354596362916387ce1c6a8b0c323057d457e11882baa2bb1be42fc915b912621664518858a2b31b148abc6930e35455609481330381454e09981a6a2a31b8437d514f8df61ae41b5514d86ba0fbc1df514b84620c7c146514986760b3a8a3c26f052d) (q (ReplayFast.packedGroup 6 0x3e240e98fca9f133e247c381db20013e260ec81d503ba3e227e5c1d703aa3f2a9cbc77110354e5625192a5a54a01fa787c309062a3c3a9c9c04300d203dc050888127231e1c3b743fd860e108c1fe538f8db2098a9c6c5e90cfd4dbe07c936ea717010426084a327134a9403e5387a70e43a426690dea70f130426390e2a70b013c05d5383813216e42db80f1004a069a9c0c1e7025606929bfc6930a454df62cf9152a6f716542e5537986360d2a9bbc0a1264207da9bac11122eb01548ba537383b20dec0a4537181f64dbe02380a0a6371a2498d536d834a06a409985a4a6d7014c271808a8f771eec13a5369807e01fa962c5f1258918ee0198127025212e431ac6350c761b529b3c31b06994d96378873088df11bc23686d4854b024c18683bd05491d463d88750a6c747ac13a536188d21242221c44b08861c6a9afc43106994d76110927526b747ac139535982264cda9abc4d309654d562968824a6a701c40f680f0a6a31824330534f887e1c6a9a6c03b09964d2e03e9349a4b6028a9a3c68b0d0947268e48424a68b1aa439851f58f0e47d29a1c5e30c194d060f6831b086a0e3420f533f863a0d1a99ec31d06954ace03892b2a6770c6c92253398e7e1cca99bc439069d4cd60f8841ea66710d418d834ea663101c078518583e246123d7c22305461ebc12b532f8bd21a12996c45b09414cae34682fca653048c0ab5327806612c2992c1f72647028c990c7710f414c7e2a184b8a30b0ca48c2531d8a8612da98dc5e30d094c6693c854ea62f133c0419315a44a07da989c4632623150c258530f8f2606423bbc2cb0eed4c3630086d4a6170d5c1df530986e6107a983c68f0a414c162a992d8a60700d4131530186d620fc4028424a5ff134c25852fd8c5612e297dc60925a94be60a587b904f50bce17982f10e354bde23184b0a5e720943c2876310464bca97ac4cf01054bce03f800909414bc636b871aa5df15cc925c1f72496052a976c57d02a14bae41291f48d7f1fdc35f52e983e2170296bd2d7083d4b9e23184b8a4f71edc93d52e58c2e12e2971c3b903254b8696c922ea5bf1d9c03f52dd8a8a4b6e23184b2a5b31d543f052d786521cc217cc45b09450bd617c871905e908be12e822f0d094b5623192d389a61252968c82d0a9d4b3e02c810b05e24b360dd80b8a5831a2c38d52978c121252444c84311114a3e09081cb0ee61dbc3ba92090f261e940a4819303ea0dcc1dc8421083d480e05092030ee54a2e3b38082a503118c24a4777808a088c0508777054511a623484670da949f602c82f30a3602f293dc1d70a5a485293bc1d71049497603d91ed23f9489e38183b6a2f31cec8bc52038ece01ea3d7c7af0f91479626d92ae87571c1432f43a387461b341d551958ece1fea3bfc0730efd034e08380d2a2fb008c8be518f811e4812452c06b23c9228e03a918e8ea714c43a9474980da1d22450c1cd24050a8604982a0913f040494b4897812a49f2447c311251d223603692269117023c92e4881839a4b0243bc07524f521d60e6928090e714ac94540a5811e0292432c4cf232901fe033807e80f7019c03d408180ce020203ec06700f9020e033808284e701ac13940a9811e02a2151c093054506460488190832702440c944a580da1292251c06d0945028604780a0894301b425044a980da12a2253c06d094d09de035827684f701ac13d427580d609d213cc06b04f105460348150829701a40a5414d80d205320a7c069029d0526034814889e7025427940a3811e028a053c08f014d13d604a84f490b7225c4324855912e216a3e9c8a30fa51d36447874c8f5f223c3d74825913e49da3a3c89f0e8d203644f88249017203440547f7901a1fda3f4c80d0fd11f6640687d88f8720343e1484390aa210a437c88110dd219e440886690bb220442e4755914a1d52434c8a510d1218645288609003200443b48539002214a41ac8011069205e400881690a3214443a47b190a21ec2427c873109d211e43988468f4b21cc3d2474b91421d2a408c8a110211eb645087ac8d7f223435f488991161afa442c8890d7d1d5644286be80331d5400c47518ea200623a6c74d00311d2e3a580188e8f1d1c00c526181fa019c93051e380d6478a8fec12100d247f20c7c1cb031d48e60399238a36b026c8da51ad813646b28d7c09b235d46a636b91a8a2ff1b5c8bf450b813a142a060c097018102f604b80bc8c1f1b64307428580e60a12286c09d0a19144604e8510851b01cc146428980e60a22143c073050d0a2e039828a8587026c16142bb81360aea15ec09b05790afe04d82bea2bf026c8af42c181360b02383c6d70e0d12ce03a84b282af01c40ab40bb812e02ea05cc097017102fe04b80be8c1b1b6430646158db21852308c6d90c21184e36c8612811701bc04547098dae1c22386c6d70e191c2e36b870aa2a702648a941a78132069a0d2c099034912d603a84b4896f01d425b518988d64622965c05322ed452e039914aa5931cf438d52c78d1e1c6a930d26100f5063e048811b031d4b162f78036a5871f9c3ebc8810fad487607f921c8fbb0c1c081842306811f1e3ee87c6a2af1d141f29156a4b31a4c28e477b83aa01ac1bd925881a7034c3bd889f0f3e0cec0fe44b980ea12e23ffd2090ff5115642887fe889b1154389844c9057) (ReplayFast.packedGroup 6 0x204c41454e98a8a12caa73c5e90d0d53963199438a9c71a9c2f48642a9c30c7c16e834aa9bf145ca6ec4650a15536e08d8190a9b31bc439954d78b3e06aaa6ac2350509534e1f1871aa9a3077418a8400a99f01a40ed8782a99b042c0d780b8a99711cc36a54c981ae0354232805f006d531e2d0916ca98b0c2c13d54c38212022aa60c05d0c2552fe4d686fca97b086c2e754bb87d252e60e181c7024a06aaa5bc5410cee11cc28654b5931e173aa59c8690fc14f6e1ef93daa96301cc143802d01e152be44988590bed52b61ef871aa9571bbc39854a98dba1bda8cbc745232d529e23e94a58bae17daa2bc6f10816515aa51d4a310ba17e435b86bd0df247541b754a38fce22641b794a18d721be2918c7190e2248c2a00c1e32801527e2808522a90f1784a43549d8bc60aac340549b8d32176c335549987d21a4c05b82faa92f02b48db87190a415256241848b006d524e02d80c0a65f027404d932ea923420484a86672139523e42a887ca91b1d0c3845363a6c601faa45d0bd1e420b248695489a376160aa43c6510c1952161f68732a907027404c85a8a9030c2c412547f813a025ca3e84dd0a3d51f604e8097005e0074a3e9307813a025c983547d892a147aa3dc3690da951d62cb870aa8bb086422b48dfa8ba237a495c09d012e24aa46fc8d911bd24ae345852091b3519446c48d38d2e1cda45fc5c10e6d22ee45d88d3125622faa2dc36d12bf1fa444e86fa9257518c49548d3805a51d4469945b1f96257a469d47b0d26234aa3dc3e5012e007404d802d04c60bf2a3ad475088e51e61f294778db21a4438d547587ca51ce04b809b05f60bd4348944ca8e317e4a37c85d0fcd51b644986f8a8bf0d541b6495f87ca24f604b8099038922ee1da945f117624f44af546387ce025c04c9462927b23e4370893d28d7090ca34c355243e0daa464c7e5245d231641f922e91770ed4a2f945d119222ec46286e10486487c9175467912a1be2a32c09d013216dc2d45463842a070aa30c29f0cd9517e476945d87ce025c04c820d0385516e1f380970136026417a84450385516600e802d04b9515e39f87348c47188c36a545587ca025c00e809b005a4664a29d38f05f91fd614f83c50cda21bc3fa544f81c2513aa28c5d70bf1513e06a834ea89b007401682628ebf0e0437c875f1139512e1068450a893025c04c820f0385511e07080d50695511618f8231050d510e8f68148a8830c64a1c46bb8d6e1aec2c0543f846e08e436a543d8e261c3c1b286d504720f6aa1dc09306061e0aa1cc229050d4d5e2319356a86f14d422f861b095150d60909206a86702542998824a8630c440ee921484ab0a441108254a85f043416d80bca85b07a41e881a4a857044ca14c1e301e1509e089942583ca03c2a11c545096d508618b834aa83f0c5c16b941d84560aeaa0dd027219a43eca0cc1e3063610e420f54179e42010c7b2514f884e2014403883f112a453aa0ac5fd2827456c37c45fb8bae17eaa08d40101e202641ed540fa76a19b2a06c6b50eb622629c4d3890941502e343868b0a1550264158018a80f023c90352a58a56131495284a6a80b00ec051540383a604840c9540181360c8407853ff8d161a029fec32505094fee08c81211d994fe609881aaa40f01a4903526d8232074c0c9926d02954fde03093f58c12098a9f9c061006d4fc639e8730a7df17ac9f6c6f30da91f1e1a283e50d2602bc17d434186060d043e39256a7d7184c347869101814fa61818223058e0a8a9f3c0ef01ba0a1c010808aa7cb079c0958156893314f424c520b839a482c0a753e383d20f44190841ea7c30f448d753df85de0d4608680bc86930d4406d8348a7bb1f9440353db88060d7c1ea53d9816e071a9ebc5d50bf14f562ea8754a7a71d0c38d53d1876a1c2a24cc46b0965123e247802309314f3e02d851708ca12429e6c08f012625e29e5c0b7033a07129e4c6cf0c1e1834030846709214f1e158919ea77f02bc29053b18bc619fa978c21508a148f628085a4942f06742d349fb8bce00da4f7c4870a4924ce36c92c69167179c2f280368fef1fdc39e89fa8fef27ec4f785b70fee27ec4f785b7116602344994a138d961692337c095012619ba504c3e10e35278e36f89cf8df626b691e8426931f084c10280f0926724cc4e7497986760b42499c5010b524ec42d247f7939e278c3fb86cb0b4a27ba3fbca1313f6024404a80930e6a1cc41f686970cde21b4438889510161fdc2e785c9277e0f0c0f98587135a263c2148415067625e449991510d260f849788a1693c7284c4f187350e62150419486b093c7273c36586c10db61ba44f18a170b1627bc37d85a711261fc44358a08a7631b2c39a81e90e620ca4362868b0d521c6c07883cb26da084c2e74a09812a024c3378671276e1a5c35e8a090e6e1a3c38d93b10796263a9e2c3ed084d4f0e1588680a78305dc0e053bf8122024c1f683c30812263a9dec2b107a94eee1ab83c4a77308ac15e53b7812a024c9d753b5912a21b29d9c72d07ad4ec6048809307894ebe2eb8670a75b01ac410881d23ce48540078274a757025c08580f0a753007c12e53a7812e070a9d2c7190a394e8e23184d109614e8630f939f90ce22129cec1f5264202829cdc05b01754e661de8400a003143c28984650a493f2e02e82629f13))) (q (ReplayFast.packedGroup 6 0x20e42b7857913b154f62628e1d8d76281403a806f1c3a163ca958eb92a0b132c8974e1d870a1aec502807500de009c2c795051c3a41e2a82c4bb00ea01cc0bb9093221e4a5ca828904aa1b224c934c83f28bd387675c8e2f2a8e38747bc507980ea01cca9e90a29ef3133c83c4e2f899e44da1c2c3851c5e01d40378e251ef6388c0398f4d09764a5c70e8f449c5f0e1403a806f1c4a3dec2678f770202388c7bc80711e6a01cc7a684bb0b8a3cfc0e692971e8a38b698a92749c57388c25d8e298052006c2484385898a0e12710c2931209387614889049c3701bc0398e1b01ce035c18883051c4249a470e4e198dee385e3aa8890870b01bc70f83851c2e05f42ffc4c31c510e1603780731c3638ac0388e15097601d4014801b03e6060c2c3952b0b2e388c71684bd092a17fc1c28e2f0c365434302c6ef0c990e160378d5f00e207cc0c185c31c4612ec71686050e364a5c70c8029003612542ff8105097a14ac2cb85871c2a387c0129557093e54341c285b70ab9555e03780731c3601c470a8065115e54d43978e20aa1b28544f085790afe15bc3ae86f6870b01bc0398e1b1abe039c06b86290daa54341d78385069e388470e8423051e23eaaaac4770ba617fc2fb89f6aaa7207c40e9191242a00340a555518bc2183aa8fd51f1d0d553e330865f0bc2184aaa6c0e701ae1984348834aaa9717542fb554986224a42aa3c6091f95192e41f83708c8f192c3648646a52f00a400d9296aa8b009400d81b5028154063049500aa8718241748260aa831e1c0a4553991522092a9bc5010cfd54d61bd8311241554b634980b70a4954ae25d95278d76166aa91c45f09e554760e99434aa1b0094013836907be0eda923c7e31125439692386fc940f09442fe48ad80de023c04a88ad1c16145c7504969915e481a35dc9690d764394503950b8e0a24144d180e701ae01d4037834f067a3a4426290cca91b3e6474f539580de3a9a716c06f1c594e2e00b80072729390e038806f1c8547460378e62a1cb1aec4d18a0723520ecc37484bb0d76039c06b8029003624144ec91bd2a1212544fb834f08fa0cf487251bd93f23aeca8551a98dd246a2503d52312d120ee1f1951c8d770ed43a186bb0dd21c2235dc9690b321aec4df4837808201f423f88110ec91aee35d864f140e04dc41d89690b0e20da41dc4cb271520de4ec89f90aa647448de856e8d7700a400d8969140e166424a81370b0e01bc4df89f708fa27642a9856f107620dc42e91bb0bee1aec2628e9c940f52340378071030208344b4859900ea00a400d8a070c9e12547cc88ce940f25a4a4695270b3201d4014801b29fe281c24a8f992a19549e0378071030208344b4859900ea01cc84984c5119d52364b4859900e201bca468181041a233aa46c07300de00a400d938b1cf23a7424a94ff140d4e2e03a806f097a3a7a711c0751c4613142658f6e9c4701d40378e25097a388a7ccc4c50996440a503cf9912091816014801b0c0a12524d5c6ed076252324b4c96922f21ba41da83b30e761c1c482807500e6006c01389ab140e13148518f990522098c83c4a0781ce035c039806f0036009c7418f9904c64e2a4d5c0e701ae01cc037801b004e281c13189ab1d064e2e738828f2a55281e07380d700e63e6432a8995069e0cf484449ab81ce035c039801b004e098c4d59055052a54b24d5c0e701ae0a44149834f20cd25a64b48904934f194c276496992d20ed48bc496992d21c2e37683b30e761c2a4b4c07500de006c01389a7271613b432a865304c654d450389ab0496035c073834f00ea01c48328f9b0aea25a2980c35526014e2e4d380e701ae01d4037801b004e4e2c13189bf0986133c737828f069e3a52a92c33d08594e2e03a806f1f3221944b3826f138a1baca844f998c9e549a4d3d53d134e3e64374873b0e0e26fc07380d70036009c32a8263069e54fa7ccc07500de54ec276865512a6006c013826301ae039c1a7807300e23e647d0904f0aea54e27ccc07300e20a54a9285751f31399e22d938a934f54f4374873b0e0e039c06b807300de0d3c73b89a70caa54da4d3c06f00e6035c073834f1cee006c01382631cce0cf449fc93f0496269aa9fc07500e601bc73f9053a0a60a54843553d80ea01cc03784c3099e39faa9dc9bf0b122762a9cc24b13bd54de19e899493572584137833d1355258619e8960940f25cc1378a06aa6b24ec1378958aa670a3c1488e96aa634f5ca97d46f06d554b61a79088aa570d3c74b552987da0eb2a93c96f04de27e275dc96f13f209bc4824e4180ea01c40378ec31c8215d475d5525867a266a4b4c9e112d209bc48055238b3226faa90c4212a31547e1478e98a7b30fa49ec551d833a0702a8dc49f1201546607380d7069d545e16b8346aa2b1024a89c3df08a554460398071082a0d7c1d6550f85260a4482f550d91fa259c13789c4aa1701d4039849f2149542603a80732a0f1784324550580ea01bc74f829120dd540e03a806f1d3e0a4c86655018036009c13154ff80e601c420583a2a8a71c5ca2954fd80420a1294dc769103e131494d54fb8cf619f432143fd839e0ff2a7cc74904e953de36786d3047553d616182bd29e70d7ca6dc3e107ad48ee07d81d7014648eca6d54f188b612fc25054ef844253b61898274a5bf153c96f8830a9d7) (q (ReplayFast.packedGroup 6 0x2356188958300ea379489387618e0a386a2c0c5870b2e235447485530dbe1d842c04e0f81a604dc45ac07100de060244dc7710141210e07280d7004a006c0db956901711c06ab880752a7e089e1489064815301bc03a80711c7a034c74f8227015239740e681190296110690487a3085f04140fb42ed81ee028a054c07500de02a40be8eb8815301bc03a84bb0ad6163c758842f015201bc0388587026e060a054d55d00de01d46b980a90e3611248bd874113cd02a6037807500e238f408c80731cfe039401284410e02052c3c784550152392c0d2847907723ab4188837b080102a6037807500e238f408c814b0f121dc400d80731cfe035c04880a91c1e4f3c05c8eb705ca0bb42948e951c76041ca1a40a9808649b405483b9058a0faa217c4bb00ea01bc2b58eb100e238f408c8843113601bc03a8e0f026e39740e380f7085d226e107953a908712ec014801b09225574039807500de39fc0388e3d1ae64f3c05b8eb7012a14a470a8e95060a041c90381cd03a63974a668e4a844f01bc03a82270b123ae223cc0e5004a11e2380c06f00ea01c471e80e5004a07640e98ead1c9611e60d883cb0349089e2c3806f00ea1c0474f859702fa11e41134841809648ea23cc73d0e01089e069806f00ea3a7c3808e5d020a10bc6b984bb0b9e1c6c2d6955d1d62034c025806f00ea04140388e3d039a04640398e7f00ca07dc3d192091102154c23c837906fa16044208843110e226c11386fd116a1d32217c06f00ea01c471e81cd023201cc73f80e701ca01940fb87a30f4248243ca888126e60dcc756842f083e0ee41e5818f1c951c0603780751d3e01c471e8f451d7212ec014801b1eea1c1438083b31d7a1254a8491bc9eeb01bc03a80711c7a3d14a9e8eb89e8b15cc2c686bb1409396e03a806f1cb612f472e4ebd80ea01bc749cebd097a3ad2706c4bd1c1910fe25e8e9281a73d14069807500de10fc74f8e8b897a3a7271dc3051d15388e038806f097a38ea21fc0d3087e05dc7114e8b86163a2a7b3d31500f53d162658f449e9b0b340504f4580ea034c2629103087e05dc7b74f358bc21832715c8990df9387e2d788530f21034e25d80290036124470f843f02ee034a713c07300de04147294e25903e213c2d94e1baa9a3856a8c8385888e4d3a069c38501a614dc70f807100de131470a857d00de38942a68e1a9c4b023c04a8e010a2e389a70dc06f1c3601c470a81db00ca1e1442985b281a7387c21f83852b0201d47bd84bb02fa3cfc715807500e23cd40378e251ece076c08080731e9a01940698edf0a2e3dd4a198763252e49d47a240d380ea01c479a806f1c4a3d9c0ed852d02020194047803b0f02463c3d280d303fa54847ac5587844209ca7b3c07300ea3d3418283111eb23d9cac1c4352a31560670f8177087d55ee14f914c8ebb1d7437e554781ca00940d58f6187c6069a70fc3851ec201bc21f85ad098a387c0b895472ac31cf42e7554780de01c4abc8e389ec310fc03a8f6102e201bc03a8e9f2ac2409a2ffc6df0df510fe1c285ad087e55ac2ff95472b02560cabd95858e7a1722ac1c4c32b0301d403785ad00e23ae471e85732b022762aa3d56b098a133c03a8e2f20f216b4038802721d23f5c265852d05260c1489795471ef256040b7903f11622282ac0c16f0b95475e8eb86f8aafb03fc1498305104a481c3b1800500f555160378d77259110fe21f85ff80ea17fc26284cf1eed17fe03a806f0bfe389221fd5452ad610fca8c5545aa8a55ae03a956b098a133c885556f898a130cab75545870a55142239518aaef44c42669136aa8b12ec03a95771cae55f4aa2557f8982131c899557d898a132c6f555778b5a1c6c0b785cd2a3255dc26284c32af701c40378e3f2af315f44ec5577897601d4abb8e2f076a5532abbc07500e201bc75c8e3d0ae62762ab7c06f1d890e16ab784c5070955b611288a49c8f09441b88e1da8de17f21c2c3851c3a391cab7873d099e01d4ab6910aa4230c2c908557585224d72ab9c02500360502ab8c32d052654faab7ce471c3a0e14ab5873d2adb05bc2e8556b80ea01bc74f84c31d4555a61f081a4aac73af425f8eb4aa8b01d40378d771ae612fc6b8552b8dd21c1a9afc1cd03f9487e90f945e9cdb1a943994e578052006c36c84949c8f54ac1c2806f1c8e05dc7524e47870a3874a9595630976039c06b807300e201bc2e285c3097a05dc73c8e391ade3a7472b955d0e36551472381211cda0c2c18883051d1a3a6c74882d926bd39b625e806f1d3a12ec45680731cf23a9c94b8e6b044204140388e39039a14ac07380d700ca2094903879f093e07f44528421051e0d3c74846078a5601bc03295691d1e024c18588250ede198406b806f00361a3c3488607017a39b470682cb014155a607380272ad20af43448660aad31a44330556781ce035c1a55565833a0d7c1eb5563aa560e1403a806f02ee3a7aaadc6f12a2154ae70e838500ea54ac2e2955b02ee3e64ab0c4bb01fa01d40398071098a3efc8879093039a4a5c716906eaabf257c919555d8052006c24a868f0921556e03a8177098a409aaacc4c5206954ae03a84c502ee443270ed52b1c39555e1258952aa7b12ec2cd4e1d9c3a1aec502806f0b1e54f4aab84bd1d65555e35d8a050b1e01bca9e80711c7e387423b86fd1126) (ReplayFast.packedGroup 6 0x12ec03288d51c1a25a425e81fd093a024c0018e8f0c0e499caa7496980de160445580a9087e110c1be817d1cb6108c21085c7060a040c0e680d3097a3aac4b481f69397495c3e6943a92d3073408c806f00ca1e8c24e9209012602444408e8f1c92236e1b993e291ab02a42c085c700de22ac21f830508860df40be8e5b02060734069811900ca023c456c1f7093b1e8c3cf9209104a12740a548ab8b02110c1be817d0152034c25d806f1cb63af40e687052a9a559ca8c954f058a10841748e0d00861d8607b939c8b8f01cc03784bd1cf911e62ae86d4888702a426280a90986034c09b807100de060c1be80a901a612ec03784bd0a563acc4b4876108f2171c0ec84431d5d171e08c806f00ca1d3c04780951c223afc28b8e2888f301bc073810711b5110e25d806f015212f475985c703a6393c23c84428ec301bc2e380731d060dec757873d0b921cbc45587611d2d22ae46a837c8ec301bc3598ec68b8f0df4054896901a60464037852b0ec212f475980e901ce039406b8065043a22ac2e38eaf115a272c1b9841f0772377c3c092070f1a15f47209403230206747274ddf9396051c4ec49cb86fa02a4ab7806f097a3acc06981190a561d8445685c701ca035c10e88ab12d207cc6bb80731d0612ec032874f03b61aec4d18a051c36254c4828e97051e453a4b4c07300de3a0c073830511b745cc74b48ad80de35dc07d81071396384474b851b1c29171e03780e501ae1d8410e88ab1aee01cc741806506220dec0ec85c70e9e041c70a8e969157023c0488e11035e393a3b0c07300de3a0c0328445086e3a5c7578305020e0dec0ec874f075e22aa2e3c4bb2ab9110eaae954486fb02a4069807100de006c01385811c72046425e852b272a3a741be81db0afa1d8474884430086012470595431cd5110e46d88ad00de160425d80d300e238e408c80a90a5612f474e837d03b615f43b08e910b8e1e243b88e0f272a01cc73c8d6f01ce035c032955d252e39ac110874b08be3a8428b84431c1603ec93780a091b701bc2c084bb015212f47148e9c915b160403780a9097a22b474e476180de01c471c80731cf20c14083896886fb383c2c0806f015212f474e93952ad6161c0398e7900ea01c475285c506fa25bc1d1872f0e5a3aa41d4861b0da219344fc437d8d7628140378ea500e238e40398e7900ea0dec1be8e9b0dee224c397872d10b23aa430d89f92aaa19322e3ce0f0b0201bc05484bd1d3a4e54ab5858701a601c471c811900e639e403a93731d3610ac75285c50d762814397872d1d52186c4fc864d0da255541d4885d12de22641be86f68b031314054449380e2061a215c1db037715f40a540a980ea02a40dd8f9900ea06ec8878075037602a403990930036009c080842b0ec649d49fa906e885706ec05480d300e201d47df81190976160446d81010856171488681db0a5a37941f685c71bbe07cc3c3879302920dcc3b090cd283610e41dc84930e3611e4a018ffa8ec301d4039909300ca0a4c1829538885702a40dd807501a601c47df810100e6424c032842b221a076c2968e21219a1d84182921d2a721d8a710c1bb0152034c03880751f7e04642c08101085644340ed852d1bca039c06b93369bcb01c403a8fbf00e6424c03283a321f60c441bd88ab0e9d10ae0dd80750b0201c47df88db0b0e01cc84985ad0d7628146f2842b07da0dec1d1896e885701d486681f321f610e44d1924f085537960548075037601cc710909291b7034c03881bb00de04dc0c341bb8b0202a403a88d51bca06ec26790e88377379425d88db1cae160406980a9007a01d406b8029003603fc71d8e3d20f20a4c182921d0eca1eb4a808f7904424d741b98e290a3612542fa8257058a02e40dd871b0892489a71ec0751c5d38ee07f803d00ea41e490e87650ee2028c2678f269bcb05f42c048db815201d42c0817d11b5369e19d842c9b37132c898449381ce035c014801b069a1a4c348849291b7133ca8248d5888a5462380c1d92a91160605480d300ea16048138701203e2354ab382ef00ea369c70a48d580ea00f477b80f511aa1dcc05148d580ea3bdc07a8073202212ec3b392752016410c94b84cb20691c0606985810e0202a2453c73b0e351c0603a80711f26046409b8073202248743b1878726e640bc3b287ad0ee200f4039807520220a4c07f84bb01ce035c014801b004e132caac9043252e125480585f50442028c12b8ef7058a0b1c05c901505764f841f181c08b03034c054803d097601d4039807101fa160438081cd1f4a3ed4265921d05263f447ec87650ed21eb43d281ff00e201d40398fa50052006c94b84951f3a17d4110833b04ad1c0605480d301fa00f425d807500e6132c0fb87a30ece01ec38088a7243a428494b90a4914f01d486f929721d51d8603a80732a06424a2c0ce0f0152133c265858101a603f409b84bb01ce035c03a80650052006c3b081cd114e10d40fb87a3068e48249ec888106e612441db912f2262165ca8548a78976034c05484cb11aa133c3b081192a42229a46ac075097601cc6f290788ec301d40388d9b1fae1d847ec48a7807a01d40e6924d24c20dec148911f224e4a5c83a458181a604dc038806f0302060c45380a901fa12ec0328e3b11aa236c2c081d10a5a4baa71dc07500e637966e087612149)))) (q (q (ReplayFast.packedGroup 6 0x1bea9e9c86910f14f2e10080f0a76303a4289539d88e6144a9c2c41527094e6639e94aaa72b1cfc39840d38bb61b7406953858de21ce29c1c6ef0bc219329bec54106464d729bbc47308ca18329b2c2390456183a9aec2c3006a144a722c6dd1c8a526a9a7c58b0b1e33ba9a6c487290d4cde0f3812b034d4ca611e8612a64b491c37e514f8812453a79ac64f1e694c5e2eb8e58a5df1f841b552dfa8be4b369ee842ca54b008c131529b8d821c6a94bc24b294538de71b8188a4db009c07382c2a49f0d1417f514f8e7e453a926c6d727a5471e9dd91c7245d492e24f861ca47708ac309522d81ce00da913c6e327a948763298644a417121c3095203891214928e8c7e906d9470ea869150a37b123412d8612a36b123429251ad80d2482a4a1c0191285468e18b834ea2f7061426f8180919f0064467515f84620c7c161514f8e6e1cd43778e34a25f1ba439a511f8aa64e82886c3b71bc13d9e07e8f66a1f7040496f50a581ee4dda850c1d125dd41e60809316854b07541524f4d82063d3283ac71528a5414e080929aa06b01aca1845b38a5a16ca813c101254940561869398a02307ac9c1463b8a8a18ea3a9c1010ea5161636f858490871a34421500b808a3d327fdd57f2aed3e960eb819284ab00fc12a4f9d81f6028a7bcc31b28553dd602180a09e8b0f8c9e54ef781f64d32150c30d0541225e2988896911b0c3c446488b8076222a725c2331c9538360308e0c9c0f14a47034ddf8632377a455c1eb1155110e086844285db010c1764ec78d1a5272440c069110121de0888876814b03d40524ec187be468a72ac73f1ca93afe34493b09c2307ac708457f8c4e15fa75ec73b2a553ae602794c29d6f07ac9be4eb38cf246d2758c73b23853abe18f915e9d5b143c286803508e2285c1604eab8e221cc439b86cb07a2169a752c61b1c653a760ce85a89d371c6474bc19d1d1f169c36983da9d13024404993ba9d0b151c19180f09d03150c9d14e7d8d9a0f5273dc25105a53996732892f0d1224d2732c6910d1a2832730c2150b9d397e32787090e0e191432183250716150c9d186111cbb08a41424e5b86be0e9272cc24b0bf1395e20487329cab102ca6c4e53848e4f5a728c3190515393e018801f04c5393608592cc9c970e1c1444e4984520a22722d3b50df5390e2f186890c1d3906a0586809c7f03fc7194e3d8da60ea271dd1ed00f938e6029922c9c6f4ca40c547dd858e1f7271ac541064619ec3584e33a71653e2718c225298938be39e87349c5301740a04e27a226447433390bc8b0b162c2a985849b3713146cd4e238de617843214e2182220d3a70dc3db05ae4692432ce1b10ca3b1270dc4c51c5d2ca623e8b289bcb00ec6f24e158bfa523c35a4e118266535a707c1092709383616b860904c308ac1304e0b8daa11a4704c5ed006d381e22e84f29c0b18aca744e03846246b26f2c0f52405089e8298293044d377e316828a94434d9420f49698d1617bc27f867e915f22bc4b48a350496290a4b4c243048e296a457ca1f145e094451048ad813a01c41d08399046a1b54239803690870ac417b47bb841a0f9c2c0c73f08a115fe36486c30d9e08d428ac319050d110e16d805b017110fe36e85d5295e1be21bec58b13b1034e70b86f88153186ca76401981a6006405484c500e201bc2618e3e81a700642c0837d015210fc0698e430976395c038806f0052006c0be8e31092a557494b85f51c66110c70a8e36888701bc03880731c6a0884182828f088601bc03880731c6a0a3c1108049020a1e7c3d58257067607fa221d1f92a3609d221fc4c51c45006628a843f0032027c25d802900361244aae8520803302a4069837d0886160421f85150976395c0be807300de00647138e811d0e0254382857f1c3639da2bfc06f00e605f472981cd023215fc92546078f4607da2bfc06f00e605f4729857d1d0a22b418383091cf61cbc744401981a602a41be84430b0210fc28a84bb1cae05f408c806f00ca55742bf8e5f23a2006404a845f252e385424f8e511caa0124110828f060a1eea2bfc4bb087e00a400d84430c0e124406980a90b021454aae85210b2e14ac72b8587023201bc457857d0afe25a404a80911d8239342e188430e3525a608288ad839a046403288ac8aff02a406981190886161c1be843f0a56181c2cb84bb0052006c24888af0afe05f418283130616034c4b481370d6a21ec3e982d111d24f6449b4969a81a1bda457c105039a019445789e702964824a9a92070f460c140fe88d58eb21bf200cc4bb2aba14ac72b811900de019472f91d1012a117c94b8e151ca239540248221020e0c1400c92071046076c0ec94371cc239643978e648c0f02a422184bb13b215f4a934515887e12ec014801b092212ec21f8e5706fa145470a843f0a2e12ec2c0807300de181c0478e071c12384c94b8e05051e22a2303c43f0a2e110c2c0837d02fa02a4069813701ca01bc01286071caa380c29591d1020e23540ed81d31cc239142d09547038e069a46ac04300de01cc729830500ca463c16695011ca1181e21f85170b02034c08c80a900e601bc03281cd0c0e381c7048105060a22b2455c5a1034d181e0e680d30b8f010c07b9324893b0974309443f815216042e3806f115610fc182844306fa05f472d81031d7a1c140e680d30232) (q (ReplayFast.packedGroup 6 0x178472f56318b5a54f2b17c0ef064622fab16c5470b8122fe39f88beac571bbc39956298d2e0fb4758562786760ce458e56258a7e143ab11c3390d6958860ce95daac3f16b435d561d867a2b92b0dc05b03895866a4a860cac2f0cf435a561586761ad2b09c33d21a1584601880350ab958362458610a23f0acc88f8ebd23521cecae283e31a1606749e0c17d2781447e39d95c50c9e447c68c55bb882a56ea88fd5c507c6342c0ce95c318962ccc68b8d0906aa09bc37285db0d32447a43cc86110f1573e01a95ceac170cec19c8b1e8ebb11dc3ae42b38566300cb0583e3033a5834aedc4092bb55836b0682b31a35583e29f850cac1b0acc1f1960b033a570ca1e8ba7196a3424625833b0b160d54a9fc6fb28b6227409b880b2a7e0702b05c2b31a15582644c88670c3d581e34b8730ac0b4524b01c243169558061938284abff088c3a687c924ad577611595dcabf31784308558b8b163422a60c1c1038a042c05e540f804200d424853ed8db217849f65407803226f2a00d40f0df148b636e85db1c2e52a28dac68f016646d28c1c3392b15445619c82ce8ebb1d742b74f6386aa1b841bf4e0b866e1092393c58f1885124e75c81808567571434783e305660674249872707ae0f6436986d106ce026c2d5922d01661234a6081c4893b13e428e44938d1e500474e42b3ab8a1a3c36c849d090a121c24682b323061c7ca6295e52bd2124c01893651c16197a38fc097013a1482159c49d090e531415983e3127a571439f849d091a1214af495cf0de20eda249c3e32bca57a41ea87212b9d0ace24e84870b360acc037849285670f8c242848d127a57fcae2873f090e48ec2cd95e52bd200c4ae786ef0e3e1c8438e84b52bde0f54afc8195056658040e3820b069a03c42938f631f82434487e911522163c7c08c81db01f60c1c2be9406ac0302b49e7854901e157fe20a86f12bfe396aae7c0310aba573aaffc0731c0657f6af283d4aab3009c11d82b301e148eeaac923aa763026401695a0893b1a3c9d8849ca47734042c48d30893b127491d55f9a7ca055c07591b8a477571434783e30a4a57e404b80b30d9a1c8491d83d4abf31a3c29295f9012e02ccae795e8abf7476c30953b1a762147291dd23b01ce0accaf455f987c61b3c369855d0c2606648d2449d806a008c2f2849cabef14fc2a0953cabeb176c34c866c97ab1b8436f8bd4abe70f8cad081c1038a008410880bcabe3078c0e055ef87ae0f6404d95e4abdb026404d83d8abd7151c8c055e987c6579401b95e783325682aa1c4150de2575c1ea81632a8557961b28367006d578e10581c70212060aaf0c5e70475577e188957498671b8436f8c32abb70f641eb809b0d9a576aa76d4ed2ba5577618b82bcabb71cfc20491b907b257661918732a87b1b7c3708c52a45b06741f195c509fa1c7c393943d245a46e2aebc35f082a1bc4ad183acabab1c443994eb387aa3acc36a55d38e7e102439a55d188ca1432ae7c6d906ca179c36a520f80d2483aae6c21108a55636201958cab97090c1b555c98c921914ae3c54509614d36347934cab8b1b6434794d2ab771bb41af83e32b755516aa280f0ab870d7c20a83d6a9470d7c20a83d4940f0944503856d294557062cc917eab7f090ca9a55bd8d2e1ad2637c6dd0dc231baaddc3d51c0656c2705c6ef1c1555c62328510aa7b1ceca9e514f87be453c39f9570ab730cec12893008fc7457444986bd0fc5281e1289415140e56de35c952eab6b015c05c55b387da1d62ad8c3b31cb556be128824b15cd56b65df953918c556ae2ed8d56ab531bccad3c5ed0da95696128824b15dd568e70183d4ab3b1b3c365959cab430f6c1eb83210579567e1288ae4ab3b0a04326559b87da0f62accc6d107a9565e8ad86f6ab2b04dca2f555d84862d322fdd55d0bf5564e1238afaab230d7c20883d4ab1f1f94a9a523ba4760af2ac6c3af1cb5562e12182ce8eb31d6437c558986be0f72a09d4132949560e196953eab03154c6944adf84a2092c56f523b8bce48eaabfc061092955de1aa8e189d5b042c05c4eab8d821b0c3214e9b9d363ab42a08eaaaae3102473e41a1834210642d386cb0e694c161aa9304a78b07cc9e2556f84a255ae2ea86dd22b955a61aa86e50ea9559e137849f210d27ee30a860f091a27ea8e9c3ed23a55576a378370a8030f8c27c819d1d2e169c36786d3234a0f5c30983210a2e0af40e19545004e5002aacc58b0b1e33a2aaac5a30da955361289247a48e4542aa3c6fb1126216441f85fb0ada0dc2a95c3e3033a54aaaa2c0ad0416070aaa1ce031cb554fe0f9842caa7b1ba4398553b8dba1be2a9cc2512a6b0d541b54e9787c63a5aa65c471299534ae2c58d2aaa57169ca93c6c50e3554862a080f0aa370f7c1af840307ad542e19682f6aa0b162c606550387da1092a80c55b0346169aa7cc24b27ad2ade2c58ab6a9db1b3476054e9882a1bc439a53ef86be4fbaa6bc46b0a7a143273ece7d0e6953368cf83d503d2069aa62c019137d491e1aa9246a98748cc1b68355185d52be0198512a93b0f94926548f90da2154a5254538e7644baa1dc019138d265600c8994a86f553c30a5435862e0b0aa18c03100660b0c0778512a6bb03ac076935ca8571fc4a0dc18d27754ec601493b0a8171b5c3a0871aa7ab0cb42165263a4c6) (ReplayFast.packedGroup 6 0x58f618e8732ac430cec21681f30ba157ce2a184eca003148480084f7230d579e36f89b4ab43163c2c58b9caab3163c2c58ce6aa9b0dd4159873d0b0e598270ece1d06d5550e88e86b321a548d614e9234a50f06742d5523589e219c274dcbcf04a2309a664c73d0b9217442dc898e934f175c335485b8a824a1a1baccc9246a216c1598cc90e8a08541ba83e3134e1b4c363871b0d2a579c74d49a7934e3a6a42dc2b319920f8c42d86cd042a0dd43a2840908a61ccc19686972a07503437e523585661d1410a83e3080648d242dc2b31992518c3a2821506ea0f8cad1840907aa114c228829d1c060c5c15e86fd047208ac449886b2cb21a5c39987370d8216e438d95590ba2216c34a49a7833a269cad04cc986ea33241af95432a063a6aaa1ccc906be0d4c1ba95432a9a54bc2eb8b7b0dc230342b09412aa9b175c5eb86e122a2504c4498561110d550e66495038da656dc1594e9baa9a305a664ce9b06ea3324a818c17140e2ef2a81c5d72a062dac37e889310b252942b08c0d2a862deaa81c5d7067657cc159873d18161b7c37b8899113a1d6c40586b50d2e1a64a818c14aa871bc4aa155f384a25222a81c6ef2a061cca664c3751d362fb46648b9104a246e2aebc6df0eb156b6379864486eb0dd4aeb95acabcf0f8c0ce96510b5556b61af86d3056656dc6a48c190bae34a42a995acabaf575c15986cd0da656dc5019663182e33245de8cf904a20cec23e95d9acce17f2aebc2b306be0d4c36995b72cc6175caec8baf16f6575c5cf55d9aa5e175c6058bd717f6575e2a986e723d2529aadbc5b7142d492e34c924aab430acc3a2821507c656841ed95f303860084a17964f08ad4f4637593d0aaef104420985f2a80f175c12883552cc94f463a085932763194c38351b78e82164c2e84a038e82165c9e849a787c606741eb8405080e17ce1f193b105660674ad091b7004e03c427c85b51d390dd674d83751406344a1bad5a305661cf41f193b10be60dd410a840908a2114c1ea8317057a009c73085d10b7203c442dc0ad02ee071a1bace9b199635245df8d290bae154c4d386db0de21bbc6318d4706761a6435a887b10fa220c443885b1016187c1ba8424934f3a6c69485531a92175caa195ad183117ce74d82b32bce0f8c9d886d70dd258f4adb86d52aee009c014806f00ea17cc4d39406aaef0f8c159873d0dae1ba4b1084172aee1b52ad1c3e3083206541eb554385661cf41f195d7082a550cad1816b0ba156b6631965f2b5955de0ca86d71d360f8c9d882b32c8255dcb3185f300421254aec56638e7a164cb30c20f0ba1593e0bb85d0abd3083c9555577856606541f185ed2bd202ccb2785b9131e4e740e3805f2aed593e39e87310b9e1ab44c7564188d211ccabb49a78b26269ab10ceb30e655766abb95f70a2556de0ca873d07c61b2c2ae802908d211c4abb959b882e57641ea55778e7a147c0d780ad0b9e16e40784e9b85661cf41f193b1033a16dc1eb95a103423a74a958417004e3a6c8db964701e15536630954d177954feadb85f89c1317ac70454899c5617e2a1ed489112117ee36f86e118a10d963e9880485670acc1f185fb06ca576c0ce8d3886cb17ec1598d3906ca17ec1598c1b199a2f041f1819d2b8634aca1e8c6506aa0ceca9f43658bf60d941598d4eaa8f490c2a75545aca64522715c85d1c55523e3568548a60b523cb2c51b9ab361bf24e5c3031395303637095768bf70f8c8dc8c0d260a570c0ce95af1a7a17ec36f8d20a60b4c145e28d2f18d209442c59246a60b50f42eb85fb04a22ec45be858b0aa655da2fdd5470ace15a42fd4c0d87c63034ae1819d1821303660685532372162c36f8c1f0bae2db45ec915111264c144439545180546e61b283e31aaa2f1c6988c2104a246e463595c3033a34faaa2c353033a5512ae6c29d059d56ee37b959ba2b6514296cd5cd01e146e61aa85d70aa64b621b2d64f06ca0acc69c4a038dae566a1b2d6611a7a0d941f1962086cb59846688bc507c60cec1b28c1f04a2280cadd8c6906aa4c04a9883ed1aa23ac435791b9032a598a1b2c3650dae0accacdc3e30e7659021b2d66119a259845e283e30676067460f82512b76551463483652b364c02ad1c35f2b46396ab33c85f10b2202c43d84252c521ad2af3c3e30062579a96cc6e725b254d2b32c75510ae5142b31c73b225e592c2e05661ac9e2edc2eb964f2b764c1660882511a42316ca9a86e72609597e373835525b1597605981c6a50f0274943564f8dae0acc1f1873b0e36593c34a559f8496567aac7c2512b1d596e1288337059d59662eb866cacaf092ca375653aca65142b2ac24316a9594e3ec885eaca314640e1564f8e761b5ca6983e3033a591caa286d306ca16ac50b83d9013a14642d685bf082e070c35d820b01e151bea9a946f28a158ee1aa952f84a20f36a97945086cb0d941e6963aac9b176c372869904de187ab25c73b1d62151c897564982ba058c0e05545ac8e0f8c9d895a107b60f5c013832108325512b23c5bd09f216a2b22c53f0b81590e2a094cb0a2551c6a38836aac831a5438d563dab420f6c018963cac7f11bc25c563d806a1574a1f563b9d620c8c15e5639864e5352b1bc60d00c2097288fc5992c690ace159911f0e76571460156358caa3af2b19c75b10111d7609b875c9cbf))) (q (ReplayFast.packedGroup 6 0x17544fb86890db21cfc4a98647295a262a323c6d92d3646644944579875e53fa1bbd329107a03a407280730dea191c4fc86dd0df2224c44c889110ce1fac72a873f12de3aec86f869913fe0ddc1bf835306ba262c2048ec1117e427c39b85a11d7e19621bbc69913fe20f472a896f0e7e0fb439986c113b24cc407380d700ea01cc038834b12520ce48438fa10c3215e41bb8886a1bf395475d896f0e7e27e407480e701ca01cc01390ab0c3e372432c85d30d7a176c1bf89ff07da3afc3448733117e1cdc34086cd0b423b048cc82baa11b22c4158959891631a349e14647803226fc03980750c8e19444fb883d0c0a39542e9896f0dc25c1241ec07300ea20f49c189f70c8e00644df8653140a0df4b83955712dd20f64d1833d01ae039c1a788b113f243e484690df140a197c36e86f911321d6c1be883ca11b4234994ca0521bf58c435d508d93f2035c073834f00e6268c19e908d0d3227fc03a908700e23e8486f857513b1437e4d189f90dba1be444c875b0f8200644df80d701ce0d3c19e90f9116201ccb8489f70bc61a2441e9089052e1374994483d80320cf487c807500e201bc032826d2e1643a48668e951f6a43b40be84dd0d3e407c86f8101039a010441e570b8c361ad287cc07500e643e4875861b21155c2637a807500de17d421f865908ee13a2b83c9a3067a035c073834f0bea1bd403983732e0e27fcb848ebb0cb2422ab84c07500e617a430257078dc2175cb82d2b712a5555e03a807300e21bccaab864d0da20eb41f686fd113a395440592371345555e35289ff0bae555ca44537f8c7e5a427a6c0431e9940560ea9014a6fb02dc9bf4e618e8a39828dec6932379402e33d937c90870f8442140f981f2402aa4fc68b293d3dd607b8f74989f1cec62756db8d225b6ab81c6ed0e820ecca3a5271862a49c23a7c0690e9d38b607e8e2caaa701a4aa94e5f8dd6397a9c4c1cd2d71414e265804100f921d682984c5232221d400a80052711473602991cca59b4b3491956fb868a0d0c078512f8e7a5bea637c40908a60d14aed4c4f8dd21cc4194912e98771bbc357873294eb1cf42e649cf80be12424bdc97b0e7a313c2e7497d8b76173a4bdc73d189e25ec63985970b9125ee53a8c4f1c5e078c39e873106525c0c61d83ed03e625f44bd821701e21ab42e48587139d318639983232b360f6409881a6989f16dc63049cf98de273a5c0c21b2df929d63748c732e0630ec36d86c103e61cf437c889d1016369c5c08c4f0e360fa453a4c4f8d26313a4d6c9ad0df110a619d8428ae07085453a570189f21692b7fc31d284d5bf6207840d01e148c639e840d0e660c7491856fb8b6e173ab7cc2ff05fa0d0c161524f8156493ab7bc6811d5e1932b7ad6bf06955bce04c809d0b555bc67fd8ec4addf054c1d456ed821202f2b75c17b038d5ba630a860f0bca1242b73c6d10d920e9ab72c7950ec95b8e02181cf0ec15b8631e86d4adbf0f9c10a81c6adbb1bcc32447278e4e31aab6dc5e704b2183a9b2d36505855b660cd813d03895b5e1b181aaadab00dc0cc95ee9bcb4dd475190711bca0a4484b56d3aa521d62b68d07d1d8a0a4485454618bb65182b67c29f059d5b362c5858f19555b2e8398f21059642f2a59d4b30cd90926124922ead5b090cb5656c9858e1092b63c25d2d455b1604c809b07b55aee38981c6a0b70274b5d4f0783e20f5a77dcefb216a3c5416590669df73bec16382cd1e0d3bee77d82c920b55b0e06b80e7068d5b0618b82bead7f0c5c18e8680ad7b0a7c1df56958bc6183cb4a963780c218327cec0471f394ea6368822d2c6d43ce0f481aaa14f00c49d44ec39d86429c14990f2ad77119401b56b98232052ab5bc32105855ad633382a2ad6711c428556b1874a05ac1d656af864a0a1aa8ec57d2a395ab670593dd245d5aae1db8186ad53156c0cd96a92c1e16aab54c5a50b4e14340cd80e2ad4f065c2d356a58c36399ab51c0191cd623f2b50c6cb2b915a7e379968d0da959f601e807caa1f21a43364e6bacfa39aca879050ad3b090c14b569b848648bab4cc3a9025e1b52b4bd68d07495a562f1868524ca183ab46c3612d2959f6b46967cad2b0d8c01b5693803223f2b48c327050d55f6035957cad1f425c83882911d455a3614a828f1cf15a2e0cb820103815a2675390d32d0f0a4c84d5685838e071410081aaad0702dc2904de59d46379478f56818da60e92b3fc20f0b9540a687e90d1084640a2b3ed0832a1e3a42b3dc36908d159e60cb85aaacef049c09486d4aceb04cc36a56738c9e1bac32453cb84164f2ab38c1c302e20712b37cec511163cb2b36c3b3074959ae11282a4accb2d4c1378d52a97702ac0e1498f931e03c405594baacbf0fbc980550387d2178c34682b10d02540c0ce8e8f0e5e0f62a81d5032cbe342aa81d65f2a061a341f4940b1a25597eb3285e30d1a0ac4342809d0d020fa405b91bd293213fc17e831d04b20d3c06b8113006e06640e155038d1a178c15886850d02150428584652cca1bd4306802922da1a5c1f4965f01b602ac17d832d1c421a9432f84e70b0e540ab34c72b0da9597e2f1868d05621a043428541013a0fa435580f10832597ab32c6d926631a348cc4405880a4cc2b2fc19507b1594600d802900de01d424b84e6ac9f285c74e96418ab214328dfc745237d) (q (ReplayFast.packedGroup 6 0x162c4ee494d8b162532bf9c6d30b5547068a891c122995fc604b809b0e221c4c17e57ef861a1d3a75ec5991d795fb61ef96c4a65f1a3499751678d26459abf5c02f0971539e04e809b29cd543e36686d10c851f46b67829f2a1e1f42bf4c29f2e955f9e36c97e58d22465abf1c35f2d895f8604d809906be467abefc3b323515f7607080df11be107abedc09b01321054ac457d9903a128abebc8232ea55f5638882faafa7026c04c97d187be0f62bb9c6ef0bd25dcabe7c34f05e927ee34789faaf9b12642904369806a00cc1b457cb8d1e1832ad3c6ef2b4d4746a52941310be1ae48e8526d85fa0bfc936929eaf9300cc2ac97238b565c8c2d25597ab2e529296cc3e925b15f1e27c85b50b495f162f1803305620d9c458931b233e15040d1850aaf87026c04e931aaf830ac41f088432f7f0bf408680baa5ab1b646e992d51ba95eeebdd8d78af53131426597a8af7b13ec33f57a9af5237d2bddc4c51be95ee60b283a6a30316848c057b78232053213bc221052209dabdac53f0a8e19faa34c6e128d156be57d8c1b048e2db2981c06126061252aaed5af2aba2f02bd9c6bd06d55ec636c86d70cc15ebe36c805304c608ac12f87170e2a3ae496582faaf5b0674a8d52d9adf64b62bd5c2150b9947a68f485f6af5337bc0309796af4f0c4c1828ddcaf4b0884bd1c30504e9203e40c880eaf43145c24b579f8ee2028abcecd7909a635c2bcdc1d92d715e660809052935b1b844d657978db24a02476c1370e2e1b5c49e88ecaf2b1c3cbc9c2170ba15e463c7837b2f1f11541ff578d8de60eb2bc5c3572f130a7c1e257878d1a17a43405377a6ee1432bc2d09b1f860dec87f54018bb61a64a005783a3c25a72a76c1e503be53b2430c3550dca09bcae5861f10c21f82bc0c5e92eff1a94340550b853a542ab29d6532d9d15e61968578aefb0cecb335545853e5512bbdc24728a15de6238859d0a255ddeb3b8036aeeb1094a42c69729095dc636a864d046a5dc2bb9c6a50c855dc6192839505095dbe12587e2aedb1a9472a576b8d22183a72fc73b1d62397ca9e56ff8a8e5bfabb4c5011d39547e2a3853f27193c1e0f58f06a0b31bbc35286449ceb4164a8f8e74a0b34164149829120d5416682c829521155d9e0e981d71fc53a1e1478e86aecb1c640e156ed806a00b4013802107c657f2a75c45d09ea53ac23f404f809e5bb25c4cb8916c6092c56e5763a94e163cacb5555aaaa0f6abb0c6e10df15d7e34682b107b20f54368813111561a12baec68f0c295d6e09281290b4d5d6627e8474ad031b2cb40575784520e6c9fe4ea58a723a92baac0f500fd5d4e0e781050f095d4635885470e695d3e19182c2ae9b1b94137883cae9745341f791caae9341cc869828f21355d1e39f96fd0e6930965ac8aff04a22bba5edc243048e30925bfd74717b6090c5bf57478496091c5b0532181ee0bb499081feae5f00fcb975745807e01f2ba1c12102955d061f381c2ae7f50fc15d573d83d20f449b6458d8b1a1b7c37b91d52b955cee29f94dcae7307344c55737846218b414357358c1259cab99d43f235d5cc637a8660a3e30c1c8f84f87839e3e1ab97c29500f55cb61888824ae57117c29884a2ae5300ec03e57278dc21b7c61f572586ba0f02b91c1eb034959ee01a80332cf54a860e692a102915c860498303058e1f6ab8fc05304c60974b8ec6910c195c6e1f4868d28155c663a085d0ae2f1784327860e863f08c418f8284ae2b044492057138a7a11ac25c5711a75a128cb87c011002e2292b86c4c30a9d0eae26e83aaa1fb1a2487e570b8a761a8a1c1c06900d60e0ab84c5010b555c1e2db85a6ae0b0c9c145567f8b6a17223f1c7e32a7f1adca9f47e38fc61be2970c35725c159ce0308264ac630a0412e560f8d9e169c2d584732c1d585e29f850aa73f1a2c926461da73e1872abcc5090b49555e3f4922e849f093c91754ff8b2a59fa2bcc5d710ba21bc2bc85f8a787018482d4e3f860a38fa15bc2b705520aca9dec1df03494ece3498348a50b019c94253918c664d5a9c1c03d023603f40c896e500f94cc672584b92c7e00d41c88288a65314dca7852ed8a5615d4a7852b78a62117c2504239857e0aec11c867e886710f4219871aa44b076c976514f85da4e4444050fd8bc61a024fbc9f7100943e684b837b21f9437e07f807ea13f1b7caaf507b849654c275dc0fd110200f471d4a058bd222c24ffc18d137d160e36686cb033a285c1f193b28aaf04642ab858293f319ec28649f78fe226fa4ecc6cb229e16924dfc3570781262e07e81f5244a01f2482c3570ea90dde1bb890492a715f443a483d86ba0fbc1bf4579acb208f414e82f686fb01d403980710de65b7436883ac86ef15e44a98019137e20f450289d906fa19444fb824b06ee27fc2eb9451256e217c37087e912de48bcaad898a86ef15e4352837693b31bbc2bc492987c24ef21bec83d140a254c2bc807500e61924a8485d313ee092c1be9488907b00644df89530af201d4038801b004e1aec323865313ee098c1258f9f2af241ea323c5e100ea01ccb3945798af228144fc8019137e254c88f89f70baa092c72c885f0fd248bc4c5955b2a6a25ba2bcc9f906ee1a5c36e86f911321d6c2bc9617134515e61bb80e901ce1ac44fc86dd0df222644338697112620fc2bc8ebb0c3e) (ReplayFast.packedGroup 6 0x3f476d81c901d6019cc7483731cba0c7c1458ed11daa18cc3168edf1dd214e4c438767098a5d12c74cee71c0203f476d80ed1afa638c76882951dae3b649958ee9235a3b7c3199330a65703b406c80eb0c5a4cf41a786b1288a0f9499551ad83920c5429c91ad0afa3b940f58ecd27f6639e048874ea35b554c8d6809331cb004476a84a90c2e5112c71cee71c0203f4075822929ca50e476f86170c5a3ba429c8e6727ee3b72c70c07d001221cac6fc31f01263b52c6ec2d70695636e0908091039203ac3bf58d986e60a12ad3c6331dcd05161188ed5012608a47688ecb31b20c942be8ee503e2087c30b8d7d315e636cad381451dc1569e06e8231046617b401a95a72ef316747209778b1b73b4476585751dc615f4772821f005a009c078853f1dc205143a5d8471c01051622f806d007e4a243a9881b028a1d2ac57d89f006a604cc578edeb1b308c476a82291da200d40168027061e3ba4c6a91851dca15f476f98d78c7e604ac6ac30f1dd20c0c76b989f314d634e0f68156b0ab615476a58d1a5720c7ac67c31f1da963362ba81491dc607340be8eceb1970764c4352b982220c6495c8ed8b19308a49fa58c78632510414598811da14ace08992b2b18b0e6436a8469025e1572c61c52908ba13d2c60c45f094562fe0068148b17b0c6476b98bb864e6182c5cc3bd032562de0ec806906f64be490a92230f6e004c13d52f9801a003c97c58b5884620943cf982ab16707340e78ecb31630e6c76d58af8afa62b63978ee4a3d747ac03f58a7b15603cc0888e0102263b3cc538ed301b662bc76f98ad050d62be0898ecf022238040e6809300ce03cc26288750afa5d1477287630ece2094c43830f30f63b6ac56c03501ba12e2c55c5290a5662a677097131dbd629e04981cd06160a4445095490a5a14bc76d987b1dc962962be986eb147076c0e88ecb1d9e0584c3a8e00b143614c8a5989f8c5a3b9ac4ec6630585626e26d863327ce12cac4cc01d013a03547708ee70116136cc2d8edeb12f01bc08880f0b12b3b3cb4b837300ce01dc079818b071e0ebc1c68ed31db60c440e788252aea024c76898939daa624616b8348b11f3b94c47857131063b8ac47cee530762064b4b80f3094200440048ed900fa0e3c1c687671da640d476d588d81e63b748298763101a381ac45c1cf060e2092c43c093061a4852b4bd6973106621cc44c1631db1620e0b58ed8ad2f059c038852b0a5214bc76f8ee11dd2027423597132312620c379863f010e5a5ac43c5271afa062c1c983891dce14ac2978edf1dd218acb1f588584e647ac04158838a4e0274295852d0a5e3b7c7728ee908d612c40449184b1030a44c3fced9071e3b4a9f9c46927e561e60398d7d2e5e01ec76880390452010401b84691db9616ec3b985b30f23b5ac3ec6b330f71cbc774585b820a117c294806f0222616c772987b039e07340e58edb1d963b340b480991dc64614b868ee910622074251861b27ca0e6c769587b82226124082806d0a520254b86882d106620943d28301241b48340fe585b820a14a42a78831103a616ac3cd879039a60d47655879ae6e01b404a8529020a20944169847020a14a4b868ee2ae6f0c04181830506123b5476997371dd16166182852b00da041c2a385411dca3b8404a98591d9e074490a881d30b661de2619848b0b74adc2be85711d9605a47715859812a14ac036985d30b6207490a81db30b161d6c2e8ed7020e0a5401f807f0ec620649ac8ee90a8e15047728ee1256e15f42b88ecb30e3059477153598d663b5a6efc10f1c02617414a803f010109fe13f8233046208a417a83e107aa4d6411880311d9e0b1476a82810772087c29581051bbe3ba418798709bbf08c411482f50502377c7735873886a3b62c38c06d0126495c90c877d039a61be0ab8ecab0db14bc7745869b0d20084c35808ab0d30374c34986b89b63b9ac34c0350961619e25880dd011561969229863888a3b62c30c6b31dd1616e95b98590aea616ac2fc1791db1617626284c31c02616e0bd8ee2b0b305847655857871e3b62a7ed4fd0115615618f985387163b62c28d1fd1d99613e26a97f4aa2f03741909516aadb024cab6584d86e6612e76a93e31d996126771984782fe3b62c22c10706260a4cc21c4c51d4961062d091a0a6c7000c0079362a5234a44765583fb06e3b62c1ed4451da960ee76c983982ce05ac70084c71dc560de0b18ecf03964f94766583582ce3b62c19c3c907d246ba311c6290c4560c632886912a9d60be2698e04b05b0fa405581c6a7bb382c9ee95cab05703f40fa580187c26002c14cdb50ad2362ac13cd712f4235d29bfc54526fd609636c92b0a6ff4dfc31f80350971608e0e68575029d608608c874eafdf024cbf7581f8372606ac0ec061092d606e02b8140af43016c36c97a0b03320bc41384f4b02f017c0a057a188ca5e82886c6d72219603ec0b86d7301d605e36c86d70b16353cc0ac24b16a5367e2ba85711b3d364e6f985691b25604e2a284b8b023162c675580f8b163082c06d44528820bf2c05c6d7076e378abcbc05b2f2d60269039553300f00542505805a0e6426c1488ea6b007165c3835801a33e07a41ea57ff8412172a9d4d3a904bd5ff60bf8e74aff704c40d257f995e62b7c59057f782225fd602a808aace7125401a967293bb))))) (q (q (q (ReplayFast.packedGroup 6 0x79e9888ee703c3008c43b8ed730be3b3c081846b1dc2118c76e8529308e3b8c264854f105e209c70341bb80f20c0418498971dad01e60dd8e0100f212ec06c8ed902fe3b8cbfa84c91db906ee03c81bb1dbe03b426784cb30d23b8a0aad0531db9032e26c918880f301e476980cb0a5a3b940f88edb03de3b2c1bd81e51d9e07ac9fd826d03ce4a82065c26d03c23b3c0658edb03da07a40f88ecb27f63b940aa90a11dc505562d9874a819709b40aa85b31c02032c0f08ecf00f23b4c03581c906221e043d281fd03cf0364075842108460d3c76b40cb84da06ec76f80791da603b404a809101963b84766846b03ce07a40f58ecb1db63b94c5b85730962136477145b384da01e476985b30122000c0068ecd03ce07a47658edb1c764dca2d9cee704da06ec76f80ed0b663ba431593571dba4c6482952ffa42a1f7e3b390528b6709b40dd8edf00f23b4c03581c901da0c4c90a876720a63b74138c46325fd078613680791da607240f081df03c6636c765426d820204143ef41558c2e06ec76f81551c0261ac0dd8edf01da12da0aac5b300f23b4c188827104da3b6cc4d81548b67185c0dd8edf01da16cc76e94f5a6ae3b9a2d9c0791da601ac0e4804120a653d43b1826f0f0e2094048800d1d9a05240f38eca837701e4769806b039214ac0dd8ecb03da079c0f08edb1d9a3b3c1888091020a209441685b31c0213142a7484f80fa002425145b383763b2c2d98169109d223e25e932c909f06ec76581e103de3b9477185cb098615c467445b38a5606ec76581e71d9a02440e480791da601ac0f08ecf020a07b476d83110f02213c0f78ee5315e3b8c2b885b2837714ac03c8ed30392223c7678105037615f477281f103d6636e76d8ecd27f60c441bd98e6b15f138c77341bb911e3b3c295810510ea38040dd9848911f14ac03c8ed330be077c0f281e31c023b347728edb020215f444741bb8a5601e4769857503763b3cc2f81df03c638047668edb0202223a0ddc4c30a5604140dd8791250720d42a741bb80f23b4cc1181bb250562aec1a8e008a7714dc76f853b0a663ba4770846b1c09626e8f68082b0d34e8c76e54f580f23b4c03581c92402024476681e703d253d2c28d43f05855ffe2f4867b0c8953d69488edaa5070dec76d51ada5c60b0a587c10301fe1f7e767985f1c0106ee0e481ed03d207c476593fb03763b923eec0ff2e5d05560f681e930a23b2a03ccb0f00f23804c2b986880f3055458781e11d9e03f40f38ecd03da3b6c03c80d901d601ec3b1876b0f8a1f7c8d68285063e087c1148ed51da21f7415092831dad46b6c2b8b0e82ab2c3c07580e501be35f401f80411da23b741148287050a1bcc1cc815527e52c3e58791aca657614c76d52718c660a1a8d6cecb1c0246b49384b0fb08e2c3a938cecf03c63b6c0f28ee503be3b34075932b050a63c41b98ee923fa14ec18a878f31b6115407f9270a6573b3c0f18edb03be3b3403c823304623b541ee83bd04122c4a8d6ce0100f203f48d68ee931e208a41188ed11daa00fc03d87630ed61e1c3ef94f51db61f7499554f5839207a4c5793fb029546b6700852f235a00fcc718ed0a35b01e4c7580fd039246b403d800d288546b60338079039203f4c75925d24023b3418a81e91db52c3ec34985f1afa06141c38391161e11bcc4d4b0fb0be06147718ecb00f23b7c2ba8b0f2ffe2cf2587cedf30d20e441c3838b00f203ac0f58b0f04625114a7a98f10c2e17a477491ad0c852c3e0f58ecd1db62c3c76a586980f203ac142831f046661a476a8edf31563b2c76c817f1dc615d4c7481f103d63b6c7668b0f87ba0ef458758e980f20c7c0758285046661a476f98ab1d963b640bf8ee30aea617c2e58b3cb1573b540f681e703de05a476d8ecd07ba3b9477183bd0ae22c3a03cd8ab1d9660d403c58abb1d262ac03c58ef8f22208c25358e981d60a1401a807931d2626ec4d8ee6b1d303ac142802101b201e404584bb30be3b3c18f8ed501260a2c30b81c91dbe3b640bf8ee30aea041429584a73012207c18691911db6052c0f493fab15762ac30b8ee70c5a18cc7748edf235b03648ba8edd06e6617c767853908b6041425e91ad09463b6c40f81e903e246449fd92251dc962ae06c80eb050e0a2c010803506e6022c773985f1d9e138c8ba989b1dc63b7476f982330ab464c9764079839203ac7008079287251141458ed131de3b541b998811dd2024c1878ecb1db20e2cc748ecf315604040ef93fb0e9d01e67738e0100ce072406c80eb0c2e18b431986311dd23b7c29c80791d9607b40f381e11db63b347678315012203f4733877d1dba4864c2a8285063e087c76a82a1058a0ce41a58ed6b0ab039406f8d7d050262041cc815527e63b4203ccee70c5a3ba43198edf0a723804c7980791dca07c40f29854b1e7380406c80eb050a08a476882951dae0d3c7008ed9052a3b5c222843530ab63a476740799dbe15f4774861703920dcc0a78791104663b42548079002200543a78315061e615476d58f181d6627ec4f8286b1df3b4414a932b9dce4cac76b4e258ae238949945271a4e23b5ac76c57d094d63ae1b9831f1daa0c3c04980eb050a08a476880210516072406c8ed931d6022cc34817f09763b7c77185390aea0414c0458eb9c02228477385390c663b7ac74cee71c02) (q (ReplayFast.packedGroup 6 0x49d4769806b02563b34048812d0f2e045c01883ed03aa5c2c13698bf0f1a169c29385450a8e15043c28edf1dca3b844158fa508be0ef4c4e84f48b4f5c2c097812d1afa1e74019970b0b4e09b40958ecd03aa49d4769812d025e62bcc5f878d07da045c0188679313662e476a467980d635f433187290daa19e4b3545a7ae1609b40958ecd01221e5c0ea92751da601ac019812d025e62bc3c2882b317e1e341f6811700623b942d38ee11f4a0ef476a989b0cc613d422f98c68b4f3b34c6885a70a25634603586630cf659aeb358ed4b15f62bc7728537318f604c76f58af9afa604c76f98af0a623b82c5fd70b04da04ac76681d524ea3b4c0358091025e04b43cb8d7d0f0214ac2948edf1dc218d4b8958af8d6262a633b989f8e521b52b85c26d2e156276331989b1da95c2e774989d02563b34048879703aa49d4769806b314e1e14415878310a200ccc548ee52e16186c76f8ee72e2612d477084d31c0e3b72b85c7972e16198cc4f58a9b14e00cc98f8edf1db249d4769861b00d604ac76680910f2e075490a8767103a059cc1c884f1c01629e29c853531516276377989cb13f04ac76681d507da49d4769812d0f2e00c4c4d8ed5044a0ef4c4f82a11db20b140b38e010a5e55b414890a71da16276774812b1d9a07541f692751da601ac048812f025a1e5c08b80311afa1b542f4989b1daa0ef4297989d0f01627e08b87cb313b1e340c9589b8586536c15e5275b0ae49d2c3bc6390c821b52b72c4f507726272995c03331ad49d601882848f2f1e5c1808031050a1e5c93a8ee9062a4caa0a8c15123264adab70c4c530ee3802429c36302560e6c42952758f2e0c04018989e92a718dcb704853a9b6380c1ee4797818a0c0408b8033003e009401580791da60c4c188830506163ba476d8ed71daa214cc4b8e0112a60ee4af283d107923b343cb8e1b1da21cbc77292752dca3e92c40cd7d0f3b188c77347979da60c4476d83131dd262b4769830b1daa0c4c774867b1dc2198c1888edb12a60f4476683b9060a3b5c03c802b0602214cc4b8e01004a3de476780d1022e00cc7d287970f3a1d9c41584f50012117c76f95c7097642824a9ced3060a3b5c03c802b0602214cc4b8e0106223b6c0128f791d9e03c41858ed506263ba406880c5006600c46be82c3235e0d1420f83630e5e62043528ee5025e604c76589531dbd214e76983131dd2151c772830b1daa0c4476d80d1019a0c0408b80310d520b0c1dc83d11d9a3e943ce88530b61620639586790da961a60ee9837071a3b6ac0cc1db03a23b2cc448ecea5ff019c296826d25fd4b4e01a84b92e26604c25a85271dc23ba49698ed304623b543338ee709b6134c7008edd08ba606444f52d38a4e3b9c25d84db09a6380476e845d0082227c87d882f0522209c76884f50456199c76a48778d2e087c01a80210c2e17b4c3483730de60a043228ed310ee0c4c13d8e0123f21d8c136905324ea3b74768860925a561a6018807902ad56a632c8ee6ab3b0d84ace95a8b0cb0c74078834f0a8e515ac23c1cd000a4982c1ec1d90ece01a413698871daa1d8c40c800d002a209418883071da63b5cc688e01288a185c31f88731dbd4dfe0ec806904da5de4bec87630ece20643c38149001a0054b5a8ee926fe3b7c2958873310e185cc1e57d984da35f48298edd08d201f425d84c51dbe3b9c31984b4aef30764034826d00060024002803f02923b443c892092882208c30b88731dbe18fc77496b58a5e0c5490a56a580d63b540498763104a3b64a78cedb03b23b2c0e790df82c63b3a712c29321bd22b60e88edf0a563b9c2718e251dc515fe76e8edf08b614ac036809d097609b403c853f29e23ba4b528ecf0afe01bc088989725324a7c18d8ed31daa3b6c30d81cf2fb2621a2bfc09d0a7e53c47748edf1dba01e46be8e0109d25ad430b861b1da6510418c92990afe3b4403194451ca20a1c76a8031006a629cbbc88ad1d955ad6295826d1ccd5a9676f852b1dba09b403c985f0226380494c96a51da553c676f8edd063a53c4c328ecea9e301e429f831d312e3804295826d29e2185c73354f18a5601b41368e350e5e3b5476d8093039e0c3497f51f190463b7425d826d2d6a3b7c036852b08b653c435984a30ae23ba430b8ee51c6a1cbc76a8edb0126073c21191f0ad6b1acc7738ee92aa718acb8953fb84da3b849b9c5290a9d4cee2a28079063a625c00e88771dcd4a86c438ed4a14303f403e4e3b9c7607740e88edb1d9e61cc99d4e3b898a09b429c806d061e024c3c088250f0a46443b188231c76428430d8ed3288239447688373007e01fcc638ecb0afa601c91250a181260c3c29c806d04da1e1441188250ec61314c704e3b80da09b43c28823104a1d8c262861731c11fee18c834b069e14ac29f82a51dc24a2441088510ff63b5418787fd8cce1a8a3fdc319058a14fc7709289103648643fd88230eda13141f2826d05ae0c7c11882dd1da2547cb7c803f080601fc76d9881062a3b2c0ec87528ff751141438ed5043e1d2e18796b4854b185c1528ed3063239441a7834b07ca6034348865907623b62152c6170a5609b403680790c363ba42a3831d0d621cbc3318edb0b664a7c0788ed5013208941528ecc8b670c440388ecb03b20deca8c842107fe1fec3fe9209317e1e020f6d5530941) (ReplayFast.packedGroup 6 0x3b3401980310126025476a87951dc10ff60c98ecb03b6031c76f857d0f2e045c58786791c02617c76786b31dd2481c0188093012a3b5477083fd0cf65d3a1fec1551d9a031c76f81931d96045c1dc83d11db60dec91287ff07f919e658781931d96076c0638edf0afa05547668797006600c414986790c363ba43518093012a3b5477083230f2b150433d82c30346144a351c1931d961e5c0ed80c71dbe15f408b92068cf34eb4b8784a88b4f05fc70041558b4e3ba40aa8ed303263b2c0e98091018e3b7c3cb811704da14aca8e874f21be3b922d3d3590b4e055476981931d960c6c76d837b04da19e22d3c26d26b2064c76581551da619e476c837b1db6031c76f853903a61e5c04880690efa1e542d3811700f210d4971841e8cf3031c3518ede8b4f031c76f853903263b2c0e980910f2e045c1b9826d0e9d055601881550b4e2c3c28a8ed68b4f055442880310b4e19e2428c0c70a563b7a0aac03102aa0c943ced853050905561368edb1dce18b40aa80c71dbe3ba4351c5390cf3064c765809103a6188e08b87970e9d05560638edf1dd214e40c98ecb03a602440348797022e0dcc3ce8ed7161e0c7c3be8ed50f2a62e2063d1f11c02055430b80c706e6064c76587970066009401592751da60dec76d8ed90c46030c0ed81cd03a63b947678ecd0a8610dc9f18f791daa3b5c112829304ea47e43b186788c47064c76580c724ea3b4c76c837b1db647c4700862302aa185c1b980690f2e00cc00f8025005601e46be92b325ca3b5c21a841f04da1bbcaf2929d05223b9c76886250c561b5477481331d9a02443c188510d46198c1a483e11c354a7601981931d96031c1bd8edb0f2e055430b862323e238041b98ed925ca3b5c21a826d2ada3b549f18ecd0122229494e822109763b44a8b84b0a5cb47c4700862302aa185c3cb8033161e0a4cc308545096212ec9b1929ca5670c6c1908ed71daa2c3c149956ca4eb569c0aa51f1b0d600cc00f9866a35b0374258519fb17a0a12311c0c703263b2c297852d1dd23b943118ed321bf0dec31ac72f1db5055601984b903263b2c3cb81170a4e150c29e8ee51dc2076c04a826d240e09b40c98ecb00d2149c2a18ee503b61e5c29e8ee1012a20943b180330ae612d477184d109b23b748298e00818f031c2a18ee503263b2c29381db04da045c3cb853d1dc202543a740c78066031c25840cf80fa001c13d40c7819e46443b486351c02031c76981551dae2c3c8298edd1d4b4e4477346238a5e4cac77441558062188c18c8ea4818f18d470080cf23221da43c791e709761e5c45181551dae031c3114635819e1e4441a84bb30be135426c8ecf1dc64fec8f88ed70c464cecc3641559dce134c0aa407f8c6a01fa451c2931c4a18d60038272819f064c76588a3019e074c76681310266188c76b80331afa12e431a98609147064c76581170291188e0c98ecb00d21e5c01988a306320c6c18b8ed31db63b540ec80930c4609b490a47b98f7238c2451c1931d961e5c08b8033004a00ac03c8d7d01e2625c07981131c023b3c0e681490e9e464404880030ed23b3403e8131026612ec4518ee69d4b14bc774863f050d1e7618c803131b1188e3db92e51c61169e1b98288832700cc0c98ee90f3a631c2d381931dd20c7476b83271da63a941948edb161e188c76c81671c0260e40b180831d9e1da421187a503f93a9614998aa8f3b064c774812f025a62020c9c6230b4e04ac7668091025e04b43cb8d7d0d663b5c18c81930f3a3b9c752918d1dbd3a96769806b0a7209b43be479d8326169c3598ed706323b4c035812b1d9a188c0488797314e1df4c1a8ed91c0203f486f419382563b342d386b31dae0c6c76d83171daa0ef431181170f2a064a33cc083097612c2311c5a701de036c0958ecd025e04b401980250056075c0e581d51dca3b3c76d918530be3de41928ee91c023b5c769919f308a3b7a2d3c02b0cf2169c76786231dd24acc9ac45a78c463ba4297812b1d9a072c3ce86231dd2169c015802500f219e407880f324ea3b4c03580910f2e045c01887810f061e34428956d0d463b5433191ac8f3b1e7476f8ea51f4b3b8430b97129d4b188c77485a70056009403c867901e203cc93a8ed302563b343cb853526823b7c30d8ea51d9e072c7d24ea581e6617cc2e8ea51c014d0633c812f025a00cc8cfcd7d09721bbc36a86251dcd3e96c1d97108b4f00ac01280790cf203c407985a71db649d4769806b02563b34048812f025a1e5c0198d7d1dce1e7476f88a30976134c26d8edd1c0201041498ed71ef23b3c0e590a125fe1d8c77288250e5e61b23cec02b004a01e433c80f101e6169c76d92751da601ac0958ecd01221e5c08b86231dd21acc29c8ed71ef23b3c0e58ed90f024d043c692e28c4700cc095812d025e19e4015802500f203c46be92751da63b9c31198af01e6169c76d806b1d9a02443cb81170e5e1e72415c38d1db119e62d38edb24ea3b4c035812b1d9a02440968797022e0374293826d0cf220ac3598ed71db24d0421a919f068d20ae77485470f3b3b940eb87810f1a064233cc5a71db619e476c838d306d19e629380dd0b4e3b6c93a8ed300d604ac76680910f2e1e043c2878d105619e477486b31dae61cc1a746798a4e045c01885450a8e150476f8ee51dc23e9422f96e48b4f))) (q (ReplayFast.packedGroup 6 0x9b41628ee7037638042fa876b1da2182416b8edd09ce3b5422d809330e63b6c81a881d1db218d4250402f8686185c773865f005e3b7c15287b1b0e6514a3b5c291044200fc04082570f621daa017cee70c2e197c03c802f0a861ffc2a28ee88fff1a5ca9e402f80ea03c401784b28fb7185c0dd87971c011ee613b803f23d508d611a82868f3b10e476746699dae3b442bfc31731b915ee184921483c30d2c162874a83773b9c2bd8ee903763b7c26d81e11c0906ee0dd8ed72e6e60d4765985f1d9e09b4c24839d8a5607342618575073a0044c04457b83764d621cec4c30739079e26d863327ce12da0ddd85f1d9e62640f38ee903763b620f3d85f1d9e01e499d857b1dbe616c77041bbb0be3b3cc4c81bb26ea3b74c2f8ecf09b63b7c456985b1dca15fc77041bba6ea3b74c1a8ecb02fe3b8c0dd85750ae63b7c0f38ee483773b8c264985f1d9e14bc13698351d96073467485cb03ce3b7cc2d845b03da3b8429f81ba8af7150418e98968aef0694766439d839a15d40f642f98a5612f417c407f9dbe3b4c03f8ed10aee618203fc30500da09b429380dd018e01e43598ee90a82151c7708ee5012a117cb70839d0f06209490a91e70ec6207477384a1314a15c41b98ee300fe4dac700439d83a2076c7678ecb30be0e7470092b710461db40414577860a0cb42a08ee10a8e3b94b70809504da149cc2c8e01007e61d494281d11d9d0eee1968ee90a823b842a38ee52dc2117c04a821f00da09b429380c700f209a411482311da23b5418182c731461e0c90a89cb0f9a20749f484a1094619a4c52857b0aee15f49d08ecb077662c23bfd2d324e114ee76c853b0efe3b5a29dc30d053a024cc5980fd00e6019c063832d0f3a0a547738ed1316a08a429387b90ffe01f429d8edd00c21f6a3ffc52700e6031c01c80411dba1f6e82d93911dc214c476f47b988461ee229dc4bb098214ec76f8ee50c664c723dcc7690f4a60aa3ced8b306e63b5c58780c730a63b6c211879d1db20e3c1c883871d9661e4c2394428f3b3b6c76a80991d9a56241de88f88f2f39443caced90eff0dcc1c7838b07220e1c765937f1db51a8e1498b0f251519f676581d9252119e62f186128c6b15f40b58eca8c47073c95445a7864e18b4a5844a988c660ba1cec57130e109aec318ece83270c643ce415583a250ca063cd7d0066031c76f81551d9a04c409981930a4e14e429b85311dd23b9477085a13152144a0c9c1930cfa3b3a0c9c0c71dbe61743118ee9073a3b94254985f1c02064c765879700d209ac2d3826d0cf24bcc0ec86348953188c77484a91da60e747728025005619f4767985f2dfe38041498ed68cfb169c3118ee90cf209b413581931d961e5c08b81cd240d188e1ce8ee50b4e09b413580c71dbe064c7658797022e00ac03c86b31dae188c76781cd10ea3804c4b853f1dc2025490346238b4e1acc76b826b03263b2c2548ed304da1e5c0638edf0c361e522d3c26b09523b4c0638edf03263b2c3cb826d0b4e3ba430d98b71db60c6c9ac45a784d612a476981931d961e5c08b832906463b6c76a81d906f64a9a135c26d018e3b7c0c98ecb0aea3b8c2548ed3073a3b940aa8ecd022e09ac0e681d9028e3b3c76d985f0b8a1cbc70086a31dd23b8430d845f10e6207c8c898cd1db109ae3ff8edb04d60c6c19498611dad09ae13586790cfa3ba2135c1931d9612a476986231db20dcc3ff8edb018e3b7c2ba8ee3073a3b940aa8ecd00d21e5c03c877d24321dfc3dc826b0b4e3b5c21a93e3083e3b541dc9257058a0d222d3c2930b4d1ee62548ed302aa3b340c98ecb00d21e5c018956d114a3b5411083d127c24f8c768941f058a10843ed8ed68eff186cc3d46238efe1ee477486790c451ffe0c98ecb09523b4c3cb811706f61dfc3dc8ee90cf21d3a3dcc1931d961e5c08b874f0cfb031c76f84a91da6186c34b839d1dca05547668033012602543fb8ed51dc214fc2d085130cfa18123bfc4a91da60e7477281551d9a031c76f803301de188c04980951daa3b8419185a10a263ba433e861b0c0a1fda311c1930c463b2a254d8bd04da055476681330262064c7658797022e00c46be84a91c02617c76781cd0efe3ba44a98679051a0dcc3a7477f80620a1495c93588953064c765826d0f2e045c01884a90efe076476d80310f391a8e29f91808953031c76f84c500060ff698c807c873b00c41fe8ed30d460c94c6c83fd1da61a8c19281931d96076c0638edf0afa0554766813302621e5c08b80311afa48943c8882304da488c049809500223b5477084a907a2185c8af828d0cfa0e7436a46a39db6031c76f811703263b2c35192250f22208c90483fd1da6076c2be80690f2e09b4911988731c91a8e1fe8ed306e600c48cf43fd83263b2c351837b07fa3b6a351c0c71dbe1a8c774861b03263b2c0ed857d0f2e045c13692f924450ff63ff8ecf07fa3b5c0638edf0d463ba430d87b902aa3b340c98ecb0f2e045c1b98ed9086a4f8c76a809310a203f47108e0090a3076c2be92068fff0ff476b80c71dbe1a8c774861b0ffe1ee60638edf03263b2c08b831706363b5476d837b0f7248923ffc26d018e3b7c3518ee90c360ff476b81931d9615f43cb8795b16e3b6c76c843524891a8e1fe8ed703263b2c0ed80c71dbe15f43cb8117063a09b4903867982aa) (q (ReplayFast.packedGroup 6 0xe24b1f862b1dcd02a6054807f1dad02a60dd8e011dc6133c063807902ae00bc07980dd01ae03546be811303160e4c1c498952c7e11bc3b18877006e00e403e407f837600bc1969889022900be03f8edf03ae00bc2a198191dc900be0eb807f1dbe01d401780a91d9607640e981db1db63b347728099230a6182054c0e300fe3b7c03a802f01523b4c18281bb1c020a4c063807902ae0dcc0f0876323f2478c13982791daa001c30b809b2e264b9c0788ee11dba0c8c1358ee883c301fc76f81bb1c0200bc0548ed305262c3c04080831dba12ec97b41d781c601fc76f802f01523b4c18281bb1c020a4c58781d71dba0104265928526c602547d241d781c601fc76f802f01523b4c18281bb1c020a4c587806708c6075c90a80951dc2078430b936304db12ec8c441e180fe3b7c04a8ee10a7a53d20ebc07f1dbe075c258807f1dbe00bc2a2986083af06ec700802f01523b4c25d86a281030104265808081c714b4772802f01523b4c1828b0f0376380414980e30cfa3b6c03f8edf00ea14bc2948ee91dc202748c240e3818e01e4b4b815680ff126c01780a91da60c140dd8e0105262c3c03c984500fe13142958ee901c63b5404d832301e201c476581d7115207820ebc1d907763b6a071c0a91da606ec700802f05266114774849b00fe038c76d832904da0eec765935301323b340eb98ac8777076cc56426d81523b4c049852b03763804262802f060a0a4c58781e180ce49ca071c0a91da60894049852b03763804262802f060a0a4c587806724e606ec70084c5005e02a4769830505262c3cc4281d90f3902a601798bb1dce00bc054862d30c102a60548edf005e0cb403c9359050e0eeca5840a98c661dfa017c1bb1c023b5c77380a9005e3b4c3198796805f3b5c054807500f20784017852f0a523ba4770831d013a03c2017c49903c2038c76a830b012606ec7008ed904da3b5c0548075005e019c03c92150f6e38c41b984ab1dd20c743c580f1117610d4be944ab9dae00bc0718ed5061609b40dd8e0100ce126404992150f6e38c41b981e1015201d4063807909563b8404e80f1063618d476d44ab9dae00bc0718ed5061609b40dd8e0100ce1264049878510021ff224cced91dae4ccca7841e181c63b54112830b0376380476c826d1dae02a403380ef0a4e150c29e85451dca3b8477481e130d2076c76541e181261e0c3e681e081c706ec70080e3052219a2071c26d1dae02a403a802f00f23b6424c929f01c6149c2a1853d0a8a3b447728ee11dd2088404a94ef0626479c2a488a489333b641368ed7015201d40178ee70376380403380791daa024c18592110f6e479c255849901e2149c2a187831dca1526c3494cf1d95126676a809d121e126477044ab9daa024c13681bb1c02019c18e831b1dd23b6ca7896b48933189431586871dd2199c48940e38afe3b5a054c0a91dbe00bc03c84991dc2152476a809b253e4a6476985b300e23b2c0dd8e0101c61d4c18884aa81c707340ec80e28a933b7c01781bb1c02126477092891042479c3a485a71da60c2c71885490ea61e761b9983f1d95169e76f802f0376380424c8ee12512206c41380a91dce01e42d388971dd11d2624c8ee11dbe1d249208ed28e9300bc0dd8e012512206c90c822506161d4c3c58ed91dd253c43a5831b24dd126676f852b0376380413680a900ce031c03c809d25323b4c24c85b31daa0d3c3c58ed906363ba476d94f1310e1edc44683730c6b0decc3745b380f2546494f4499815201e404e92991da63b7c295826d005e06ec700806709323ba418e80f1004e01c476585491daa19ec16184090b663b6a2a4c52b0376380413680671db210d476d94f106f614eec4387b71c61126629581bb1c021314136802f00ce0c4c24c82911da23b6422284351d9e3b6c0e7857f1daa5a94c43881d109d12aec398eda893306ec700826d308509fe18f887f05f902a676f80ef01520d2c29380ef0376380403380c700f20b1424c8719069e0b741758ed51da2024c11182911da63b648b984351d9e071c76d80fd039e14ec18687831ca248e43e6827f054215da24cc0ef069e35f425540a9805e3b7c0dd8e011afa02a499e878b0a823b8494488230eda0a9401f8ed105d612aa054c5271dbe06ec700802f04da13143a4938b01de35f477480a91da61264770853f1dca38ec76a94e1069e12ae1c28ed88933149c76f802f03763804262826d27161d2477480a91da63b9c27887fb0a910a96262808084d7132c22e80810d321d8c40684f481c71e7476d402f805e468c773802f0f163ba43ed8ed30c363b7c30b80e309323b840dd8e011daa09ac8ee8edc84d7199c29a8041099653ac2fa865a81c71f6c7698ee7005e1e2c774831309a63b74071807900ea4a7c76a86172e2614bc13681bb1c023b8422e866709ea1f7c41440e38a8614f47728ee1012a12aa017c7db1da6185c77381bb1c0200bc99e834b1dd203bc180831b062e186c76f93571dba01040718eb10cbd038e0dd8e01097609b429796a5214209aa017c7db1da6185c7738079068600bc1528edf00ea038c76a8093061612ac77285432fd603c2255c4d31dba06ec700981925fd038e77384d300ea06ec063807905ae4a7c03184ab25a6038a152c02f0fb63b4c30b8ee7054a3b9431a87b12b5118d6295849b0976) (ReplayFast.packedGroup 6 0x113a1ddc3df08a10e4e0f5964487130d7cb6b42d98d961b4c1d342cb8e8a0f9c97842798bd2178c32b41e180e60782139c6910c2509c634b90fc84d71a2415c9495268508ce34682b10d0906ee2809346832702e406d91ab0579051634586930565038e349968281931b4436483a4818f1a642ed87d0815314b40ee882480ff0ca4a144079820615ea017c3e708a5004e00990b7059641aa009c2cd05924172007c10526a9003602d905a800f043416d9420800b00341b980131da601fc7658005005e001c43f8ed131aa633a003c1bb001e001a006c1bb001e00bc08a80131da6001403f8ecb005e02a476d800d1daa63547688229032500360548edb00263b4c006807f1d9606ec700800f005e03cc063823100f23b3492e8039007e3b4416b825c815300bc0098ed3001a01fc76581bb1c02001406880cd01e60c54bbc8ee900f61d8cc1e954080f350b4c1693e080273b6403f8ecb03763804007802f01e6004c768803f000a0c4476d83051dae10d41858ed5001a031c1a482d91dce01e41b9925d1d9a071ca164079876e1c140c14013800a0c4476d83051dae10d41859892801b00140dd8e01001a3b4c182831106160a4476b8edb1daa3b4476c84353121003600280d1037638040068edb060e3b5c3ca8232801b0014068800c801f001401781131dae0c1c76d83031daa0c24774830531423b4a003c115005d0016002852b1dbe00bc06e852f1dd214a4770846b25fa3b9a002c00f000e3b4c002800db0a601fc765802f01e6036c0dd8e01050a0a2c8ef8ed1052a3b5c77381130c663b3c76f814510e90016002807f1d96076c772800f000e3b4c006801330fa3b5a002c00f000e3b4c006807f1d9600bc07981bb1c02019c9008005007e1d3c768837304d5003603f8ecb005e03cc06d81bb1c02031c03c8d7d012602440648003001a3b54766807b04620f44a16876327c2457c3c3868d029260b42199308800f003c03f8ecb037638040718421000e1da413887a51d9e0734c154007815200bc07981bb1c0201ec1398003000d09c621b8ed881c7038c76b80a9001e09c4003807f1d96076c772987d001d09ce017807f1d96073476781db1dca03cc0dd8e0120a6020c76e985d099e3b7c7408ee2800f038c76b80a900fe3b2c01780f301ba06ec7008067104a4854900957d0ec61edc003808304ea12ec24f8617096e3b7a138c07f1d9600bc07981bb1c02024c04880c91daa3b3446d91ee81c702a4007807f1d9600bc07981bb1c02044c76781cd23de3b641b984350026024c048984a802701fc765802f02263b3c0e680f301ba06ec7008067104a48043b1804101064bd40098edc8153003c03f8ecb005e03cc06e81bb1c02019c14982911dae3b9c7688ed9022610d476781cd0152209490a8763103a414c0718edd001200143a7826f10e609c476f40a980fe3b2c01781131d9e07340498091309a02a2071c02f01e603740dd8e0120a601f476e84cf0027131477193a31dbd003e03f8ecb005e03cc06e81bb1c02019c76d81d9001e3b5c0718ed306f655d477380131da1038e0078ed701c63b6c119c1bb1c0221fc768803f005e1e5c03f8ecb03b203cc0339239063e3b9c1198ed50c62621c3b397d8801f038c0dd8e01001e0a5414982791da208a4769400f805e03cc0dd8e0100fe3b2c76d81d9001e5524769400f81c606ec700800f007e3b44135c229233d075e06d8284801f01fc7658edb03b206ec7008067005e03cc90080e31db601fc765802f01b6024c001800f1daa075c768822b04f209ac3b191f904e63974769427386f609ca13cc02f01b606ec7008293050a3b4a135c02f01e606ec03d8e0083af038c03f8ecb1db606ec700829503ae3b4c1bd88f483af637c071cedb01c63b4c13582791dba031c0498ed504620254770802f01ae4f0c768800d06e601fc76581d901e606ec70081d71dae05248f6972e84f309ac006800306e601fc76581d9005e03cc0dd8e010996510c03e426b80fe3b2c0ec802f01e6036c0dd8e0100ce209490a8763103a075c1358ed71dba020414a8ee71da25394a1c8edf0c2e0be2135c07f1d9607640dd8e0100ce00bc07988250ec6037406b80d5018e35f40eb8ed7022a3b641c3839103c23b446ef8ea51dbd078611493f283af06ec3ca8e0081c70dcc03f8ecb1db6076401780f301ba06ec70080672a9255d41498ed11dce3b5c009c0a9104a48543a787630f6e0014009905300fa09ec76e84c50c2e4d5c76f40a9805e01fc76580f303763804049800d1daa052470691911dba1da4829407f818e01e40ab987f01523b5c03f8edf018e01e40ab969706e600bc07981bb1c02019c1348293060a038c30d8ee9022a1314105816301061a8c3b191f9311e09cc007872f0de2485476d8e5b03aa15da071c0a91dae0c140dd8e01052601fc76f80c700f2055cb4b802f01e660ec71940a9818e01e40ab80a910563b6a054c02f02263b3c03f8edf018e01e40ab969706e603cc0dd8e0100ce073c0548ed3062255d476880e30c2e186c7748ee703ae3b74c4690531dc21d9c71a92a083af182432d95a909ba1c2a071c02f01e606ec70083112aea3b440898ecf039e019c7338edd1dce383429d8ed48153031c03c985702ad01fec4180c700f2055c01780dd037635f40548ee900fe3b5c089818b0726)))) (q (q (ReplayFast.packedGroup 6 0x4852549c7112cc12a0639f8409005d23ae8f0829a91cf0ac487e48038d261492124c80307d22aec12486e315aa1b6c1f28a930e264a8456285b7266a1cc4683880890070fa4566424987d22b341f48ac507d24cac5518abb0aa629841f08a8106ae0924569847d23d2175456a83e91562174c2eb8ad70d4a1e12124c3e926562a8c1f28a93156229841f08a8106ae239c47587131006174c9788ad70bb617742ef8ad514664a8499a8805101220fc3f8875b049248cc35a81390d3a14bc332854d23ee4eec0ea83bea66b10941f685b70fb54bc638c92f10a021482401c3e915760f94549855314c20f8454083570eaa200c5199525266707cc897532b87d22b345628713265316dc9515309849622b297fc6f10b6e38ba97ec2af04754bee415864c884f063421352f99c86121c32f51c987de4724ba652f58e3215fa979c1eb03514bc68de83e905ca0bc49f593cf268d4b9e37091d6a5cb1a949c652e3821e4aba96bc6512aa127de83890d1051e425a2fdc7130d4a53642fd9786884f27dc21352d3890e19e295cc3b703094ace2a0850aa54f078c3e852a1867a28ca94ec287288a0c6417a5273803600940379272a5335b6cb0c52918dea0eda1decff9077a42d2945c2d9064a38f293ac06125f549ce0a08186a4e314a48c7526f87de5c92930c3570799497636883632c31495638c86130cf2583a929c61309a6183a927c311061a4202920c3030f5d48aea5b85a4a44b04b4c694f6183963d826efc5e91bbd3b8e59a8ee2a447072c9c152198a6e63b21cec105073948060e6814ea3e313f4be451ef87c25d7a743c2951d0d40d60189034a3db0f9c927500d8d9e40324f7c68f13dd47ae2fa954c86eb17d41ba500b81d6402a8f1c5312a4547363a297aa8c6b0ecc31a488f8a56223a82cc5e920b1467e07a9728a30300ecbaa51578b2a5e528a5c5712651223639e888ca1bf1a249a14c61882e3182855c06f239941fe1f196d4a0bb0d8cb4c505387ca5be281ac01f2d5140362ac96a0a0171034b174fa587be576a0d0c5bf03413e7e3a294bc9c3f387cb5c4f67a31214821c9c5a107253d8607b81f69e8f074cba14e1785120a1c1b983010e9d10ee1ab8e16886310c421d871a9e2f16848c34849864619ec9dc45b18b6221243cf4e3d8d9638f2784c68f090e1472774c4e12a593b9e192828a9dcb0cd435086b49dc70acc34994d29dc31b4c36595d30b3e3b0276fc5f50cb131be39f83df18dd3b761088456889f1cfc2274edb8fae0b5276cc31304f53b5e27792e709d9307e41182f894bf297c60f47df87ce1f7a76ac28104753b4e1078c178b2e5c6252fcc1714bd3b46a1e86f69d9f13c428e4c178b6e305a766d40d0df1297e39e8a5e9d97083c2e74ec98d26282252fc5cf041e297a752c41b29b1396e05790009c77194cae04e338b6e54f2146c28d22960f5270ec2512a61148e34784fd090a148a70dc35f02624ef2706c5010e221a1434186cf0e461692702ce0101e216fcba34e018b7a1aa49ca4ddf8d4a4e34343868d1d5d35f6049922a9a43017c24a428d864a0a32227c44f0e69341e3ad95bc966b1a2ca694b298812113cae946798d1219e22fdc3ed0bf52c3e1ae88869617094442c883f13af5ecc2fc49d583761b3cb8449cbaede2c2a064c0c90c89244e0c6978a921f3d1c8068efd229e3e7a47cc5a10a4121d6295887491eb07340fb48db839a4982456c3571c39064e2f181bb0d1e19e4a4f822b00b20b840c948a58c5a5c12446c6ef0b721ab43984877890e5d72227c73f08a2113cb7f873290a32ca459a482b88de12c2400c32526691ffe0e68f668ffb00c401a940f13f6125205fc10b017d1fee3a294ac8fbf0ebca2547db8dde1cd23e8d2d70e691f360e1805703811ede14f95f48f630f8415897c52a0653323cec68d29391e5e02b80ba8f2b1a1417e854129bd1e1634595368f071b048ab477f806a0aec160832312d11d261e88e108e1b1a3415883e105f91c2e855907f05223b22351cc1315f22dac7298c148cfb1024b2546698df20cf492a46358b321bb438642998df2494c14c46318bc21944b0645fb853a0efa2a4c6df1a4214ee29d86df0dc21ae436d873d0e621ccc62889d513ae16e42dd83ed083610542058c91197615242fd8d23067a109440287f1077e0a7487e8d27053e2ebc4c78ab28bf71b7c2a4976f181515de1f481c08a771b7c29d857b0aee34822d9c69305ea0bfc1f0900b0a4115fe292852108ca144a2bbc5fb0d2e1abc35685770afe1b7c4ea89d719ce18c4397841d0b6603c2318c6df0e7a1b6c71785bb0c621bf444c875b0d6a0cf459d46318b0e1b7c4ea89d72f2603c22d9c21726f515de36f8d270aee15fe36f86e118a232ec20583af05962aca2bbc4bb0d2e1b7c37086b70aee15fc6288c9106be16ccaac86fc8c4b3d841ea45b391262264435875b0cda1ad414e833b07aa0f845d7457f8dbe1b846288415192110a619d84292c661ad22bbc73d0d5a1abc34b86df0aee16ec4ea89d701e215fc2d3c5872f2515fe36f86b70dfa224c435866b0cda13c414f8baf1a0e1a4c9df45778e7a1b6c71785c90b9e0fb42c385768af71b7c36e8d248aef07cca5f45498dbe2cea29dc6df0dba1a9469244ab813a01cc19395208933027429f94248027004c78b8efd058e3c22219c7110e32) (q (ReplayFast.packedGroup 6 0x20c4419881d0f4a128c1c88fd126de3bba79dc73d18753bc636a8b3d8ab62cf271dc20f0aed387e3598fc499833ec4619c6b31f9d2cf62ac80369637446435990d093f3037c114889b80a6098c2f0971e90ff3f4c7788f8b1e6e21047f14643845247ea31ec04324e118d69c98f5881bf138406f46038e7a1cca1c8d01f1fee3d8478943258b162cf2173c2291c46098a16cc39d21d90a6629c98ef029d068e577833b164d037e029822904c60c941938e5d04525a4431b86170c7a0b6417384bb09aa037c0d182990a56014cc12806f0906182c2438391013649749ac98c51e6e3f747dc98c1020e206c3b886031de20b8402746038086028a1c8c229064a5a4430b82d905ce12ec26a80df03460a642958391012e180c79b8fdd1f723eac77898c1020e010c164889b1035180e11496910c2e059c889852b0b03630440d882723c50e462418325064e397411496910c6e0b6417384d503460a64029982500de52541c8812f2d3d0e46b4886370c2e14ac03684bb1fba3ee47d58391012a630408383031f16207490a976703aa1cbc7e6432585b2068c029822900de1604192828701c2098ca4a81531635160616c82e7097613540d182992a86392430b8229050a0c048ef852b00da05e40b38f951fba3f3404a97d731810b9e114805305ce180c18f828501de098c23285808c0711941148053064a511414380ef04c6160624390fd0a190b9e232805300de08a482d809d304a0c9c72e968d13f2121c9c142d980a6137c0d185810c0621fc06f822904c6121c2419441064a18dc31a8319304a01bc71082e7088a086421c816105b25a7c4ee89d28c07411c0b08fde8b03037c0f982e790fe044495a82e7063238841d7917b2eae160214ccfd902ce443a0d1c0df09be135425d81a305320c7c43f91df1c92180c8218179221d180e30b80690a56190c6198575094e20746608f511eb6180c7b54cc1af3640cc0bc90fe9867411c0bc91168c8714ac3c892091046190c2ba84a685330dcc26f84d5097608a4029806f05321454a2282872d5e5a4407080ef04c6120c24390fd292a143408b8c33227e43ac86091270a5e041c0ec97ee986730cc0a681490aea07648954c338a5601a43c892091046190c2ba92b7218a43c430191288c8701a487a90c72256180e08398ca8533068c26f84bb00de185c14182990a56190c3c888230c0648642538575208e450c08784988c870c9431b837301be137c0299825045201bc8fe82630c865edc2ba8391200d190e1c88f3a85330c9431b82830c2e0dcc0d180df09be135425d8053304a08a40379043226e3dec087817904c6120c305848705320e448018cc103a647f43c88823226a14a408c913700de30cc2b98642998302742a0850b24ba4d62619c11900de387c321d13b0a8e1cbc0f293ab0c8603ec794439189060264a4a81332d3d0a6624384830de6050c04d851124ba5254b4f9135074e04cc294918520065d9c89d85731c3d068e06f84df09aa12ec0e6839106e6068ca2286170532110444042999efe3dec29598230aea63ba0d1c4d509be0e440f9814301be0a640d192bb0309068e25d84d509be0e4414c94390c2e0dcc08281cd03e6050c06f805300de061492f938b023222043c888230346190e30190c1224e44d429497ee8c0714ac9d643258de613540298e2326fe190c91486930bd6125a14cc4d509be0e441b98105039a07cc0a180df00a601bc1808327064a0c64619938b03460a6408c9141226e431c89585312fdd0e46114831f10fe0a148ef8301064e30cc14c86b322890a6608281cd00d20e748609127227e024c211852f23e64d7a0d1c22920b60d8c232982504c6061430184870722068c4fc86d521fa156cab840df81be045c9d08cc1039a0a641b984410291037e03782292786014c9c880df011a02640b98cc105320dcc9d084df09aa041471d910e81bf0384a1c861701be025c04d809919820a641b993a109be135425d80d1276a3f949dfc2c51c714ed69d6881f2322608c8fe9006a75b129cc60857522813f9606290c11e52400c1869127251e029a71dc1cd0a560e743a78121200d30ce61990ea9983056c0b98fc285334e840b684df09aa08a411e826900ee21fc14291df1c92056c180832702e6113471d829916373f943598fb88533443c58d8c33053215d488b4c33873a43d258dc39d22550a662118b1b198230cc14c53a182da05cc8155391a92a098a9bfd37f27054e2e7b58f7f1ef63d6c183839ca707014c958537f9c461354a4353758ba207942e453638dba50027fcc2330a8222c27f4c05904c53e46076850a8547089418582a28be31a342f882af0d013e1e1ce8ff89f0b3e140e981cd03b23fa27c2cf85039607547c84f859f0e3e12312c62507b94d660398037050e0a142ad93ec93f31504b4894dd0ab6254a429c6511c4514462a089f88347027418f94450de65a34a7d915f0a22214c0d181358ab604d29aad39726e13a1604d8e84a4ef024493b53538a5204140aa92d0879f07a41e797fa9c7f131471f534388124d061ef83d4a67b52a49da95f4a677163c5d0504b83a2076c7ca4fa780d201ac7d341d783ae022a7c1c06f00a25dda797cf8320964c847975335827a06fa978c055092d4a8632e9116a3c316d42d44ad78e665bfc39a4ad3a3263d1a558c0930606) (ReplayFast.packedGroup 6 0xc5402980110116036ca1c80d50452075c173815105c60b7c16280d10c4e1bcc30b92cb25c63ae4c1285870a2a3ec492f83952ee2130c0c28f8308e21164233883307a20e4228ac309062a033400892cb25c63ae4bab815b1e1e406c7aa83a18086429216cc01125960b647dd816721a90b6616280d1060e0e8416c975702ce440216cc2d900a6004404580db2872035411481d705ce189c37980f325c63ae4c128ef31f9e130c92f9771030a3e0c233954726de3f521d0c16902fe3f1216ccfe12eae44b20a8c2c500a6004411481d706e64b2c9718eb9074214540a882d902ce05a488c45158a2a0c3c18490131e0642d49c981751e9d145628a830321923c2c80b817527263d4a28ad0f71e3240940ba93931eb90b6600892cb02a20b621d0c0530022022c06d94390452075c30b92cb029e05440f682d99f5a0c0c7dd41ed8b0e014c008808b01b650e4313822903ae1bcc06e80d901aa4b8cc12806f2eae0e641318ef10c9e06d630185cb2475054600892cb062a0c3c1848fa92eae42ba0a7c0d1019a0dcc2ba814f0f22208c26184a68023014c11489f900220c048fd943881bf037c876830f2165037e1818309218500464fc822900a600448fd9444802327e4029822923f627e40f383a105b2076c0a8878902da037c25d822900a601bc28a8e49050e5a441b980e1036a14b40f6857d0022053c08381050f22408470f901c83db07b40838e4a83db14b40ed8e17198240120daceef036a06cc12e82630d220bea008d809002207b21c4c1250b420e22660c6b319813bbe092917d006d385e048920e88e3027436a84711f05190e36a84758b3a14fcb5942d985b227e4029822923f6392216cce171dde27e40f3815102e61e240b683a10286037c02998250452190ca2282872d5e5a4407080eb25160b6488c837302e611d479b812507121684826839d22790e261c4862503553cde08381431f0a3cdc79c852b22213ce6034874f242a0484904900530463fba79bc09301223fca23ac17302865b9c23a86f11f050b6616c90f6906719fc4194eef93f2014c11491fb2881385e4fc8053045247ec70b4e4b820a407a70bc05304520e840a189f91c925abc0a881732dce05b428a878903ce0a1c94580ef01d603841b9869701be609437887391f06180c23a85a12d5e050c7c2852f0d663304048812123fa385c3c881051046408480f92ed203933067fb8f871fcd27e60a881730742050c06f822913f23924b578cc08a733ff4883902b1e42074c29c4e1f9046452a44bd19330451e260ba81508a73011c3b043bd8a72129a0a8c3a10286037c1148e1f1c920a1cb5780db02a24dac0bf8cc082a30ef41d0822901be387c28a8e492d5e5a4414381510f125114180837309763cdc44b8f511ef9225e0ec811902921e3c22a83ff0ad6439c211910902f240f23c4d12d1eda15ac89141519c3e08a4b57828701b614540a887890d6643648f290dc8f131acc1d081d902a208a470f85151c925abc0a180df0f1233040f390cc8f13054470f8229050e036c28a81790f12407c8f290228f13054422082291c3e39241b98515074222047ac83bd9c3e39240298229050e036c07796af0742050c06f982523ca4cc466041518452387c28a94451c925abcb4894d90e22014c14380db07421bc412e871305f6037c39e87391dde098c07780eb01c20dcc037849b0c062cf40a883bd23fa1e240ec8149022e046445980371e72168423a47899ed23ffc4409031035e08721dec0df074208a470f8515288a0a1cb578e4906e6014c13196910de21ce407580ef0c0605442fa84bb0f1220441de91211ed2116c025847e877b1e3c22a8789104e482406f83a10452387c28a9445050e5abc724837300a65a44378873900de038407580ef0c06054459e8539060207641ff84011c9642d41de88970b4243ba725c3a103b2387c72486f100a608a4131944500d2108c72590bb020e621a725c053304a05e4725930d208d054629c84bb0aea1acc0a8932d103e46442b5814f03b23d520a8d0d71eae42c40ec81192f6e05443c790e108aa168480a8ff49ed70f841ea4f518aea3d44c2a912321ce42fc0ec8107012614acc044f51af6e053c0ec8f6c9e6f5a44b57944521ee44b47c090c9227214ac08381d90232024c70b4eef8452387cb488e551c913bae294854f2486028231ecf2d228a44ac7bf914101f60c5431e4a1f867a0cec50f460188b6180216cc2d92049387e114805323f627e23d3c6b321d10e8606f822907421e9c44d822900a601bc724828702a6098c07088b32e3d1e9e1d080df04521e9c72496af1c3e05cc6604e1f87421e9c72482292d5e037c660817f1fa63cdc2b58fde99835b9cb8f47a7874227e2300c06d0a72484a1d0c2291dd60a1c07780eb01c25a44b578e4900a6609403782630c021e9c1d083991de230ce39c86038c0617023d3ceeb1c9208a4660828706020dccb4896af0a2a02249b580df1c3e3d446198eef02061e9a7a8cfb71e673cc42b58fb29867108c6194e1f9dd608a4b4885151c3e05e47c686b31f2d387e70f8fae9ddf3ccc7e4856b1f8d33061148eeb050e0c0472483732d225abc28a816d02b605cc7c78cc11f7a108c7d74cc1998204143d3c1cf03fa5e3c3d34eeb80a6190a419d15f05f50e461c880fb020a3baa1c8d5470a9e))) (q (q (ReplayFast.packedGroup 6 0x48ec034863c850b03ec0838f0c83db079c31f81d72a85076e25880ef01ba53f20ebd86700420a140bf816702f205cc1b983af03ae3ae4008815103ce57e4b8a82f500263ae42588543121e172caae8b6c83af076c362863f03ae1c6416c87130e3218fc50481ed22bd075e0ed986700420ebc3cc8eb902fe05e40b9863f05c61c4416c87111d72075a171c6c50e360b8c757868d22bd0b8e362871b038e1b4c1eb8eb70b9a0b8c7648aa885c7380c3458aa883b7076cc33802130ee0e1c142c28501de12c20edceb902f205cc008815103ce57e438a8717038e076c17e88af1b6d076e75c87150c7e0c7c1d781db05b3380c0f6d1892719076e38b871503af0044b8a82fe836b1254248868f2aa1054602a84d50116037e23184d52359004602982290022022c06d80dd2872037c0f392f71135053e89984bd226d037e0da806f00a608a4c12801103ae022c06a80db2872037c31b862d11361bcc0a7825d058a05441b992e31d7205cc0bf8fdf208e3cb49c98f7e836b08a400880530116036ca1c80df0c5a226c037982503ae03543798637029e06d4971902b00a6097416283731d723f0c9c98f20836b0044029808b01b650e406f862d036a05d47b241b580a6004404580db2872037c316911702a30044029808b01be036ca1c86370c5a08a40eb86f301aa4b8cc12806f0b0e0544778838722fe44bc91d415180de014c11498250022075c04580d50b0e036ca1c86f301be18dc06e862d25c6226c0a782630c16097406c8eb902a211a436a8f83279206141d9923b0b965dcc80041518b0e0e1c1af836322fe0614714898f2475053e1cc8ef13189037e11480530022075c04580db2872185c07992cb1d720b9cc64814f03da037c0a881b503b61acc7d941db85b21acc77641b59de60b647ea41518a56130c2ba9171094d037e0088eb92596037c79586b31e25037e02980110116036ca1c822903ae0b9c0a781ed25964b8c06f8f931fb605443598fb502b6171c7ac415181be014c008822903ae4b2c04580db28720b9c131864f02a2073c3598fb52eae43620a8c14f00a6004404580db287201bc06a822903ae0b9c31386f301ba036497198251f265d5c1cc81b481bf004496592e301be4114359901e81bf014c008822903ae0dcc8a780df1efa05cc88840df8022014c04580f30452075c1b980df2596453c0e68069011e14bc412876f02a21acc7ac415180a6004411481d70116036ca1c82e7319205cc71c82c526e2440a0a7c151029e05cc0ba910a829f05440088eb9029e3c9c0bf8f1c829f05440a780df00a6004404580db287208a40eb82e70c4e1bcc1b980f325c6609404782e31e7e411408c852f0e9e074c0ec81db1fda40bc1d0904085c705440a7806900a6004411481d70116036ca1c82e73192037c1b980f3039a453c7be8f6f0a5e011c9df918e82a3014c008822903ae022c06d943905ce63240a780df00a6004404580db287208a40eb861701e64b2c9718eb902a20b8c1c882f9103e464422c817302ea3c7a22cc373000a22043598ef887230b8c0088eb91e4605fc78d42e38452004402981d725c6022c07980db2872185c06f814f0a560b9c31386f306e6609404782d905c605d40bf83911e7a04643a781d303b2076c7f5902d20720e86bb887491c220f2ca5143918a5607343a781191ebd0b8e2958373206e07343a781191ee205cc88242d985f20b6440d85f50ee248a4162937082a3014c0a8817521ee408478a90e3039a023c25e860082a30dcc13185f502a2001477a8f11072222020a8c52b011e0b6480e8f57039a60820a7c0530022022c06d94390452075c173861725963ae40a7815105c63bb413186091f663e749cb82f885c7014c008808b01b650e411481d705ce053c0a886171d72098c2fa86090d663bcc7ea82d9808e12f414cc45b05f2203c23f415180224b2c0b381691635053e9df814f1fae05fc7df414f80224b2c9718eb92eae056c0b3816920523ddc79391252dc640fa06fc053002208a40eb837325964b8c75c814f1c720b1406f815105b25d5c0b49125060e43a20a8c15106123cac89c9045272605d47be4151a1d2407c78981750c69037e00892cb029e037c029808b01b650e403780d50452075c17386271c720b8c16f86f301ba03649718eb9304a161c958864f02a2457c4198299036a5a342848c3285b33f6c1848fb4836b161c77881b4853308a4029801103ae022c06d94390de64b8cc12975724be0e54238818482a3161c06e80d901aa0d7c778923b0b961054301414f9c72033402980110116036ca1c822903ae0b9c30b837325c60b640a8814f053241240ba82631e82182408c903d0722052214cc0111d72014c045822903ae0b1406d94390c2e0a640b9817522310a661b982630c120a649c988811e4a0e4660f8790853300147b9935505f1054616c80530022022c06d94390452075c066861706e605442ba84c30531054616c8053002208a40eb82c506e64b2c9718eb90722014c008808b01aa08a403780db2872075c17381510c4e1bccc129771072a3bc417182df01ba4b2c75c82630c121494b59841510650e4618483151e1e406c86d939302ea3d5216cc011058a033496582d9062a0c241c883a12eae05a486d43a180224b2c9718eb91f6e3e34776817507423cc21c8c2d90612) (ReplayFast.packedGroup 6 0x1b7437c889310720ddc454807500de1654480855311c615bc23b84e691c701c40378137116e083c0c148a98b16240219fc33f0c8e01d403783770b2a13ac43bc48711fd0cfe19f8877047a22a243bc0e5004a0ecc323887713a122a6072802507660cfc0328a1512b6006c013825d1152174c4f386e30aa6556c970899291531a44012833f01ca0ecc323860d06fb121c4e8433f804a01cc038833f07da0eb41a986d106fa238c11e836b0fd22274a9d88a891c701cc0378e752ed65b0a454c06501ce035c039806f13c21b7c2c586fb112620fc1b5834f047a39d21bec647004a01cc038833f07da0eb41a9806512b2252c2a980d314be437c2438944867f18e4032833f12b254ec44e880b084a0cf431c433f8c720cf431c8425100a20fc31c802501ce035c039806f069e3a64845837f05220daa032c647004a1bcc03286512a110196072802500ca0ecc31c833f141e242419e87590dbe277a19fc639067e0cf419f80e5004a01941d9863906fa256c1258425100a216441f97b31cb10df631c833f00ca5dbcaeb894a867f039401288f107662454aad874f11ee244419f86df12010cfe1ab91d70ada504a032c0250de6191c07283b30c7201d4039807100ca0fb4bc6837d06a61b441af86510c9a1a5c47188a9122a23c447b890912020fc41f986df0fc61be476691d70482094c3a78893067e244443589a70bae504c22e8529110e047c8fb48e38c720cf403980250de601d403883ed2f1a1b44326869701ca0ecc474895b11c6252a474c073004a1bcc03a807107da5e34368864d0d2e0394323837d0ca20ecc3a788e914365dbc50548e98d6a21ec42c9317141e277c471c6df1d99191e07280250766006431c807500e650ec47e89430c8e092c4e188e30de61784326833d0d2e579c76648e381ca00941d9943b003223f44a186470cbe006412589c30486248c348823d0c7201cc038806f1d0e5dacaa886d10d9227141d686dd2b65191e072802512860ecca1d801911fa191c47189c52a76224c41f922f2ab62602471c0190de6542443cd76f1385191e31c80e5004a250c1d9943b003223f432f833d0de60dfc1b587e9113a579c37c437f80e601c41a986b92da50096012801910f2271c47e896701ce035c039806f11c60dfc1a78e7486ff00644b388e312860d5447e801b004e08f413195350c8e1f844e287eb0dca09bc1bf83ed0dd21ceca2998032c3d238e4a1801911fa18e400d8027136a238c11e82632a6a191c3f389c50f820cf48a348e381ca1c1400c88fd0c72039c06b807500e601c41a7833d11d2092c4e1864711c62712474c07300e23e6c980837b209d21fe34c8ecc908f0d54973484586aa51c22c8c3e9016e1a4c17f44ed87d21a44a054025804a03941db966306ed009643c887f0c7201c40378025003613b447485990282060c0f98591067a22da2c8c01b004a050407380d7069e006431c80730b223d2413792df11e1164647d807300e201bc45b826f1f4239dc8448119007a164442288470f0e1da40a580c300f923ee03a807300e222dc471c26f1f42421c2ba908891371cf4b1544ed91c613b432988e889db01d403784ed0b321654566487f90fe0edc072487f92de4f444bb893b11e618e44b0911f12e6092c2ea96670bf121e694880e4843b01c4037821c81cb039435d883380e201bc0c49273041e0dda10ec21d03111aee2ca837681d343e47e040e581d222d409b80e528760064073807300e201bc012801b004e250c0a081890b0e26f44d889b50dbe427ca2d898106a60d541f1819d12ce59c41ed8e3d016e5c2415e40e980e201cc07483a307da07cc31c80e5287600644da818113c503a60f980e52876006431c89670302250c8a8889d1016491c216823d065a03a210ec20f24e506062c7858b136903968bc859901ca5c0ca6240e980e601bcb5140e5906646a4072864f01ce035c1a7807300de006c01382632d45039639d86e922f2039439885ad0b2e1aea072d1a91066196c07380e90d62035c1a7873b0dd245e407280250036165c35d85ad0fa206040a0807300de006c01388788303039406b807300e201bc00d80270302087443cd5032d8d20ce2cc9178901f1b8476647998baa58223c4c5531c3118e647d89a30f32266c3c489af01ce035c1a78639132a01cc037858b0b2a3b0a3ccc79913451e2631c86bb01ce035c1a787890f3316dc4cf4789932a1aec2c9963500e601bc00d802704c624fc8348e730526415a3a7c07500e619062f4863d8d4a181231cc5ad1346265439e92a28c6f0a547414635842252ea313c05f2c35180e34682b1278e0f6436386d10e361c944584601a70256349f245398daa0f4cb9f451587be1024af68b2888e35bf422744598dba1b8458443a18da21b3436986492c72543a1c8cd9b1d250b9e24397ca85c704cca6042d9ac9a21e435a41ed8bce08a430741e78b162ec20edd55d2b5d075e33390ce82a3075c31c86410c7e00440a881e71d72076c140828303da0444b8a834b0116108416283e5003e014416c816902f612c4076853d0a860b8c20181c7034a14e443f42e387ca11441d3871106be19fc82942d9858a075c25881e713561084320863f02a214f42a182d91e5e06142e5839b247644ac8238f2d1efe07742e342d99356058421c8219041a0e9c70d8f8910fe)) (q (ReplayFast.packedGroup 6 0x102c621835d19d20efc2a986e70d7d250e1d8894292e751944b9498393062a6c4c18caf1306006c4ca873b0dae459c67e8ba10676267c1f68eb10d2e58545fe8b0b10f5267e212880516162ff24c1c01b130624c24a1c9431885266e9b685a8932b006c4988cdf1307165c454496f803225ba00dc9310036260a4c9c6932331260e6808aa313031cf42db8eca92c310942afc29d065a526200dc96100362ff4bb78b2e803724c400d81af843244ba00dc931130624c4214898112c2006c00c873d28ca16dc36d86dd0dbe20e4717832919da2234a5a8a9680371cf42db86f7112606bc2af801b13261bbc3ed87d103c644ba4c9c73d0b6e3b2c54f41afa8ca16dc3788e2f07da44bc0f981af121e52fc54141af8032519437888390b6e38bc194841d225e1bdc44988590e7a06bc23b95972a962a7c68186a9296906be8d586b109f2591c28f81af26d9157ea3285b714ce243c62285d50abe221c1ab8bd29303337c49889811152161c2db945728ca25842148ce5187a2a54370801b121e338a4c1c5871151260666f893128ca16dc4b0842919ca2a546548bf7130230f450386f1173622a471783e90b0e0fb437e90e5297e224c09b81f30fe227fc0e049818e7a1b841f789ad03e6173448785870036338a4bbc0190dde2234ba3496199fa24c42db873d1d962a72214c961130624c42148c8312e7006437485b728a63e7c20797472bee4784730936c885325844988c7d190631d436b873b0b6e38cca29869707da29dc8b38b83225e07cc214496f81da52d24b0cc8512c2321a4b3c24b0baa0d54ab492ee92c3272c5f0495b85865d3c190873292b317a4b7b493787ce4e7a498c93712621ba44a5ca0319e52516345977e92872ff4597965719fd24fe349949c926f24c466e8c81126e33d46568bfb173e094419d893f2cbe310249fd70319e524ee34592e4926f1b5c39d9167153124c667d8cf517f65dbc596492380b6393248ac693016e0bf22bcc75b0af21ad22afc5610abe552c8ad94a892230064227840f08e25bec76e490f80321bbc39e9399111a38bc19494b4921b5dcc82c916d1bbd242636596b308ea4d12480c5e90d4a1a1a47fc553244d180e1f0860291fb0ac4acc823291f723ec1e8970891f71a2c280872f0d0523de91e97690d9e23ba479c87b2c2923c6758867307b123be28081bb2e7a16a2474c65f0c1d238e00c8b3d2af200da33bc5b70d9e1b242d286771071236e74e952b0cea3a5a467ca5104a22a7245bc6d5116b006496248a98b6e5612288c5590a2220e243cc58b17f121de3528a04907316dc9f84833882e1aac399480f9b4e1d3eb19961484e30a7413846bb93b2574a323c6a5295515be280868b247a16a48b2855b0349111620587ba86ef16dc53a42cb8d1a1c6a10ec6ef0fb61cc41f68697077e1af433640e78bd21a943408711295501d6347852480e7044c8d14025850256b200cc019004a0ed41bb821d003101c62ed924a80df00fc46d401b8baa52a44498859161e1584aa540198032245435d801911e2006c41940298d2e203a00dc0190d76006c012807100de0ebc22288f303061b84013c355026e475a00dc01911e2191c165801900ea01bc014801b004e20e443c807309d221dc13184970b2222da039c0190596191c25d80e70ade01ca073c83900320b2c32388f310f2006c0138263003200941f280e7004e196437995110e9e0b0c17b869311fd21e600d802711e6097447788790b0e23fc4548a07121122a63478487269a184c33c890d0d922444a88933d053e23da43cc07500de139c5038877121120e632382cb003201d403786bb09ce21dc45b86e10df2224c41f801b004e2424131953911de1644b2846bb8d760b2a323c01912290b2e00c969283031d141f392168033191ca1d83770c8e06040128219003226d42ff8893107e20e445a9573026e250c16592331302100c1b6835512cd20e62ff8893107e00640128745075e250c4b395bf119e248c1f3947710f1191e323837683ff0a3c6b441f98d1a1a02061c1ff018607e2323c0250c731d1410c92aa843b165c10e443b831a49ba1bec6992c290cfe1f1956481cb47e43b18e2481af14ac2504073921a194447e406587de5b248a6402581ca00941d98065067e556c039891511e22424486890111ee54ec36e85d50aa610ea039c02700360394012833f04c601941d980e701ae01cc037834f0cb239d219fc0250de218e441c833f107e2014a9281f306fa0ddc1bfc73d0ba10df635d8646867f0cfc323837f0d760df21bfc0e5004a0ecc4ad83572ab6264a1bec6390c8e039401283b3067e256c41c80e701ae0d3c039807100de0dac1b695cb047a04dc49b81830d2207cca9288050fe20df41d683ed2ab6264c1df829d26560bda1bec6d106fa184a19fc8390c8e0cfc03280250c7201cc038806f1152256419e837f11c6224c44e880b2a4a10940f983ed075a1b4441f836d11d204dc26e818291d30dacae5823d04e624c2471c6f90dbe2782454c33f0c8e22a4304807500de1aec273487f8dba21fa454c8a90c7220e419e953b113a202c323802500e601c421283ed075a0d4c4a5855301a625149698a5e915318e441c833d2a7622744058893107e191c012807100de54941bf81f306da04dc35d81829073191c03280e5004a0ecc48a890d0adf) (ReplayFast.packedGroup 6 0x1b8c0384f8787da226a7c1c8f1246a4df25c5c3ef17153e0639e89b49eff441c25e910e9efb1a3c3074f798d9619f27a7c6d31e9e5c1a238c6ad08e11d562eb94130ac21d527bbc0ad038d26d644e880b11321d6c19d97752c29106620c841713693dce39e85b7225e4a9c7174f71881234027b7c2152dbe0494ba042e38daa59dc17145eb8aa62c3c44944818bd612b424085592eb13db639e888d0dde16dcb2786bf032e1f427b4c6ef15ad3bbe06c8eee9eab1bbc7aa4f5f8b6e243a1a8c2e906a1314e0c48c5331a53d7675b86d49eab1abc3224f538e8a48fa636c58b14d5315e36f86e118a9314e0c58123031130be37086dd18d9271e9179535185d0aa62c58c52833f0f84019801f140a271c154819f01e10e8636383a0962f1b7458b405d80ba00da5adc58b181d2c5e36f86e118ad2c265ad8b0915d62c5c7a08b229e7b1b2479e4f5184862caa7a7c5b71e9d244eaaf86fb026e224c0e087f112253d3e1e78e2e86cf07ac1b34f498db21a3c9644c85990a065c2db87d09e830a7c8e0417182e205dc2284f3fa30e1cc279ec6cf0b6e48ac41c4f3b87d251da79cc5b901e13cdec09931f0e613cc624297ca9e5f1cbc2e74f2ba1fa4c6c354850a93f351144fc48038d221b6424392c905e2200a793d0a723b609742ae918a9e4b1bc41d24f2393fe086c1f28452874b0ebc1d24f1d80b201740e34f1b93be071a78cc59519ea16e4ac24f158bc2541c23195c89e271bc46808733064e0eb209ac13d02693c463a291629e1f2a842d24a9d8d222a72786c0db273527e6143831905ed0e664fc8610830f0e1c1cc81869e17135400895069e07162c65e4ef9acee061a77ac6f1083a16ec39a4e879d0e0cfa779d44528720bda778c01f01793bbe10183e7032e3bb63e680bd2e813b761f381c69d97567c57c4ec380b6071a759c211038127e64fc84e8875305f40b283a88827106c07844118822104c0784e9d8ab2156c28693bd0b513a5e23195c687370e2c1cd81869d270bdc7f482fa96372c6c0784e8f911a2f4c67a4e87a78a20ea742d4570a8e3952222c3af08893a0e10b807e99eb165439e937519e90eee20183ba81931bcc18d831d019139de1b196ee9ce716548df4e4d8b2a260a2dac5b51cc1392e20a833e9c7b0a04b6e4135833604d271cc5471429340e2058d029c670f848464e1f8a1219fa70dc0b7038538663a28215005d385e3a2945c8fff00fc3ff46a78d4e538c29e938c885310a49c64e09a87e0b02702d3370759366e14f8a5e9a071bc41d7844e9a035d443994cfd90ae21a4b2c4cf5af2603c2679c6ef14761b52672c6971071288639b81e31441338e389873299c31bbc352873899930d5ca9744398e7e10e454f4cc1822a27ea658c40b2fba27ea4c5c1cd0082262a643c5bb0d621cda642d0f3035616ec7174c838e6a57ac3994c7d83565d0263ac5b90b7631be206898e988b54d4a2f823d183f04dc5cd4bfd84a222b25f0c29f0d3257d49e9961497a7106c79d493b8a0224ea5cdd3d92b0616425c1c18b030e08040ab4b818fc62cf68dc8a5e922b0fa405b968491e30fa448a48db869a0c6c18e8738919f4afc17b467d8d9e1b4c97d45f383d257c2288c697067a3b3200dc01b11b62a6a00dc01b119e10242f994531d6219f437486d72fa60f7c39f86bb0b76144463080f10436114c4ff836718de23c49264b2988121cfcae9962d0e652c6e10d85d086cf3adc0d383671d651aee2db86ba803300647424471803211c256bc0191de12a8600c8b3c8a2b006428a4a9f80322b5a54ec019253129de00c925c94eb0064702444f8032113a135c01904d5126600c84988ffb00643fe4a67803252d251dc0191c11003600c800c94370064c32407f803201fa50ac01925b1283e00c969e916700644594a0b80325d1a502c0192bf927fe00c96fa93f70064b7e49e780322e024f1c0192dfd278600c907e93bf00649e549d98032416a202c0190809274600c968c931f00644c749cb803257924e3c0192bdd271600c89fa93870064a4a49c180324a7a4dec019284d26d600c9410936300647bc49a380324eaa4cfc019230903c600c80f0806f006401b497390d6218a467c8cf196217cc00d8a830e761b5c49f8ca8919f236c54d88db0be61cec36b801b152a3b2454c8a3b14a216dc467833b28a653a41f6930114cd236e2f985110dae006c39d8ee319bd189e2db88da8be717cc54d85f319d217cc66f8cfd2476006c1f18cf31a02067436f862723d633fcacb84772a59189e8d597090c4e156424a45f3803617cc2888973152e268c4cf873d0aa62a645518aa10b6e162c2eb94e914ce303452849afa666369a4d1c3e114762a8c5038a50933f1a2c39e871b0d8a2a644cac5b7247925ce54a85118be61cf400d83e30a2224fc36287150d8e1b04b6295a32b36260c2c3897306ea3b2c05b95b72001260e00c8cc892e7006439e820f1d9616e407891d9015a071c290894389fe348249fcec9166a47aa288c01b07c633742db8583033a56dc74e85111d1d17ce54e873d00360f8c6708cf50b6e06842c1819d2b6e5da474787310da645a419185f29263555c42f46bf8b6e5c1cb2085a888534624326401b9262006c4c18973153600644ca801b130624dc1f3893112e624fc374842919fa27045d08cff1286113c2eb829f07da)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xe0c44e880b11321d6c44987d3279a369cb0a833b020a1a7434d8fc10eb110ee37a86e10df2224c41f945f026e32f4107843a84ff09fc52c827f0cca0dd410586e10df2224c41f88910fd60d541c1889d1016159454d854b156a28b40a388dd1ec654941fa8751820a4baa2b2d34d159239142788f0884ff19941ba820b0ea209fc159856484ff1a3c37a855f183a4d342cd83b7222e09fc304952c84ff445c05b83e9058a1644a96827f1bc91d461ba86650dc2082c37c889d1016224c41f86f528be311415987510f56166c1db834921a20cf419d8ae68f571bd49a68487076e0d24584856d067a432a332caa904161bd4332859b0f560edc1a4961316651eae60183e906ea1a4437a86650b361b8437c8893107e51a4a2f823d026e342c7d0968b02ae578c3d5955130620edcbfa8b828f57345c2bc950b267919961ba86e104161be43328c0328d208f43a88d1725ae1bbc3888757936a2e9a3a8c6e10df2224c41f945f1122176c2b195688ccb0dd460186910dc21be444c886728d208f496b8d172c9a2cca2bcc87f1a2d15965f18f4116d9158630991050ba6159460642578ea2095a1c0c6e10df222448dd889910ce2ffc5fb8379180d0dd61ba838116b61b842b394128927083c31043818dc21be4449883f0dea2f2ca2f8d2b026e0e0465e8ab68703163cc08437584160dd41c0849314b61b8437c889310d622642eb9597276e294c2b08a57161e1cf42db83f7149a1a4c1f08a090af21b04b0344939f661b8437c8893107e517ca3483550926158c52180d30e7a26d4377875689271b847d986f9112620fca2f9469009222443f5835507060b1455f81390ac623842db8c0d01a61cf42ee85df159e1d1c3ed87ab07da3d8c12b43818702124c1ba820f225e304a249c375041e124c310c73d2555124e3709763003510ee1f484931c750e061ba86e104161be4449883f28be04dc7d9820f113a202c44c875b0fa610ec6228563181a0e048978bb91e82325a1c0c3e31076071c1c08bb88877083c370820b0df2224c3f88d0d0c4220ec71d843b1919124e0e393e5092518861058d0d107632347a08ba886eb0dd452c83751f662b1a1bac6211836082c31086e10df222744058893107e345462282b306e918867d986e10df2224c4358891180618848f58be306ba1d521fbc6e10df2227440588990eb628d44608da72c2a0cec7e24381813e585419d866505a1051e1fb814707010dd61ba8b6f1e822f921bac6e10df222443f58893107e51a41ba8f4107de3d8c5744375971256fc58a420b951a2a3c10586e10df22264433837519523d3c5438a391506293c51283550b193d3e34886e10df2226443383750db22a2439e86ef14123dca65bc6ef1e9e1b52654d34d15092fa6b8984e6951b082c5f48a8c987316dc9cc4be98dc21be444994130ada2fa2614c6e118721be25f4d269149d2a3e1058a8a86eb2894b268a8e8417082c1ba820f0dc22fa4b6686f711262e3c897883f17da2e445f9d5bf1639124e1db849297d70f8c7a44be98dc21bd465e86f9026e224c44c883f10ce517c5f4934d15e659345f94b8f8db22e2e1f4869125910dd6105820f06ea1bd465e86e12d9a1bdc449885917164f646144b8b996e529c6544375826e1b8437c8893107e2faca2f8b8f17e2162c2a985d706ea2e2c4434beb8dc220fc435945f17e22fac5f4858b0c4130a641f8c28997b083c2ca92b927ca070438985d0995f1a3caa7975c84173c0c37086f50dee224c41f8f831f0e166c1058b9317de56fc58f420b997a1b8437b8caf196a22448dd889910ce1bd41f480b706f2333c2f091bd1f8e4f640e2820b27ca022cb554fc7826e470c5f74f879f061b8478186f7112232f42a98cb5269a333c2ed956917dd3e0e3708f030dee224c4358859197a33342a985d7294a514465a8b0f08ee08f463d8f8306e92f7eaca8a5e804f009c52f4b8f97d62e3cb1d8cbe97971b8437c8893107e517c2b5941297170d545ef4b19aa6a2c647b195bf17152c66576806516312d5e5ab95bf17952c1e125953495e32c1c56d8a0715e129ce37e889d101622643ad833d10fe1ad42128a730d2e3e1a672c6ef19c93f1621281050d3a1a6c7e0c3f725d53d8e37095350eb20a3c7b14be796e255ec39e8be72b8a301a7dfd3d91f7b164403988f09f77197c88b4fb785fa50d417f4fb58d9638ba7d8d52d13b2038a61ccfb1112130a66148b21172a56fc5f84c29a8a22b7e56f97f9048e2d925bacb7518723ed46144bdf86ba2f7a7dac29f26793ece8a888910dc23ec61aa87548f9f208c3e74fad89823a9a1bcc5530dc20de2310d5bb0bae565c2c2c23d08ee3e0a1bcc5db01a6127c31083790b09315662a8a0716f12d9e1be8b668abf4d8c2af887e9f5701c45b4419fa8ca3d7a015c02b033d032618c80c89d670f9c7594cb1881232c231ac3e50c691ff601687fc9f5312ecbd44f8d820a3e320fdc10503f521d607e8874938b3cc44e24f4f8d9a3d3a012c5ed004923f61f088fc9f4300cc81a4ef58e7a3bd2798c5e51e610e5e1cb92248f2b1e543404f978e82600a630c0eb18c109ae04d826a8ffb00843fe48a3860a228a7cac1033115003e0e8800e8f730a443dc4f93affa5d227c7c68d2f813e36295970c83f707440fd4f8b8d125a527c4d33b178d2816af68a0480e3) (q (ReplayFast.packedGroup 6 0x6142525d2dd10c9075e0eb94909473195c460491b891e246a333d1410cce431a51bc4c52085231e46396f0944b289426484cf1d6928d60198494944b44cc2658ec4943f15149ca48a5863e229487e497192e239e24d7c67913b24c6a4b8c4c5212525b68c4862b1d7d259619182ba92931a04341809d1169246e1c8801a91d348e49fe84528c6f18dca998e710526419a31bd0890c6e41522f5c5eb15da176c57545eb95de2b8c56e8adb162e17ac37b48e18c7e508a1c0c6092ce5075e0eb82930701075e85681d721a9199e33391448c5f18bc41548dd98a6237422642d785ae577246ed27f1c6d231e7fd9562907720eca4648c3a28a1acc87a48c19d4e131488748b9a63a508ca9e483b9f323a2a3aac31d0d611c9e67f85891a5d1afe9d1851e8d3b01c468446218b1632fa2eecef50de215942db88391336150428686bf006606922b2c41525fd1536378883887eb0d7c8f889d086eb28ec507435b8b2223c418b985081a7066c01b4027804e034c4bd80d3004e31a2069c02701a629942a68c6d14e6288a069c0d30a9a009c1ad83f5041e3d241f18375225e31421bac6df0b161be4449889d0fa6202c1ba912f16f62f5c615833b1b4e427c14f875905a2157e0e785c686eb25945ba8f5f18690d6e069854d004e30c46248b8f16ee0cec43f8f6d1899034e06980270a9a31744c08a7084ff281c51b40d3804e09fc069889310b21594a28427f8abe1534013827f06b61b7c535435b804e15342af827f0d260b142eb86f928264574449889108ee013441f886b0ada11ec3aa8a4b118e48cc1ad8ecf041509fe1078375016e4f641f486db0dbe070c09e827f033a31422afc54d004e29a41078c4718921b7cbb18c3d0b2a0dda2a6c6210bba009c37a854d14de1c9c61b934d18ce157c43f833b16f9153631085dd004e1bf4449883f14de1534159883b004e1774310854d17b22df41218b048a9b316c53783e9016e4c1c291854d04b60964b6c80368a9b29bc37e889d101622643ad85912a5a0cb424386b51886152c2a6869d186e25c44b6842d084a21e60e792ea90772f649178c2c8ccb48bc6154621804e31945ec976f1609177e94197528bbb009c625456596fe2bc2069c6f90dbe31545ea40278bba159401380d30dc2297c37c889d1016199441d86210bbe291a310c5f50c42083c5f5912f193120ee0698a5f06aa1b8437c8893107e009c5cb95cb164919960698a5f06aa1b848eb81370bba15942fa8cb90c422abc1078d111076323a2efc9af158517762ee80d3004e297c37086f9112620fc44e880b11221fac3f88b190bbd188637086f9112620fca9a889d10161fc403288788bbf2e5cadf8b248bbb009c15980d3004e297c37086f9112620fc52395bf146115962b2802701a6297c2ee8ad1140e291a2eec5dd0dc21be4449883f23d62d5a2eec6e10df2224c41f87f111221fac44e880b163115960698cd501a6009c5cb8a0714bd009e2ee8027058a034c52f85df0bea159431088790cca29fa43cc6e10df2227440588910fd6224c3f8883f28d20d548eb804907de45342128f632481188606980271595177e069802715a21b8437c8893107e297c5838a308bbb009c0698aae8b0b3ae417f4565804e034c548402781a61b8401386f91126227441f880b0aca311452f456581a6159401386e10df2224c41f8bdf1c761fc40c6926f191e0674688456581a63462013c0d30dc233441078565004e4f622b2c0d31971158675c8e7886eb1be4449886b10b20dd21fbc137047a3efa1bac5d728261614a28408780761d82031c08700c509fe39e8c8484af17847b4420ba76e269c9d7830f2bfd04e61f7923681a70dd406981390416541413f825706f3163c43c4257a69a095a13fc20f0b16163c3108bf8841704e4069858b17fd051e4548aa682731b8437c8893107e517c2b480d38416051c09c80d311860fda069c37504fe034c0a381390db2095c52b873d0dde3b247b942578dc21be444891bb1132219c12b8a5514a20de452e42578dc21be4449886b1e1213c4a4d8a5c8273051c1ba80d30d1e09fc370820b0272095c2b08a1f0aca3b346728a3e8ac31b8437c8893107e517c460946884af1a3c2ca934d090e3c2429297130f66139a09cc6e10df2224c41f945f28d2012411e88910fd60d541c1868f0bea0b1409c85611182158c60685dd0bbe095c7b1833d07da3b3434b889a84af22e412b48c1847a1bd42b18c0d0ba623a22b0c68f0dea165424383b70ac119961f08f48828f09fc1ba86e104161be40a384930cca230439e86ef136a246c7af8b6a91831b8437c88990eb6219c44987f117ce0df47d58b6687eb0fa47a4414784fe0dd4069868f0dc2082c37c889d101622443f58893107e1bd41aa946928be31141c1823d009204dc65e81390ac630342e985dd0bbe183c3d58565033e2b945d78927173e3d8ca9281470e9a152c1fa810524291eae37a865e87033a8475486671d19034e0698a5301a609fc1ba820b0702159451e4381954e16dc79e873d0db21a4450492a3070232dc4468e9d2ac10e0637086f9112246ec44c8867152a2ab41bc8aa481a709fc0698493180225247af83808ccb0dd45c7827e88770fa496440d384fe1b8410586f9112620fc1aa945f087615942b180d317563db45d245658dc21be444887eb06aa) (ReplayFast.packedGroup 6 0x3a2225ce43114a2f5c57644498896112473549af971e2a1a15dc2bb08761b84a358ba4857710ec370946b174e2a1c15d8a7f004d18a64fb8f1085771bd454382bb08761b8437c8893107e56fc5d342bb8bc6390c45286792f861a2436c8f11076e0d2415d8ca91cd6161c32f91a7281e015475c97f5021e276401b89af01b6174475f84670e2618a429c81c28877300c21d8027150e300453fc215225d27de10a874507ce102454085d102e25b7c003810d26860d2c3669230887734246018689150e1b6421d86f5150e27dc1db8e43114a32a41bc49f78d121b6421d82bb876e390c452867919520d248d3940f13ee39ac02a81752fea29fc4d780db07c60aea684c689150e1b647888c02950f29a455486e10df2224c41f8a5306aa2a1c36c8a292b965f9451e4cfd911a1a9437792e510725372672c6512bf130c676d87e697ef4754a9d4b99a0e23a8c14a90d0950f009c72186f50cf22a1c452848715db2fdc32f479587c20ac43ca4aa58a021e140dd82af006e2a842d5923d0262627a543c0270cf22e6466a86892f861b6437a8aa518624b5c2458aa7162e1be444e880b15da43f453986ab0d522a1c5ef8a951e0604e41544aed8b0e009c37a829d05562bb4964873d2cfe2a1a576cbdf15da0cf47814c31954a161c37a8c31115248ea618c0270cf22e6466a8c30954b009c33c8b9919aa1bd45eb8aa499ab3e3c02d870c97af0b1472186790bea12ec26e84e1076e229466a4aa5804e390c2f18bd712da2a9431e4ce186161eba66ad071212e1dac7514cc18f56390a618ce430dea197c34485e318612e660138b991c8622945fb4cbf848651a25cccb99004e19e465f84870dea48ec2c3873d162e5b3437c889d10165884ad04cbf97321bd46608cbf247533060138e430dea0edc4528ca9145132fe2c38146989b13742cd4b99804e178c37a8c4d004e390c33c85f50dea524c5cc8bd7097613841db88a506923a8c8388f1f212e4344166876a97af1bd45eb80269733009c33c8e430dea137432f41e98d1219e42f1940f234e2e6435581e9057626ba467d44504fa233a65ec62b22da3afa65cce0529b532de8298f0d058532a6721867909c20d247354b99a1fa3afc15d80ef29b920063478b8887870f0c63d4643a33a02acc16873122e65f52288c5a301c5068e5cc81a28757390c34483491666345c1d586dd288a32d42888680883b2acc36f8ed0847722cc11d8ad6858322cc56b42b58bd2377c3218ce0847323bc16040e18136025c06a80e12f9d039e36786a5121a039c3308eaf11de200430282b50e2245b411c40eb8de203ac20e8d00989b1a3c626860e9933123c32e814f0035039e07384751201324e35290fc991f5f0c471432b88360caa0d2d60f2e460694076850c990f05e42e84c85844e39fc1478e9498db17a42144b99867a2e625fbc5e30d121bbc3528bf708510d9616783651c1531562cd865f21e9314e32e923b2da13136905865e988f33f4a284a0b890a32ba3bbcbff0e7e1bbc3bb86ad0b3e1f6c50584371eed167e2df859f188746cc07847778e7e1cc439985bd0b3e46cc6584667a18e1b2c39687290b5644ac8a28667035a06cc18a90471e5a03dc3bb4acf88be50248f147238d1a1c8c38d48e38d561aa4078472391c61c8c5674c3d86ba5e221a8c05906a1200637786a50c8e1ccc40092e8986716e4364872d1c32001c9ef80231c8130c637786a5154a4b948b6864c96472c8c21f8b20981b50fc4ad4bff8e7e103461d475f8dc20d743af4b9986722e62552c6a5063e5e1c5524bf7a1fa3afc328831f2ffd200635285e910012fae328896c900312bc29f8ddf0c090c8639e86470b761bbc3528839113617a44008aa5083e19843268321149f12b45274be98a025c242d486cf0e461e125f3c55315652f9697c86788dcb1b9462c86e318e11b9637286e71a6d2f7e1928b5297af197c72143ab8cf20eac270863695df16dc39e912f02fa172252ac4831e562bbc52a4bcb86723b325d5c73f1982114a5d4c73f01d603b42078c8696af1cf435297870c8e226c1558b5690031bbc44d88010c892e5e564869915952e2656d861297074d9c39b4b7f804202e25bbd5f31dad2b0e62786b0947328e400d4a878e2616545438ac296eb1c6492a8613013222ca5b3c6850cfe1aaca0e4b5b9e56119498d4b578b76107a592d16104ce1cca58cc7130b9d2c3e364871d0cfd2c26b0b873091df0aec8d780eb01de1aac61946738ce623ba578d0f3035607ac39b41e98046008435586a90576142c34241a9835207a40f5873495df46bc190841f006a3e42576c2a91e065d2c54a4ae38b7e5a9a282c50515bb1aa433f42a5807e0a9256dc46908f12956285973b14a92b463558ebe918f15044cd44eb89d6231c00d4acf9292026c45a8e1f006d2b0e9ba80f0956f1b7c36e8d32955f11dc8d54aad97d21472552c5e90d4a1bbc75780e70d022004aea4a8fa4de2a3c8a64a9b853a275254ac58b192523beb9987328cef16dc33b899511de3ed2548c68b25912a3e14e818d13a92a361ea81e907b52a1e2ca87132f252a0e4ec85208eff17bc3bf8a5094ff013cb75414f829e1324261913094e75efc17b4a6b8d164d1c4b2867e94cb1a2c2924a558d521cda4d3c9a72b5619aa528c4ff268d293e25785e91c81293617a82ff0d1a))) (q (ReplayFast.packedGroup 6 0xd3c3c582830c99038603185e1016209cc34892d7234e03a437986d906be4d8402d870d01c20d7c37985e10db22e22070ce4b08cd02c607080e900c61bcc2f080b1028e079c672863125ae1c4438c819f164a19f42f8944913b9079e0a381a58dea48ec2c388a92ab1051e05880e900c6038437985e1028e3394328863125ae1c4438c819f164a19f42f88099012e24f4bb2967102de445a0cfc35f05665f8cacd8e4c828f018c05880e9017e038437985e1028e184c38887190dfa067c0f3823b0349079e37e8893107e300c599875703cd08eea248f5e833f0d7c72581352b36573c15e414780c602fc074834901c21bcc2f086d90dea469c37e8893107e051c0cf859b18062ccc0f3833d20ce090c5d341e797265a6c63d419f8dfa1bcc39e819f034b32cc4da8ba4828f0d7c7258ada826b0f8ca5140e18162119c07440b180c61a2496b8e4301d21bcc2f0896d0d4a25641af841508ea4fb2039c9d91e1d018e0a381a507d21a4434e80b1017e03a40f38063017e038403980b11e060c9419e85791a31038634e848b090602fc0588147034a0fa434880e92f86178c4e888cf25fa270c0a981351a1501ce0a381a507d21a4434e80b1017e03a40f3807300c7233c13985e70da21b3c34883e90cf203843788063116627dc79d813d02a639dc1d6841b2d6e1c9417b8643069d01ce34e848b090603a405f81e7034a1a440a383e901621bf41d580e113a21bc446780730bce22cc0a983ad08365adc17e82f701560d3a039c0b11a1603a437886d90d3a122c24180bf03ce0694348814707d202c437e83ab01c227442ee85ad119e227440588930fe23e84160823b054e0a7459986372d1e0cb41a7807305b660b40e1815d031a0eb41f6842507850eae24584830de2224c3f886910db25f0c2f189d10daa233c97e8aa113862d6c6018c9502a60a74a94930a83cf051c0d283e90d3a03a4bf084152946112c2458062834b02fc05881a50cf2079a0d2c0bf016206940f3c8a50756079a452c6fd11321d6c68c8d17196a0df45d343ab9a32345c599833910fd069607486f10d3a122c24180b1028e1b64be185e313a21b540d283ab16b62294b0888ee914b5f0c20a88a48757392c0f38325152a300c68b8bf72d35069634e85e3017e0d2472184dd0d12177405883ab034927de36c8fa12de60b0234eccc101621bd491d86fd1132219c34e49e5a33a006221dc73d2cc102c60a38493028e1cf479d80e9087602fc77a873d041e44bc30080b1269e5b34ad0833b10fe343a058c6fd112621ac4f24063816204fc03148cf919e27e24f2cba51a1e34443db8c88935f03ec77547ab827e3b0a21dc6791c86051c37a820f0e7a10ec32f46258dbe1b744f246018de20d7c20a94d91e2634040a983230c49119e2338aa8828f2aa4074814708cd11d633f84750e71051e55486791c86330426e8146844f089c6428e6e8be3120c36c89d105c6270a225c2ad13c2112c2f28272817f03a422280be81d71cfca2b8e8501d6170205fc0bf1551177630984e10c1d16b613984dd2ed502fe31c80be88cf177455340bf817e1bd491d80bf0b0e3d4a05fc0e9088a02fa20ed0f307473bc430a41e9842a0f9c77640bf817e07a407484670bc20e8c34883e5068a0d0c139939b05fa026ca0782c31caa515c50d835f1e0d0e8e5548467017e03a4a2381e90bba515c2d68e5508160ebc68187192aa218b41d1814317ce1072233c0bf03d203a437a84670d220f941a187ab0cbe0bf4c06976b26ca1b4436484032a3618041d6446783d202fc07492950eaa3952219c6f3281e1244233846327de457cba7864c817f02fc22280e8834b2e6459940bf81d206942f081e90db202fc34883e505ee0bfc139805b281e124465b846727dd02fe07481e9034a26bc37985f10e7e102c72a8b25089a10cc05f95510c5a0e8c0b28efb147919f61b08ed4857f1bcc70182bf22c23824077867c935f1bcc1af840327b6546c70186012f191a7668c8cdf0d3a345a3d5c65f286e016cb7441a58be21bd40d2859b1f75185610a8f6f18f9069607489f7034a1eac30a41a581d206941f389ae834b03a40d289f78e3226be1d78e16834b2a9c0f491a70db21bd48b583df0cbe5ba430793c900460692489c219075e1132452c2b9089507a60f483e70d121b64391c73f0e3507a655486890db2465c3a286792f86390c074872307be102c72a8e851dea4bfc0f486ab09ba2c6a391c6890db245aa31ec40b0de2113a2f8c3af01d110ee26e85d081d303a462580e908763122225c48b09062782224c5e3197a18f2074c44901d22cca224c44901d21b8457a8569243d112654386d9171603a45438449004e112c2f8821507ce1b8436c8629161a244c57045f1889203a459b444b81d22bd2224ca870dea1a247218679087633f432f86890db24b241f1873d1e225f0c26e8a5515a2260a21dc981150d0aee1f192c881d303a454382bb171e342a074c2bb01d21b643489199004d03a615d86e1150e0fa4a3b86f9135e227440597f108761b6407484472a1a04dc22481f32a4a3c0a224c3e90aee5aecc16819b032e02c447185f10e45111e34886d9233103a633c8a870576390c45286e107d251dc37c89af112620fc348843b0db21bd422591ed22ea112407495950aed03a68f69175189a4f9431b84470862) (q (ReplayFast.packedGroup 6 0x110e3148a5884371d141ef92c10d821b1c34584091d824d0cacd95d30e66404433d821b0a42147422184528c530ad43148a07147e19dc5234629856a297c30fc67714ad17c631c83788343140411988fd0d9e06822f7c2b112523fe43e384048bcf12e452b45dd81fe020c182935a8a0b0d7c28244138e7a104a2dac69f0c3d15e639e8f1901b6104e77a86f111c61cc4a6c85b90825141649491d31085140e43b8b5689cb26d45b544b9940e28fa24bc73d12f9051e149814688e317b433e44598bd22512228c5ef0a09113e3888b0e889717bc528443387ca24421e0c0d51e450e2649e8f1a85bb138478542a788163c920f3d4631305068647d88f6830307ac1c441478a5638fa073c36114ed02ae39f80ab08161f7c1d540ab80c60eac0738147081202aca0c86f503020f0421a83450e5e1cac20683e708420684a41845908e2149c32c911b205607442d881fa8157051c0c0872b01ce0eac1f3873f28e6079c35689fb122208440558edd02e62eaa0f3c14703021cbc03183ab01ce1bd415386590e5e10340d086b10a8215142d28559041a0f9c39f84570866246c27487ab092d06061d580e7028e10240f3818128321cfc22782dd081e52ac228844b08b3102420783e713f6026404b976524d91146346932f2a3e27fa227c0630756039c0a3840903ce060421a840f0dea19646f18d0b0c2a0bbc788418187560f9c0739473028e10240f382dd13f60604225c88d1a1506060a38ee70dea018c32c83ab01ce079c1f3947308120b744fd840d1a1608540c085b9239a39340b58f9302fe123c42890771fa63ad43ff903a85bb0f9c10891ed01565d940e3812521e5079e0a38409081a103c073806307560f9c39f86f503423e840ab81e7068a506416e94ab0b7a27ec04c93a685bb506421a82c50cb23b9c46f8fa72056378c839909b223a3f0c4ff91630626073429382dd05de42f47908093008a03dc90241e78756051c204840d01ce0f9c39f947303ce1bbca5585bd13f647b431a80ab0e2a384452641e7828e3b9c37a80630cb20eac1f380e728e6103453f81a103ce27ec2de93950d961694a6b850316661964ba48e75086705fc97884e51931079e20483e70e7e037410880ab305a115c17a96b702ee05cc09f80350972125c27541a18d1a47b48cc94550d8229d20a3c6f500c60eac073873f04760d141a18147086606840f38d0a83431cfc0d0844b0fb61ab42df8a1511761eea225c6b12ea215042a38a1283431cfc770819d142e068400c97d083cf1cfc11d834328c6260c2ca81e7003619842478a150a8a02fa219c73f075608ec0738343089610cc685444b8e7e1ccc36587370b7e16f4b798a148867518c219414781ce0eac39f823b06860d140a388df11c6079c6858ae30d9629d20f3c5bb12dd051e346873f0e661b048b140e78756039c0a381e707831cbc153ce611a15079e39f823b063a0d2c0868d0b030f0f9c8df81712dbd051e07380630756051c0c3872f1cc2067a0c3c73f0d2a458c46f86c107ce113c577819e828f018c1d580e70dea1aa435286ab028e0fb4204872f196239840c3845915f6112c37c91d7112604dc3f88eb315c2063458583c11629061e32c81e7086a0a9a0a3c6a52e0a1bd403186590d561aa477783e70e7e08eca23834b312e04341088edd225e11440bb8b331dae314a073c5791a161bd403183ab0af2039c34a85ad08125f74206840f07ce1854788804f130639842dc8187021a060459893c11c9a43cc330803127fa051a2d6c3e70e7e08ec399927f252a1b0496488be81cf1bd403183ab0af216d42f8872d0bba1024207873f0b824a5429f80e70bce2cca073c0e70b59179e39f820d07ce115c32c8ee70bcd17c637a8063075615e42da85dd0e7e191c2f842a79dce196415387ed2e9117c677386f500c61964599806307560f9c68a820d1806092c83984350bcf39d40278173038d177620497dd081a103c30a804f1cc23934330890d263a246a2dac3e70e7e08ec399873724fe4a5436085c10c52185461992c88af3018c1d5873f0af21a548b186c11072067e0cf8b328b5b4b9448087150ce50a9e32c82a68af3018c1d585790b5a16d4601976f166516d620483ed180a315c37c8893107e1fc4a61813707ce08340e0818d137e32322d6c6f500c60eac2bc873f04761cfc39986ef0cb21b2439b820d0f7616b40b9817716ee4c7464c45ad87ce3b740e0800707261a1a2bcc73f28c616dc39b840d0b6a299a248cf2301e110ce1f2873f0e6e16e42dd89ff0865119e15891ef1cf90eae1d58a5288970d541ab8b0088670864229442996c22d8c5b88b6906ba17542c58788883b1a9444d43c39aee376414a8db48757018c555976f14510e6e1d783ba86d319846f142b5856a28a217ec6b910f620fcae542c186720b5215ad76f14a50a9e773980483cf08340f397491cea013c0b98edc8477083401741e7863e0a24b828ee7004200c401787111291067e68a976f1805061e0f484050839051e6db8dc7052235e2074c32908a503861b494ca817f0e440bf8f7e80c7018c2f080b104e602fc34892d701d21b6437a80e1030e051c1f48466830f1a4496b85e104e6503c8d386d919fa4b9423289d9139e015435286f30b3610a4379818707360ad20a3d40f0de63edc02d8433092229cc17b84630156) (ReplayFast.packedGroup 6 0x193426b864483cf16f4b804087a95e06aa018c0d103ce0f9c131873f00621a4c4c9945525361b1c1338087041a0ad6349945507ce1cfc94d89930d8e099c8d89169016e4f64ba081250aaa43cc3c2872f2479099e39f83e70812568cacd95d31c721cca043c3e70e7e1a4c94d945502e210e40434171a9320ad42c8408787ce1cfc349929b28aa264c05b86f50bea4f64ba08137024a0e1404390f302e2378c21981030cb105c621a85ba80630344106803080df150c2a28736806303440f3826302e2103420784092fba17d412f85350dea0f9c39f845700621c6c13391b10842179c9f286fd1126216403781c7015a32c4129837680df115c0bb806e86ef17d41bb85f502fe166c25d83a308ee31342fe8dab1b42365c6bc80492e710e8e25d80dd093a14741d184f71e2e216ca55865884cf0f9c39f845703824f04b248137070a01be22b817308420f0c037403181a20f9c39f853508ae05c420497dd081e098c0f3868b0062071cba0813d02e606ac2f384291756040e2de86ad295500c60b880d103ce02b465885190a361a2c1f3873f0a6a115c20497dd04c613ac0d985e7006216f421487770b4900c613181710812079c2f380d1015a0f9c39f853508ae13cc345851b196213ac9f281b30e2a14642d681830116149c13385f504be1084879803127fa167c82390c71fbe41f487a84f91f4e040c0e697208b3f179c37a85f50cb2136c35686050ba6167a2f3c5f5055254140ed94688b3f17d437e889310b2167a2d6c4eb0dea161c0bf859b0b5a13a425784288b5b161c37e889310b21bd42cd85f50cb2135c37786ad291e3844bb885d30b3f076c2fc44eb8dea03442fa81c1278204dc0b983850b3e230c2a284ea8b3f198432c84af09cd14d62fa81710e7e03440f383e70dea10d429a871b1bc6167c088866123b2137446e459f881a0d2a29ac0d107ce079c279817108121c549bc91b3081e02b40e38125035604dc08892950d1610d419697dd081a1cfc13188dd070a10a437e86ef147622643ad86b50d2e52ac2cf85a10d7e5dc20b8c73f04c603440f383e708a605c4056853506962ffc21483252ede5412214c429140e16b459e4429962e034415986f50bd65dbc21445ad940e564a29ac73f0d1646c4b7a417181a20f9c0f386f50e7e17d4131825f08a60cb40e39741026e05c409e853505665b0493f81ab070a1bf444c875b0d6a1a5c39b87330b421bbc32c866720f9155694d873503d623e40d545358e7e1a2c960929b0d8e1ccc93f85210a0219ec9a181aa870b0c9494b9504810f4f6405b82c50842021c3308ee90976155429a85ad0d260e142ddd4990b2208ac7e545ad9d46222c78f455589ba54b229acd7711163612043c087222e40ac87f8f2102ea073c3b0803b1d4d021e0b98177208e44ac7968ec5039e021a24ec49d01e10f0e22b8177078501be6ce8d771b6a01bc6d444f99cea05fc83e90a9051e43d2279c13f2cb912e6280868b015a1482248c501250d065e28081970b510dde12f81db1b69098e06881e7042a0ddc05b86932e8239840f58263200217bc30a437781a2518c37a85f506ee47ac73085b70b7216ec30a80ad196203c470c8bff063a196431c85ad003612dc75c851b07210ddea3187450d1645944ca8e610b7216ec1bb80ad23b25b7c290805f09fe18e424a43779962238c2d64263842a02dcba0869311f1079e055823d03ce098c3f1950484c71bf4449883f015608f4131885913ad098e60181e781a217d413f81e70b0e02ac1f382151e3a098c115849083cf0ddc1a181e6892308f42fa86fd2372224c42c84910c9604dcb6f85fd05d211f41bb85950035124652f93d70d1a5e04603447b806a4a921bbc21528c6473470c8377150231d2221c8e31c65090612089e0874736ac6f78d79131636820f4c1e9074606aa15ac22b12b509fe12f80aa84a71a2c47197bc81a30ad4068802704a6110c23d86e10df2281ca348893047a216413f85e70d1614048d592e508ee552c522447b8886034450380270cc6094c15a847b092229ec37086f911221fac44987f105470fbc41e914d0ebe26b43ac82a302061f2c3d288f489230344544447b8dc21be444987f10cee2a2c5478a7c8887034415a802714ae1a2c28092e514ba2abc21f427f8d160f84158870d016a02bc225809713962814546841911c613ec341425394da034415a80270cee29ba105c20b17a9090615c8a0484171b7c370862916f1034622184f9092209fc25c82c50772175c53786e106aa1be48ae941311262244129824108f621ac44387eb276e15541c1874d04161f2441484f301a214d492b866c84ff1244221827f09732964248c4f907be0ad43a284090d7657b424884f90d7612e42f844918f06574c63085bb0b7212422f8c4f90d76295a27cc4430be230a427c8a6e8be3296427cc4f9088630a45318357079a092c511427f84fe0d54a978a4089f31d1415a88df0886175c33185f10dfa295c44985b710d63e7c4bb8ba9133613c427c866b13f6234a221c4430c3e18d4bb78a308c6b190c15a8abd0d26140431a92e508ee10fc5644643856a19dc31bd76f145517be349892b232e1b1c36185ee8c3f297c30f8a588c6b1cfc1f286930a024b04a4f94550d821b0c0578685055629d230fc61f056918a6128953e8887110c2fa88af0fc5)))) (q (q (ReplayFast.packedGroup 6 0xec42f543a197f20f2465583a1187e1bc42448c7f075e1452244c3c919560e8461f83af16560f2465583a1187e395434b89b909122e742cfd69b0b3e1f9a1d0c8d307422e72469c3c919561cfc47b947919d5231611e80aa87430e846768b2b10c30ce413797832b7d177e14f94b3246513b619b88d287932cac2ef83c919de0e8467684ed173a0cec43f8cf10e761ba434c85db10c230fc1af84151a0223ecacd45df89da2e741e4890089db2cac1e48cef074233b419e887f09da33c21e4c8f719d60e8467683c90bbe33c436e86f91126226441f875b2c2a2e7432f8e43047a51a49178c3f07ee31fa2efcb2b0bbe0a741e484ed173a3d44b0a887b107e56fc9178c3f18fe04d454b47ef8db228222efc5df173a13b654b88f719d6190c2768cde8bbf0f247a891490fb2220cb0a43c991ee33ac34486d9074233b44db89b30d2e43f414e86a10d3e1fbc5ce833b0bbe33c439d8eb107da1094402871b0fe20f249858c7e8bbf0cec36e86f90eb2224c44e87d310160b446d380f70bbd1fbe47b8ceb11ce31fc47b8ceb21fa0a741d08ced16561fbc1f68eb119e2197ca9d8e43112608f446247ef8fde4c2a47dc3e3152d23de2fa801a87430e8400d48dd961623ca1d0c8dd0d2e0e845fc88f71656193c67882fd173a243443d887d10d6225437c86b70d4a33bc336829d11f631fc1f094a291f723dc3278cf1121a21f444a86fd11ba1a5c36c8b2b17f20bf45ce869111f615a4919490d91ba1a5c35a88dd0d2e2fe447b8b2b0c9e33c417e8b9d067a111c65548fb8fce1d6c35a833d11f50bf65e582fd2c4523de47b8cda920333bc63f8b2b11fb0ce446948f787421bcc2f086d913723cc4be5848d2b92283c1408aa119cd184637985e11e625f2c24695c92c6206d21d0c8f7173a2cac47e890119e224346558bf9048630fcadf87e70fae445414e86eb0e861c1c19c85e111ba1ab43528cef11a631fc9a183a12b8e4e8c8ed8610921b2e7459583390dd630fc46e8bf91f2e090cb2f8c7f0d4a0acc54b490191ee2e7446e86972e4e2f2c59548fd91ee2e7446e86970c9e2cac6789727179523de61f88f70c9e33c4bb08893107e23f411e953517f123f661f88f70c9e33c4bb0889d1016224c41f86910db2018c5fc8a97188a23ee8cc8caa91ef1a4461f85e111ba5dac30696db047a2fe4a348cf10dd6580478a4855849644543ea87e510aa572c35e8e5891df3df403148dd8dde33a441c8ce68d2b1a547bc48d384865b3c961969a919f528c20a8ce29187397c00d46778cee2c8419c8b94917739a483284c720cd22964468ef517a603c243bc25b04b200da42dca371cc5214607e8082851f0c141479586905312f43b98813103a116c17c847f0c2e3b7a3ffc7110a490f0e1e197f917e2090c5ca47ed85ba521a3efd3d71a391f2e6a38c6304de2d2a3e4ca7f18c517c61c2850126fa17c2313c73d0c4d112e347920a83430f8436c81a10bc6239c15891bd089628144e593c73002454cb3447bb87ce1d14499456f832e15ba3d9c62b28451eae294889e8f17024ca4047898f0e20642be8537300e10aa3bbd61123150d9619b83648ebf1a94636475781de4a32392c31f1ca20bd2386c01f14691c26a65850a8d7f3b9cb828eb08d77019c0368e9e8d3b03d4bcf87b48ce74c74a118730822b148408a86728d2b151c95646878136389c50e467d8c9e1c2233bc33d06762ba2339d5f701e10b9601980b70a46245213ec36104b202bc17280f104fa5782335cac32a7917062e087308ccf053cbfa88648c035b6c01b825b1389159639e8ef50aca1802325c6d90bc646f455246438dae1cec8b346358a023e2a236d31d2e2612d423685a48c535c4c8ee851c8c3f1a24788461d8bb618722f8c68f0bc619e42808b668bdf016475645eb87ce18f22f3c53f233516ee34b85ad8bc61e122cfc75b2c450a1e661833b176d08d6143961104691556242848d13a114d691d8c5489ff196483544f987c2570a27bc3490cc241aa279c7b3155913ae23b949e893b1a944ac4491815e0452244c3e50c7910ee2fa81da88733b2cacf824716d50e9eb84923d270207acbfd83a681671224059949e886b1a2c28080b30a4110ce27f937c885357a45624403891e0e421ddc35f08065ee41dd43f786be105449443c38bea2b7a175c69305d60eaa1bbc25301e10c86b7997c701e1082e02a849481c7038c068820f0416161c1bf42ab8166480a105c031004e1a2c068820b07d2038c155910d25910aae068820b016e0fa40718031004e17d4107859506ed082e06880e30876034401880270d16038c2ca85f500361bd433082ab08ee0edc12f87fd04161bdc44983c307ee0f8c19043f7841e13cc1bb92811d7223021e1c8592a9600c41a490d30bea0a24ba48b2306762baa157c2af11e10dde34585210a4a250c0e3422f84ca08ac11742ab8a3a462405f42a9816e0fa43458fbd11e216449ec81c305560abc092834f0a42532429240e381a20ddc01880e305520f0c37c40e381a20ddc018802707ee140407143f781a20ddc0188c5b1822491c1fb91c286ef00c4013868b06ee140497280310dea17d412f83b70cb2076c83942a98dc20aa21e1c89d1016224c41f8f032a0a311415443a382fa05dc9ec43858d160f8c1c2952709210e160ce8be886ef2edc5038c1084c7) (q (ReplayFast.packedGroup 6 0x2aa434988a684fb1b5c05a8aa90d1e229a062c68f0dda1b5c79a934d0bc212342aa86d515ae07b480640b594b202d40628199867a28b205aca2d055e290406282e5047a092c56383a7101610941f68abd0e261bc439a85bf0b7a536434b8aa907c247c41568ac9260e1ad4325887b159634043aa886b29360c8c19382f509e202d413e89d1006e066409583ac874f0b941258ac7055a2aa455e88830d6a1a5c2d68b9685cb0abc52083e114fa0314389922f0fce20fc3ad88050de20b9421242af855a2b2406282af14590e1e1218337070d0abe1218337055e2b1c139838790f6220c1bec7d3107e202c16a83711c16157c92842af866e394cbb79667159909ce5548abd06fa5854127c5bb1595031654583af1516395434b840b0de20f7c53e83e5148209cc1568ac90e262aa455e80c5159614041d386cf2d0206ec1188a6a818b1bc41ab83730cc60a7c2ed8b252172177c33687f5023621b443881d503221f943ec879b0f1a093c22a877507fe031418380a305a10ab61568a8b07ca0f7c1398a4114fa5db456588fd14590ab638c8abd15520ab41578aca855b0efc51687130e322af41568a4114b20f8453e8357155247c4379871707a62b1c9a685e10cf25c5c32791bd2b920e1c12c930715ad0f4e12583cc877f28b43898a590de62aa4566976f158e4d3491d86fd113222743ad880b067a0bbe91b82e5a90a1ad2157c50125c90ab651682ad058a10841f586f3055d0ab638982ac855f2964563976f159a0cdc58587bf100a5a74212826907da56c2156c2c50de62aa49a686110c9e48ec56689b50df909ce1f38a58841b1bac38342018e16145473a41ab812a2b3a0ccc5ab29ee2a82069c69905dd021e36c9167010e4f641f48e1b024a0664478825b01a50666100808727b20fa470d81250332026405b86d9035621dc242852326fa532c1e9935d27f106ae04393d907d2386c092809905d2164410691b5116609cc2428037055a06aa106c591062e0fa40438e1b27b2049410081990db2067428898508403021c9ec83e91c36049404c86d90d961b3436491bd041a271413986ff090e08020d5d2490355083604393d907d2386c092809910ee3cc437f82590d9246f436686cb0db20834100ccf30cbd034e12c8fb0810f021c069813d033306642f191bd2f8621dc15780368333121421940d3810e540c17283e9016e07140ef80872f86178c8de86d92582540c552968527f204cc36a871d089e3b1c27d89de810f0ba405b83e90d2208048da952d0a421c7c24280d3038a3ef412c88770332066c043943101de4914a4c40d38d2254b4242871f027a034a177c02719b231cc1f78ca681a70ba443b8fbc810f021c29180d285d31b644c942ab95aa06566a982ab1a3a1cf40ca8ca505de189c6a342ab832a32941f18d1d0e7a4564adb8d46832b065466b8c2705560ba463883ef077e2b52213c23d1016307a174cad505d20fb41558c27032a335c1dfcd1d07370e6c09b92330fc220fc910880512c24c2a1cdc0b707d24f640e281f3084d0aae613819519ae2f3c1558d571d3648bc41f88050676597c2128c7107da0ba20c0c6f129b21ce438887132d761a0c0c081c2855734740ca8cd7179e0cec15583ed07de31c4174cd5325fe351a155cc27032a335c21288050fe24c2c14e829f1ab6178c0dd8d46832b2b541cd82e9032a0d0c70c8d52841b1a4c1558fb0832b0e6c1068ca505d20efc076819529b65f4436682b10d624ce21dfc39b041a32941748a190e7e285406e84431a02160c6a3439b841a1024652420d85d2083434886d907ca45ac6a9420d9a8e309c174839b0d1a0f9422b8c7114322b5439f919925361b147008ae313fe0efca2f87e710ba355c174820d056a2d7412587de877f1cfc17483e5143204dc1068453305a27ea1cdcd5708ae356c613839b0dca175c48288570f990e6e2a98d36858356fc12187e70fae0b02174cad5184e354c3a283e7179e286468e83bf1aae250c3f387e10fae488417487c90d165b7c8d8809f015a39ec1cd829d0be6238c9ff42e99aa61d145e78d5b05de0ba46524943877e355c22b953918e1187e36c861e88af115c3a28d5288af354c56a83af041a0f9c22b91bf1ce63414730931d0cbe02fcbfb88c08f9b4c5c5ae43bf984e1d141f386d92582356cae28ca506ae0ba43f987e52b962d72174c357053e5e2c1df818d07da0ba23e4c215056a1d1410a92ab07ce1d144998d571d361f243bf92c11a0a348423e825f1b611f261c28d468737309c70c832d042a1d141f381c727b2027c5e789331aae3a6c16a87d50fca54d491787c907363292177d5c523d6355a174ce19042a0f9c0e081370386043404f87cd065a1d141748bcf017a24cc6ab825118620dc2174ce19042a0f9c0e1874505d20bbc79d8b5d1aae19641258db71e2124f607e92ea92374d349bb49158c12123a488ca4b14492436a0b9113135e3c82480c5a12c2d1e6636e87992a7523ee12f8db70f2b1e5461248e79e3a0972469c3df06be5fb46814007800e14823cac79517b656945b9479596b22f6c5e647418dea282c031467d87ce1b6439f92c68ceb1d04a3a43d787b20f5c33a97f287771bb43a183b10776473a33cc6eb0cf917ae34885e32a060ac433c879503763352244c26f091114563ab8754891356fc19b97828793) (ReplayFast.packedGroup 6 0x2d40038251235245e4a3f83c92a6a31a20a2c199028a2d0a0ccc0b507ce06649268d3e8333342c05a82a90cfa34e20a2cd0b000e02d4345868f028a34f469c8c9502e30ce41239652800f0b040cc82e5016a001c0cf81710d260ad44c994550422080c36188e30f09067e003819905ca0ba40cf8d3f006234e20b8c19905ca1a4c00380b513261cfca2a86c50d8e1b040f38ae304ce27fc0b842e5833e066400380b5178e0b04018867d17810b0600382ad888a02d212bc65b2351067e0cf8199000e1d0c36b80b507ce4b1c5e08ee3170e24dc5e28b6d06ae10ec1e6419f816a190c0ccc007174e095c62580b507ce067c3a194771a2a1e7468c81991665095e05a83e7033e1d0ca3b8d150f3a34641dd8c8b18060d5c1e6824b1665067e68d82a3112620fc0cf8c8b18062314917419f9a1602d4bd680311896345403180c9847a51a46014007816a001c68582571c96001c64580c9000e0a8c0cf88928547346cac586fc838b071414e941a833f20fc68d8c03245e08f4031819e84af001c6858cb50192346c12b80b5004e312c33186e10df2224c44887f10fd609f41518c8a84fb067430140078192095c13e800701c602d46698c6b055a31ac6698d3f04fa02d41f48385033a3d146108d551c3604dca3781f328be08f441f8591100a4f52003c0c904ae09f400382c11aaa34fc05a8e4b194630841ab981507990b0669f827d016a02dc1c2949f194611dc16088571276308469882ab06ae23fa160cd3f2a9624ec15540078192095c160800718f6330c13e80b5016e2fbc1728cd105ea15b42b390e485eb4744a5285691c550b96a4f893b08ee10fc66742c184fa02d472582a998225dbc5a140078192095c13e800717c65dbc58940078192095c13e80b5016e0fa40038c110fc608f417240078192095c37880b504fa0bd41608007047a55ac60e893b2a0a2e02003c1e715c61a4c1f488f10b220a744e082a91f7a001c8ec835b14be386c27e84770e1e4c1478b960685830bbc3f1823d0ad20b0217ac0c904ae09f405a82f52ede2f7c17742f58aa202d405b95050dfa224c44e885910160bd411e952d0eba2e6a17ac5fd09d62e0213ec0b5010e33346a7827d0736327417a8c1a873702d40438e4b1a710bd605a80871a560bbe1ab86fd21ca4c94213889c84fb02d40438d4f199a34e40138c65070a327413e8c1a85cb23c4160829d026e2e6c0e2942b10090b0691987e124420d5c1f488f10b220a7419683c5259a06340f98e1a855b328c610827d87de0e6a12bcba701922e4c12b8bc10d1e2f1c5b680b5176e093c5c3827d090e521c5e186dd0df2224c41f922f047a0ab213ec0c9176e2e9c05a824f178e2e4c12b8bc116da2e1c1ab8f89264a08f413e82ad95ce2f0c5e38ba717ca0cf443f8bc484fb1b64377893b0bc2009c9838caf057e12342aa847115ad095e5e38b6d2ede2b9a0f6c0ed0b7e19aa064c1ed016a03245d3824f170e2e4c573833d04ae2df41f791c9246e2f0c402883f16da2c1ca9a8bc1047a1a3cb8b425783da0d245c980c916da2b9c19e8257047a10ec5e08ba70d1e5c5c5e197df0caa2e845d8846d093e162486682738e0a43a212bc6ed067a02d45d3824f170e48bc3f3883f0eb6201439d82ee8337066c2ad9708849f0e1415941ed816a190c0f642318dda59b20f6c0b507d21b5c599873b059651dc68c8d150bae32d419e96671cb2300a0ccd6571805064e70881c2819302d46858643176d02d652c8a2d016a29bc5548abd06aa0324563907b2cae2b2449d8aca819302d45378a2d157a2aa436c868f03261c6c0648a8b07ca0f7c5208a7d10c223f45648acb0d4a16b2064c6d9157a2aa434780b514de28b40c9871b06aa0cf40648acd0dd2066453e83e114820b0443093dd013e2b241f685232e2e193c61d85e1269a3974ae4419995521a3c05a8a6f2cbe472411e97171591032619e84210191064e51680b514de2aa455e873f0e762a2c566833d01931b8401385bb1d9902d613e8acd01922b2436e86f911321d6c44981ed016a2aa452c819314822c2c563930704e618f4545419384fa29645668193158e5dbc516419384fa2b340648ac90dba2aa455e86d913262a2c0cc887f049e3b32064c1ed016a2af45548231151628b419e82e50326434c5638de30692032495e93b3260e178438d96db0ffe46f42aa8256846309f45668a2d04620ab4563423183da02d455493070c7907b61d78a8b033207b40c9ca8b04fa2b3455e8aa9145a0b9456386d9260e0e9c37882f5269a064c242848d0c12155456b8a0f08e208c455a923b0dbe235476683ed0d2e1a5439c419384fa29643788aa9260e1a3c36c8acd016a2af40c9861315960efc52082fd11fa1a5c53e835f2b863d749c243bf8db209648de83f504ad0bd65668aa9157a2b2432f887f090e064c56541ed951609f45668abd15520bd456386d90d1e4c1c3788199074e183cbe5848d0aaa121c56b825903da3c541a48534874f178c2f08acb10fe2b2217aca2d05cb09f456682adaede296213ec0b515521b5c13e8ac7145a0ab44d58a8b067a1cec38d869308760abe12f834920d50ab613e8ac7145a1b5c05a8aa9055a1c0c1d892c114b22a2c5659317067a599a156c0b515520ab48bc947f0c7a28b4520833904fa2b1c123834904be417a156c6d7016a))) (q (ReplayFast.packedGroup 6 0x109414e8181813e1a5c0f983ed0301064e36b80b501621cec77180b3000e09449eb885f0fd248bcbbe8c7a8323308408d8007031a306c0b88afb03264f5a08dc11b183a308460d80b1000e0b1405a86d70e7624fc608818d08762f8c49d954514bd046e0588007016a046c12881911a760aac36b873b032e0d5c91788ad0fce11dc3eb819b2a5e35420cdd2c1293e027c0db8a9b1cf5065e05a80b1000e0b1469d824f193d064600380b1058a02d40c881970566093c20a86a51d6234fa0cbc0b10166001c63d8ca3192a24ec589819f2ef6064e19b96668323001c128922f0fce1f5c1ab952f115a2c2c05880b3032224ec22c8cc316860a74b2d419190f61efc0598007058a35545a883392c460a6c15786970996194c461411b816202cc00382c5016a333469c8d4b049e24ec64e8d4d09da2d32081c10302360c9437e411b800e040c0cb80b3058a02d40c8866305662d0c0c98c7b053e046a0c9c0b5000e0b1433182b30de202c40cd829f1625064644e880b11321d6c44987d3000e065c50386f1016202cc16280b50322330c69c8d3d0db24c1c14389b52c2a369c2f184250e261a5c0f983ed27fe25a439c91b5053a09044e889790daa027c0c94191800e040c0cb86f101620b1405a824f0386066c08dc8990eb6224c3f8883f016631ec91993bb2616075408d81910f3611541ff8315060e1ad20e1c0b3163e0a74049889d101622643ad80b1000e0cec4da96151b4e10947068315020a14bc0e789fd25d5065e37880b1000e02d4608818d032e297ca8286fd136a066c14e8e0c832f02d40588007058a30441278be3031a1bc414f819703370cec4498899113a26d43e9875b10161c4438989792c2a369c212809f0d2e07cc1f681c311f21ce2081c6f50de202c400382c5016a040c608824f17c6063419b81971126226444e87d30eb6202c212925107e6066c1f8823d048a05c40f38a5f053e0b4404780f701461dbcb0a869b12a220920f3c93b17c9066e44987d3031a02d40588007058a30441278be3059e5b3c14e8a5f1c1a26d20cbd5050df906360598bee820702c40598007058a02d412181031986093c63d922f0fd2227478186fc8207090c19b80c90df254ec35c95cb0fce1f043eb969d05360b3c16a8e3100761a72064c3370486224c1be889c8163001c59981031a36300c12180c90162312a081c0071666040c1218c028207300c00380b3196a2ccc68580b50192312c0818c8b2d5a48bc1f687e71d621d6c0a2410387c60d7c0ce833f07b60fb414e83648193001c0598cb516660cdc68580b52b7e597c98087e719160fb43eb83e3033a57341ec40b1816632d46858007058a02d437a8a0705463454449889d016220fc405823d06e248bc09b8e87191502ce08180b3000e0b1415680311896345406480b082e3001c16281da828b1a5cb11410382e202d40a28007058a093c059867d0336111446f8031193a31946a686e106ba0a7ca36873f02062ffc3f8886b043a0f142df818d188505c605a8145000e0b1412780b302e219f439f819b032e1b2c36981e70062102c72a83a5064e34020f3c007193a353414f93631a95065e0598145000e065c0188c9d18ca30bc6a6835d0df20a7c44987f110d60f140c685ab09e219c42ed8d4a832f02cc72a8b13169e1a5c0cb419b8e7e1a2c28084b90ade46c48b2867f0d0a59e400c4197800e1b7437c889310d651840038d4d2ade297a0b8c171016a051400382c5049e02cc003819b03ce3194bb08893107e065c60d41e79caa1a5c55b8bca8337001cbb782472ad630720cbc0072ede5a6c64e41718cfa02d2059c0b3184202cc60180b507ce49343478937032e02cc0038a5f15f605c460d41978166051405a8007058a300c1278be28167051405a83e7000e0b1405986d9032e06643a1924d258e1a241598c8a8333001c16280b51a36093c6514197816a02cc36c83e7000e19f439f871b0d12346447e8b32816702cc6a780b51a2a24dc6a68145000e0b141278c9d11fa2d32059c0b507ce05140cc924d000e0b1468d824f194602cc6648d54816702d40a28007058a0f9c0cc924d1a36140425c8435045e02d41f3800704a202cc6db8722816702d40a283e7249a346c0cd81e70136065c3c28279016622d20f3c19b0376275436786d10d861b2413c8099016622da0cbc0b5028a0f9c9268d1b0136238c2df819683575b3c46487d48333001c1288145058a02d40cc8d1b049e1a2c65192611aa906660a280b507ce06640d5819d08120f5a0d5c0b5126e001c1288c8b06ae2c2c456953116661efc43d8d170672588c37585e905360a5c34b84cb04d2487466f4199800e094416280b50566066468c92611915066605a8007058a0acc12881990356079ca28885f0fd20844a9a8b048423001c12896570672594c61641e7800e09440cf8c691aa21bac5a895bf06721f9c456885d0f821d6c23b847d0bf20a6c14b962319fe174c03b82690d2e194c13184ee835702d48e789ab28fe0f220cfc0b5000e0b141598ca0833302d400382c50566094430b93d70baa215c42f88690fd2097c0cc819f04ae08440f391cf13560dac1b884d709ba138c08e835920de41b435d949b009606aa108c3552ad2158c1b741e7800e1edc616419f800e09441d8922f2a7230b20ccc00703320ec4a9c8c688333) (q (ReplayFast.packedGroup 6 0x1dc405395232129029e07980db0cf603e482893b9058a029a0aad09d0d66420c08881c31cf102d60638767233d0176000909321320434841805d016a0516359909c816b425422f810b201e043484181091cf201b484c80c70d2e051405a9090828b14b402087ab21f620c44179353052a204c413830308fe311cc6140b5a12a117c085900f03a2043484181091cf201b429680c701e6037406d80b521020c0c5588753103a185c25086b1213615c498d909709ba006a05ac05b212a042c807810d2106042406d80b501be0b849dc82610c123e2a06fce791cd60a9482840b583a201b407987630ed205140aa405d80ba1db441a80b480bb14b406380f300ba153a05ac0c70a5a066202ec10b201e042473c80c701e6065c086908301ba36f418383090606423c84e90810cf60174286872b29950176086908306064204184909d021202d473c4001a132000406f909500ba3bfc0868195210502d6057851710924244735808080bb426400080df212a031c02e87730ece065484181110169017684c800101be425423580d5038639e4088810f2106403c1848303213a420433d91a101f20bb48288f4b2eb608ac02e41c38a5a067e06380f32632031c8cf40df8a5a031c0cd8831105e1d9c409882701be420c0868111016a3bfa06fc0c706120c0c84e819f1dfe381c84884a90386037c73c41c3ad0e46020cfc1091cf2426c84e80c709524244020808108ba630c23f8295188d066e063819981e6153a000d09900023bfc084810d021639e484181990d66065484e909b212a12a43d59090833339e480780c701e6065e0338831105a1d9c007800300f90656359909d2aa6426a0c9d3a3212d0006000900f021e046e73c803b018e03cc9a5400b9cf200ec0339083011e14b406380f301b626bc2a790fb058a0b244168e6b210249dc054941d1fe20f448474001811e426429680c701b6046c406800f00ce00040058e790222420c0c99095135e13d416282cd0592198c82893b92101064e0338e790112462208dc0c701e64b42063c0dd0976031c84b84c90986424497b9092818f426c06384bb0f66031c06e909d02364e8c8484191a3ea4e2208dc4cb1cf204443599082818f12ec079897121260444084810f00da14ac25e90831dfe403c848909b011e05c43b880c7213a0c240c640c78222420c036852b021e403c0848eff011e05c43b78f95211e046c063418d8efa07340c0c1691f45046e087900f03a2046a0b8c2ed02ea3d2a08dc52b00da042477f810f201e044484180f30236414402280f9059a1dd48c781458f4a0cd40fe411b8c124c0a081c88b01f20b14164905101ff212484040c78e5e4262062c72f211d02d68cf8e7881671e7c07f833d03f902c629581010a9e20c440e8767109d00a66cb871a800f02d400382c500520acc0588be3000e02d41628029056602c406283550166572c58940b3818a001c05980b5058a00a415980b118f60cec1b9802719461f9c41f875b100a10941f68eb10d2e5852058c0b30052040c06380b103022c7a081c0b1000e00a4062833b07de5d2cb56829f16a102c60c680c50052001c19d8d9b2e9500a606280b1000e0b1405a8029049e046c081814517c5040e00382c5016202d4014824f02e216b408d8697018a05140818b12823702c40148007016624ec062811b031a218458f4171816200a449d80c50166001c0b8835d028a046c6668e1d031905c605880291276001c16280b5049e03141b98197193a038c651819317c500a606280b3000e330c0148c9507de05c46084029818a0dcc05880b5032234fc0718d390052065487e40298166001c16280b5018a02c40c88d3f050e00a20cac2b9056e57142f197c30db20f8c34589690cfe13ec8da89cb048200dc39084192cee02b41c441918dae1cec7714171ad5a2d0a0a2c33b07de472c54740c5818a2f6406280b50162001c1628c5b049e30b41ab8171160a13b412195cb18d21f9c28087d7127644540a2829d1c3a4c6c6324171818a02cc61b4145818a319a08dc0b3199d04568ed90a70ab9040e19b83870d69031e0598cd0818b02c400382c5016a040c06386d9022a308439d8ee3182206345f193070676031460e8be114be178c0b84115818e1b6405880b3000e02d408d873b1dc6045463d8c9516260e1c98380c52c46065c34b86990b5a067a08ac6d9016a02c439d8ee30166001c1629307022a178c0a28b1f16860cec0b8c5f10b5a06ec2aa86971d5e1d3c21283ed0461051605880072d361f9c3ad8171028a16b20b8c0b3000e330cb5696292c4504560598007022a330c69e84ed168504563788007058a1cec36c80b501623b8c59280b306924c1c34780c503da05c4121969b0fce1f043eb875b0302354419c96232d3a0a6c16a869704d2186c03b809f065627bcbe681150e4e1e9c0be90cc830323f400341718166001c58f8b4f17c22d42062c64f0189046e05880b3000e02d46698d3f0332046c0ca893b1aaa13b45a9411b800e046c1218b52823734fc0cc80b319a6001c05a922f0fce20fc3eb886f0eb6201419d91490f6e58546d3842505aa0a740c08d54818f001c08d8191018e34fc6a7819904a224c49eb40c78dae02d4058873b1dc6064c64e8171000e02cc666833b016a48bc06387e7107e35343eb875b100a452416a96151b4e) (ReplayFast.packedGroup 6 0x28473c411b8242425c0ba811a824304847d1813f028a3fc4266919f0ed21e947b08159201d04fe0908fa3027e424c25f8047026205160ad8e78827f06b4807809902423e8c0918047000236f405187750f4a07dc0e881cf2132423c2a193e5072e0e7c208813f2c7e11bc70883748243011c09081ad201e4c8c47a41219fe204840e9804701464c3c3b74131a33e03d49a4412daa0a3082094c79f066207f2093c1233035042e7109082802b20643c384a1002a052a059c1050002025cada87970a2e425404a85290a9e20c44178767104e428404197450012414427a921b05c25244841899f0166423a07fc1050331037e569888e801f04a409384631b7a003a06ac76901fa019c048800120a21ff43ee84a9210642741a5852f06021e02066c57326224262062d7990eda20d43d580c4818f000426484cf212239e402f808a818b462484a40a982ea39e2050c16d201d00ee350909c801f463425a400d82ca3e8a005c52f0a5a42744f190988007496c9b840018152403c089810f001e3bfc00690990002033400580ff2129000607980c7001a4264296800f1dfe02a4807810f1cf2044c841803b018a424400085af01aa3e8c1cb908f060e000a01dc03b109a212c3b3877123020ce405040d5801a426406e857d0ae6064c84940c5aa8e3e72054c00d2132074407981f7001a42640e8852d0b61003e00690990a5a000406380f3021204340858e792106403c033800f072e423c2268423060e07ec3cf815501524dec4d2400f801a4264085900f021a420c0848e79018e03cc06e8fa311ea1e8c3cf87670f125e6400790930d6642449ab862b213901160288140801b00348488001028a403c05a80f3008a00348488001028a403c05a80f31cf24c54bcc4045822204248418eff1f3a1dd43d286b3213a1cbc954908e801b00040a2900f016a031c079800d1cf2044408490831dfe023c02290971d02137c849806d0a5603540ba8f4b037e010c06280a10ede0554412908f0612057a06ac145201e003473c81091dfe011484b84df0222000406380f301b2036c06a8397079e3e8c7f8928f02e10356841900f211e11349494045801a39e40008145201e02d421787a9106a035402284631f1a424a06ac145201e000405a842f0f421dc400681951cf102d60e781cd211e0e5c7d1404582123bfc00086cd0da603546de8045008641447a58127215500360a28077016a00340c440798aea21d2006c145201e02d47d181cd00ee019c00080f31d02424c2958197021a016c84180df0ece2ac4840823700f2025404890951fe204c4006407980ee05148078e812126065c086908300ce02d47d181cd0a56016c06f8767025a423c03c815f8e5e427206fc0770002037c007822d27e904b603b8145201e3a048498197021a420c2958067018e3e543b180df001e1374304801a816b01dc0338145201e000406380f301b20e5c0968157211e0d8405a8f4b031600f4740807d21261d8c2958197021a00348419095012a3e5205ac00101b204b40ab8361072e423c0a2900f02be532484b9095012a14a40e79079085e02cc3d19083016a043477f4145828a424406a80dd01b626f484180d913463bfc08781ec828b037406d80d913463bfc087811b9dee39e2062c0010da21b3436980db1b7a0b1416485392101003e73c80c7233e214477f810d2d11000e73c803b2106023c00080c701e64a14b438e6b045a4fda000c11b1dfe04348418145001e424c295811b1dfe075473c810b201e04348418001018e0844850885100060314059c067039e3e54059421182363bfc085900f021a420c00080f30ed21e943978623211d003e007909101ba118c258805d89a6426a007c00f03aa39e408d8eff021a420c000847700ba5e643b688350d661eac84e909508d6462498f862b09dd046e108909101aa037400080db0236403c4de908303aa39e4063919f11161d8c16282cd0592203482890810d664ee484e86630cf6630c84a421181aa037400080db0236403c4de908303aa07b673c80c711160b1416682c920a2420403082610c12426a0f3c5292129046e0ea8e790076031c85087650ee2046a0eac1d52126044484186b3213a426c26d87b283ab14ac087900f02123bfc0079097018e3e34418882f103a1dc41768f4b032a002425081c38aea067e0ad8fa2832b042477f811b81e6028a007c001001e424c0ca8eff02360444841814500da14ac062810f201e0444841808f1f2a1dbc0b8419b91ee11fa08dc19502363bfa0ccd19f00764d220cbceff1cf214ac0cf4195801e424c0008109021a0174848805b032a037c84d84dd122a02bc1c041958ec60004007810b00ba4244807810d2106424c295806d018e1acc84e909b09ba03140aac3ed08463e54226899680bb042c807810d2106042473c90930a5601b406380f301ba036c0208e6700fa185c3b18767101a1acc84e872f0d62423c33181cf310e630c840867b2129003e00080dd1b7a426c26b862f2639000684c852d018e0004849805d1dfe003c807810f022639e4841803b01fe425400589af065e43ea07fc10f1cf200ec089908302aa14b406380f30a9e43ec4178e6b0ee2029416282c901fd029e0ac8fa2801f023c036852d018e03cc053800f25a1029e0aa852d038639e40889083060642040cd882f104e))))) (q (q (q (ReplayFast.packedGroup 6 0x493c84e867b22c100ae295806d0ea1007e091804f0a32028c6de801f036e1c6c2e18392803f02c4000809d024607ac07885a111564bcc00f80b9082e00aa058c00d201e0414058404f801a403c082804f016314fc090404f8246003480780a300123d2c058804f21264624a63812589b23fc49118e78809f048c00680a3001236f40928e791c1e013c1f481270b8615dc16585a12c49049e0928e79009e383c091800d00120e4c2bb412582164244bcc87690f4a14ac0368123001a403c08280a3013a000405980f1060204947f883930b4224042e1850f0066008c23988e315e222c405e41258122072c49e4123801a403c0828121a1320744065c1f70216424405187a30ece5e6473c81210196424a090c10b21221e8c3b397991cf2207484c80c7111d02c60859091097612f48c49092801b028c00680b121250036051800d0a56028c091810b2122048473c97990ec61e1c3b3810100ce000421590990b8a0e4c24c8ff1060202440e99214824700247a58119001904860bd80a2823712f4295842b0afa1e44411932c8217042c08bc0431dfd042e05193cf0207137484d40ff8ad6425a051c0a3212d03d62b5909081ab0004c2740a3801215a47a5409f800245d2021c0091e96010c06a909701ea03fc04f81311cf1027e04f8001309e424c29580d5212e03d407f80fb00123d2c0219547014503fe261826d212503d606a9097013e00247a58043000203d473c80ff09765fd207fc0091e96010c84a80fb01461de441a937281eb133c09840d5813e00247a5804301aa39e409884bb12e2037e740909b09520314a9e859a81ab05ec80781691f46073400485c71e95033608c842a818f15c42be8181212d031604f846300ba477444684b0816707bc0f28fa311ea403a058d1890143135c84d409fa122015e004856d1e950116bcc92790f55003e8c497133082135c82c400ba12e00242b58f4a8013027c0048fa30246056c73c800b016100260078e79008a015c8498009212236f4050852f0c764272007c04500ae424c00784db2135003e02b9093000e003c0b685cb0a864c9a022c143013e02cc06280451cf103160078077031102ce0b68e790016607c77f40b1b0363bfa02bc09f00ae3bfc05881271f4502c60588001013e015c77f95b50d26001c00790970012424425f849b0aea0e8428e84e701be3fc40b6812511564dea058c001013e1e5c77f8057801e425c0049091097e14ac07d80a10a9e39e4418815b103a4bb47d140098012424c0079097013e000429584c3016220c4416876700ae42540598eff233e39e40ad816d1f46403c2ba81cd002902ce28b879681630024849800f212e130c29580b3016239e2059c0092126003c84b84c30a56001c0ad816d1f463d4c8078575073a07340828301002a1e7c9af8335021502c6080854e80af003c84b84c3013e20743b392b70ae215d40e190991f4639e40ac919f201e02cc77f4009801e425c23180091cf213540ad8fa3019a031c1d0400980123bfc02b800b801e425c267919f0eda20d43b487a50eca1dc407a809f0a9e14b429785292132427484a88ab013a040c7f890831ec2002c8074009801e425c04f80012b6a1e5c28b90950a52031473c8101099e02c4418882f0ece209cba2807d01064144004921b05c213d4b4484a903ad031602f800109aa022a02bc463001e425c0008117024604947d18ff103a6015c77f805d019a052c3c8883501625fd473c40b1813e00043cb800f212e040426780a680af118c02e81231f4604947f881d3022e003c84b80cd029648248c887a30ed23d84807816d1cf2133c8cf400f8162003c05480572122017c2319281139e1a3c7b34057815202c40ba80c51cf1003e0038001013e1e5cada80b1001e49642ca9188801f035404f80570162118c268981723ba003c0da40d5800e000404f95b5016205d473c8dbd01fe426429680a1212249d484d40b18002001c04f81751cf2424c05489710a560404050909101aa02c42a7861710621d9c84d919f2e8a3bfc82895b50a361824178940b0cb903fe2e182f281ab02848488101013e00049cd8eff2632467a054c595000d0286bcc9279113d027e04f8eff0372001c1bf80a12122027c77f81b9201e06cc7f881cb020a07dc3d187672f3202a2050c09f1dfe06e480781b31fe2072c048810503ee1e8c3d48767106a0284849806d0a564bac06a8e7912e22144ba280a7066641441a8908281ab0284849852b013e3bfc0dc900f020a05d484b84c30289028600080a1309e39e2050c09f1dfe06e480781b31fe2072c003810503ee1ea441a87a30ece06f4000807701422144ba2905124fa502c05383512d12134c9a840a78a2e079c2a740a188c6027c77f81b9201e06cc7f881cb020a07dc3d281bd00ae025c25d909b139e49d40078e1b01aa00da04fc007013e046c84880a11cf2029c80780ff097604844b8871108c63d9c4e741218ba2173c7408970814f028408d9091000e06b410282151fe2029c73c80f500ce023c84d8155024214ac2949093212a134c8c441559cf203d43b794048243074c3c38793104a47f4a01830107f20dcc1dc841f211d02860508007023642440908175212e07cc2e5813f2126130c2958145833e073447a8575002a1e7a09fc4d52625048607b820f201d046e08d80f501ee) (q (ReplayFast.packedGroup 6 0x1b7c0b78f5b023205343c791e704ee422c1c590dd03b248240348bb30486203c4ab81012d6900ee12f906b007610b440388950df21b745e49655184500ee1b990d300763a640b981671eb63ee444081cd088100ee0f990d304be41ac2c3807700ce00fc07e804303063ee409b81cd009609a41c5944521ba42dc049830d009e015c61186dd1d9a1a7c267803a80af088c1218bc90dba54ec43f91d7113235f435e88670b69013e5aa88a10dba1a7c766404b80ee39d48458b550e021b743ac404386e60e3c1c6908b2bbe4372015c677003e00ac1e186fd113a202c21688d5039e22643ad87c111261f4c35a852f062a010c9e6875100d62554b4e890680870414496892f25d500ae33b825f069213dc0549066803f0d2412f81a30f2a13dc27f8007003e068c1a4905f076e00ac49c8e8e8057068c1a4905f076e0dcc25d861700562c9c5fa8b0b00861efc8fc829b0ec60404bcc967d1c8d00ae01589171d1d010e58588550f7e38c414b402b80862c2c42a87bf0536024c033802a80871654833906b1b5e257453085690ace30646048f4320c63854240805f027a134c34b959d006d00ae58588dd10aa1efc402830f0536369c7058101039e14bc975401f8346097c3ca834909ee417c00383b709fe284474740198fa2106c39a40138b6e20e41948e2e801f0a2c37794d4801b1cfc72b400b941e5352004c0970136511c009893880030024000805700ba4242004c00d212a002c848845d001239e408084cb11ee20da005c0091cf2000423184b10a4e002c84b84cf001d002e06f80008013000406a80091e96424407f800b02f6403a007c0091e9600f400f40018016403c00081650012424c84b80191cf2131c7a5803d001a003c84a401f82020ff200cc00b201e0584000d0930016403c7d18019000215d40bd9096800300647d1800d212a424c00092b70016403c0bd84c3212d00060048f4b0232003484a845f0a62002c80780011b7a206c40f8827232213d4bdb842b1e8e5e6c331837321323fc48478099133e52443a493e307a210f43968c0c803339e44b880091e9600f400690952126003e080807d0ec620348f1400b80863bfc00f800b00ce1582005c00b020a003484a853303a20254975802b2122007c0258fa3009e003c74b909d0612027c841400fa12600644b884c3001d0066006909508be1d9c40e810500123d2c06b80192cfa39e2027c00b020a0744303404b8602002c08281d10002012c841809f213a013c90487a32419013e0048f4b023200ac848801f009e002a04fc30100863bfc015909100b600046de8315061e423c840942f05b6146c218834c80971acc025909c809f10ac74b9092809700247a5811900564244005810503a20cd484d81fd09521e8c8499209085500ae00f80431dfe003484a80450ac1007e006909500123d2c00f9093005642440228e7909b203fa015c01f00ba424a00fc4bb00160744006909508be007c8488103212e15c406b881f0f4a10ba00fc00d212a117c00581050a6601142a78e791062006440e80d68033031c005400f82d2425a005c00d212a14a40079099003e002c84e802b211e073c84c800d212a02540048f4b0002012c73c803d01fa428401d8769249e1e9405980188097002c84e802b211e003c84c81f300120004082809f0096493c0278018813f003c84b909900123d2c0369093027e03d2027c1ef0309012e015908f039e003484a809525d500ee033803a8017003c84c801f0056423c18a81cf001a425404a80091e96002c73c8067007a03f401dd1ff2141002e00590910056423c18a9099027e424c03681cf001a425404a87508017003c005402b801e425c84c800d212a00247a580010086041477f8097133e42740158e79007a011426790a121221d8c3b686b300b61f1441a9083014e02f4a178351058a420482882230e9500ae007909700123d2c07a809f2135007e84b84bb0992130c84893132125003e84c800f003e00ac02189711d723bfa015c0091e9642640258e79007a03f403e87630f261e1c0069095001e424c298806d012a010c77f802b1f4604640e68149104a00ec0f581f11fe2423c1fc818e8057426401580431dfe016c04b801f0742003c849800d212a14c422f80091e96012c73c803d01fa01f43b1881909461b8c0368587012a00046de81ef0076072c05a81cf1fe2423c09593e5133e0e7c84e84690c3200dc10f8747023a047c44485568077025c00690950a62117c40c84a300da02540008825060203c42a3803a809700ac00f80012fe900ae0069095001e424c298845f003e42440158765009e128c03680952f32041473c818d0c2e00247a5804b001a425418086a1213a151c3588663003617d4a75404f803e003484a800f2126117c40d802b80123d2c02588110335007e0819091001a425484d84e3008a39e2007c0a1018a150c2588023263a000474090910b361cec33c801b0116132c73c400d822e0034807800f21320744015800f803e424c006900f014600247a59189001e12ec092402b801a403c08280ca803f0034807801f1fe202440e5802b009e048c058809d00020c0407881f1211e0c549278307213a420c33d82db16fe0af2027c009001a403c00f8ff10396024409180b1009e042c04e80012a5a07041f1802b060203c40f8908f062a) (ReplayFast.packedGroup 6 0x1fb496b413d80d61e2a098ce490e49044e3a28112825717b471e41278de2233a092c6d91001048e38c82e282430d9c979411f8d9611d205fc0bf029d04763a28186822f112482c411381b20f0202bc35f00ae1ec2085ca27165e260459640e5807e039414741039c9e069a07fd703000d03d6b328c6a81bf021c0d040d7869243a206ac6f9112622643e9875b009345241389614801b1a94377800d0091033e241948681973c5430640c7a3e22a9203fc0570bd501d62f181bb045618d4b9a9267293d01ce798860080670ce412188eb2b95004e2db873d00261f6c4468c3928ca3a0c8974013a25e004c97f854d0b6e1cf4a748ef528ca083c4638e828027004c01982170b6e514c0d7873d0e6e38bc365970703be519447180270b4a12ac9f284f10d2e1724039801b0cae01d40be978480eb0aac4bd8c5900e225cc4d340738e7a4ca2019c217002651942db873d006601fc19485450b923c642cb8aef008705ec51c403383c6004c019841710721b2cb8385b70b4a5c4ca9e80130e7a083c9de80750e7a17242ca801b0cae1c341c840338b6e20e436585a52e2654f4a32873d01e20c84b3f859502f6006c32b8402802706bc2db873d0026044c021947707c2506439b831d022606bc2db873d041e0824019854100e5010e99f8b82806716a42d2899b0d961cd446d83cb28ed004e36c81af0b6e1cf400988a90b5216940ef86cb0da6156439a87d11e6e4f8c0ce83cb26361c6c49980270b2e16540be817b0556032ca07860b051a010a009c1af28ca16dc39e80132a7a20e439b86cb03c65c1c9f190fd004e085c0198a2101e20f2cb3f8aef28ee165406340cb90762a8a063c1a30cbe434a019c20f004e03bc20b93bd006614347a4824907d501d60bd85c88027150400980738d62085c1048c8e802706bc2db873d189e1aac0138013049251da009c54100261b2cb8393e50b6e313c0d786ab004e1b243668327065238d439e80730a1a574401980751cfa083c9de4075804600cc8ed8b7480e706bc2db8f490d1e06c41f5950100ea16dc39e85c915de05ec03940758bde248c3094073835e51942db8075091a01ccaf08609034643fcb4490831f5e3a441428700818b150c50f40bd8e7e545205ac64f041902ce2c9800681631784aa880a71e4d02a62be8190814f58dc30740a386be32e2050ca3f1456295c65f8a6c808728cc0218226813f0b7c9324099880e544a03dc405268101e638d86c707a901a6043868f0db2534c39e824e80cf1a24a5640498e7e1b643528bff0c8e1bbc024405f8dea2f94031405da5a6018a02bc5e30466096412d97c50a1200da027c68f0db2021c1278f11004e0d7cabb833e809b1a2467e90de809709bc00040498bc21a2464989592a3e3abcb9f941d24a63de2021cabb093e2a8a01dc3e9016e0714478402b8d1a2b7200fc699067a0b6200bc34904be010c024801f002e281c025905f076e0dcc27b84bb20d613fcab5802b0bfa418ca0a8e1510be134c27086df0a5e1f0c8328e6915ee129c08082971042208c18991e70eda033a015ca07009600ac2ec915d0bf21b7c42f87c30fb22bdc14b8225222900ae82f83b706e641ac01d86b70dbe17e442f88590f8621ec35a802b009900ee82f83b706e641ac37c8ecd113200ec01587c1009b0a6c57b404b86760ce45794049803e005c02187e30096097c00f8017008601241a48b65067a419c2c58b688097010c00b801f04be161ca4486b7282a01241a487e316ca0cf42b6905f02ee3d0a024c7e315b1010e00b843903b62604457403b8df2224c42c905f20d617f48ae83b70bb20dcc0158e6902fe136c0b3906720ca15d47cd402b8c2e14bc0808e672f3241943b1863323f23b648274017803e097c1a48677005600ec330801700860edc1b98049201205bc0b181791e863e6c734804b0dbe1be444e880b085a1882025c03d09765edc8c88769020201f2024c01f0056005c33b83c3085a201440388950df21ae436f8569107e0122021c6770692010c80c404986da303a021c25f20be076c10788ae802f00ec33084bb0cb2185c0158677003e097c1a48043009201341db804f1cd2015c8508763103247e40258f9b071e05741c6904f1e864184188827b002e15ac83184d310e64192025c4bb0096428202bc041007a418c7a184d302ba419403c8f9a809f07cc2c3837f03b5013630b825f20be3a4401f80fd21421ee43b18001103218b431990d5219a162c1de404983e6161c12f83730dc20edc37c905f03163a4444e83c3026e019c01f80fd2142202c4238767084a2bf45b78957039e5ad45e540438076198425d86590c2e19dc12f834909c2136c02483b706e6010a024d05f219643340268298808700ec33084e1005619dc1a4817302ce3ccc1a4803b0cc2136c33b817309c2196430b802b008615a401540439eae3d6444b82f8807700ac33b801f0692434c1db803b008601240b985691eb5012612f90d300923ee4835824d1d3203f41b984cf00fa012e3b187870b164802024c38f02ce39d2021c58b167d00ee1a4867721a60edc1b9825f20d60f0c00f842d2046201c0b7816302f222547ad8fb91d321be402481190dbe05348c887690076040403d403b869219dc869902302c63ee41db801f0056097c83583c30076185c1b981791d3210b440388950df2))) (q (ReplayFast.packedGroup 6 0x43d414990a8802b3ae4790805101ba044408790d3002a0214025815b017240ac7e18f21039a429402392f7220d012e0288085002a043c815811101e63ae47908f6501763dd43ba87a5009623d47e1404b9e423d947ba87750f4a05a488b842f03a2446c9899189220e13244864015a21e0144295810f2056044486980f31d72021402591170986042c036815b1f8615d41ce81cd002a04a2036d02b21a63c847b280bb1eea1dd43d2833d0185012e0348051010a14ac036810f2056044486980f31d723c840b481751f863d940e680a9223602ec0258f7508461dbc87f88250e5e0c2488e40bba1a63c8405cc2c5059a522c932907281530734054405180d23ae4790808b255e5fd40289073220e3d9405d911b0172443c29b80c70ee61e8c2b5911702d205ec7e1904b205604642be80f71e9a3dd40fa920721a60b142108301068d02e605d911b011601447b297f5220e008c0108eb91e4212c405c88411ff902ee0458023019a02ec258910e819b150c05d910e818f2074904914b222e05a40668fc2817701a4bfa910708b601b404580511eca4abc83980391d723c847ce84bd0ee6042c2b58813222e11fc0b48fc3047e04643a640b980d2149c07791071e4214f42a285432226447488d845d01f63e743b787f9101a13d43318e2705860f441dc90ff03ba53440c28373063e0002025ceb902ea3c84a0b8760801f1bbc37482ab0de21b2436086cd0d960edc0258ee7063e04c4724800f2e0a0a247b581f901b6008405d809321fe034c88e40938cb2112c32f409198c62d2c4308bbe811f1a645af408d8896018a03fc3df1a0501e675680b9274a043422940698296066403c889300d21be436e87f70d4a1b7c402807f11360fb491b890280ff066403c88930df21b7c4ed40798326052c0c883f700fe066403c86f880ff064c44e880b107e052c0cc808f012601fc046823d018e05144f5894f01220dc415883e101c6235c09b9591016e52649ec91731e09031e3f8814b1392251c744898504fa2342046c7f10296066404683ab139209f44c28e89128d02360a289eb0296066403480910a0a038a03fc1930fe2052c04686d90bc601fc04391bd018d01fe2fa814b128e2724744807e818f037c06380908327064c4928919124e1fc40a58e89123e0e1445e4193811e065c034414b829606640cf8193276d067e500801313e1064e4368895033d052e0c987f7035a224c3f88199012606bc9b1814a835f06bc36c81930fee06b444987d3033201a4047809312f24d8c49a8e6507c24b2450041af83261fdc0cc809326c628320d0c35f294604d41ee87131d6e1f6a0cdc5e10db21bc407786af05063d5430286511055064e0d68893032606640348421004e10540c84193835a224c3e98069011e024c4bc81a10336064c49a41a18326297a0cdc7f1033201a421080271d12064c4c894f313e20674472419390d619bc065c6971136001a04ac6d101ce032a03cc095033101a60cc806900f2025637086df12d501e60cc80790df101a60cc807900d2067cbb686f90dba1fda048c7f1129e3a244c4407991261fc40348199032600c40cd8091088e1cfc1628e6507ca28344ab8e89131a10241588078812321ac04a80930ce257d433786bd0fee1a5c3f8809101261cfc377873307da10241e381451311066e0cc8031112621ac3f880910126066cafa866f0fee1a5c0d08975125e30f439f86ef1cae26320d0c86b0cde1a5c04995f50fee025433886bd034206bc3f8873f0cfa1bbc39983ed08125af446541af8cfa22f20d0c19900c608f4435866f0d2e024cafa87f70fe2068448c873f0dde3a243998409123d06863e9808f01260b4a0cdc1990062224c3e9808f0126066c506893505a608f403189f10fe206640a5804f11c9066e0cc803111261fc40cd892f123a068403189191d12247c45e804f124d0686449883f047a54d448c419b833200c444987d3011e024c16882d3067208f44858195801a017a0c9c06911a6224c0c8c193000e1fc474480131311052e52f8e89132101a6466814b11261fc403481951c9626820a5c1990df21b7c4ce40699282258c0cc808f0126066c49081911352052c3ea87f305a6065411e8063119a01a44d0419b92c60664013808d035e26a40cd814b0fe606540d089988337066404880932a06021c4bf819b00c506be0cc80e3133106460478093032106b60cc819f82be1bf20c9c193000d058639d8160833305140cc88d680ff261403f89cc833708f48e341998332001c00989f283333b4c003419781261f4c4bc419592fe3a244a041938026253a0c8ce7b2b1e1f520c7c6f5002d06362fa8016831749ac17f41898d024acc34241879d763682017c203005d0616035972c813349fc04c418390ca47745124181800e086460b417193622a7a0b7c6f11c5d05964cf845282c31bc41f095c3082a528ca7481eb13ca1cca0afc007002605762c3800702ba057c29d95590df2224c41f8161152653fc80080b702ca162c6914165890e3c2429f9187273a57ea0b0cd0d00c6300411e856906e1057e0af858b1a4d057e00385670a76504a0aec1450b162aca0acd60b15cd055637593b0829b0fa4165414b8dc2519a0a4c7e5112a52841b541458026001a0a1c0db0836104c789407faf8601fa027c385009d01eebf6807a827f) (q (ReplayFast.packedGroup 6 0x57a066c4bb0bea0dcc88b84d109b2437c8838ea70a1a0104889845d0dfa11fc44c8815102e1d6c8f3876d11461ad2061c5e1011a19449a684bb0bea1bcc88e86451c46009400884af095a3a9c29780bb222e1344b8e90df220e380c28680411c4e53ac88940bb8db2161c0af84ef0d125f0c75f848b01ce2b5c8b640b9817643f205ad1071f5a443a055c1810cb101de33c87112e2d00ce01980ab1da62afa019c1810e761ba401d84bb0b2e5c0c7cb80b511721afc06680f70172021406b803301862d1a019c03b2ace2eec60a8355048600cc03b93870c1222ea06bc18101720214b81873b0b2e02d401d8c5f0187127c2c480d681731ba4b81873b0b2e02d433a803b018630d45818c5f067a127c2c480b8818700ec2cb97030e7602d435f80c3163a331c137849f0b12428a061c73b1e765c0c2cb80b50d7e00ec0618ac1093e09bc19e908681ef00ec6058b3b197631446928489067a09bc00f8baf239242248438d27192212fc42186092109033639d85970dd206043ab944f02e25c6205cc27321d502ae05c80cd007611f405580f70186092caec40f781720cf406180cc815702e405580b90076001c0669667294e297cb8d8a56819b1084042803b08fa599c21c85fc8173060405c85f5019a097c21c803b0e761b5c25d8bed0692021423e90631512123c49f80f6817302e4066cb1d0dd2280c5a140b9817200ec125847d0bfa217c3f48b07019a30d4b81816101ef4c2463c40cd8dd2280c1da83e513d218f462d40ab867a2be204ccc83013101b6a7680bc8093102439f8f3b01ed00ee024806d015600ec00340b3aa6a199201dc0b30a761cf4066803b1e76034c11e853b01fb1be4079c893107e48bc53d40d38e7a1b6402e808d00c61b4436485e51e12590c79f403b99020d5c37c91d7112604dc41f87f106d608f4031803b1531033639e86910fdd031e39e80270de23bd420a835f09f25364051915312a61592055c04900da02ac059801b000e031c24986368197036c06e898e818f031c6868c97198a348c2c582ef157d031e4f6873d07c2343434992c90d8e1b04acd8f188157001c31c844700350246366934320161bbc204873f0d621cdc78388be80ff16cc1d5406d80da33ec003873d08510126059806d00fe012401e8cfb199602ac0658091018e35245df82ab019a0a74069409181e6194487e8ebf13ea0aaca2280910de20d7c20a83ad270a15e42f340f38bc60b9c68940cb977e332c34b80c7019623cc41f96032a6a318c09a8ac481a70aac562813501210336afa88710fb25812065ce351e12344a055c06d002d00f603f803d0166012403680850156042c12182fd029251a434b87d518820b3c14e81268157005c04280ab00c6476c2a48063047a1be476688930d2e1f4c167829d1e56049c01340aba69a02ac11e824300ba034a055d34d28d215ec37c8ecd0156224c34b8b1d186a1f4c09380bb853a460a055c0d50df20324069403d80fe01241dc80b3173e2e440558bb9010a2b945d2934d17761b74a9d887f0eb2224c44c889d177a20fc3e0880b00ba549411e81cf28d219a41b8829b062200f407e8401232a01f2055c07f00da0632024c06d016602ec00b80490196018c02e8085269a034c0558bbd10fe2eea055c24301560332069cb4910fe2d1a065c049177e326c665833b2c0606ac6a485e30896344a024c23d01962efc64d8ccb245e0cec3f381ab0fae1d6c0248d48819708f406580ab1709032e11e80cb18f2033406a86df1921033663c80270de215240038f810df1032e11e80aba45e1fa444e80aa81772e7c6568c81016601b467d833b06ae26ec05d8cf702164f7417e83ed019502ee03483570dba475c3ac8ecd0ad20fcc1f8869f0ea2498a03fc0b300da01fc54c801b0cfa3372055c5490df101fe05d807f019a03cc07f80ab0cfa034a055c0ab047a51a462d40ff8a761be405088930cfa20fc055823d01f748bca348c2a81e701fc066840907be03cc7a480ab047a03dca348a6881ef0f7c30f8e19042a0b5cb7688e681e7102403f80cd0e7e034c11d927f252a22fc34b8b4305fa2eda069ca2b147e090ca348a6e819b234c72a869700fe033458882fd1709033674280070a761be4449883f245e08f4031805d011a4e74784407f93ea2efc5a580cd1caa1a5c03f859f1935033604882ab018f4d3468940bb81762efc5a58d450672215414e8b0b0f7e5a7413480c718c61f2cb2b8d490d4a293c32040c790aa0a749ed8c9b06ae23f483d8d492eda0aaa05dc0bb08721f8a05dcb451772090c17e94690d2e395462e40b397f6001c39e95e914ad02a631c800680db02a4059806d017306045f6406d95f2447c19e84211d7a194c0368c010c86295a059c0a901721cec05991792c6a05541d980bb168a2c0c5a383551c3a2b94061cb310c8628aa05dc73b016605548bc963507661b5c19e80bb1a82317400f88612392350c5dc8c9707c20b2a05dc0b3067a1cec0aa9667000e53e48db820f158102e60c080a90e762c742cc911f22f2055466283b3198e092c2ea8845186902a607f810b0152006c3748c41017233dc3278f97000d02e65fd833d2392007c4308c8119f22e7ca818a9881531ba44a58cac810b589cb0e8b9080db1a8cb338bec80a301a419d8da71dca2354082854b10f1012e2b48d90808f) (ReplayFast.packedGroup 6 0x13cb98873f04fe01d4011806908d64b6c03c851e80d301a400d407580365cc40278e85096601a61d78057802a2302027c145000e015c027840b28ae5db4034871900ea229413f9001021a244a03ac0690e32015c016801d012e02741328521075501a602b804f000e102c0349447122501a6681804e80af001c4468bff028a01341f2840b1dea044c078947305d65152027c145009b00c455f404b93f61cca01bc6f50002024a012c13b2385000601b8025058a0004026806280031bcc01b8025058a000436c85e106be1b5420a819b0342012c3a081452b9e157415e8133009e1c4cae1404f8de610547364025808e0094003804f002628fa027c6f3006e1b642f0835f0daa0f8c02795cf041e45544738124804b011c012803711a6017444e880b112620fc031823d171a0dc409b8a3d1d0e2e92026c6d90bc21bcc1af86d500ee10540cd93b90341012e8ed90a700ae4ee2023c0370d221b6400383e1259100de000804d28fa013434785e1004a0174449883f009648bc11e86130aaa011c0008087000e12343a086110db21bcc01b8beb093900de37986d5057e11c456b80370266243c4529187292d012e0268047010e001c02580131709012e02580250486004c588404b804a011c026805d112620fc00387bb0095015e2f086d900ea11e2026c02500ba224c41f8063047a48bc00380131911011e012805d112620fc0238063047a48bc53c4047800e236402e8893004a001c02683570fe2011c009888d1e9222941f580af0bf64bd2023c68f0bc2011c11e8613091a1b64012855500ba224c3f8806900ae2aca034c68f0bc2011c11e86130aaa001c0128357091a000436c805d11261fc4bf38057147e2a642c68a2a80af1bcc56b828108e20a7498583ed074901360a28a7a808f051401280f300b9000602680470bc202340008651269a0094379805706be4fb41d791db214e15740348095234a067454240958db23e2c135955480d300942f0808d00024d340238057075e0f8c542405780ba224c41f823d075e48bc63b404d804a0174449883f0bc2023411e922f269a0134bf08986809b1a442f080cf011a0964034804700024d3436c8a0f15420ebc6594047804a0174449883f0bc2023411e922f269a1b64379836b06a6011c0348259009a5f0c02b8ad7191101360128047000e16543798691027e0b1402e8893107e1784046823d06e204dc1b583530ca212ec0af804d012e59ba026c6510de64fb42f0808d04b201a49a686d9153a2b5c0998e3b154d011e0238007269a19440264047804a057c21085e1011a429ca2c865100ba224c41f823d06d60d641a9837109761b6437983730692001c2ca90f50ada44cc16e81e11d8a42a402385dc80ef1a9434485e106be105408f93ec804b001c0098077004a05bc04a868f0e3e400445280ad14ad02560098c00804b102c1f6873d0026017444e880b004a295c79d8ad9246e2d9203bc88d00261b6437986891926107404a8a91269a1d7c140983314ad017602e8077111a1bf40af86a529ce3bd45e980f10e7a169a04ac6a50db23afc08b83950e1101de02e86f90dfa057c36e86df0c4a104c06d858f0742393455c405d8df21b7436f8d2d00ee1bf469586fd02be1a942f486f90db61bd43448c932476214c02e934d0ca204fc11580ba80ef01dc37c86fd2a0a004c29d40778dfa1be435c86b700ee15a41b640778fce21742b385f680d3096c8de80628097001c917836b0d720dc409b820f2e06004c6448b1118f2326c9ec86f901922e1201ec23d02921f5402580690bc61a2436c82c50de2429c01e86092752051456d403d8bc61a2464986f50c1a197c25d8145007901a611e82c5053a4994933822b00c201a472a88d312c901a616282cf229205640098a651965012e17e81490d2e1f5405c40258de2001c39e8013004a1bf44da8bec804b001c009815d06f225342bc400b80d26082004c04b1bc10006328934d0bc21b6437980c3000204acb6e8025001601dc67292d70c625dac2418e030012270c4e8812301825b2c524400b8bc2194400096dd00220094887800b01ce13a2012c0010ca2035c721400180d2002c32885e10db21bcc30b8373095a18fc000905d00d6009434497c31c86029c09f8877141e499475380b11f1642f4080859d0b460c2c718911b24f63ff2012c651269a535c88984bb0bea009426884d9220e3a9c22e8101106d009632880c300164d3437985e10db218fc82e917f004a274c54e4025804a194430b84d51d4e12ec005863f00020dcc06181010f7241cc305911722fe0254869968903463d4c5ef40958de60d24a238095054d0096328917f01864d342f0971d0c1a1c644e98b39175a0ce48698d030691002e06186510bc21bcc3228e23004a0a0c06684ad0bc21944322934d0db21a24be18ebf014e002c550916c819b194425685e10c8a4d34a6b80f709a2135406640f78ca24d342f0971d0c1a380c3888e270cf2347a066c5e10ca2191436c917f09de122c343800b138604bc77c40c3818603342f0808d0ca25b7488780d70732039e328860b01ce444c2a0891a81cf14ac25d86170b01035e32885e12dba0044753812b269a12ec36c86f30d125f0c35380a7019e039c56b850b03123e2c93382c511163c82066c65101861a5c9a684af095a18fc00080cd20b2)))) (q (q (ReplayFast.packedGroup 6 0x33d431688e10e1a02fc00d4025804a03440098abe804b004c536800d003e140c02f823d002651a452b400f800e004c0128c01004a001c00780130dd23062007c007004a004c378800f01c6304a007c6db0dd21bbc00680070e7a003c012801317ca00dc79d8a56806f2fb411e80d516d5009600780070e7a004c37886ef0dd21b6c36486c1009200dc5488025009e2cd40288059047a2f9202dc83d00ca33848e040598dee224c41f80b280a3161c0d285d1090e112c9678a64809f013c012800f006e1a2c02486ef00a2161c0d2848709e62992028c6f1000e004c024800d004a013c37786db14da0d54a3392470df6201c43e823d1122034c3f58383158228fc54c80511511013e0038025001e00dc49580490e7a004c37786db1e76037c02f823d01f900963608007006e012439e80130de200948b380d1157d009600380370092004c37880e31a4601243788007006e004c0718c5d0092162c36086f1000e003c01b86db0dde004c39e80e3009e17fc44e880b11221fac44987f10cc6491c0128059166a325c8e0806507de20f41858bc9238a1eba02cc049000e00dc378801301c62afa027c00d0026331201bc049000e004c02780590092003c003873d0de21b6c360805b006e053406883ab047a257c4e3405b80b2012400380130de2016c033cd0d04a22e9202cc049000e004c378805900c608f402dd2471891016602480070026013e2c7803a80931ba400380131a26012400780070d923d24027848708962994967926716321ca49ff404f800e01247a4800f0d125f0c39e86ef0dd21b245f2865f014e027c9ff87290d56173c104821706ed012637480070026344c02786e90dde0aac024801b093e45bc00780070d1618a402c8067002e1c3400386ef001e1a2c314873d0d82108478894ad0432605c3bf90431ef61254990805b1e51019e009913108fa351202cc6e9000e003c36082491521012600380130091013e37480070026560437782ab0de2316469a89671681012625d803a801f1bc400f800f000e004c37495810dde1b6c60c801f0026351400f82ab0092004c027835523d211f401d404f8026318c00fc00d004d003e00386e90dde0aac378804f00b2003c0338bdd16e61e0c00f8bf480cf001c7a486e90026560437782ab0de2318c2ed86db06aa221c442886310de526c2788f0904922ed40388ba2801f1cf437886e912f62f4479d8783001e2d7a02cc6e9000e004c689404f800e004c374804f1831007e00f8afe809f001c00986e90de2318c00380130dd234a437486ef0556218404783550dd21bbc15580070026560436d803b1a92127c30e40378d921b3401b40498baa176c6ac403792521cac458402fa66a4fe4b3a402b8d521144584802a801b00bc2238145005e012433e8059001a028401b88ee801b00bc00685e100d23a142058e55009e019a034c02f028a012433e80a080cf00340344059805e012434780750db205143bb825d091a0164292400d805e012433e81450dea0034033805d1caa224c3558be5107e08f4a1c82a706a60dac52b406780ce0124017867d0436102403a81450e7e02645944067805e065401785e300cd012603a802f0db2051439f8063009201bc03b86890bc62d9c48480e1231608e47954077800e0514024807701ba03b40f48aa680ef237c017800700c601d436c814500ee279c3bb8aa707ce239a033c0750db205140334077805e001c024806f00c601d436c81450e7e1ccc03b85e100cd01be0178007028a3a142058e55000201bc03bc7551c322a9a037c049028a01d401786d900c61ddc11c806e80cf429c3bb811528f5012639f8075005e018c0248067056620cc20495d3028a08ec8ce834a80cf00bc03a873f08121cccae986d907be051409080671f49012603a873f08121cccae9802f0db20f7c0a2804902423e9434487fa80eb01e403a807680f301e4017807500c6001c37786d9028a0f9c30f92c900923c745d494b927be39843968e1880f3001c03a821500ef05145534075805e19f40a286f1014101be8ed8f2a80db1cfc47182530b81013639a85470e6500be003804d07ce051439f9463042a00bc0368e610b7227fc05e8c6f08a501b610a8496805f0134a31814504fe00bc036840d0812185473080ad1e7101b637a804d04fe00bc03783e7028a1cfc39987371c32226c366929b0b72196431c801b096e01b406d831700f6185428d80be80db3864036834a805f1cfc207927f005d01be39f821507ce01d4a318e610b721cbc078806d815a0472026c0a9009901a60a280ea809f1d54489404d828a1bd439f801b2e62013c03483e5009a102423380770d9a3b0403687830122166c076806f034e1c340a7406d809a0514027806907ca1cfc204846700ee1b34760934307560b5c036810280ef1cfc6308f70809b051403b8e55009901de027942300ee013cb98801b00ae05f40bc891080ef1cfc0a2806907ca01d402780770d623a14026407780ee01a43548079075601fca2689fe80ff01a41f281450e7e114c205804c80f31aa4034868d00ee1cfc1f28075028a1c7c4ff80f108a612443e380af08161cac33d807f0a3e55fcbd7967a80ef013cb98801b0dea0364a1184970b36199a03ac31d01d101a60278069006230bc37c8893107e29c45218a5b2b7e28ba034c40b1d0a) (q (ReplayFast.packedGroup 6 0x1b5c36c8659001a376c1498305020237340168225002e08f400082ab16b24f5c42f87e9004a0dccc4240258dae2bfc0068ddb301610849178340802f00b40068ddb0db21c5c36b87151b6e0bdc3b5879501ca005c1b98030803b003436c87170dae1c5413480250cb251146bc8ddb005a00746db82f7052a1e545758ae90d661e6200ec00d0db21c5c38a8229003900b636c82c504be00346ed8db7058e3732012c025001e009e36c86d709761984bdd4025804a18cc31f86b31bfd00960068ddb1ada18cc0128dd480471b6436b80010f29007e6db800d1bb603e46c3401d9d26097a00dc6d91c9e097c00687170e2a15d42b484a51abe207c7e58e292322062c7a381b31ac5003600686d90dae19840068027003a238400f801a803b007c00686c30d8200b400e95c91af2008c8bb402d804e007c00686d90dae508c32e801b9bea35e475c92cb0035009e00f800d001e1b6436b80270cba35e408897f7011637bc01184b51bea12fc6fd802b82fe378a013c01d003e003436186c10c8a3aac6bc81110116008c0a8401f801a009c8c487150056007c7b3402b803a003401391890db2123c6fb80451bdd009e00686d90dae00943308df4804b1314007401faf2e147200ec00d2f61006e00786d90e2a35e425e8def091e1c343fe805515050036006801d013600b404b9075288d0036006804c801736746d48dc51bce37cc6ca837b020a0c44295800a801b010c00686d90d861b0418c831d0156098c7a980068013138c0b6800880331b6436b812d17be603c1258d2b1a69003601e8027006e006c02386c30d821c3c38a8019001a00d40768025003e18e4036802a806b006436187152d7e27fc0e484210d821c3c4fd97730e6a37a414581eb03de012a013c0370036011c25d86c30d821c5c38780191bea0034162802713fe012410386170c9223a418f8035043e37344fd87350b7e37a40f585131b4637dc15087cf2e55009e00d801906860034023802705161ab47554027803600641a1800d008e1b0c36086d70c92371c78c80f4803712ec38b870f0e2a00f40138373001a378c027801b02fe05f40bb816b1af236ac0c38028809f1b0c38a804e804f00f43618715000e18e4013804fad7e0d3a026cf19000d011e00080430e1e011c00c8343009a03c400382072555013636080c4809736846d18dc70ef60c44bc840498d821c3c3aa804a808f0d1400c4043806e00f68ab8006806f1d5c92486c10e1e03c418d963c804b1b0c38a97b4803f1b1428385a48037057c6fd40198db21b5c47d40159af2003cbdd92dd099637ba007c145007500361d78de28003001c00a8493002a00041f49449001a00640af873d1e761bd4007801b041e0094330801f22ce123c01b88a5305a05dc0b98a24806f1cf479d801b0ce602fa00fc3e92892083c39e8f3b0036003c6fd83a302ee05fc247982d1af237bc45284c10ce637d2006c00d002a000439e801f029a140c79d86f50926195cc05402587d2512425d873d1e76003c0128de322ce123c01b841506be01344158f7e806f1cf41078ef509760fa400980cb297222943398eb90169009639e8f3b0cc100661fb8ef50026032c2094001802a004c006800f000214ec37c8893107e00dc0128019007a2ee4a9a80e300cd00f600680130a761be439e8a07136a3312012c73d0026009201bc73d002630d44da8b7a8033004c01d858f003e0064006853b0df2224c41f80fb0bea227440588910fd61fc43318847027600dc5c28b910272016a01bc893107e004c39e89b517e5006636c86890575000600780010e7a1054399869700ba22643ad8013001a021435a4001803200f401b805d112620fc009800d008648cc1ab804700762ef42c78563245a00045dd4047912620fc39e8013001e26d4b4d8b1c80871cf4009800f170a26d463c403d806e006402e8893107e0054009802f00c608f401e922f170900be34786d91dea004c00785e32f86104c10980ad23b215540178ada806f017439e8013001a003c012c4e517d90066006818e802b005439e8013001a003c29d86f9151226d451f401580262a9c00a868d004a1cf400986f5001e24ac20980db01ba02bc292852108ca006436c80470bc624cc5f28555046a0b7c43b86d521fa04bc1d68e831e5d006600a892b0d1a009420980db015e14842928465001a0fdc39e8013001e06a402e889d10160b1437a801907da1ccc20e9813006e174478c865f00361254abf8057004200e402a929d02d6216c7c290a51dfa3c047168e12806f009400a892b042e104a00cc2170ba22a24212832d0922137c105401582be004c00780250dea00540238aa7006e197cb6d86911dea1cf438f807306c6054c78981432d5e00642dc95850752173a01bc0131006034a00ac013154e009439e86f50d261c7c02480151e3203bc2ca86591dae321c88b4015804a1a4c38f80491dea1cf437a800f0ce6006c00a80190b72013c2e7817d00850066349873d00261ac40788e5b0e61005601286930e3e012437a865700361cf40078673001a00dc0098ef500323a9420d90010d2e0c9c02796b10d8e0bcc0288015147101460bf82011455013e32b81830ba205e49504049911a1a4c00988a5015e15fa01bc0251dea1cf4009800d001e031c1f0841509f25f6c36c8c610e660134ba880a3034e) (ReplayFast.packedGroup 5 0x87c17d86d7002e005430b801d1ad21accbd18d791af61ef4330862b104612ec01340178006005430b801d001a1b6438b86d70e2a009412f82fb002e00846b48d6f1ad601ac6bc8661003600b423b8107093614ac17c84e7103a05ac0be8ab11ac207346b2401b897635e46b8979d09ba5e846b98d771aea117cb95801b103a358441881631f1a3592010c715001a1c5c36c825f1d26008417d847b1c9e1b5c08082931b8e198425d8dc70c2e00c46df97990ec6206417c8dc10c561acc6e440318db249d4bd0981d1b82370c05b92890282208c0188d8c802f000c38a800d0e2e1b6400e802504be3a4c10f802105f611ec72780150c2e1b5c6b68dcb1b76373c0808ddb0cc212ec00b8dd325aa5e84c0e8dd7016e4a240a088231b1e00c63b6967c802f185c0068041002e37542958e66802f12ec18586d904be0b147278617001a1b5c3158ddd0a5e01f43b187c523f204f492b8e3103920fec1b981571ba20edc6cc8437039a3692001c00d0db2005c12f822b24ce0b149c78061000635b46c080351ba5000e001801704564e3c03086d904be0b14933801d00620a4c6bf8dbf006b132c4454031802e499c115938f00c200e436c825f058a005436b8030805b35cc359862b1af5000e00b926704564e3c03080390db2097c1628015003a1b5c001802d006335746b886b326e235e46bd88290c5635ca016c6170d6600b46f78dbf1be2051c3158dea805b185c04087630eca20643b882f926e2361c6c4862b1b05000e0068d6d1b02374c0018080802f003400f8ddb001a007c6d7801d1b7608846b6803f02021b5c01280150c2e1b64330801709760b149b487b90ed61d8c3b2881923f21eb413a82552f4e0d543158dd5204e0be443986e70aa611848f4401f8dae007401280150c2e003436c87170e2a00b400f8d690d665e946bc8d7b0f7a198400b862b104612ec17f80279ae65cac17c9826803f005436b801d004a00b430b800d0db21c5c38a8101003e1acc6e38dc90cc2005c31584bb05fe37049b4876310324a2417c8dc32f4236fa00fc0150dae0074012802d007e185c36c97a50f6a47e43b887631c4a12ec0138661003e0204bcb8dee805b185c00e8d671b5a051c3598db31b6e18ac6dc4025804a00b46b382931b5900b614a81fe804b00346b68daf052236ea00bc0150c2e1b6436b86610976007400680171ada36bc6dd81010f724da43ca86e10ec63b348fc94ee802f185c35980231ace36b46dc81470c5636ca00ac01d001a1b6436b86591af2376c6e382930d6637fc00a84bb002e00946db80e506e602a4c0540258db2097c93382c51b0e460492d80a4802f))) (q (q (ReplayFast.packedGroup 4 0x1b6436b800d09c61982006c00b001a37f43598dd88017000c004800502ce05fc0b9800b002a136c2708d93002e003c6ce8ded1bf2046408d40178012000c0bf817302ce002c002801509b6364c0bc870f0b9a000436b8d9f1a61005600180090e2a1c5c0b9817f0e1e00a42b48dfa8017000c00487150e2e002c36c825f00a64e3c0b9800d0316059c084944d02f2004400286c10d8e267c1d6801480170024001817f002e006c000801711da04dc00280090006003436c87170dae1c546da8dfb09b613846f98ded0f2a0bfc17b810902f2059c1918da91b3a073408c811b1bf2267c005862d1de5006e09b800900061c3c64380193051005e0048017001f000c0bf800e802f161c00480030e1e05cc6c58c8700310016001800d0e2e1c5400b85850009005ebd78002800b000c75c8003001205cc0bf801700021c5c0e3801b000a008c2b48db4800b00346c58d8f059a001200dc6d71491005e00481790005005600180890012059c0bf800d0e2e1c3c36b92b911be0592007c1731b29002600380090db21b5c1b4400980061c3c6f184e300121742001c01d001a1b6436b80150c2e000c00b800f1ada372c6dd8101242247e43b18083097619846ed400f803e006c00786d90dae12ec3308fa88037000c38a800d0e2e1b6400f825f1d26) (ReplayFast.packedGroup 2 0xf9c33e8a911a8a501c6a4400d86760fbcbf4974b2b7210946a4829d1a8a202468390fc8017000c004893f2b8a3512004c001158a00cc00340059a9223f45a54003800a00342c3800b00061b6436186c10e1e1b5c004817902e6174400a84db0cb2193400c8011305100360068dfb001a00ac001400d8006)) (q (ReplayFast.packedGroup 1 0xc39e800b193600248b38bbf2b0234a460c803b001a318c0078d45005e0012007c47d17f90036001873d0016326c0049167177e3064373800d1996) (ReplayFast.packedGroup 0 0x38013000e00cc0008d13000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok42218 : (runProg 6 (evenMask 217) (s42218,get4 s42218 0) p42218).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R1.H2 := by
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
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
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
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
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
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
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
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
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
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
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2719 := (m.sepC 52 (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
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
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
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
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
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
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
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
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4057 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4061 := (m.poolC true [13, 26] [2] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4155 := (m.poolC true [19, 42] [4] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4165 := (m.poolC true [19, 49] [2] 0 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4229 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4341 := (m.poolC true [26, 47] [2] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4479 := (m.poolC true [35, 42] [4] 0 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4481 := (m.poolC true [35, 44] [2] 0 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4657 := (m.poolC true [47, 52] [2] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 52] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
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
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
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
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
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
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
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
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h40 h42 h46 h52 h56 h64 h76 h84 h90 h104 h106 h107 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u63 := (R u127 Z3211 127)
  have u45 := (R u62 (R u46 (R u42 Z2354 42) 46) 62)
  have u48 := (R u62 (R u46 (R u42 Z2360 42) 46) 62)
  have u38 := (R u62 (R u46 (R u42 Z2365 42) 46) 62)
  have u14 := (R u62 (R u46 (R u42 Z2367 42) 46) 62)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s42218 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3613,Z7367,(R u1 Z3 1)⟩,⟨(R u76 Z785 76),(R Z4659 u48 48),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨(R Z1579 u63 63),(R (R (R Z5365 u38 38) u45 45) u90 90),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨Z2590,Z6713,Z2590,Z2590⟩⟩,⟨⟨(R Z165 u12 12),Z3830,(R Z7568 u28 28),(R Z165 u12 12)⟩,⟨Z958,(R Z4977 u14 14),Z958,Z958⟩,⟨Z1739,(R Z5524 u45 45),Z1739,Z1739⟩,⟨(R Z2767 u125 125),Z6812,(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨(R u40 (R u7 Z341 7) 40),(R (R Z4154 u84 84) u107 107),(R Z7740 u28 28),(R u40 (R u7 Z341 7) 40)⟩,⟨Z1129,(R Z5088 u84 84),Z1129,Z1129⟩,⟨Z1905,(R Z5691 u48 48),Z1905,Z1905⟩,⟨Z3107,(R Z6969 u52 52),Z3107,Z3107⟩⟩,⟨⟨(R u76 Z593 76),Z4374,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R Z1364 u28 28),Z5218,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2210,Z6058,Z2210,Z2210⟩,⟨Z3386,Z7169,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3649,Z7440,(R u65 Z22 65)⟩,⟨(R u1 Z814 1),(R (R (R Z4905 u14 14) u84 84) u90 90),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1606,(R (R Z5401 u48 48) u90 90),Z1606,Z1606⟩,⟨(R Z2637 u52 52),Z6739,(R Z2637 u52 52),(R Z2637 u52 52)⟩⟩,⟨⟨(R Z268 u14 14),Z3868,Z7605,(R Z268 u14 14)⟩,⟨Z1044,(R Z4998 u14 14),Z1044,Z1044⟩,⟨Z1787,(R Z5568 u48 48),Z1787,Z1787⟩,⟨(R u56 Z2832 56),(R Z6842 u28 28),(R u56 Z2832 56),(R u56 Z2832 56)⟩⟩,⟨⟨(R u1 Z398 1),Z4203,Z7772,(R u1 Z398 1)⟩,⟨(R u71 Z1169 71),(R Z5121 u84 84),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R Z1974 u104 104) u110 110),(R (R (R Z5789 u45 45) u48 48) u107 107),(R (R Z1974 u104 104) u110 110),(R (R Z1974 u104 104) u110 110)⟩,⟨(R u127 Z3244 127),(R (R Z6999 u28 28) u52 52),(R u127 Z3244 127),(R u127 Z3244 127)⟩⟩,⟨⟨Z641,(R Z4439 u45 45),Z641,Z641⟩,⟨Z1387,(R Z5251 u48 48),Z1387,Z1387⟩,⟨Z2336,(R Z6226 u52 52),Z2336,Z2336⟩,⟨Z3470,Z7216,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3718,Z7471,(R u1 Z39 1)⟩,⟨Z873,(R (R Z4930 u14 14) u48 48),Z873,Z873⟩,⟨Z1644,(R Z5446 u45 45),Z1644,Z1644⟩,⟨Z2659,Z6761,Z2659,Z2659⟩⟩,⟨⟨Z298,(R (R Z4057 u14 14) u90 90),(R Z7671 u52 52),Z298⟩,⟨Z1074,(R (R Z5031 u14 14) u45 45),Z1074,Z1074⟩,⟨Z1822,(R Z5623 u107 107),Z1822,Z1822⟩,⟨(R u121 Z2949 121),Z6871,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R (R Z491 u90 90) u106 106),(R Z4263 u90 90),(R Z7838 u52 52),(R (R Z491 u90 90) u106 106)⟩,⟨Z1203,(R (R Z5163 u84 84) u107 107),Z1203,Z1203⟩,⟨(R u71 Z2019 71),(R Z5823 u45 45),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 Z3302 126),Z7081,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R Z701 u110 110),(R Z4488 u48 48),(R Z701 u110 110),(R Z701 u110 110)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5292 u48 48),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R Z2449 u107 107),Z6422,(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3512,(R Z7253 u28 28),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3784,Z7513,(R u65 Z71 65)⟩,⟨(R Z913 u84 84),(R (R Z4950 u14 14) u90 90),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u1 Z1675 1),(R Z5484 u45 45),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R (R Z2718 u84 84) u120 120),Z6790,(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4099 u14 14),Z7706,(R u71 Z325 71)⟩,⟨Z1108,(R (R Z5062 u38 38) u84 84),Z1108,Z1108⟩,⟨Z1860,(R Z5657 u38 38),Z1860,Z1860⟩,⟨(R u57 Z3022 57),Z6895,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u76 Z577 76),Z4318,(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R u121 Z1276 121),(R Z5193 u90 90),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u46 (R u42 Z2141 42) 46),Z5962,(R u46 (R u42 Z2141 42) 46),(R u46 (R u42 Z2141 42) 46)⟩,⟨Z3341,(R Z7130 u28 28),Z3341,Z3341⟩⟩,⟨⟨(R u71 Z736 71),(R Z4602 u107 107),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u126 Z1535 126),(R Z5328 u90 90),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u121 Z2535 121),(R Z6554 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3563,Z7289,Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3617,Z7400,(R u1 Z7 1)⟩,⟨(R u76 Z791 76),Z4675,(R u76 Z791 76),(R u76 Z791 76)⟩,⟨(R u127 Z1583 127),(R (R Z5371 u38 38) u90 90),(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨Z2602,Z6720,Z2602,Z2602⟩⟩,⟨⟨(R u76 Z185 76),Z3839,Z7584,(R u76 Z185 76)⟩,⟨(R Z967 u84 84),(R (R Z4983 u14 14) u45 45),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1751,(R (R Z5534 u38 38) u45 45),Z1751,Z1751⟩,⟨(R u126 Z2803 126),Z6817,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4166 u84 84),(R Z7747 u28 28),(R u71 Z361 71)⟩,⟨(R u7 Z1139 7),(R Z5097 u84 84),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1914,(R (R (R Z5718 u38 38) u48 48) u107 107),Z1914,Z1914⟩,⟨Z3119,(R Z6980 u52 52),Z3119,Z3119⟩⟩,⟨⟨(R u76 Z597 76),(R Z4391 u45 45),(R u76 Z597 76),(R u76 Z597 76)⟩,⟨Z1370,Z5229,Z1370,Z1370⟩,⟨(R u42 Z2244 42),Z6098,(R u42 Z2244 42),(R u42 Z2244 42)⟩,⟨Z3424,Z7185,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3665,(R Z7449 u28 28),(R u65 Z27 65)⟩,⟨(R u65 Z840 65),(R (R (R Z4910 u14 14) u38 38) u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R Z1630 u30 30) u64 64),Z5418,(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨Z2644,Z6744,Z2644,Z2644⟩⟩,⟨⟨(R (R Z272 u14 14) u38 38),(R Z3903 u84 84),(R Z7628 u52 52),(R (R Z272 u14 14) u38 38)⟩,⟨Z1051,(R (R (R Z5005 u14 14) u38 38) u48 48),Z1051,Z1051⟩,⟨Z1791,(R Z5587 u38 38),Z1791,Z1791⟩,⟨(R u127 Z2865 127),(R Z6847 u28 28),(R u127 Z2865 127),(R u127 Z2865 127)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4226 u48 48),(R Z7785 u52 52),(R u65 Z422 65)⟩,⟨(R u71 Z1175 71),(R (R Z5127 u38 38) u84 84),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u40 (R u7 Z1981 7) 40),(R (R Z5794 u45 45) u107 107),(R u40 (R u7 Z1981 7) 40),(R u40 (R u7 Z1981 7) 40)⟩,⟨(R u127 Z3254 127),(R Z7020 u52 52),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z649,Z4447,Z649,Z649⟩,⟨Z1391,(R Z5262 u38 38),Z1391,Z1391⟩,⟨(R (R Z2345 u110 110) u125 125),Z6334,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3475,Z7227,Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3750,Z7485,(R u1 Z43 1)⟩,⟨Z878,(R Z4935 u14 14),Z878,Z878⟩,⟨Z1651,(R (R Z5456 u38 38) u45 45),Z1651,Z1651⟩,⟨Z2663,Z6771,Z2663,Z2663⟩⟩,⟨⟨(R u7 Z308 7),(R Z4064 u14 14),Z7684,(R u7 Z308 7)⟩,⟨Z1079,(R (R Z5037 u14 14) u48 48),Z1079,Z1079⟩,⟨(R u40 Z1829 40),(R Z5628 u45 45),(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨(R u121 Z2955 121),(R Z6883 u52 52),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R Z514 u12 12),(R (R Z4272 u38 38) u90 90),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R (R Z1230 u84 84) u120 120),(R (R Z5168 u45 45) u84 84),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R Z2024 u104 104),(R Z5833 u45 45),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z3318,Z7096,Z3318,Z3318⟩⟩,⟨⟨Z705,(R (R Z4523 u38 38) u45 45),Z705,Z705⟩,⟨Z1475,Z5298,Z1475,Z1475⟩,⟨(R (R Z2501 u104 104) u110 110),Z6446,(R (R Z2501 u104 104) u110 110),(R (R Z2501 u104 104) u110 110)⟩,⟨Z3521,Z7261,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3801,Z7519,(R u7 (R u1 Z99 1) 7)⟩,⟨Z917,(R (R Z4955 u14 14) u38 38),Z917,Z917⟩,⟨(R u65 Z1695 65),(R Z5490 u48 48),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2738,Z6795,Z2738,Z2738⟩⟩,⟨⟨(R u71 Z329 71),(R Z4114 u14 14),Z7714,(R u71 Z329 71)⟩,⟨Z1114,(R Z5067 u84 84),Z1114,Z1114⟩,⟨(R Z1867 u104 104),(R (R Z5673 u48 48) u107 107),(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R u127 (R u121 Z3045 121) 127),Z6900,(R u127 (R u121 Z3045 121) 127),(R u127 (R u121 Z3045 121) 127)⟩⟩,⟨⟨(R u76 Z581 76),(R Z4334 u107 107),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R Z1282 u90 90),(R (R Z5199 u90 90) u107 107),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u46 (R u42 Z2149 42) 46),Z5978,(R u46 (R u42 Z2149 42) 46),(R u46 (R u42 Z2149 42) 46)⟩,⟨Z3355,Z7141,Z3355,Z3355⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z4624 u45 45) u48 48),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u126 Z1546 126),(R (R Z5341 u38 38) u90 90),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u121 Z2544 121),(R Z6594 u52 52),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3570,Z7298,Z3570,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3633,Z7416,(R u1 Z14 1)⟩,⟨Z798,Z4688,Z798,Z798⟩,⟨Z1590,(R (R (R Z5390 u45 45) u48 48) u90 90),Z1590,Z1590⟩,⟨Z2610,Z6727,Z2610,Z2610⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3858,(R Z7589 u28 28),(R u7 (R u1 Z205 1) 7)⟩,⟨Z973,(R Z4987 u14 14),Z973,Z973⟩,⟨(R Z1760 u106 106),(R (R Z5551 u45 45) u107 107),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u126 Z2816 126),(R Z6829 u28 28),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4174 u84 84),(R Z7753 u28 28),(R u71 Z366 71)⟩,⟨(R u7 Z1146 7),(R (R Z5107 u45 45) u84 84),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z1922,(R (R Z5728 u38 38) u45 45),Z1922,Z1922⟩,⟨(R u126 Z3201 126),Z6984,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R (R Z621 u14 14) u45 45),Z4407,(R (R Z621 u14 14) u45 45),(R (R Z621 u14 14) u45 45)⟩,⟨Z1376,(R Z5239 u45 45),Z1376,Z1376⟩,⟨(R (R Z2267 u12 12) u48 48),(R Z6130 u28 28),(R (R Z2267 u12 12) u48 48),(R (R Z2267 u12 12) u48 48)⟩,⟨Z3430,Z7193,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3691,Z7457,(R u65 Z31 65)⟩,⟨(R u65 Z849 65),(R (R Z4917 u14 14) u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1634,(R Z5432 u38 38),Z1634,Z1634⟩,⟨Z2648,Z6749,Z2648,Z2648⟩⟩,⟨⟨Z290,(R Z3947 u48 48),Z7635,Z290⟩,⟨Z1058,(R (R Z5010 u14 14) u38 38),Z1058,Z1058⟩,⟨(R Z1813 u107 107),Z5592,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R Z2874 u120 120),Z6856,(R Z2874 u120 120),(R Z2874 u120 120)⟩⟩,⟨⟨(R u65 Z430 65),Z4234,(R Z7801 u52 52),(R u65 Z430 65)⟩,⟨Z1187,(R (R (R Z5140 u38 38) u45 45) u84 84),Z1187,Z1187⟩,⟨(R u7 Z1990 7),(R (R Z5800 u48 48) u107 107),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u127 (R Z3258 u125 125) 127),Z7042,(R u127 (R Z3258 u125 125) 127),(R u127 (R Z3258 u125 125) 127)⟩⟩,⟨⟨Z681,(R Z4470 u38 38),Z681,Z681⟩,⟨Z1427,(R (R Z5278 u48 48) u107 107),Z1427,Z1427⟩,⟨(R (R (R Z2425 u45 45) u48 48) u63 63),Z6370,(R (R (R Z2425 u45 45) u48 48) u63 63),(R (R (R Z2425 u45 45) u48 48) u63 63)⟩,⟨Z3495,Z7239,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3756,(R Z7491 u28 28),(R u65 Z63 65)⟩,⟨Z882,(R (R Z4940 u14 14) u90 90),Z882,Z882⟩,⟨Z1655,(R (R Z5473 u45 45) u107 107),Z1655,Z1655⟩,⟨Z2695,Z6779,Z2695,Z2695⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4079 u14 14) u38 38),(R Z7693 u28 28),(R u7 Z316 7)⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z5043 u14 14),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z1846,(R Z5634 u48 48),Z1846,Z1846⟩,⟨(R u121 Z2962 121),Z6887,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z519,(R (R Z4285 u48 48) u90 90),Z519,Z519⟩,⟨(R (R Z1234 u84 84) u120 120),(R (R Z5174 u48 48) u84 84),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨Z2083,(R Z5843 u48 48),Z2083,Z2083⟩,⟨Z3325,(R Z7116 u52 52),Z3325,Z3325⟩⟩,⟨⟨(R u7 Z714 7),(R Z4546 u38 38),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1487,Z5308,Z1487,Z1487⟩,⟨(R (R Z2506 u104 104) u110 110),Z6498,(R (R Z2506 u104 104) u110 110),(R (R Z2506 u104 104) u110 110)⟩,⟨Z3527,Z7265,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3809,(R Z7527 u28 28),(R u71 (R u65 Z125 65) 71)⟩,⟨Z935,(R Z4960 u14 14),Z935,Z935⟩,⟨(R u65 Z1703 65),Z5501,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2744 u54 54) u61 61),Z6802,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4126 u84 84) u90 90),(R Z7721 u52 52),(R u71 Z333 71)⟩,⟨Z1119,(R (R Z5073 u84 84) u90 90),Z1119,Z1119⟩,⟨Z1871,(R Z5678 u107 107),Z1871,Z1871⟩,⟨(R u127 (R u121 Z3057 121) 127),(R Z6915 u52 52),(R u127 (R u121 Z3057 121) 127),(R u127 (R u121 Z3057 121) 127)⟩⟩,⟨⟨(R u76 Z585 76),(R Z4343 u48 48),(R u76 Z585 76),(R u76 Z585 76)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z5203 u90 90),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2194,Z5998,Z2194,Z2194⟩,⟨Z3373,Z7148,Z3373,Z3373⟩⟩,⟨⟨(R u71 Z751 71),(R Z4635 u45 45),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1555,(R Z5346 u90 90),Z1555,Z1555⟩,⟨(R u121 Z2551 121),Z6626,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3591,(R Z7322 u28 28),Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3642,(R Z7434 u28 28),(R u1 Z18 1)⟩,⟨(R u76 Z803 76),Z4704,(R u76 Z803 76),(R u76 Z803 76)⟩,⟨(R u127 Z1595 127),(R (R Z5395 u45 45) u90 90),(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨Z2625,Z6734,Z2625,Z2625⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3862,(R Z7594 u28 28),(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R Z994 u28 28) u52 52),(R (R Z4994 u14 14) u45 45),(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨(R Z1764 u106 106),(R Z5562 u45 45),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R u56 Z2826 56),(R Z6837 u52 52),(R u56 Z2826 56),(R u56 Z2826 56)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4191 u90 90),(R Z7765 u28 28),(R u1 Z389 1)⟩,⟨(R u71 Z1161 71),(R Z5111 u84 84),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z1960,(R (R Z5734 u38 38) u48 48),Z1960,Z1960⟩,⟨(R u126 Z3208 126),Z6991,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z631,(R Z4427 u38 38),Z631,Z631⟩,⟨Z1381,Z5245,Z1381,Z1381⟩,⟨(R u76 Z2288 76),Z6190,(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨Z3446,Z7202,Z3446,Z3446⟩⟩⟩,⟨⟨⟨Z35,Z3708,Z7465,Z35⟩,⟨(R u65 Z856 65),(R Z4924 u14 14),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1640,Z5438,Z1640,Z1640⟩,⟨Z2655,(R Z6754 u28 28),Z2655,Z2655⟩⟩,⟨⟨Z294,(R (R Z4051 u14 14) u84 84),(R Z7643 u28 28),Z294⟩,⟨Z1067,(R (R Z5024 u14 14) u107 107),Z1067,Z1067⟩,⟨(R Z1817 u107 107),(R Z5604 u38 38),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u57 Z2941 57),Z6865,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u42 Z450 42),Z4248,Z7829,(R u42 Z450 42)⟩,⟨(R u56 Z1195 56),(R (R Z5146 u38 38) u84 84),(R u56 Z1195 56),(R u56 Z1195 56)⟩,⟨(R u7 Z1996 7),(R (R Z5817 u45 45) u48 48),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u127 (R Z3263 u125 125) 127),Z7064,(R u127 (R Z3263 u125 125) 127),(R u127 (R Z3263 u125 125) 127)⟩⟩,⟨⟨Z689,(R Z4480 u107 107),Z689,Z689⟩,⟨Z1447,(R Z5286 u45 45),Z1447,Z1447⟩,⟨(R u127 Z2435 127),Z6398,(R u127 Z2435 127),(R u127 Z2435 127)⟩,⟨Z3503,(R Z7246 u52 52),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3776,(R Z7499 u52 52),(R u65 Z67 65)⟩,⟨Z897,(R (R (R Z4945 u14 14) u48 48) u90 90),Z897,Z897⟩,⟨Z1659,(R Z5479 u107 107),Z1659,Z1659⟩,⟨(R (R Z2714 u84 84) u120 120),Z6784,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4092 u14 14) u45 45),Z7698,(R u71 Z320 71)⟩,⟨Z1104,(R (R Z5057 u84 84) u90 90),Z1104,Z1104⟩,⟨Z1853,Z5648,Z1853,Z1853⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6891 u28 28),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u76 Z573 76),(R Z4294 u90 90),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R u57 Z1244 57),(R Z5181 u84 84),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u121 Z2126 121),Z5858,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3333,Z7121,Z3333,Z3333⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z4594 u48 48) u107 107),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1497 u125 125),(R (R Z5320 u48 48) u90 90),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R u57 Z2516 57),Z6518,(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3534,(R Z7276 u52 52),Z3534,Z3534⟩⟩⟩,⟨⟨⟨Z160,Z3826,Z7548,Z160⟩,⟨Z942,(R (R Z4968 u14 14) u38 38),Z942,Z942⟩,⟨(R u42 Z1714 42),(R Z5513 u45 45),(R u42 Z1714 42),(R u42 Z1714 42)⟩,⟨Z2758,(R Z6808 u28 28),Z2758,Z2758⟩⟩,⟨⟨(R u7 Z337 7),(R Z4136 u84 84),(R Z7732 u52 52),(R u7 Z337 7)⟩,⟨Z1125,(R (R (R Z5080 u45 45) u84 84) u90 90),Z1125,Z1125⟩,⟨Z1899,(R Z5683 u45 45),Z1899,Z1899⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z6945,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u76 Z589 76),Z4351,(R u76 Z589 76),(R u76 Z589 76)⟩,⟨Z1355,(R Z5213 u107 107),Z1355,Z1355⟩,⟨Z2204,(R Z6022 u52 52),Z2204,Z2204⟩,⟨Z3380,Z7155,Z3380,Z3380⟩⟩,⟨⟨(R (R (R Z781 u12 12) u14 14) u48 48),(R Z4654 u48 48),(R (R (R Z781 u12 12) u14 14) u48 48),(R (R (R Z781 u12 12) u14 14) u48 48)⟩,⟨Z1564,(R (R Z5354 u90 90) u107 107),Z1564,Z1564⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z6690,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,⟨Z3606,Z7349,Z3606,Z3606⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3614,(R Z7381 u52 52),(R u1 Z4 1)⟩,⟨Z787,(R Z4660 u48 48),Z787,Z787⟩,⟨Z1580,(R (R (R Z5366 u38 38) u48 48) u90 90),Z1580,Z1580⟩,⟨Z2596,Z6716,Z2596,Z2596⟩⟩,⟨⟨(R Z166 u12 12),Z3832,(R Z7578 u28 28),(R Z166 u12 12)⟩,⟨Z961,(R Z4979 u14 14),Z961,Z961⟩,⟨Z1741,(R Z5525 u48 48),Z1741,Z1741⟩,⟨(R Z2769 u125 125),Z6814,(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4155 u84 84) u107 107),(R Z7741 u28 28),(R u7 Z342 7)⟩,⟨(R u7 Z1132 7),(R (R Z5094 u45 45) u84 84),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1908,Z5698,Z1908,Z1908⟩,⟨Z3115,Z6971,Z3115,Z3115⟩⟩,⟨⟨(R u76 Z594 76),Z4376,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R Z1365 u28 28),Z5223,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2212,Z6074,Z2212,Z2212⟩,⟨Z3388,(R Z7170 u52 52),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3651,(R Z7442 u52 52),(R u65 Z23 65)⟩,⟨(R u1 Z817 1),(R (R Z4906 u14 14) u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1614,(R Z5403 u90 90),Z1614,Z1614⟩,⟨Z2640,Z6740,Z2640,Z2640⟩⟩,⟨⟨(R (R Z269 u14 14) u38 38),Z3875,Z7614,(R (R Z269 u14 14) u38 38)⟩,⟨Z1046,(R Z5000 u14 14),Z1046,Z1046⟩,⟨Z1788,(R Z5570 u48 48),Z1788,Z1788⟩,⟨(R Z2851 u63 63),(R Z6844 u28 28),(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨(R u65 Z415 65),Z4206,Z7775,(R u65 Z415 65)⟩,⟨(R u71 Z1171 71),(R Z5122 u84 84),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z1975 u110 110),(R (R Z5790 u45 45) u107 107),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u127 Z3245 127),Z7012,(R u127 Z3245 127),(R u127 Z3245 127)⟩⟩,⟨⟨Z644,(R Z4442 u48 48),Z644,Z644⟩,⟨Z1388,Z5256,Z1388,Z1388⟩,⟨Z2339,(R Z6286 u52 52),Z2339,Z2339⟩,⟨Z3471,(R Z7217 u28 28),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3722,(R Z7472 u52 52),(R u1 Z40 1)⟩,⟨Z875,(R Z4931 u14 14),Z875,Z875⟩,⟨Z1646,(R Z5447 u48 48),Z1646,Z1646⟩,⟨Z2660,(R Z6762 u52 52),Z2660,Z2660⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4059 u14 14) u90 90),Z7672,(R u7 Z304 7)⟩,⟨Z1075,(R (R Z5032 u14 14) u45 45),Z1075,Z1075⟩,⟨(R u40 Z1823 40),(R (R Z5625 u45 45) u48 48),(R u40 Z1823 40),(R u40 Z1823 40)⟩,⟨(R u121 Z2951 121),Z6878,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z493,(R Z4266 u90 90),(R Z7849 u52 52),Z493⟩,⟨Z1210,(R (R (R Z5165 u45 45) u48 48) u84 84),Z1210,Z1210⟩,⟨(R u71 Z2021 71),(R Z5824 u45 45),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u126 Z3303 126),Z7084,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R Z702 u110 110),Z4490,(R Z702 u110 110),(R Z702 u110 110)⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5293 u48 48),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2486,Z6426,Z2486,Z2486⟩,⟨Z3515,(R (R Z7255 u28 28) u52 52),Z3515,Z3515⟩⟩⟩,⟨⟨⟨Z87,Z3786,Z7514,Z87⟩,⟨(R (R Z914 u84 84) u90 90),(R Z4952 u14 14),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u65 Z1689 65),(R Z5486 u45 45),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2719,(R Z6791 u52 52),Z2719,Z2719⟩⟩,⟨⟨(R u71 Z326 71),(R Z4102 u14 14),Z7708,(R u71 Z326 71)⟩,⟨Z1109,(R (R Z5064 u84 84) u107 107),Z1109,Z1109⟩,⟨Z1864,(R Z5658 u38 38),Z1864,Z1864⟩,⟨(R u57 Z3032 57),Z6897,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u76 Z578 76),Z4319,(R u76 Z578 76),(R u76 Z578 76)⟩,⟨(R u121 Z1277 121),(R Z5194 u90 90),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u46 (R u42 Z2143 42) 46),Z5966,(R u46 (R u42 Z2143 42) 46),(R u46 (R u42 Z2143 42) 46)⟩,⟨Z3351,(R Z7133 u28 28),Z3351,Z3351⟩⟩,⟨⟨(R u71 Z739 71),(R Z4603 u107 107),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u126 Z1536 126),(R (R Z5333 u48 48) u90 90),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u121 Z2538 121),(R (R Z6562 u28 28) u52 52),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3564,(R Z7290 u52 52),Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3619,Z7404,(R u1 Z11 1)⟩,⟨(R u76 Z795 76),Z4678,(R u76 Z795 76),(R u76 Z795 76)⟩,⟨(R u127 Z1586 127),(R (R (R Z5382 u45 45) u90 90) u107 107),(R u127 Z1586 127),(R u127 Z1586 127)⟩,⟨Z2605,(R Z6721 u28 28),Z2605,Z2605⟩⟩,⟨⟨(R Z190 u84 84),Z3840,(R Z7586 u52 52),(R Z190 u84 84)⟩,⟨(R Z968 u84 84),(R (R Z4984 u14 14) u48 48),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1754,(R (R Z5535 u38 38) u48 48),Z1754,Z1754⟩,⟨(R u126 Z2806 126),Z6818,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4167 u84 84),(R Z7750 u28 28),(R u71 Z362 71)⟩,⟨(R u7 Z1141 7),(R Z5103 u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1919,(R (R (R Z5725 u38 38) u45 45) u48 48),Z1919,Z1919⟩,⟨Z3120,Z6981,Z3120,Z3120⟩⟩,⟨⟨(R u76 Z598 76),(R Z4394 u48 48),(R u76 Z598 76),(R u76 Z598 76)⟩,⟨Z1372,Z5231,Z1372,Z1372⟩,⟨(R u42 Z2245 42),Z6114,(R u42 Z2245 42),(R u42 Z2245 42)⟩,⟨Z3425,(R Z7186 u52 52),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3670,(R (R Z7451 u28 28) u52 52),(R u65 Z28 65)⟩,⟨(R u65 Z843 65),(R (R (R Z4913 u14 14) u45 45) u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R Z1631 u28 28) u64 64),(R Z5423 u45 45),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨Z2645,Z6745,Z2645,Z2645⟩⟩,⟨⟨Z287,Z3915,(R Z7632 u52 52),Z287⟩,⟨Z1053,(R (R Z5006 u14 14) u38 38),Z1053,Z1053⟩,⟨Z1792,(R Z5589 u107 107),Z1792,Z1792⟩,⟨(R u127 Z2866 127),Z6848,(R u127 Z2866 127),(R u127 Z2866 127)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4228 u48 48),(R Z7792 u52 52),(R u65 Z424 65)⟩,⟨Z1177,(R (R Z5129 u84 84) u107 107),Z1177,Z1177⟩,⟨(R u40 (R u7 Z1984 7) 40),(R (R Z5796 u48 48) u107 107),(R u40 (R u7 Z1984 7) 40),(R u40 (R u7 Z1984 7) 40)⟩,⟨(R u127 Z3255 127),Z7021,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z651,Z4450,Z651,Z651⟩,⟨Z1392,(R Z5263 u38 38),Z1392,Z1392⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z6342 u52 52),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3488,(R Z7236 u52 52),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3752,(R Z7486 u52 52),(R u1 Z44 1)⟩,⟨Z879,(R (R Z4937 u14 14) u90 90),Z879,Z879⟩,⟨Z1652,(R (R Z5457 u38 38) u48 48),Z1652,Z1652⟩,⟨Z2664,Z6772,Z2664,Z2664⟩⟩,⟨⟨(R u7 Z309 7),(R Z4067 u14 14),(R Z7689 u28 28),(R u7 Z309 7)⟩,⟨Z1082,(R (R Z5038 u14 14) u48 48),Z1082,Z1082⟩,⟨(R u40 Z1831 40),(R Z5630 u45 45),(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨(R u121 Z2956 121),Z6884,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R Z515 u12 12),(R (R Z4278 u90 90) u107 107),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R (R Z1231 u84 84) u120 120),(R (R Z5170 u45 45) u84 84),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R u56 (R u40 Z2036 40) 56),(R Z5838 u48 48),(R u56 (R u40 Z2036 40) 56),(R u56 (R u40 Z2036 40) 56)⟩,⟨Z3319,(R Z7097 u28 28),Z3319,Z3319⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z4526 u38 38) u48 48),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1476,Z5299,Z1476,Z1476⟩,⟨(R (R Z2502 u104 104) u110 110),Z6450,(R (R Z2502 u104 104) u110 110),(R (R Z2502 u104 104) u110 110)⟩,⟨Z3522,Z7262,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3803,(R Z7520 u52 52),(R u7 (R u1 Z100 1) 7)⟩,⟨Z919,(R (R Z4957 u14 14) u107 107),Z919,Z919⟩,⟨(R u65 Z1698 65),(R Z5492 u48 48),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z6796 u28 28),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4115 u14 14),(R Z7716 u52 52),(R u71 Z330 71)⟩,⟨Z1115,(R Z5068 u84 84),Z1115,Z1115⟩,⟨Z1868,(R Z5674 u107 107),Z1868,Z1868⟩,⟨(R u121 Z3046 121),Z6902,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u76 Z582 76),(R Z4335 u107 107),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R Z5200 u45 45) u90 90),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u42 Z2151 42),Z5982,(R u42 Z2151 42),(R u42 Z2151 42)⟩,⟨Z3357,(R Z7143 u52 52),Z3357,Z3357⟩⟩,⟨⟨(R u71 Z746 71),(R Z4627 u45 45),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1547 u90 90),(R (R Z5343 u90 90) u107 107),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R u121 Z2547 121),Z6602,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3572,Z7299,Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3635,Z7423,(R u1 Z15 1)⟩,⟨Z799,Z4695,Z799,Z799⟩,⟨Z1591,(R (R Z5391 u45 45) u90 90),Z1591,Z1591⟩,⟨Z2611,(R Z6729 u52 52),Z2611,Z2611⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3859,(R Z7590 u28 28),(R u7 (R u1 Z206 1) 7)⟩,⟨Z976,(R Z4989 u14 14),Z976,Z976⟩,⟨Z1761,(R (R Z5552 u48 48) u107 107),Z1761,Z1761⟩,⟨(R u126 Z2818 126),Z6831,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4176 u84 84),(R (R Z7757 u28 28) u52 52),(R u71 Z368 71)⟩,⟨(R u7 Z1148 7),(R (R Z5108 u48 48) u84 84),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z1923,(R (R Z5730 u38 38) u45 45),Z1923,Z1923⟩,⟨(R u126 Z3203 126),Z6985,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R Z625 u45 45),Z4414,(R Z625 u45 45),(R Z625 u45 45)⟩,⟨Z1377,(R Z5240 u48 48),Z1377,Z1377⟩,⟨Z2285,Z6142,Z2285,Z2285⟩,⟨Z3441,Z7195,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3692,(R Z7459 u52 52),(R u65 Z32 65)⟩,⟨(R u65 Z851 65),(R (R Z4919 u14 14) u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1635,(R Z5434 u107 107),Z1635,Z1635⟩,⟨Z2649,Z6750,Z2649,Z2649⟩⟩,⟨⟨Z291,Z3955,Z7636,Z291⟩,⟨Z1060,(R (R (R Z5021 u14 14) u45 45) u107 107),Z1060,Z1060⟩,⟨Z1814,(R (R Z5600 u38 38) u45 45),Z1814,Z1814⟩,⟨(R u56 (R u40 Z2888 40) 56),Z6859,(R u56 (R u40 Z2888 40) 56),(R u56 (R u40 Z2888 40) 56)⟩⟩,⟨⟨(R u65 Z431 65),Z4235,(R Z7813 u52 52),(R u65 Z431 65)⟩,⟨(R u56 Z1189 56),(R (R (R Z5141 u38 38) u48 48) u84 84),(R u56 Z1189 56),(R u56 Z1189 56)⟩,⟨(R u7 Z1992 7),(R Z5802 u107 107),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u127 (R Z3259 u125 125) 127),Z7044,(R u127 (R Z3259 u125 125) 127),(R u127 (R Z3259 u125 125) 127)⟩⟩,⟨⟨Z683,(R Z4477 u107 107),Z683,Z683⟩,⟨(R u76 Z1430 76),(R Z5279 u107 107),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R (R Z2426 u48 48) u63 63),Z6374,(R (R Z2426 u48 48) u63 63),(R (R Z2426 u48 48) u63 63)⟩,⟨Z3498,Z7240,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3757,Z7494,(R u65 Z64 65)⟩,⟨Z884,(R (R (R Z4941 u14 14) u38 38) u90 90),Z884,Z884⟩,⟨Z1656,(R (R Z5474 u48 48) u107 107),Z1656,Z1656⟩,⟨Z2700,Z6780,Z2700,Z2700⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4080 u14 14) u38 38),(R (R Z7695 u28 28) u52 52),(R u7 Z317 7)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5045 u14 14),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1847,(R Z5636 u48 48),Z1847,Z1847⟩,⟨(R u121 Z2963 121),Z6888,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u76 Z522 76),(R (R Z4286 u48 48) u90 90),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1235,(R (R Z5176 u48 48) u84 84),Z1235,Z1235⟩,⟨(R u57 (R u42 Z2086 42) 57),(R Z5845 u48 48),(R u57 (R u42 Z2086 42) 57),(R u57 (R u42 Z2086 42) 57)⟩,⟨Z3326,Z7117,Z3326,Z3326⟩⟩,⟨⟨(R u7 Z716 7),(R Z4548 u38 38),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1490,(R Z5315 u90 90),Z1490,Z1490⟩,⟨Z2507,Z6502,Z2507,Z2507⟩,⟨Z3528,(R Z7270 u52 52),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3823,(R (R Z7529 u28 28) u52 52),(R u71 (R u65 Z126 65) 71)⟩,⟨Z938,(R Z4961 u14 14),Z938,Z938⟩,⟨(R u65 Z1704 65),Z5504,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2749,Z6803,Z2749,Z2749⟩⟩,⟨⟨Z334,(R Z4130 u84 84),Z7727,Z334⟩,⟨Z1121,(R (R Z5075 u84 84) u90 90),Z1121,Z1121⟩,⟨(R (R Z1893 u38 38) u45 45),(R (R Z5680 u45 45) u48 48),(R (R Z1893 u38 38) u45 45),(R (R Z1893 u38 38) u45 45)⟩,⟨(R u121 Z3059 121),Z6916,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u76 Z586 76),Z4346,(R u76 Z586 76),(R u76 Z586 76)⟩,⟨Z1341,(R Z5206 u90 90),Z1341,Z1341⟩,⟨Z2196,Z6002,Z2196,Z2196⟩,⟨Z3375,Z7151,Z3375,Z3375⟩⟩,⟨⟨Z758,(R Z4643 u45 45),Z758,Z758⟩,⟨Z1556,(R Z5347 u90 90),Z1556,Z1556⟩,⟨Z2556,Z6638,Z2556,Z2556⟩,⟨Z3593,Z7342,Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3644,Z7435,(R u65 Z19 65)⟩,⟨Z804,Z4714,Z804,Z804⟩,⟨(R u127 Z1597 127),(R (R Z5397 u48 48) u90 90),(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨Z2632,Z6735,Z2632,Z2632⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3863,(R (R Z7595 u28 28) u52 52),(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R Z996 u28 28) u52 52),(R (R Z4995 u14 14) u48 48),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨Z1765,(R Z5564 u45 45),Z1765,Z1765⟩,⟨(R u56 Z2828 56),(R Z6839 u28 28),(R u56 Z2828 56),(R u56 Z2828 56)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4192 u90 90),(R (R Z7766 u28 28) u52 52),(R u1 Z392 1)⟩,⟨(R u71 Z1163 71),(R (R Z5118 u84 84) u107 107),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z1969,(R (R Z5736 u38 38) u48 48),Z1969,Z1969⟩,⟨(R u126 (R (R Z3210 u110 110) u125 125) 126),(R Z6993 u28 28),(R u126 (R (R Z3210 u110 110) u125 125) 126),(R u126 (R (R Z3210 u110 110) u125 125) 126)⟩⟩,⟨⟨Z632,(R Z4434 u107 107),Z632,Z632⟩,⟨Z1384,(R Z5247 u38 38),Z1384,Z1384⟩,⟨(R (R Z2289 u106 106) u107 107),Z6206,(R (R Z2289 u106 106) u107 107),(R (R Z2289 u106 106) u107 107)⟩,⟨Z3447,Z7204,Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3712,(R Z7466 u52 52),(R u1 Z36 1)⟩,⟨Z859,(R Z4925 u14 14),Z859,Z859⟩,⟨Z1641,Z5439,Z1641,Z1641⟩,⟨Z2656,Z6756,Z2656,Z2656⟩⟩,⟨⟨Z295,(R (R Z4052 u14 14) u84 84),(R Z7648 u28 28),Z295⟩,⟨Z1070,(R (R Z5027 u14 14) u107 107),Z1070,Z1070⟩,⟨Z1818,(R (R Z5617 u45 45) u107 107),Z1818,Z1818⟩,⟨(R u57 Z2945 57),Z6866,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u42 Z460 42),(R Z4254 u90 90),(R Z7830 u52 52),(R u42 Z460 42)⟩,⟨(R u56 Z1197 56),(R (R (R Z5157 u45 45) u84 84) u107 107),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R u7 Z1997 7),(R (R Z5818 u45 45) u48 48),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u127 (R u126 Z3291 126) 127),(R Z7066 u52 52),(R u127 (R u126 Z3291 126) 127),(R u127 (R u126 Z3291 126) 127)⟩⟩,⟨⟨Z692,(R Z4481 u45 45),Z692,Z692⟩,⟨Z1458,(R Z5287 u45 45),Z1458,Z1458⟩,⟨(R u127 Z2437 127),Z6406,(R u127 Z2437 127),(R u127 Z2437 127)⟩,⟨Z3505,Z7247,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3778,Z7508,(R u65 Z68 65)⟩,⟨Z909,(R (R Z4946 u14 14) u90 90),Z909,Z909⟩,⟨(R u1 Z1663 1),(R (R Z5481 u45 45) u48 48),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2715 u84 84) u120 120),Z6785,(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4094 u14 14) u48 48),Z7701,(R u71 Z321 71)⟩,⟨Z1105,(R Z5058 u84 84),Z1105,Z1105⟩,⟨Z1854,(R (R Z5654 u38 38) u107 107),Z1854,Z1854⟩,⟨Z3018,Z6892,Z3018,Z3018⟩⟩,⟨⟨(R u76 Z574 76),(R Z4306 u90 90),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R u57 Z1245 57),(R Z5183 u84 84),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u121 Z2128 121),Z5864,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3335,(R Z7126 u52 52),Z3335,Z3335⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4595 u48 48) u107 107),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1498 u125 125),(R Z5321 u90 90),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R u57 Z2518 57),(R Z6526 u52 52),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3545,Z7277,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3827,(R Z7550 u52 52),(R Z162 u12 12)⟩,⟨Z943,(R (R Z4971 u14 14) u45 45),Z943,Z943⟩,⟨(R u42 Z1720 42),(R Z5514 u48 48),(R u42 Z1720 42),(R u42 Z1720 42)⟩,⟨Z2761,Z6809,Z2761,Z2761⟩⟩,⟨⟨(R u40 (R u7 Z338 7) 40),(R Z4138 u84 84),(R Z7734 u28 28),(R u40 (R u7 Z338 7) 40)⟩,⟨Z1126,(R (R (R Z5081 u48 48) u84 84) u90 90),Z1126,Z1126⟩,⟨Z1900,(R Z5685 u45 45),Z1900,Z1900⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z6955,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u76 Z590 76),Z4354,(R u76 Z590 76),(R u76 Z590 76)⟩,⟨Z1358,(R Z5214 u45 45),Z1358,Z1358⟩,⟨Z2206,Z6026,Z2206,Z2206⟩,⟨Z3382,(R Z7156 u52 52),Z3382,Z3382⟩⟩,⟨⟨(R (R Z782 u14 14) u48 48),(R Z4655 u48 48),(R (R Z782 u14 14) u48 48),(R (R Z782 u14 14) u48 48)⟩,⟨Z1565,(R (R Z5355 u45 45) u90 90),Z1565,Z1565⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z6694 u52 52),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3609,(R Z7355 u28 28),Z3609,Z3609⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3615,Z7382,(R u1 Z5 1)⟩,⟨Z788,(R Z4666 u48 48),Z788,Z788⟩,⟨Z1581,(R (R Z5367 u38 38) u90 90),Z1581,Z1581⟩,⟨Z2598,Z6717,Z2598,Z2598⟩⟩,⟨⟨(R u76 Z178 76),Z3833,Z7580,(R u76 Z178 76)⟩,⟨(R Z964 u84 84),(R (R Z4980 u14 14) u38 38),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1744,Z5526,Z1744,Z1744⟩,⟨(R Z2770 u125 125),Z6815,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R u40 (R u7 Z343 7) 40),(R (R Z4162 u48 48) u84 84),(R Z7744 u28 28),(R u40 (R u7 Z343 7) 40)⟩,⟨(R u7 Z1135 7),(R (R Z5095 u48 48) u84 84),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1909,Z5700,Z1909,Z1909⟩,⟨Z3117,(R Z6972 u28 28),Z3117,Z3117⟩⟩,⟨⟨(R u76 Z595 76),(R Z4379 u38 38),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨Z1368,(R Z5227 u45 45),Z1368,Z1368⟩,⟨Z2213,Z6086,Z2213,Z2213⟩,⟨Z3390,Z7173,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3661,Z7443,(R u65 Z25 65)⟩,⟨(R u1 Z823 1),(R (R Z4908 u14 14) u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5406 u90 90),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2642,Z6741,Z2642,Z2642⟩⟩,⟨⟨(R Z270 u38 38),Z3881,(R Z7616 u52 52),(R Z270 u38 38)⟩,⟨Z1049,(R (R (R Z5003 u14 14) u38 38) u107 107),Z1049,Z1049⟩,⟨Z1789,Z5579,Z1789,Z1789⟩,⟨(R u127 Z2862 127),(R Z6845 u28 28),(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4211 u38 38),Z7778,(R u65 Z418 65)⟩,⟨(R u71 Z1172 71),(R Z5123 u84 84),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R Z1976 u104 104) u110 110),(R (R Z5791 u45 45) u107 107),(R (R Z1976 u104 104) u110 110),(R (R Z1976 u104 104) u110 110)⟩,⟨(R u127 Z3246 127),Z7015,(R u127 Z3246 127),(R u127 Z3246 127)⟩⟩,⟨⟨Z646,(R Z4443 u48 48),Z646,Z646⟩,⟨Z1389,(R (R Z5260 u38 38) u45 45),Z1389,Z1389⟩,⟨(R (R Z2342 u110 110) u125 125),Z6306,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3472,Z7220,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3725,Z7473,(R u1 Z41 1)⟩,⟨Z876,(R Z4932 u14 14),Z876,Z876⟩,⟨Z1649,Z5449,Z1649,Z1649⟩,⟨Z2661,Z6764,Z2661,Z2661⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z4060 u14 14) u90 90),(R Z7676 u52 52),(R u7 Z305 7)⟩,⟨Z1076,(R (R Z5034 u14 14) u45 45),Z1076,Z1076⟩,⟨(R u40 Z1825 40),(R Z5626 u45 45),(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨(R u121 Z2952 121),(R Z6879 u52 52),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z506,(R (R Z4270 u38 38) u90 90),(R Z7851 u52 52),Z506⟩,⟨Z1222,(R (R Z5166 u45 45) u84 84),Z1222,Z1222⟩,⟨(R u71 Z2022 71),(R Z5826 u45 45),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u126 Z3306 126),Z7088,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R Z703 u110 110),Z4494,(R Z703 u110 110),(R Z703 u110 110)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5294 u48 48),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2487,Z6434,Z2487,Z2487⟩,⟨Z3517,(R Z7256 u28 28),Z3517,Z3517⟩⟩⟩,⟨⟨⟨Z88,Z3787,Z7515,Z88⟩,⟨(R Z915 u90 90),(R Z4953 u14 14),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u65 Z1692 65),(R Z5488 u48 48),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2732,Z6792,Z2732,Z2732⟩⟩,⟨⟨(R u71 Z327 71),(R Z4107 u14 14),(R Z7710 u52 52),(R u71 Z327 71)⟩,⟨Z1110,(R (R Z5065 u45 45) u84 84),Z1110,Z1110⟩,⟨(R Z1865 u104 104),(R Z5661 u38 38),(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R u57 Z3033 57),Z6898,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u76 Z579 76),Z4320,(R u76 Z579 76),(R u76 Z579 76)⟩,⟨(R u121 Z1279 121),(R Z5195 u90 90),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u42 Z2145 42),Z5970,(R u42 Z2145 42),(R u42 Z2145 42)⟩,⟨Z3352,(R (R Z7135 u28 28) u52 52),Z3352,Z3352⟩⟩,⟨⟨(R u71 Z740 71),(R Z4604 u107 107),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u126 Z1541 126),(R Z5334 u90 90),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u121 Z2541 121),Z6574,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3566,(R Z7292 u52 52),Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3620,(R Z7409 u52 52),(R u1 Z12 1)⟩,⟨(R u76 Z796 76),Z4679,(R u76 Z796 76),(R u76 Z796 76)⟩,⟨(R u127 Z1588 127),(R (R (R Z5383 u48 48) u90 90) u107 107),(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨Z2607,Z6723,Z2607,Z2607⟩⟩,⟨⟨Z194,Z3841,Z7587,Z194⟩,⟨Z969,(R Z4985 u14 14),Z969,Z969⟩,⟨Z1757,(R Z5536 u38 38),Z1757,Z1757⟩,⟨(R u126 Z2807 126),(R Z6819 u28 28),(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4170 u84 84),(R Z7751 u28 28),(R u71 Z363 71)⟩,⟨(R u7 Z1143 7),(R (R Z5104 u38 38) u84 84),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1920,(R (R Z5726 u38 38) u45 45),Z1920,Z1920⟩,⟨Z3121,(R Z6982 u28 28),Z3121,Z3121⟩⟩,⟨⟨Z599,Z4399,Z599,Z599⟩,⟨Z1373,(R Z5236 u38 38),Z1373,Z1373⟩,⟨Z2250,Z6118,Z2250,Z2250⟩,⟨Z3427,Z7191,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3689,Z7453,(R u65 Z29 65)⟩,⟨(R u65 Z845 65),(R (R (R Z4914 u14 14) u48 48) u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5424 u48 48),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2646,(R Z6746 u52 52),Z2646,Z2646⟩⟩,⟨⟨Z288,(R Z3931 u38 38),(R Z7633 u28 28),Z288⟩,⟨Z1054,(R (R Z5007 u14 14) u38 38),Z1054,Z1054⟩,⟨Z1794,(R Z5590 u45 45),Z1794,Z1794⟩,⟨(R u127 Z2868 127),Z6849,(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨(R u65 Z427 65),Z4229,Z7793,(R u65 Z427 65)⟩,⟨Z1182,(R (R Z5130 u45 45) u84 84),Z1182,Z1182⟩,⟨(R u40 (R u7 Z1986 7) 40),(R (R Z5797 u48 48) u107 107),(R u40 (R u7 Z1986 7) 40),(R u40 (R u7 Z1986 7) 40)⟩,⟨(R u127 Z3256 127),(R Z7032 u52 52),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z679,Z4451,Z679,Z679⟩,⟨Z1393,(R Z5266 u38 38),Z1393,Z1393⟩,⟨Z2401,Z6350,Z2401,Z2401⟩,⟨Z3489,Z7237,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3753,Z7487,(R u1 Z45 1)⟩,⟨Z880,(R (R Z4938 u14 14) u90 90),Z880,Z880⟩,⟨Z1653,(R Z5459 u38 38),Z1653,Z1653⟩,⟨Z2665,Z6773,Z2665,Z2665⟩⟩,⟨⟨(R u7 Z314 7),(R Z4071 u14 14),(R Z7690 u28 28),(R u7 Z314 7)⟩,⟨Z1088,(R (R Z5040 u14 14) u48 48),Z1088,Z1088⟩,⟨Z1833,(R Z5632 u48 48),Z1833,Z1833⟩,⟨(R u121 Z2957 121),Z6885,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R Z517 u12 12),(R (R Z4280 u90 90) u107 107),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨(R Z1232 u120 120),(R (R Z5172 u48 48) u84 84),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R u56 (R u40 Z2049 40) 56),(R Z5839 u48 48),(R u56 (R u40 Z2049 40) 56),(R u56 (R u40 Z2049 40) 56)⟩,⟨Z3321,Z7100,Z3321,Z3321⟩⟩,⟨⟨(R u7 Z710 7),(R Z4531 u38 38),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1484,Z5301,Z1484,Z1484⟩,⟨(R Z2503 u110 110),(R Z6486 u52 52),(R Z2503 u110 110),(R Z2503 u110 110)⟩,⟨Z3524,(R Z7263 u52 52),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3805,(R Z7523 u28 28),(R u7 (R u1 Z101 1) 7)⟩,⟨Z924,(R (R Z4958 u14 14) u45 45),Z924,Z924⟩,⟨(R u65 Z1700 65),Z5494,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2741 u54 54) u61 61),Z6798,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4116 u14 14),Z7717,(R u71 Z331 71)⟩,⟨Z1116,(R Z5069 u84 84),Z1116,Z1116⟩,⟨(R Z1869 u104 104),(R Z5675 u107 107),(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨(R u121 Z3048 121),Z6906,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u76 Z583 76),(R Z4341 u48 48),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R Z5201 u48 48) u90 90),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u46 (R u42 Z2154 42) 46),Z5986,(R u46 (R u42 Z2154 42) 46),(R u46 (R u42 Z2154 42) 46)⟩,⟨Z3359,Z7144,Z3359,Z3359⟩⟩,⟨⟨(R u71 Z748 71),(R Z4628 u45 45),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1553,(R (R Z5344 u45 45) u90 90),Z1553,Z1553⟩,⟨(R u121 Z2548 121),Z6614,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3579,Z7300,Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3639,Z7427,(R u1 Z16 1)⟩,⟨Z800,Z4702,Z800,Z800⟩,⟨(R u127 Z1592 127),(R (R Z5392 u45 45) u90 90),(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨Z2612,Z6731,Z2612,Z2612⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3860,(R Z7591 u28 28),(R u7 (R u1 Z207 1) 7)⟩,⟨Z982,(R (R Z4991 u14 14) u38 38),Z982,Z982⟩,⟨(R Z1762 u106 106),(R (R Z5559 u45 45) u48 48),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R Z2821 u120 120),Z6832,(R Z2821 u120 120),(R Z2821 u120 120)⟩⟩,⟨⟨(R Z386 u104 104),(R Z4182 u84 84),(R Z7763 u28 28),(R Z386 u104 104)⟩,⟨(R u7 Z1149 7),(R Z5109 u84 84),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z1956,(R (R Z5732 u38 38) u48 48),Z1956,Z1956⟩,⟨(R u126 Z3204 126),Z6988,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z628,Z4422,Z628,Z628⟩,⟨Z1378,Z5241,Z1378,Z1378⟩,⟨(R u76 Z2286 76),Z6154,(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨Z3443,(R Z7200 u52 52),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3696,Z7461,(R u65 Z33 65)⟩,⟨(R u65 Z853 65),(R (R Z4921 u14 14) u90 90),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1637,(R Z5435 u45 45),Z1637,Z1637⟩,⟨Z2651,Z6751,Z2651,Z2651⟩⟩,⟨⟨Z292,Z3967,Z7639,Z292⟩,⟨Z1062,(R (R (R Z5022 u14 14) u48 48) u107 107),Z1062,Z1062⟩,⟨(R Z1815 u107 107),(R (R Z5601 u38 38) u48 48),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R (R u56 (R (R Z2900 u52 52) u54 54) 56) u64 64),(R Z6861 u52 52),(R (R u56 (R (R Z2900 u52 52) u54 54) 56) u64 64),(R (R u56 (R (R Z2900 u52 52) u54 54) 56) u64 64)⟩⟩,⟨⟨Z436,Z4239,(R Z7821 u52 52),Z436⟩,⟨(R u56 Z1191 56),(R (R Z5142 u38 38) u84 84),(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨(R u7 Z1993 7),(R Z5805 u107 107),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u127 (R Z3260 u125 125) 127),Z7046,(R u127 (R Z3260 u125 125) 127),(R u127 (R Z3260 u125 125) 127)⟩⟩,⟨⟨Z684,(R Z4478 u107 107),Z684,Z684⟩,⟨(R u76 Z1439 76),(R Z5283 u107 107),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2429,Z6386,Z2429,Z2429⟩,⟨Z3500,Z7241,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3763,Z7497,(R u65 Z65 65)⟩,⟨Z885,(R (R (R Z4943 u14 14) u90 90) u107 107),Z885,Z885⟩,⟨Z1657,(R Z5475 u107 107),Z1657,Z1657⟩,⟨Z2706,Z6782,Z2706,Z2706⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4086 u14 14) u107 107),(R Z7696 u28 28),(R u71 Z318 71)⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z5049 u14 14),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z1848,Z5639,Z1848,Z1848⟩,⟨(R (R u121 Z2964 121) u125 125),Z6889,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨Z531,(R Z4289 u90 90),Z531,Z531⟩,⟨(R u57 Z1239 57),(R Z5178 u84 84),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u57 (R u42 Z2093 42) 57),(R Z5848 u48 48),(R u57 (R u42 Z2093 42) 57),(R u57 (R u42 Z2093 42) 57)⟩,⟨Z3327,Z7119,Z3327,Z3327⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z4590 u45 45) u107 107),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1495 u125 125),(R (R Z5318 u90 90) u107 107),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R u57 Z2509 57),Z6506,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3530,Z7271,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3824,Z7532,(R u71 (R u65 Z127 65) 71)⟩,⟨Z940,(R Z4962 u14 14),Z940,Z940⟩,⟨Z1706,Z5509,Z1706,Z1706⟩,⟨Z2755,(R Z6804 u52 52),Z2755,Z2755⟩⟩,⟨⟨(R u7 Z335 7),(R Z4131 u84 84),(R Z7728 u52 52),(R u7 Z335 7)⟩,⟨Z1123,(R (R (R Z5077 u38 38) u84 84) u90 90),Z1123,Z1123⟩,⟨(R Z1897 u45 45),(R Z5681 u45 45),(R Z1897 u45 45),(R Z1897 u45 45)⟩,⟨Z3071,Z6935,Z3071,Z3071⟩⟩,⟨⟨(R u76 Z587 76),Z4347,(R u76 Z587 76),(R u76 Z587 76)⟩,⟨Z1352,Z5209,Z1352,Z1352⟩,⟨Z2198,Z6006,Z2198,Z2198⟩,⟨Z3376,Z7152,Z3376,Z3376⟩⟩,⟨⟨(R (R Z779 u12 12) u14 14),(R Z4644 u45 45),(R (R Z779 u12 12) u14 14),(R (R Z779 u12 12) u14 14)⟩,⟨Z1558,(R Z5350 u90 90),Z1558,Z1558⟩,⟨Z2560,(R Z6646 u52 52),Z2560,Z2560⟩,⟨Z3594,Z7345,Z3594,Z3594⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3645,Z7436,(R u65 Z20 65)⟩,⟨Z808,Z4716,Z808,Z808⟩,⟨(R u127 Z1598 127),(R (R Z5398 u48 48) u90 90),(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨(R Z2634 u52 52),Z6737,(R Z2634 u52 52),(R Z2634 u52 52)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3864,(R Z7596 u28 28),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1023,(R Z4996 u14 14),Z1023,Z1023⟩,⟨Z1770,(R Z5566 u48 48),Z1770,Z1770⟩,⟨(R u56 Z2829 56),(R Z6840 u28 28),(R u56 Z2829 56),(R u56 Z2829 56)⟩⟩,⟨⟨(R u1 Z395 1),Z4195,(R (R Z7768 u28 28) u52 52),(R u1 Z395 1)⟩,⟨(R u71 Z1165 71),(R (R Z5119 u45 45) u84 84),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R Z1971 u104 104) u110 110),(R Z5745 u38 38),(R (R Z1971 u104 104) u110 110),(R (R Z1971 u104 104) u110 110)⟩,⟨(R u127 Z3242 127),(R Z6994 u28 28),(R u127 Z3242 127),(R u127 Z3242 127)⟩⟩,⟨⟨Z635,(R Z4435 u107 107),Z635,Z635⟩,⟨Z1385,(R Z5249 u107 107),Z1385,Z1385⟩,⟨Z2332,Z6218,Z2332,Z2332⟩,⟨Z3449,Z7208,Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3713,Z7467,(R u1 Z37 1)⟩,⟨Z864,(R (R Z4926 u14 14) u38 38),Z864,Z864⟩,⟨Z1642,(R Z5443 u38 38),Z1642,Z1642⟩,⟨Z2657,Z6757,Z2657,Z2657⟩⟩,⟨⟨Z296,(R Z4055 u14 14),(R (R Z7650 u28 28) u52 52),Z296⟩,⟨Z1072,(R (R (R Z5029 u14 14) u45 45) u48 48),Z1072,Z1072⟩,⟨(R u40 Z1819 40),(R (R Z5618 u48 48) u107 107),(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨(R u57 Z2946 57),(R Z6867 u52 52),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u76 Z467 76),(R Z4260 u90 90),Z7831,(R u76 Z467 76)⟩,⟨(R u56 Z1200 56),(R (R (R Z5158 u48 48) u84 84) u107 107),(R u56 Z1200 56),(R u56 Z1200 56)⟩,⟨(R u71 Z2016 71),(R (R Z5819 u45 45) u48 48),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u127 (R u126 Z3293 126) 127),Z7074,(R u127 (R u126 Z3293 126) 127),(R u127 (R u126 Z3293 126) 127)⟩⟩,⟨⟨Z695,(R Z4482 u45 45),Z695,Z695⟩,⟨Z1461,(R Z5288 u45 45),Z1461,Z1461⟩,⟨(R u127 Z2441 127),(R Z6410 u28 28),(R u127 Z2441 127),(R u127 Z2441 127)⟩,⟨Z3506,(R Z7248 u28 28),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3780,(R Z7510 u52 52),(R u65 Z69 65)⟩,⟨(R (R Z911 u84 84) u90 90),(R (R Z4947 u14 14) u90 90),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u1 Z1666 1),(R Z5482 u45 45),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2716 u84 84),Z6786,(R Z2716 u84 84),(R Z2716 u84 84)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4095 u14 14) u48 48),(R Z7703 u52 52),(R u71 Z322 71)⟩,⟨Z1106,(R Z5059 u84 84),Z1106,Z1106⟩,⟨Z1858,(R (R Z5655 u38 38) u45 45),Z1858,Z1858⟩,⟨(R u57 Z3020 57),Z6893,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u76 Z575 76),(R Z4308 u90 90),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R u57 Z1248 57),(R Z5185 u84 84),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R Z2131 u106 106) u107 107),Z5954,(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,⟨Z3337,Z7127,Z3337,Z3337⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z4596 u48 48) u107 107),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1499 u125 125),(R Z5325 u90 90),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u57 Z2524 57),Z6530,(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3546,(R Z7281 u52 52),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3828,(R Z7562 u52 52),(R Z163 u12 12)⟩,⟨Z954,(R (R Z4972 u14 14) u48 48),Z954,Z954⟩,⟨(R u42 Z1726 42),(R Z5521 u38 38),(R u42 Z1726 42),(R u42 Z1726 42)⟩,⟨Z2764,Z6810,Z2764,Z2764⟩⟩,⟨⟨(R u7 Z339 7),(R Z4142 u84 84),(R Z7737 u28 28),(R u7 Z339 7)⟩,⟨Z1127,(R (R Z5082 u84 84) u90 90),Z1127,Z1127⟩,⟨Z1902,(R Z5687 u48 48),Z1902,Z1902⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R Z6957 u52 52),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u76 Z591 76),Z4356,(R u76 Z591 76),(R u76 Z591 76)⟩,⟨Z1361,(R Z5215 u48 48),Z1361,Z1361⟩,⟨Z2207,Z6030,Z2207,Z2207⟩,⟨Z3384,Z7157,Z3384,Z3384⟩⟩,⟨⟨(R (R Z783 u12 12) u48 48),(R Z4657 u48 48),(R (R Z783 u12 12) u48 48),(R (R Z783 u12 12) u48 48)⟩,⟨Z1574,(R (R Z5356 u48 48) u90 90),Z1574,Z1574⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z6698,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,⟨Z3610,(R (R Z7360 u28 28) u52 52),Z3610,Z3610⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3616,(R Z7393 u52 52),(R u1 Z6 1)⟩,⟨(R u76 Z790 76),Z4674,(R u76 Z790 76),(R u76 Z790 76)⟩,⟨Z1582,(R (R Z5368 u38 38) u90 90),Z1582,Z1582⟩,⟨Z2599,Z6718,Z2599,Z2599⟩⟩,⟨⟨(R u76 Z182 76),Z3835,Z7581,(R u76 Z182 76)⟩,⟨(R Z966 u84 84),(R (R Z4982 u14 14) u107 107),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1750,Z5530,Z1750,Z1750⟩,⟨(R Z2771 u125 125),(R Z6816 u52 52),(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u40 (R u7 Z344 7) 40),(R Z4165 u84 84),(R (R Z7746 u28 28) u52 52),(R u40 (R u7 Z344 7) 40)⟩,⟨(R u7 Z1137 7),(R Z5096 u84 84),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1911,(R (R (R Z5717 u38 38) u45 45) u107 107),Z1911,Z1911⟩,⟨Z3118,Z6978,Z3118,Z3118⟩⟩,⟨⟨(R u76 Z596 76),(R Z4380 u38 38),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨Z1369,(R Z5228 u48 48),Z1369,Z1369⟩,⟨Z2242,(R Z6094 u52 52),Z2242,Z2242⟩,⟨Z3422,Z7179,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3663,(R Z7446 u28 28),(R u65 Z26 65)⟩,⟨(R u1 Z827 1),(R (R Z4909 u14 14) u84 84),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5410 u90 90),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2643,Z6742,Z2643,Z2643⟩⟩,⟨⟨(R (R Z271 u14 14) u38 38),(R Z3899 u14 14),Z7627,(R (R Z271 u14 14) u38 38)⟩,⟨Z1050,(R (R (R Z5004 u14 14) u38 38) u45 45),Z1050,Z1050⟩,⟨Z1790,Z5582,Z1790,Z1790⟩,⟨Z2863,(R (R Z6846 u28 28) u52 52),Z2863,Z2863⟩⟩,⟨⟨(R u65 Z421 65),(R Z4223 u45 45),(R Z7780 u52 52),(R u65 Z421 65)⟩,⟨(R u71 Z1174 71),(R Z5125 u84 84),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z1977,(R (R Z5792 u45 45) u107 107),Z1977,Z1977⟩,⟨(R u127 Z3247 127),Z7018,(R u127 Z3247 127),(R u127 Z3247 127)⟩⟩,⟨⟨Z647,Z4446,Z647,Z647⟩,⟨Z1390,(R (R Z5261 u38 38) u48 48),Z1390,Z1390⟩,⟨(R (R Z2344 u110 110) u125 125),Z6322,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3473,(R Z7225 u52 52),Z3473,Z3473⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3729,(R Z7484 u52 52),(R u1 Z42 1)⟩,⟨Z877,(R Z4933 u14 14),Z877,Z877⟩,⟨Z1650,(R (R Z5455 u38 38) u107 107),Z1650,Z1650⟩,⟨Z2662,(R Z6769 u28 28),Z2662,Z2662⟩⟩,⟨⟨(R u7 Z306 7),(R Z4061 u14 14),(R Z7683 u52 52),(R u7 Z306 7)⟩,⟨Z1077,(R (R Z5036 u14 14) u48 48),Z1077,Z1077⟩,⟨Z1827,(R Z5627 u45 45),Z1827,Z1827⟩,⟨(R u121 Z2953 121),Z6880,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z512,(R (R Z4271 u38 38) u90 90),Z512,Z512⟩,⟨(R Z1229 u84 84),(R (R Z5167 u45 45) u84 84),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u71 Z2023 71),(R Z5830 u45 45),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3317,(R Z7093 u52 52),Z3317,Z3317⟩⟩,⟨⟨(R Z704 u110 110),Z4506,(R Z704 u110 110),(R Z704 u110 110)⟩,⟨(R Z1473 u61 61),(R Z5296 u48 48),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨Z2499,(R Z6442 u52 52),Z2499,Z2499⟩,⟨Z3519,Z7257,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3789,Z7518,(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R Z916 u84 84) u90 90),(R Z4954 u14 14),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u65 Z1694 65),(R Z5489 u48 48),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2735,Z6793,Z2735,Z2735⟩⟩,⟨⟨(R u71 Z328 71),(R Z4113 u14 14),Z7711,(R u71 Z328 71)⟩,⟨Z1113,(R (R Z5066 u48 48) u84 84),Z1113,Z1113⟩,⟨(R Z1866 u104 104),(R (R Z5672 u45 45) u107 107),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u57 Z3034 57),(R Z6899 u52 52),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u76 Z580 76),Z4322,(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R u121 Z1280 121),(R Z5196 u90 90),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u46 (R u42 Z2147 42) 46),Z5974,(R u46 (R u42 Z2147 42) 46),(R u46 (R u42 Z2147 42) 46)⟩,⟨Z3353,Z7138,Z3353,Z3353⟩⟩,⟨⟨(R u71 Z742 71),(R Z4614 u107 107),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u126 Z1542 126),(R Z5335 u90 90),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u121 Z2542 121),Z6586,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3568,Z7296,Z3568,Z3568⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3632,(R Z7413 u28 28),(R u1 Z13 1)⟩,⟨(R u76 Z797 76),Z4686,(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R u127 Z1589 127),(R (R Z5384 u90 90) u107 107),(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨Z2608,Z6724,Z2608,Z2608⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3854,(R Z7588 u28 28),(R u7 (R u1 Z195 1) 7)⟩,⟨Z971,(R Z4986 u14 14),Z971,Z971⟩,⟨(R Z1759 u106 106),(R Z5538 u38 38),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u126 Z2815 126),Z6821,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4172 u84 84),(R (R Z7752 u28 28) u52 52),(R u71 Z365 71)⟩,⟨(R u7 Z1145 7),(R (R Z5106 u84 84) u107 107),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z1921,(R (R Z5727 u38 38) u45 45),Z1921,Z1921⟩,⟨(R u126 Z3200 126),Z6983,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R Z620 u14 14),Z4403,(R Z620 u14 14),(R Z620 u14 14)⟩,⟨Z1375,(R Z5238 u107 107),Z1375,Z1375⟩,⟨(R u42 Z2256 42),Z6126,(R u42 Z2256 42),(R u42 Z2256 42)⟩,⟨Z3428,(R Z7192 u28 28),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3690,Z7454,(R u65 Z30 65)⟩,⟨(R u65 Z847 65),(R (R Z4915 u14 14) u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1633,Z5425,Z1633,Z1633⟩,⟨Z2647,Z6747,Z2647,Z2647⟩⟩,⟨⟨Z289,(R Z3939 u107 107),Z7634,Z289⟩,⟨Z1056,(R (R Z5008 u14 14) u38 38),Z1056,Z1056⟩,⟨Z1797,(R Z5591 u48 48),Z1797,Z1797⟩,⟨(R u127 Z2869 127),Z6852,(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨(R u65 Z428 65),Z4231,Z7799,(R u65 Z428 65)⟩,⟨Z1183,(R (R Z5131 u48 48) u84 84),Z1183,Z1183⟩,⟨(R u40 (R u7 Z1987 7) 40),(R (R Z5798 u48 48) u107 107),(R u40 (R u7 Z1987 7) 40),(R u40 (R u7 Z1987 7) 40)⟩,⟨(R u127 Z3257 127),(R Z7034 u52 52),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z680,Z4462,Z680,Z680⟩,⟨(R u76 Z1426 76),(R (R Z5277 u45 45) u107 107),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R (R Z2423 u45 45) u48 48),Z6358,(R (R Z2423 u45 45) u48 48),(R (R Z2423 u45 45) u48 48)⟩,⟨Z3491,(R Z7238 u28 28),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3754,Z7490,(R u65 Z62 65)⟩,⟨Z881,(R (R Z4939 u14 14) u90 90),Z881,Z881⟩,⟨Z1654,(R Z5460 u38 38),Z1654,Z1654⟩,⟨Z2694,Z6775,Z2694,Z2694⟩⟩,⟨⟨(R u7 Z315 7),(R Z4074 u14 14),(R Z7691 u28 28),(R u7 Z315 7)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5042 u14 14),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u40 Z1836 40),(R Z5633 u48 48),(R u40 Z1836 40),(R u40 Z1836 40)⟩,⟨(R u121 Z2961 121),Z6886,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R Z518 u12 12),(R (R Z4283 u45 45) u90 90),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R (R Z1233 u84 84) u120 120),(R (R Z5173 u48 48) u84 84),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R (R u40 (R Z2052 u38 38) 40) u48 48),(R Z5841 u48 48),(R (R u40 (R Z2052 u38 38) 40) u48 48),(R (R u40 (R Z2052 u38 38) 40) u48 48)⟩,⟨Z3324,Z7107,Z3324,Z3324⟩⟩,⟨⟨(R u7 Z713 7),(R Z4535 u38 38),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1485,Z5305,Z1485,Z1485⟩,⟨(R (R Z2504 u104 104) u110 110),(R Z6494 u28 28),(R (R Z2504 u104 104) u110 110),(R (R Z2504 u104 104) u110 110)⟩,⟨Z3525,Z7264,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3806,(R Z7524 u28 28),(R u71 (R u65 Z115 65) 71)⟩,⟨Z926,(R (R Z4959 u14 14) u48 48),Z926,Z926⟩,⟨(R u65 Z1701 65),Z5499,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R Z2743 u54 54) u61 61),Z6799,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4122 u84 84),Z7719,(R u71 Z332 71)⟩,⟨Z1118,(R Z5071 u84 84),Z1118,Z1118⟩,⟨(R Z1870 u104 104),(R Z5676 u107 107),(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨(R u127 (R u121 Z3055 121) 127),Z6910,(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩⟩,⟨⟨(R u76 Z584 76),(R Z4342 u48 48),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5202 u90 90),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R (R u42 Z2160 42) u58 58),(R Z5990 u28 28),(R (R u42 Z2160 42) u58 58),(R (R u42 Z2160 42) u58 58)⟩,⟨Z3372,Z7145,Z3372,Z3372⟩⟩,⟨⟨(R u71 Z749 71),(R Z4631 u45 45),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1554,(R (R Z5345 u48 48) u90 90),Z1554,Z1554⟩,⟨(R u121 Z2550 121),(R Z6622 u52 52),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3589,Z7306,Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3641,Z7433,(R u1 Z17 1)⟩,⟨(R u76 Z802 76),Z4703,(R u76 Z802 76),(R u76 Z802 76)⟩,⟨(R u127 Z1594 127),(R (R Z5393 u45 45) u90 90),(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨Z2613,Z6733,Z2613,Z2613⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3861,(R Z7593 u28 28),(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R Z992 u28 28) u52 52),(R (R Z4993 u14 14) u107 107),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨(R Z1763 u106 106),(R Z5560 u45 45),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2825,Z6835,Z2825,Z2825⟩⟩,⟨⟨Z387,(R Z4184 u84 84),(R (R Z7764 u28 28) u52 52),Z387⟩,⟨(R u71 Z1158 71),(R Z5110 u84 84),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z1957,(R (R Z5733 u38 38) u48 48),Z1957,Z1957⟩,⟨(R u126 Z3206 126),(R Z6990 u52 52),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z629,Z4423,Z629,Z629⟩,⟨Z1379,Z5243,Z1379,Z1379⟩,⟨(R u76 Z2287 76),(R Z6162 u52 52),(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3445,Z7201,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3707,Z7464,(R u65 Z34 65)⟩,⟨(R u65 Z854 65),(R Z4922 u14 14),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1638,(R Z5436 u48 48),Z1638,Z1638⟩,⟨Z2652,Z6753,Z2652,Z2652⟩⟩,⟨⟨Z293,(R (R Z4050 u14 14) u84 84),(R Z7641 u52 52),Z293⟩,⟨Z1064,(R (R Z5023 u14 14) u107 107),Z1064,Z1064⟩,⟨(R Z1816 u107 107),(R Z5602 u38 38),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R u57 Z2939 57),Z6863,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z440,Z4246,(R Z7828 u52 52),Z440⟩,⟨Z1193,(R (R Z5144 u38 38) u84 84),Z1193,Z1193⟩,⟨(R u7 Z1995 7),(R Z5809 u107 107),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u127 (R Z3261 u125 125) 127),(R Z7051 u52 52),(R u127 (R Z3261 u125 125) 127),(R u127 (R Z3261 u125 125) 127)⟩⟩,⟨⟨Z686,(R Z4479 u107 107),Z686,Z686⟩,⟨(R (R Z1442 u84 84) u90 90),(R (R Z5285 u45 45) u48 48),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u127 Z2430 127),(R Z6394 u52 52),(R u127 Z2430 127),(R u127 Z2430 127)⟩,⟨Z3501,Z7244,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3775,Z7498,(R u65 Z66 65)⟩,⟨Z887,(R (R (R Z4944 u14 14) u45 45) u90 90),Z887,Z887⟩,⟨Z1658,(R Z5476 u107 107),Z1658,Z1658⟩,⟨(R Z2713 u120 120),(R Z6783 u28 28),(R Z2713 u120 120),(R Z2713 u120 120)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4091 u14 14) u45 45),Z7697,(R u71 Z319 71)⟩,⟨Z1103,(R Z5052 u14 14),Z1103,Z1103⟩,⟨Z1852,Z5645,Z1852,Z1852⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6890,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R Z545 u107 107),(R Z4291 u90 90),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R u57 Z1242 57),(R Z5179 u84 84),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u57 Z2099 57),Z5855,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3328,Z7120,Z3328,Z3328⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4592 u45 45) u107 107),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1496 u125 125),(R (R Z5319 u45 45) u90 90),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R u57 Z2512 57),Z6510,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3531,Z7274,Z3531,Z3531⟩⟩⟩,⟨⟨⟨Z141,Z3825,(R Z7544 u52 52),Z141⟩,⟨Z941,(R Z4967 u14 14),Z941,Z941⟩,⟨Z1712,(R Z5510 u38 38),Z1712,Z1712⟩,⟨Z2757,Z6807,Z2757,Z2757⟩⟩,⟨⟨(R u7 Z336 7),(R Z4134 u84 84),Z7729,(R u7 Z336 7)⟩,⟨Z1124,(R (R (R Z5079 u84 84) u90 90) u107 107),Z1124,Z1124⟩,⟨Z1898,(R Z5682 u45 45),Z1898,Z1898⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),Z6939,(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u76 Z588 76),Z4350,(R u76 Z588 76),(R u76 Z588 76)⟩,⟨Z1353,(R Z5211 u38 38),Z1353,Z1353⟩,⟨Z2200,Z6014,Z2200,Z2200⟩,⟨Z3378,Z7154,Z3378,Z3378⟩⟩,⟨⟨(R (R (R Z780 u12 12) u14 14) u48 48),(R Z4650 u48 48),(R (R (R Z780 u12 12) u14 14) u48 48),(R (R (R Z780 u12 12) u14 14) u48 48)⟩,⟨Z1559,(R (R Z5352 u38 38) u90 90),Z1559,Z1559⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),(R Z6666 u52 52),(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,⟨Z3596,Z7346,Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3647,Z7437,(R u65 Z21 65)⟩,⟨Z811,(R (R Z4904 u14 14) u84 84),Z811,Z811⟩,⟨Z1600,(R (R Z5399 u48 48) u90 90),Z1600,Z1600⟩,⟨(R Z2635 u52 52),(R Z6738 u28 28),(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨Z247,Z3866,(R Z7603 u52 52),Z247⟩,⟨Z1032,(R Z4997 u14 14),Z1032,Z1032⟩,⟨Z1773,(R Z5567 u48 48),Z1773,Z1773⟩,⟨(R u56 Z2831 56),(R Z6841 u28 28),(R u56 Z2831 56),(R u56 Z2831 56)⟩⟩,⟨⟨(R u1 Z396 1),Z4199,Z7769,(R u1 Z396 1)⟩,⟨(R u71 Z1167 71),(R (R Z5120 u48 48) u84 84),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R Z1972 u104 104) u110 110),(R Z5748 u38 38),(R (R Z1972 u104 104) u110 110),(R (R Z1972 u104 104) u110 110)⟩,⟨(R u127 Z3243 127),(R Z6997 u28 28),(R u127 Z3243 127),(R u127 Z3243 127)⟩⟩,⟨⟨Z637,(R Z4438 u45 45),Z637,Z637⟩,⟨Z1386,(R Z5250 u45 45),Z1386,Z1386⟩,⟨Z2334,Z6222,Z2334,Z2334⟩,⟨Z3469,(R Z7213 u52 52),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3716,Z7470,(R u1 Z38 1)⟩,⟨Z868,(R (R Z4929 u14 14) u45 45),Z868,Z868⟩,⟨Z1643,(R Z5445 u107 107),Z1643,Z1643⟩,⟨Z2658,Z6760,Z2658,Z2658⟩⟩,⟨⟨Z297,(R Z4056 u14 14),Z7666,Z297⟩,⟨Z1073,(R (R Z5030 u14 14) u45 45),Z1073,Z1073⟩,⟨Z1820,(R Z5619 u107 107),Z1820,Z1820⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6870,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u76 Z477 76),(R Z4262 u90 90),(R Z7832 u52 52),(R u76 Z477 76)⟩,⟨(R u56 Z1202 56),(R (R Z5159 u84 84) u107 107),(R u56 Z1202 56),(R u56 Z1202 56)⟩,⟨(R u71 Z2018 71),(R (R Z5821 u45 45) u48 48),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u127 (R u126 Z3294 126) 127),Z7075,(R u127 (R u126 Z3294 126) 127),(R u127 (R u126 Z3294 126) 127)⟩⟩,⟨⟨(R Z700 u110 110),(R Z4486 u48 48),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5290 u45 45),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u127 Z2443 127),Z6418,(R u127 Z2443 127),(R u127 Z2443 127)⟩,⟨Z3509,(R Z7250 u28 28),Z3509,Z3509⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3783,(R Z7512 u28 28),(R u65 Z70 65)⟩,⟨(R (R Z912 u84 84) u90 90),(R (R Z4948 u14 14) u90 90),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u1 Z1672 1),(R Z5483 u45 45),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2717 u84 84) u120 120),Z6787,(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4096 u14 14) u48 48),Z7705,(R u71 Z324 71)⟩,⟨Z1107,(R Z5060 u84 84),Z1107,Z1107⟩,⟨Z1859,(R (R Z5656 u38 38) u48 48),Z1859,Z1859⟩,⟨(R u57 Z3021 57),Z6894,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u76 Z576 76),Z4316,(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R u121 Z1274 121),(R Z5188 u84 84),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u46 (R u42 Z2137 42) 46),Z5958,(R u46 (R u42 Z2137 42) 46),(R u46 (R u42 Z2137 42) 46)⟩,⟨Z3339,(R Z7129 u28 28),Z3339,Z3339⟩⟩,⟨⟨(R u71 Z733 71),(R Z4598 u107 107),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u126 Z1530 126),(R Z5327 u90 90),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u57 Z2525 57),(R Z6542 u28 28),(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3550,(R Z7288 u52 52),Z3550,Z3550⟩⟩⟩,⟨⟨⟨Z164,Z3829,(R Z7566 u52 52),Z164⟩,⟨Z956,(R Z4975 u14 14),Z956,Z956⟩,⟨(R Z1735 u38 38),(R Z5523 u107 107),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R Z2766 u125 125),Z6811,(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4146 u38 38) u84 84),(R (R Z7739 u28 28) u52 52),(R u7 Z340 7)⟩,⟨Z1128,(R (R Z5086 u84 84) u90 90),Z1128,Z1128⟩,⟨Z1903,(R Z5689 u48 48),Z1903,Z1903⟩,⟨Z3102,(R Z6961 u28 28),Z3102,Z3102⟩⟩,⟨⟨(R u76 Z592 76),Z4371,(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R Z1363 u28 28),Z5216,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2209,Z6050,Z2209,Z2209⟩,⟨Z3385,(R Z7168 u52 52),Z3385,Z3385⟩⟩,⟨⟨(R (R (R Z784 u12 12) u14 14) u48 48),(R Z4658 u48 48),(R (R (R Z784 u12 12) u14 14) u48 48),(R (R (R Z784 u12 12) u14 14) u48 48)⟩,⟨(R Z1578 u63 63),(R (R (R Z5364 u38 38) u90 90) u107 107),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨Z2589,(R Z6710 u52 52),Z2589,Z2589⟩,⟨Z3611,Z7366,Z3611,Z3611⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p42218 ok42218)
