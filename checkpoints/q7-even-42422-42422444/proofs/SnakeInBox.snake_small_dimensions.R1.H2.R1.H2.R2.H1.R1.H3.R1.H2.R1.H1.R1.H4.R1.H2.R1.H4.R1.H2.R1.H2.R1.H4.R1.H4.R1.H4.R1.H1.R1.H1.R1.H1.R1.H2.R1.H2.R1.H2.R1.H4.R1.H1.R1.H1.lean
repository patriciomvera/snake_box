import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1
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
private def s29778 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 15704883339) (lf 155653) (lf 155653)) (node (lf 1342104577880973322) (lf 15302230044) (lf 1342104577880973322) (lf 1342104577880973322)) (node (lf 14027448523) (lf 128657893621812) (lf 14027448523) (lf 14027448523)) (node (lf 2007229) (lf 891802895300214820) (lf 2007229) (lf 2007229))) (node (node (lf 1155085) (lf 954868679756480523) (lf 1155085) (lf 1155085)) (node (lf 12282388627) (lf 128657490919452) (lf 12282388627) (lf 12282388627)) (node (lf 16711950549) (lf 8043735281518988918842) (lf 16711950549) (lf 16711950549)) (node (lf 3162411) (lf 6272613637970259607564) (lf 3162411) (lf 3162411))) (node (node (lf 46731190509573) (lf 11542954008) (lf 46731190509573) (lf 46731190509573)) (node (lf 11732417495893935570990) (lf 125358553333800) (lf 11732417495893935570990) (lf 11732417495893935570990)) (node (lf 17248821409) (lf 1117015860944044104) (lf 17248821409) (lf 17248821409)) (node (lf 3277151) (lf 1044936278955327514) (lf 3277151) (lf 3277151))) (node (node (lf 35736342732825) (lf 1008908577555300376) (lf 35736342732825) (lf 35736342732825)) (node (lf 125908377247941) (lf 125359359361120) (lf 125908377247941) (lf 125908377247941)) (node (lf 16644907236) (lf 134702523793446) (lf 16644907236) (lf 16644907236)) (node (lf 9060122652) (lf 1071984267011932264) (lf 9060122652) (lf 9060122652)))) (node (node (node (lf 1204359) (lf 119852807651339) (lf 1204359) (lf 1204359)) (node (lf 95119232770189) (lf 864791188308672540) (lf 95119232770189) (lf 95119232770189)) (node (lf 5436416017) (lf 8486367065097252634678) (lf 5436416017) (lf 5436416017)) (node (lf 3162371) (lf 101166882029616) (lf 3162371) (lf 3162371))) (node (node (lf 1433739) (lf 126452897726536) (lf 1433739) (lf 1433739)) (node (lf 105015777091763) (lf 123156845821992) (lf 105015777091763) (lf 105015777091763)) (node (lf 999920078253867210) (lf 112163071524928) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3391803) (lf 6125012668180596998164) (lf 3391803) (lf 3391803))) (node (node (lf 12282224791) (lf 100059182333976) (lf 12282224791) (lf 12282224791)) (node (lf 35738356162593) (lf 116559775957044) (lf 35738356162593) (lf 35738356162593)) (node (lf 128108474425541) (lf 126459139686502) (lf 128108474425541) (lf 128108474425541)) (node (lf 3252619) (lf 1071957877122252832) (lf 3252619) (lf 3252619))) (node (node (lf 2885984291) (lf 126450682888216) (lf 2885984291) (lf 2885984291)) (node (lf 12027736546106338197510) (lf 128655074705460) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16040943823) (lf 693635715602530324) (lf 16040943823) (lf 16040943823)) (lf 119852807454731))) (node (node (node (lf 9463472261) (lf 100064886849590) (lf 9463472261) (lf 9463472261)) (node (lf 7449468971) (lf 1116994970222805020) (lf 7449468971) (lf 7449468971)) (node (lf 1794259) (lf 8265096208204882935862) (lf 1794259) (lf 1794259)) (node (lf 3162383) (lf 1044942874817134660) (lf 3162383) (lf 3162383))) (node (node (lf 9731940489) (lf 1008922874092453972) (lf 9731940489) (lf 9731940489)) (node (lf 136352328261814) (lf 954863182198259752) (lf 136352328261814) (lf 136352328261814)) (node (lf 1576312652513787934) (lf 8486457142587358347328) (lf 1576312652513787934) (lf 1576312652513787934)) (node (lf 3178821) (lf 8560036929110215540756) (lf 3178821) (lf 3178821))) (node (node (lf 8043618172539877081226) (lf 116559775957016) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 106115288670369) (lf 102266124697658) (lf 106115288670369) (lf 106115288670369)) (node (lf 131407277777123) (lf 9150621005030519259220) (lf 131407277777123) (lf 131407277777123)) (node (lf 1879244807) (lf 8560081975002093977638) (lf 1879244807) (lf 1879244807))) (node (node (lf 1315073083908046852) (lf 125358956036120) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 120410282221763) (lf 1008911876090232884) (lf 120410282221763) (lf 120410282221763)) (node (lf 974899) (lf 747680010642702358) (lf 974899) (lf 974899)) (lf 9328558120))) (node (node (node (lf 1237127) (lf 864793387331960843) (lf 1237127) (lf 1237127)) (node (lf 11215908654132681310224) (lf 15704064028) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 121510330671253) (lf 8265006138411358617658) (lf 121510330671253) (lf 121510330671253)) (node (lf 3326235) (lf 6272559594774731063308) (lf 3326235) (lf 3326235))) (node (node (lf 10403094675) (lf 1035951066443415563) (lf 10403094675) (lf 10403094675)) (node (lf 102816351084699) (lf 1035933474257109032) (lf 102816351084699) (lf 102816351084699)) (node (lf 1843297) (lf 15705145416) (lf 1843297) (lf 1843297)) (node (lf 3211601) (lf 8191210135125922136086) (lf 3211601) (lf 3211601))) (node (node (lf 6375596059) (lf 15703900184) (lf 6375596059) (lf 6375596059)) (node (lf 13356277955) (lf 119858310889544) (lf 13356277955) (lf 13356277955)) (node (lf 8121032807) (lf 134700107628564) (lf 8121032807) (lf 8121032807)) (node (lf 9328721944) (lf 1044936280029069354) (lf 9328721944) (lf 9328721944))) (node (node (lf 1035923583015338118) (lf 4832165916) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 121510062301381) (lf 126457528238132) (lf 121510062301381) (lf 121510062301381)) (node (lf 8121147447) (lf 1044919785072951322) (lf 8121147447) (lf 8121147447)) (lf 100067101294603)))) (node (node (node (node (lf 155659) (lf 100064886702132) (lf 155659) (lf 155659)) (node (lf 129204227498147) (lf 102258474123292) (lf 129204227498147) (lf 129204227498147)) (node (lf 13893198023) (lf 136354743648308) (lf 13893198023) (lf 13893198023)) (node (lf 17248805055) (lf 792724803009511462) (lf 17248805055) (lf 17248805055))) (node (node (lf 95117487743109) (lf 125357210992651) (lf 95117487743109) (lf 95117487743109)) (node (lf 29140480991253) (lf 1117015860944044060) (lf 29140480991253) (lf 29140480991253)) (node (lf 52232909905947) (lf 9150539925943575281722) (lf 52232909905947) (lf 52232909905947)) (node (lf 3244337) (lf 6272631652368769122316) (lf 3244337) (lf 3244337))) (node (node (lf 116558232961156) (lf 105557411463192) (lf 116558232961156) (lf 116558232961156)) (node (lf 12953575607) (lf 1008926169741606952) (lf 12953575607) (lf 12953575607)) (node (lf 6913024067) (lf 136355146301512) (lf 6913024067) (lf 6913024067)) (node (lf 3440993) (lf 6493992592248802672672) (lf 3440993) (lf 3440993))) (node (node (lf 53330676293657) (lf 1116994970222805016) (lf 53330676293657) (lf 53330676293657)) (node (lf 1026937276964839618) (lf 136354744074360) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 129207851638955) (lf 1103509464806129726) (lf 129207851638955) (lf 129207851638955)) (node (lf 100064886702108) (lf 8560226109981379395658) (lf 100064886702108) (lf 100064886702108)))) (node (node (node (lf 1335435) (lf 15301959732) (lf 1335435) (lf 1335435)) (node (lf 846773498580123812) (lf 125356539822108) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 123159329751244) (lf 981884780365283382) (lf 123159329751244) (lf 123159329751244)) (node (lf 3326211) (lf 104465953783870) (lf 3326211) (lf 3326211))) (node (node (lf 1695879) (lf 136348770959432) (lf 1695879) (lf 1695879)) (node (lf 105015777091735) (lf 102258474123304) (lf 105015777091735) (lf 105015777091735)) (node (lf 999919527894007962) (lf 125357211058240) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3522875) (lf 7674539170375017906196) (lf 3522875) (lf 3522875))) (node (node (lf 1269787) (lf 13690535960) (lf 1269787) (lf 1269787)) (node (lf 106115691421881) (lf 126455380754484) (lf 106115691421881) (lf 106115691421881)) (node (lf 1099005867797004484) (lf 1117019165116268646) (lf 1099005867797004484) (lf 1099005867797004484)) (node (lf 3449251) (lf 8781695102167609573408) (lf 3449251) (lf 3449251))) (node (node (lf 11476967587) (lf 123158993305624) (lf 11476967587) (lf 11476967587)) (node (lf 44535120453701) (lf 112162668757044) (lf 44535120453701) (lf 44535120453701)) (node (lf 1076488969238724782) (lf 792714907404861460) (lf 1076488969238724782) (lf 1076488969238724782)) (lf 123154631229468))) (node (node (node (lf 10000375941) (lf 981884780365135883) (lf 10000375941) (lf 10000375941)) (node (lf 11879702695) (lf 981890277923356700) (lf 11879702695) (lf 11879702695)) (node (lf 14698569875) (lf 1026940574022451254) (lf 14698569875) (lf 14698569875)) (node (lf 3326223) (lf 1044943974328762438) (lf 3326223) (lf 3326223))) (node (node (lf 10805715081) (lf 1035944469373550603) (lf 10805715081) (lf 10805715081)) (node (lf 1531963) (lf 1116992771199516712) (lf 1531963) (lf 1531963)) (node (lf 15101321435) (lf 1053962172457762880) (lf 15101321435) (lf 15101321435)) (node (lf 3211591) (lf 891813891221798932) (lf 3211591) (lf 3211591))) (node (node (lf 18143888187405) (lf 15704883224) (lf 18143888187405) (lf 18143888187405)) (node (lf 7121298999747529801888) (lf 125356809224250) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 131407277777063) (lf 1053965472737525850) (lf 131407277777063) (lf 131407277777063)) (node (lf 9060024344) (lf 909828290939273254) (lf 9060024344) (lf 9060024344))) (node (node (lf 125355869642914) (lf 125359358738456) (lf 125355869642914) (lf 125355869642914)) (node (lf 129207314800843) (lf 1116998268757737524) (lf 129207314800843) (lf 129207314800843)) (node (lf 1666396739890462770) (lf 891795198718820374) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 9328721960))) (node (node (node (lf 79174032212100) (lf 954865384912748602) (lf 79174032212100) (lf 79174032212100)) (node (lf 105564995961004) (lf 15302492188) (lf 105564995961004) (lf 105564995961004)) (node (lf 1728663) (lf 112162668871738) (lf 1728663) (lf 1728663)) (node (lf 3490077) (lf 7231790286609372577804) (lf 3490077) (lf 3490077))) (node (node (lf 12013723795) (lf 126459138850827) (lf 12013723795) (lf 12013723795)) (node (lf 846779546229620890) (lf 123151745351720) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 1585320401457250336) (lf 125358553333832) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3391829) (lf 7305631313796454940698) (lf 3391829) (lf 3391829))) (node (node (lf 10805829787) (lf 100060390408216) (lf 10805829787) (lf 10805829787)) (node (lf 13624729795) (lf 136350985551944) (lf 13624729795) (lf 13624729795)) (node (lf 66527500754985) (lf 134703463071814) (lf 66527500754985) (lf 66527500754985)) (node (lf 119852807421963) (lf 1044936280431722544) (lf 119852807421963) (lf 119852807421963))) (node (node (lf 26940786663461) (lf 15301148700) (lf 26940786663461) (lf 26940786663461)) (node (lf 936861435992506508) (lf 1008922871206674484) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 206716307161192) (lf 101165808287776) (lf 206716307161192) (lf 206716307161192)) (lf 105564659515403)))) (node (node (node (node (lf 548899) (lf 105557411659787) (lf 548899) (lf 548899)) (node (lf 6862972516324592599178) (lf 116553870114844) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 16040714439) (lf 918836590779252790) (lf 16040714439) (lf 16040714439)) (node (lf 17181687998) (lf 891803994811842598) (lf 17181687998) (lf 17181687998))) (node (node (lf 918813498284261508) (lf 13691347016) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 169328347742228) (lf 136355146301468) (lf 169328347742228) (lf 169328347742228)) (node (lf 1558297154224209946) (lf 9150566947541339553850) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3473717) (lf 8560081960708442816524) (lf 3473717) (lf 3473717))) (node (node (lf 14228299908) (lf 119852807454744) (lf 14228299908) (lf 14228299908)) (node (lf 105015911309471) (lf 126459138850856) (lf 105015911309471) (lf 105015911309471)) (node (lf 15369789635) (lf 1117009269511618644) (lf 15369789635) (lf 15369789635)) (node (lf 3359079) (lf 8560036935707285307424) (lf 3359079) (lf 3359079))) (node (node (lf 123708011454609) (lf 125357210992664) (lf 123708011454609) (lf 123708011454609)) (node (lf 1026937276964839556) (lf 864791188308672564) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 129207784521898) (lf 720652915320291340) (lf 129207784521898) (lf 129207784521898)) (lf 105557411463179))) (node (node (node (lf 1597603) (lf 15704580148) (lf 1597603) (lf 1597603)) (node (lf 846773498580074636) (lf 864793387331960860) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 123159329751184) (lf 128655074852918) (lf 123159329751184) (lf 123159329751184)) (node (lf 3547567) (lf 114361558433872) (lf 3547567) (lf 3547567))) (node (node (lf 7600842271574581133446) (lf 15302492299) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 855785096552530086) (lf 116553870114856) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 15101305045) (lf 954875284074168384) (lf 15101305045) (lf 15101305045)) (node (lf 3350935) (lf 828750302298767380) (lf 3350935) (lf 3350935))) (node (node (lf 85232590957989897410068490) (lf 15301148696) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 106115691389089) (lf 100067101442102) (lf 106115691389089) (lf 106115691389089)) (node (lf 1892455) (lf 9150566961834990714964) (lf 1892455) (lf 1892455)) (node (lf 3187075) (lf 936849888569327652) (lf 3187075) (lf 3187075))) (node (node (lf 12013854883) (lf 136353133035544) (lf 12013854883) (lf 12013854883)) (node (lf 12101532530700077023300) (lf 125356808290356) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 7449944113) (lf 891794099207192596) (lf 7449944113) (lf 7449944113)) (lf 15703703563))) (node (node (node (lf 13221666949) (lf 1008906381418037302) (lf 13221666949) (lf 13221666949)) (node (lf 12819226795) (lf 128655745875996) (lf 12819226795) (lf 12819226795)) (node (lf 1531270608053633044) (lf 1035953270835429430) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3277079) (lf 999913475613114448) (lf 3277079) (lf 3277079))) (node (node (lf 14027071633) (lf 1008926169741606923) (lf 14027071633) (lf 14027071633)) (node (lf 1414164371814563866) (lf 981886979388424232) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 15101321375) (lf 9150593972437638709312) (lf 15101321375) (lf 15101321375)) (node (lf 3457353) (lf 8560226080294565445652) (lf 3457353) (lf 3457353))) (node (node (lf 1279038238836817932) (lf 105557411659800) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 9445602264933327044768) (lf 105564659580992) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 127008828350631) (lf 9150621008329054142554) (lf 127008828350631) (lf 127008828350631)) (node (lf 9060122648) (lf 1071957877524906022) (lf 9060122648) (lf 9060122648))) (node (node (lf 125355869642884) (lf 126459138850840) (lf 125355869642884) (lf 125355869642884)) (node (lf 8634058124478226456714) (lf 123151745351732) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 1859795) (lf 1044917586049695766) (lf 1859795) (lf 1859795)) (lf 123154362794024))) (node (node (node (lf 106507) (lf 125356808290315) (lf 106507) (lf 106507)) (node (lf 1466419) (lf 1008922871206674460) (lf 1466419) (lf 1466419)) (node (lf 14967005383) (lf 125356808405050) (lf 14967005383) (lf 14967005383)) (node (lf 3277089) (lf 8191020978444014092300) (lf 3277089) (lf 3277089))) (node (node (lf 7748434236364146507923) (lf 136354743804024) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12953559213) (lf 136347495497768) (lf 12953559213) (lf 12953559213)) (node (lf 17248821471) (lf 1008926169741606984) (lf 17248821471) (lf 17248821471)) (node (lf 3539285) (lf 828753601236353050) (lf 3539285) (lf 3539285))) (node (node (lf 12819095707) (lf 125356539822104) (lf 12819095707) (lf 12819095707)) (node (lf 15235375299) (lf 981901278542774356) (lf 15235375299) (lf 15235375299)) (node (lf 7047028777) (lf 1103475376589717516) (lf 7047028777) (lf 7047028777)) (node (lf 123154631229464) (lf 936856486981271620) (lf 123154631229464) (lf 123154631229464))) (node (node (lf 10920940892388331929636) (lf 11543150620) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 5436465227) (lf 1117009263874179124) (lf 5436465227) (lf 5436465227)) (node (lf 141303956185273) (lf 909815094786474016) (lf 141303956185273) (lf 141303956185273)) (lf 119858310889483)))) (node (node (node (node (lf 1204357) (lf 13691346996) (lf 1204357) (lf 1204357)) (node (lf 8633913991695749628042) (lf 126450682724380) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 53331750412361) (lf 9150422830154240180278) (lf 53331750412361) (lf 53331750412361)) (node (lf 2105569) (lf 1044926382142717990) (lf 2105569) (lf 2105569))) (node (node (lf 1302673) (lf 123154362794056) (lf 1302673) (lf 1302673)) (node (lf 65424633159703) (lf 11543314472) (lf 65424633159703) (lf 65424633159703)) (node (lf 122610245066955) (lf 9150593969139103825978) (lf 122610245066955) (lf 122610245066955)) (node (lf 3408183) (lf 8560145011103226118156) (lf 3408183) (lf 3408183))) (node (node (lf 84022336846697872777953286) (lf 15703703576) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12819292335) (lf 102266124582964) (lf 12819292335) (lf 12819292335)) (node (lf 15504007331) (lf 125359359623264) (lf 15504007331) (lf 15504007331)) (node (lf 3482023) (lf 8781442900588476366880) (lf 3482023) (lf 3482023))) (node (node (lf 1008911880453079184) (lf 116553870278680) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 12027628456416746422278) (lf 981884780365135924) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 7449927727) (lf 891789701160681484) (lf 7449927727) (lf 7449927727)) (lf 13690437643))) (node (node (node (lf 2483134469) (lf 837769590141796363) (lf 2483134469) (lf 2483134469)) (node (lf 4228259887) (lf 981886979388424220) (lf 4228259887) (lf 4228259887)) (node (lf 1745107) (lf 125358017265718) (lf 1745107) (lf 1745107)) (node (lf 3244301) (lf 891817188951375934) (lf 3244301) (lf 3244301))) (node (node (lf 5435957261) (lf 15705145483) (lf 5435957261) (lf 5435957261)) (node (lf 855784546461073558) (lf 126450682724392) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1826911) (lf 1117004870659801152) (lf 1826911) (lf 1826911)) (node (lf 3473729) (lf 8560009907512451268628) (lf 3473729) (lf 3473729))) (node (node (lf 837756402512576650) (lf 102266124582936) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 141300197744801) (lf 125356540788790) (lf 141300197744801) (lf 141300197744801)) (node (lf 61029808136231) (lf 9150593983432754987092) (lf 61029808136231) (lf 61029808136231)) (node (lf 9059893259) (lf 7305676356389798494246) (lf 9059893259) (lf 9059893259))) (node (node (lf 8338730055520019054755) (lf 1035944469373550616) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1486237360290619402) (lf 105557948629044) (lf 1486237360290619402) (lf 1486237360290619402)) (node (lf 663601) (lf 1044916486538067988) (lf 663601) (lf 663601)) (lf 136348770959388))) (node (node (node (lf 188423) (lf 1035927979182309430) (lf 188423) (lf 188423)) (node (lf 16040583343) (lf 119852807815196) (lf 16040583343) (lf 16040583343)) (node (lf 121510330785989) (lf 1117021362663129142) (lf 121510330785989) (lf 121510330785989)) (node (lf 3522841) (lf 5682263784414951669772) (lf 3522841) (lf 3522841))) (node (node (lf 1543675923) (lf 128657490919435) (lf 1543675923) (lf 1543675923)) (node (lf 103916399648939) (lf 1116994970222805032) (lf 103916399648939) (lf 103916399648939)) (node (lf 14967070927) (lf 116561923440712) (lf 14967070927) (lf 14967070927)) (node (lf 3244363) (lf 8191048005539336503318) (lf 3244363) (lf 3244363))) (node (node (lf 4228128799) (lf 119852807651352) (lf 4228128799) (lf 4228128799)) (node (lf 6644342851) (lf 125357211877440) (lf 6644342851) (lf 6644342851)) (node (lf 1044962122311188646) (lf 1117021365481701472) (lf 1044962122311188646) (lf 1044962122311188646)) (node (lf 102263909990424) (lf 8781541983078813581350) (lf 102263909990424) (lf 102263909990424))) (node (node (lf 88859811084653856798556166) (lf 136355146301464) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 121510062301387) (lf 136347495497780) (lf 121510062301387) (lf 121510062301387)) (node (lf 2040053) (lf 101165405634586) (lf 2040053) (lf 2040053)) (lf 15704612904))) (node (node (node (lf 1155211) (lf 1116994970222805003) (lf 1155211) (lf 1155211)) (node (lf 3959840803) (lf 1117009263874179100) (lf 3959840803) (lf 3959840803)) (node (lf 122059885166742) (lf 1008918479200059450) (lf 122059885166742) (lf 122059885166742)) (node (lf 3211559) (lf 828747003226963980) (lf 3211559) (lf 3211559))) (node (node (lf 29139004497941) (lf 1117019160754192486) (lf 29139004497941) (lf 29139004497941)) (node (lf 35738356244527) (lf 15705145384) (lf 35738356244527) (lf 35738356244527)) (node (lf 15101304993) (lf 1117012562409111624) (lf 15101304993) (lf 15101304993)) (node (lf 3490139) (lf 8560036932408750424090) (lf 3490139) (lf 3490139))) (node (node (lf 14966841503) (lf 102259413696536) (lf 14966841503) (lf 14966841503)) (node (lf 1459205866317692932) (lf 1117009267364134996) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 136355080093924) (lf 1103509462121775126) (lf 136355080093924) (lf 136355080093924)) (node (lf 136348770959384) (lf 1044946176573243466) (lf 136348770959384) (lf 136348770959384))) (node (node (lf 1333122667527872548) (lf 13691617308) (lf 1333122667527872548) (lf 1333122667527872548)) (node (lf 6375989323) (lf 128657490919476) (lf 6375989323) (lf 6375989323)) (node (lf 2105589) (lf 1071944681372106784) (lf 2105589) (lf 2105589)) (lf 15302230027))))) (node (node (node (node (node (lf 286725) (lf 136350985551883) (lf 286725) (lf 286725)) (node (lf 102816082665643) (lf 15704883228) (lf 102816082665643) (lf 102816082665643)) (node (lf 14027448519) (lf 1117015860944044084) (lf 14027448519) (lf 14027448519)) (node (lf 1810621) (lf 936838891574001700) (lf 1810621) (lf 1810621))) (node (node (lf 9887580933094851559428) (lf 954868683447631936) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 12550824099) (lf 1117012562409111580) (lf 12550824099) (lf 12550824099)) (node (lf 16644833492) (lf 8265096210403906191418) (lf 16644833492) (lf 16644833492)) (node (lf 3195179) (lf 828750301761896460) (lf 3195179) (lf 3195179))) (node (node (lf 46732801187861) (lf 3489890328) (lf 46732801187861) (lf 46732801187861)) (node (lf 11732412989545260630046) (lf 1035944469373550632) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 141302345375905) (lf 126459138850888) (lf 141302345375905) (lf 141302345375905)) (node (lf 3318163) (lf 8191210137324945391642) (lf 3318163) (lf 3318163))) (node (node (lf 53328528777241) (lf 125356808290328) (lf 53328528777241) (lf 53328528777241)) (node (lf 117111747289221) (lf 128657894244448) (lf 117111747289221) (lf 117111747289221)) (node (lf 131407411962059) (lf 1103509463195516966) (lf 131407411962059) (lf 131407411962059)) (node (lf 3489890315) (lf 8781560015069509140550) (lf 3489890315) (lf 3489890315)))) (node (node (node (lf 1335431) (lf 119856096297012) (lf 1335431) (lf 1335431)) (node (lf 97318390243469) (lf 100060390408220) (lf 97318390243469) (lf 97318390243469)) (node (lf 12396644407632502259728) (lf 1053947878135300150) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 3195139) (lf 891809492369981488) (lf 3195139) (lf 3195139))) (node (node (lf 1695883) (lf 126453166161992) (lf 1695883) (lf 1695883)) (node (lf 101717107957927) (lf 15302230056) (lf 101717107957927) (lf 101717107957927)) (node (lf 999920078253867162) (lf 954868679756546112) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3440955) (lf 6272586620770541846548) (lf 3440955) (lf 3440955))) (node (node (lf 819742003734659206) (lf 102258474024984) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 175926223028272) (lf 119858310889524) (lf 175926223028272) (lf 175926223028272)) (node (lf 128108474425509) (lf 15705342156) (lf 128108474425509) (lf 128108474425509)) (node (lf 3375481) (lf 8560226086891635212320) (lf 3375481) (lf 3375481))) (node (node (lf 2886000675) (lf 15704064024) (lf 2886000675) (lf 2886000675)) (node (lf 15503777987) (lf 1116992771199516724) (lf 15503777987) (lf 15503777987)) (node (lf 16040943791) (lf 720657313366802452) (lf 16040943791) (lf 16040943791)) (lf 119856096296988))) (node (node (node (lf 10000343173) (lf 112162400288779) (lf 10000343173) (lf 10000343173)) (node (lf 4228243495) (lf 105557948629020) (lf 4228243495) (lf 4228243495)) (node (lf 1728707) (lf 1026937275487518774) (lf 1728707) (lf 1728707)) (node (lf 3211535) (lf 909835985507401798) (lf 3211535) (lf 3211535))) (node (node (lf 10805715085) (lf 125358553333771) (lf 10805715085) (lf 10805715085)) (node (lf 16644513974) (lf 981884780365135912) (lf 16644513974) (lf 16644513974)) (node (lf 1576312102422429726) (lf 1053958873922830400) (lf 1576312102422429726) (lf 1576312102422429726)) (node (lf 3227973) (lf 7453250299084138692628) (lf 3227973) (lf 3227973))) (node (node (lf 18143888236565) (lf 119858310889496) (lf 18143888236565) (lf 18143888236565)) (node (lf 141300197695665) (lf 112162669690938) (lf 141300197695665) (lf 141300197695665)) (node (lf 128108608643271) (lf 1117021364676395092) (lf 128108608643271) (lf 128108608643271)) (node (lf 9059926040) (lf 855785095410728998) (lf 9059926040) (lf 9059926040))) (node (node (lf 125905692565667) (lf 1035947767908483096) (lf 125905692565667) (lf 125905692565667)) (node (lf 129206375243971) (lf 125357210992692) (lf 129206375243971) (lf 129206375243971)) (node (lf 811091) (lf 792716006916489238) (lf 811091) (lf 811091)) (lf 100059182333963))) (node (node (node (lf 1368199) (lf 102263910105146) (lf 1368199) (lf 1368199)) (node (lf 106114751783085) (lf 136347495497756) (lf 106114751783085) (lf 106114751783085)) (node (lf 9003002017000365523092) (lf 1026926280639512634) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3375389) (lf 6493920523659648335884) (lf 3375389) (lf 3375389))) (node (node (lf 12013707411) (lf 128657893621771) (lf 12013707411) (lf 12013707411)) (node (lf 855787295844221098) (lf 13690798120) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 53332689952801) (lf 136353133035592) (lf 53332689952801) (lf 53332689952801)) (node (lf 3244369) (lf 8560226081394077073430) (lf 3244369) (lf 3244369))) (node (node (lf 4228112407) (lf 136347495333912) (lf 4228112407) (lf 4228112407)) (node (lf 13624713411) (lf 15302230088) (lf 13624713411) (lf 13624713411)) (node (lf 7047274569) (lf 134700241846294) (lf 7047274569) (lf 7047274569)) (node (lf 116557292929048) (lf 8781541985277836836906) (lf 116557292929048) (lf 116557292929048))) (node (node (lf 1035927981061849222) (lf 116553870016540) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 114912724033677) (lf 15705145396) (lf 114912724033677) (lf 114912724033677)) (node (lf 7986798647) (lf 738678308946083872) (lf 7986798647) (lf 7986798647)) (lf 100067101990966)))) (node (node (node (node (lf 548875) (lf 102263641554996) (lf 548875) (lf 548875)) (node (lf 129205167038635) (lf 105557411659804) (lf 129205167038635) (lf 129205167038635)) (node (lf 14966972619) (lf 1117019159478976564) (lf 14966972619) (lf 14966972619)) (node (lf 16040845503) (lf 101166210940966) (lf 16040845503) (lf 16040845503))) (node (node (lf 112711552868493) (lf 1035933474257109003) (lf 112711552868493) (lf 112711552868493)) (node (lf 169328347856932) (lf 126459138850844) (lf 169328347856932) (lf 169328347856932)) (node (lf 52232909840411) (lf 8265123232001670463546) (lf 52232909840411) (lf 52232909840411)) (node (lf 3375413) (lf 828753600296828940) (lf 3375413) (lf 3375413))) (node (node (lf 14228299922) (lf 4832067608) (lf 14228299922) (lf 14228299922)) (node (lf 12953575599) (lf 125358956036136) (lf 12953575599) (lf 12953575599)) (node (lf 6913024035) (lf 1008922878454530132) (lf 6913024035) (lf 6913024035)) (node (lf 3490145) (lf 8560027928508030550048) (lf 3490145) (lf 3490145))) (node (node (lf 53330676293649) (lf 105557948629016) (lf 53330676293649) (lf 53330676293649)) (node (lf 954875284410613892) (lf 1117019162968784998) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 130857656139978) (lf 666609719791747084) (lf 130857656139978) (lf 130857656139978)) (node (lf 102263641554972) (lf 8781695128555888640080) (lf 102263641554972) (lf 102263641554972)))) (node (node (node (lf 1597579) (lf 126452897726516) (lf 1597579) (lf 1597579)) (node (lf 792728653582860428) (lf 1035927976698888220) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1008921229322190992) (lf 1008906378532159542) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 3449251) (lf 107764488667204) (lf 3449251) (lf 3449251))) (node (node (lf 1433759) (lf 116561923440651) (lf 1433759) (lf 1433759)) (node (lf 101717107859607) (lf 105557411659816) (lf 101717107859607) (lf 101717107859607)) (node (lf 15101305051) (lf 1035933474257174592) (lf 15101305051) (lf 15101305051)) (node (lf 3211583) (lf 6051252713483388846100) (lf 3211583) (lf 3211583))) (node (node (lf 50031738724379) (lf 116553870016536) (lf 50031738724379) (lf 50031738724379)) (node (lf 106115691421873) (lf 15704883252) (lf 106115691421873) (lf 106115691421873)) (node (lf 1099005867797004452) (lf 136355146989688) (lf 1099005867797004452) (lf 1099005867797004452)) (node (lf 3473785) (lf 828753601907441700) (lf 3473785) (lf 3473785))) (node (node (lf 12013838499) (lf 15302492184) (lf 12013838499) (lf 12013838499)) (node (lf 57729259987013) (lf 954865381221548084) (lf 57729259987013) (lf 57729259987013)) (node (lf 909393) (lf 101165002981396) (lf 909393) (lf 909393)) (lf 15301050375))) (node (node (node (lf 11074117765) (lf 981884783653765174) (lf 11074117765) (lf 11074117765)) (node (lf 12819243183) (lf 1008911876090232860) (lf 12819243183) (lf 12819243183)) (node (lf 1744981) (lf 1053962171786674230) (lf 1744981) (lf 1744981)) (node (lf 3162391) (lf 1071965572093034566) (lf 3162391) (lf 3162391))) (node (node (lf 11879456905) (lf 128657088217099) (lf 11879456905) (lf 11879456905)) (node (lf 34638576050203) (lf 864793387331960872) (lf 34638576050203) (lf 34638576050203)) (node (lf 123710025195679) (lf 9150566950839874437184) (lf 123710025195679) (lf 123710025195679)) (node (lf 3227975) (lf 936849887495585812) (lf 3227975) (lf 3227975))) (node (node (lf 10477894764999764770828) (lf 136350985551896) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 9445602264933595545776) (lf 1035930180420157498) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 128108608413863) (lf 9150593986731289870426) (lf 128108608413863) (lf 128108608413863)) (node (lf 9328459800) (lf 936849888703545382) (lf 9328459800) (lf 9328459800))) (node (node (lf 1026915284114751620) (lf 1035951066443415576) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 129207314768067) (lf 13690798132) (lf 129207314768067) (lf 129207314768067)) (node (lf 2007267) (lf 909809597228335126) (lf 2007267) (lf 2007267)) (lf 116557292929064))) (node (node (node (lf 9195012228) (lf 981886979388424203) (lf 9195012228) (lf 9195012228)) (node (lf 97318457409680) (lf 15705145372) (lf 97318457409680) (lf 97318457409680)) (node (lf 1827015) (lf 954865381221662778) (lf 1827015) (lf 1827015)) (node (lf 3522845) (lf 7305577262904345001996) (lf 3522845) (lf 3522845))) (node (node (lf 14161207443) (lf 126459139154022) (lf 14161207443) (lf 14161207443)) (node (lf 855786745484361882) (lf 15301410856) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 193520556703776) (lf 1035944469373550664) (lf 193520556703776) (lf 193520556703776)) (node (lf 3424597) (lf 7674566195271317061658) (lf 3424597) (lf 3424597))) (node (node (lf 12819112095) (lf 954863182198259736) (lf 12819112095) (lf 12819112095)) (node (lf 14161600707) (lf 15302492332) (lf 14161600707) (lf 14161600707)) (node (lf 57731273269289) (lf 134704134160464) (lf 57731273269289) (lf 57731273269289)) (node (lf 119856096296984) (lf 8560145030894435418160) (lf 119856096296984) (lf 119856096296984))) (node (node (lf 57727112241189) (lf 126450682626076) (lf 57727112241189) (lf 57727112241189)) (node (lf 990906280989769868) (lf 125358553333812) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 25233924214) (lf 855771899257929760) (lf 25233924214) (lf 25233924214)) (lf 13691617419)))) (node (node (node (node (lf 77978150488493595035746308) (lf 9060286516) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8633859947400709554314) (lf 119852807651356) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 16040845519) (lf 7822257256844736544822) (lf 16040845519) (lf 16040845519)) (node (lf 140753462083774) (lf 909818393321357350) (lf 140753462083774) (lf 140753462083774))) (node (node (lf 81605370723245044590002182) (lf 116557292929096) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1499191) (lf 11543150632) (lf 1499191) (lf 1499191)) (node (lf 1558295504352788506) (lf 1026943872825819194) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3506485) (lf 891813890684928012) (lf 3506485) (lf 3506485))) (node (node (lf 1237015) (lf 123151744991256) (lf 1237015) (lf 1237015)) (node (lf 12819325111) (lf 136354743648296) (lf 12819325111) (lf 12819325111)) (node (lf 15369789603) (lf 1008926176989413466) (lf 15369789603) (lf 15369789603)) (node (lf 3457383) (lf 828759099197227040) (lf 3457383) (lf 3457383))) (node (node (lf 105563922088080) (lf 128655745875992) (lf 105563922088080) (lf 105563922088080)) (node (lf 1630279) (lf 100060390408244) (lf 1630279) (lf 1630279)) (node (lf 1071985919098699946) (lf 747674513084563468) (lf 1071985919098699946) (lf 1071985919098699946)) (lf 105562444922908))) (node (node (node (lf 7158066364012550996100) (lf 15704612916) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1433647) (lf 102259413696540) (lf 1433647) (lf 1433647)) (node (lf 123159329734800) (lf 1116992771199664182) (lf 123159329734800) (lf 123159329734800)) (node (lf 3383707) (lf 122058139828318) (lf 3383707) (lf 3383707))) (node (node (lf 1187857) (lf 126457528238091) (lf 1187857) (lf 1187857)) (node (lf 855785096552530070) (lf 119852807651368) (lf 855785096552530070) (lf 855785096552530070)) (node (lf 15101305037) (lf 1008918479602712640) (lf 15101305037) (lf 15101305037)) (node (lf 3375425) (lf 7305631310497920057364) (lf 3375425) (lf 3375425))) (node (node (lf 120407194820755) (lf 15703801880) (lf 120407194820755) (lf 120407194820755)) (node (lf 141300197744825) (lf 112162401255478) (lf 141300197744825) (lf 141300197744825)) (node (lf 61029942616135) (lf 1026943874570649684) (lf 61029942616135) (lf 61029942616135)) (node (lf 3219847) (lf 1044936279626416164) (lf 3219847) (lf 3219847))) (node (node (lf 15235080355) (lf 981901273039798296) (lf 15235080355) (lf 15235080355)) (node (lf 1477237857751474244) (lf 1035930175722176564) (lf 1477237857751474244) (lf 1477237857751474244)) (node (lf 7449747505) (lf 909808497716707348) (lf 7449747505) (lf 7449747505)) (lf 15704612892))) (node (node (node (lf 13221798021) (lf 125356539822091) (lf 13221798021) (lf 13221798021)) (node (lf 16040452267) (lf 1116998268757737500) (lf 16040452267) (lf 16040452267)) (node (lf 186922681532436) (lf 128658162761782) (lf 186922681532436) (lf 186922681532436)) (node (lf 3326231) (lf 1044949471886901328) (lf 3326231) (lf 3326231))) (node (node (lf 14027202705) (lf 1008926172627337306) (lf 14027202705) (lf 14027202705)) (node (lf 1414162721943142426) (lf 1008908577555300392) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 14967070927) (lf 1117018064799334464) (lf 14967070927) (lf 14967070927)) (node (lf 3490121) (lf 8781695095570539806740) (lf 3490121) (lf 3490121))) (node (node (lf 1279039888305586188) (lf 4832264216) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 9445602263833815416992) (lf 954868685662224448) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 131407143297191) (lf 1117021365079048282) (lf 131407143297191) (lf 131407143297191)) (node (lf 9328558104) (lf 8560145025396877279270) (lf 9328558104) (lf 9328558104))) (node (node (lf 1368103) (lf 15705341976) (lf 1368103) (lf 1368103)) (node (lf 8634058123378647646346) (lf 15301410868) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 1859763) (lf 720660611901685786) (lf 1859763) (lf 1859763)) (lf 15301959720))) (node (node (node (lf 221195) (lf 1035930175722176523) (lf 221195) (lf 221195)) (node (lf 3691421747) (lf 125358553333788) (lf 3691421747) (lf 3691421747)) (node (lf 14967005335) (lf 1035930175722291258) (lf 14967005335) (lf 14967005335)) (node (lf 3178789) (lf 8559955859918876213260) (lf 3178789) (lf 3178789))) (node (node (lf 1220629) (lf 128658296324107) (lf 1220629) (lf 1220629)) (node (lf 105565801365676) (lf 119860458373160) (lf 105565801365676) (lf 105565801365676)) (node (lf 15101321377) (lf 125358956036168) (lf 15101321377) (lf 15101321377)) (node (lf 3359067) (lf 7231871359099246788634) (lf 3359067) (lf 3359067))) (node (node (lf 14966579355) (lf 128655074705432) (lf 14966579355) (lf 14966579355)) (node (lf 8338874188302428700867) (lf 1008922876307046484) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 66527500509225) (lf 1103475377126588436) (lf 66527500509225) (lf 66527500509225)) (node (lf 126452897726488) (lf 1044942878038360132) (lf 126452897726488) (lf 126452897726488))) (node (node (lf 10920940892388331929636) (lf 100067101294620) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 5436465223) (lf 1008926169741606964) (lf 5436465223) (lf 5436465223)) (node (lf 17249018041) (lf 936836692550746144) (lf 17249018041) (lf 17249018041)) (lf 119858311290970)))) (node (node (node (node (lf 1335429) (lf 116557292929076) (lf 1335429) (lf 1335429)) (node (lf 97318390292645) (lf 15703900188) (lf 97318390292645) (lf 97318390292645)) (node (lf 5436465225) (lf 864791188845625398) (lf 5436465225) (lf 5436465225)) (node (lf 2105537) (lf 1071947979906990118) (lf 2105537) (lf 2105537))) (node (node (lf 1433745) (lf 15301410823) (lf 1433745) (lf 1433745)) (node (lf 11437512784544503578662) (lf 13691617320) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 122610245066907) (lf 1117018064396681274) (lf 122610245066907) (lf 122610245066907)) (node (lf 3424567) (lf 8560226075896518934540) (lf 3424567) (lf 3424567))) (node (node (lf 10256524826167014998022) (lf 136347495137304) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 12819292319) (lf 105564659515444) (lf 12819292319) (lf 12819292319)) (node (lf 15772442819) (lf 1035951073288568928) (lf 15772442819) (lf 15772442819)) (node (lf 3359091) (lf 891813892027105312) (lf 3359091) (lf 3359091))) (node (node (lf 1008911880453079184) (lf 119852807815192) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 98531217785703672605851654) (lf 1008906378532012084) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16040943847) (lf 936825697434468364) (lf 16040943847) (lf 16040943847)) (lf 116557292929052))) (node (node (node (lf 4630618117) (lf 837769595577647158) (lf 4630618117) (lf 4630618117)) (node (lf 7449485359) (lf 1008908577555300380) (lf 7449485359) (lf 7449485359)) (node (lf 14698586323) (lf 128656552149046) (lf 14698586323) (lf 14698586323)) (node (lf 3260685) (lf 1044939576282251326) (lf 3260685) (lf 3260685))) (node (node (lf 3288604689) (lf 136353133035531) (lf 3288604689) (lf 3288604689)) (node (lf 136902151184567) (lf 136347495333928) (lf 136902151184567) (lf 136902151184567)) (node (lf 53332690034767) (lf 8043735284817523802176) (lf 53332690034767) (lf 53332690034767)) (node (lf 3506497) (lf 8781370836397368541204) (lf 3506497) (lf 3506497))) (node (node (lf 981871590588432522) (lf 105564659515416) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 106115557171377) (lf 1035927981396901942) (lf 106115557171377) (lf 106115557171377)) (node (lf 108203214782563847118798918) (lf 1035953272848695380) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 100064618266635) (lf 8781415882289246978086) (lf 100064618266635) (lf 100064618266635))) (node (node (lf 1351717) (lf 128657088217112) (lf 1351717) (lf 1351717)) (node (lf 12175256455500754599946) (lf 112163071459380) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 7047094321) (lf 1071938084302340116) (lf 7047094321) (lf 7047094321)) (lf 11543052299))) (node (node (node (lf 319495) (lf 128655074705419) (lf 319495) (lf 319495)) (node (lf 1450033) (lf 123151745351708) (lf 1450033) (lf 1450033)) (node (lf 14832804037) (lf 864793387868880954) (lf 14832804037) (lf 14832804037)) (node (lf 3195163) (lf 5903624713299868942348) (lf 3195163) (lf 3195163))) (node (node (lf 1812111379) (lf 1117012562409111563) (lf 1812111379) (lf 1812111379)) (node (lf 105015911276715) (lf 105557948629032) (lf 105015911276715) (lf 105015911276715)) (node (lf 14967070879) (lf 119860458373192) (lf 14967070879) (lf 14967070879)) (node (lf 3293515) (lf 828753600967917590) (lf 3293515) (lf 3293515))) (node (node (lf 6375612447) (lf 123151745187864) (lf 6375612447) (lf 6375612447)) (node (lf 5033746499) (lf 1116998272247857216) (lf 5033746499) (lf 5033746499)) (node (lf 1071984270166769830) (lf 1117019166726881382) (lf 1071984270166769830) (lf 1071984270166769830)) (node (lf 105557411430411) (lf 8781559997477323096102) (lf 105557411430411) (lf 105557411430411))) (node (node (lf 127005875298467) (lf 3489988636) (lf 127005875298467) (lf 127005875298467)) (node (lf 121509793849541) (lf 119860458373172) (lf 121509793849541) (lf 121509793849541)) (node (lf 2007269) (lf 891797397742075930) (lf 2007269) (lf 2007269)) (lf 136348502523944))) (node (node (node (lf 1269899) (lf 105562176553024) (lf 1269899) (lf 1269899)) (node (lf 3959840787) (lf 1008926169741606940) (lf 3959840787) (lf 3959840787)) (node (lf 1843413) (lf 125358017298490) (lf 1843413) (lf 1843413)) (node (lf 3227943) (lf 7305604284502109274124) (lf 3227943) (lf 3227943))) (node (node (lf 46731190542357) (lf 136355146301451) (lf 46731190542357) (lf 46731190542357)) (node (lf 35738356244511) (lf 136353133035560) (lf 35738356244511) (lf 35738356244511)) (node (lf 123709890896033) (lf 125359358738504) (lf 123709890896033) (lf 123709890896033)) (node (lf 3539291) (lf 8781397861293667696666) (lf 3539291) (lf 3539291))) (node (node (lf 1318945) (lf 112162668757016) (lf 1318945) (lf 1318945)) (node (lf 117111747289283) (lf 1008926174841929818) (lf 117111747289283) (lf 117111747289283)) (node (lf 15638249700) (lf 134702523744288) (lf 15638249700) (lf 15638249700)) (node (lf 9328459804) (lf 999913478834339920) (lf 9328459804) (lf 9328459804))) (node (node (lf 1400875) (lf 116559775957020) (lf 1400875) (lf 1400875)) (node (lf 7449731147) (lf 1117012562409111604) (lf 7449731147) (lf 7449731147)) (node (lf 2105565) (lf 747687707224096804) (lf 2105565) (lf 2105565)) (lf 126455380754443))))) (node (node (node (node (node (lf 548869) (lf 136350985707640) (lf 548869) (lf 548869)) (node (lf 129204361732267) (lf 136350985551900) (lf 129204361732267) (lf 129204361732267)) (node (lf 14966989007) (lf 126459138850868) (lf 14966989007) (lf 14966989007)) (node (lf 140753864720572) (lf 1044925282631090212) (lf 140753864720572) (lf 140753864720572))) (node (node (lf 1206973497100812292) (lf 981890277923356683) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 12550824083) (lf 125359358738460) (lf 12550824083) (lf 12550824083)) (node (lf 1794139) (lf 1026937275755954234) (lf 1794139) (lf 1794139)) (node (lf 3309867) (lf 7305631306099873546252) (lf 3309867) (lf 3309867))) (node (node (lf 46732801122309) (lf 100059182235672) (lf 46732801122309) (lf 46732801122309)) (node (lf 106115691405495) (lf 128657088217128) (lf 106115691405495) (lf 106115691405495)) (node (lf 9445746397716005126304) (lf 15705342024) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3342687) (lf 8560226083593100328986) (lf 3342687) (lf 3342687))) (node (node (lf 53328528777233) (lf 1035930175722176536) (lf 53328528777233) (lf 53328528777233)) (node (lf 125907840311429) (lf 1117015864433901664) (lf 125907840311429) (lf 125907840311429)) (node (lf 131407411962027) (lf 1103509463866605616) (lf 131407411962027) (lf 131407411962027)) (node (lf 9328558108) (lf 8560226107782356140102) (lf 9328558108) (lf 9328558108)))) (node (node (node (lf 1597575) (lf 123154631229492) (lf 1597575) (lf 1597575)) (node (lf 103915728511117) (lf 954863182198259740) (lf 103915728511117) (lf 103915728511117)) (node (lf 123709085573325) (lf 112162400436278) (lf 123709085573325) (lf 123709085573325)) (node (lf 3252619) (lf 936845488643768368) (lf 3252619) (lf 3252619))) (node (node (lf 1302663) (lf 15704580168) (lf 1302663) (lf 1302663)) (node (lf 101717107957911) (lf 15704883240) (lf 101717107957911) (lf 101717107957911)) (node (lf 999920078253801626) (lf 981890277923422272) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3473723) (lf 828747003763834900) (lf 3473723) (lf 3473723))) (node (node (lf 18143619768341) (lf 105557411561496) (lf 18143619768341) (lf 18143619768341)) (node (lf 175926223028256) (lf 123156845822004) (lf 175926223028256) (lf 175926223028256)) (node (lf 125909316706469) (lf 136354744336504) (lf 125909316706469) (lf 125909316706469)) (node (lf 3408249) (lf 8781587015776552484896) (lf 3408249) (lf 3408249))) (node (node (lf 6644129827) (lf 136347495497752) (lf 6644129827) (lf 6644129827)) (node (lf 15503843527) (lf 864793387331960884) (lf 15503843527) (lf 15503843527)) (node (lf 16040911055) (lf 738671711876317204) (lf 16040911055) (lf 16040911055)) (lf 123154362794012))) (node (node (node (lf 11074084997) (lf 954863182198259723) (lf 11074084997) (lf 11074084997)) (node (lf 7449468967) (lf 112163071459356) (lf 7449468967) (lf 7449468967)) (node (lf 1728659) (lf 8486457137089800208438) (lf 1728659) (lf 1728659)) (node (lf 3244303) (lf 936857583271673926) (lf 3244303) (lf 3244303))) (node (node (lf 11879456909) (lf 125358553784404) (lf 11879456909) (lf 11879456909)) (node (lf 136352328261814) (lf 1008906378532012072) (lf 136352328261814) (lf 136352328261814)) (node (lf 15101321435) (lf 9150539929242110165056) (lf 15101321435) (lf 15101321435)) (node (lf 3293509) (lf 828759098391920660) (lf 3293509) (lf 3293509))) (node (node (lf 18143888236557) (lf 123156845821976) (lf 18143888236557) (lf 18143888236557)) (node (lf 141300197695649) (lf 954865387127341114) (lf 141300197695649) (lf 141300197695649)) (node (lf 128108608643239) (lf 1026943874973302874) (lf 128108608643239) (lf 128108608643239)) (node (lf 1879244811) (lf 882806693175001126) (lf 1879244811) (lf 1879244811))) (node (node (lf 125905692565637) (lf 128657490919448) (lf 125905692565637) (lf 125905692565637)) (node (lf 129207314784459) (lf 1035933474257109044) (lf 129207314784459) (lf 129207314784459)) (node (lf 811059) (lf 101165137199126) (lf 811059) (lf 811059)) (lf 9060286504))) (node (node (node (lf 1630343) (lf 112162668757003) (lf 1630343) (lf 1630343)) (node (lf 106114751766673) (lf 116561923440668) (lf 106114751766673) (lf 106114751766673)) (node (lf 1827027) (lf 8486367067296275890234) (lf 1827027) (lf 1827027)) (node (lf 3391773) (lf 828743704692031500) (lf 3391773) (lf 3391773))) (node (node (lf 14161191059) (lf 1117015861950873696) (lf 14161191059) (lf 14161191059)) (node (lf 855787295844221082) (lf 116553870278696) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 193520556818512) (lf 981901273039798344) (lf 193520556818512) (lf 193520556818512)) (node (lf 3342673) (lf 6272613645666841002010) (lf 3342673) (lf 3342673))) (node (node (lf 6375596055) (lf 837769590141796376) (lf 6375596055) (lf 6375596055)) (node (lf 14161584323) (lf 126455380754504) (lf 14161584323) (lf 14161584323)) (node (lf 7047274537) (lf 134700912934944) (lf 7047274537) (lf 7047274537)) (node (lf 116553869885451) (lf 891813893100847152) (lf 116553869885451) (lf 116553869885451))) (node (node (lf 1035927981531652230) (lf 119852807553052) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 121509793800333) (lf 136353133035572) (lf 121509793800333) (lf 121509793800333)) (node (lf 2039929) (lf 747685508200841248) (lf 2039929) (lf 2039929)) (lf 102266124582923)))) (node (node (node (node (lf 286739) (lf 102258474123275) (lf 286739) (lf 286739)) (node (lf 129205167055019) (lf 4832264220) (lf 129205167055019) (lf 129205167055019)) (node (lf 16040714443) (lf 136355146301492) (lf 16040714443) (lf 16040714443)) (node (lf 17181819102) (lf 855775197792813094) (lf 17181819102) (lf 17181819102))) (node (node (lf 112711552835717) (lf 128655745875979) (lf 112711552835717) (lf 112711552835717)) (node (lf 169328347856916) (lf 136354743648284) (lf 169328347856916) (lf 169328347856916)) (node (lf 1558297154224275530) (lf 1026940574290886714) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3391797) (lf 7305658327697637818380) (lf 3391797) (lf 3391797))) (node (node (lf 116558232961156) (lf 13690437656) (lf 116558232961156) (lf 116558232961156)) (node (lf 12953575583) (lf 1117012562409111592) (lf 12953575583) (lf 12953575583)) (node (lf 15504023779) (lf 125358554316884) (lf 15504023779) (lf 15504023779)) (node (lf 3514795) (lf 6494001599448057430048) (lf 3514795) (lf 3514795))) (node (node (lf 87046200935750735069642768) (lf 954868679756480536) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 1026932878448541828) (lf 136355146727544) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 130857656139946) (lf 675616919046504460) (lf 130857656139946) (lf 130857656139946)) (lf 102258473926667))) (node (node (node (lf 1335443) (lf 126450682724363) (lf 1335443) (lf 1335443)) (node (lf 846773498580123788) (lf 128655074705436) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 114912791199888) (lf 125356539969590) (lf 114912791199888) (lf 114912791199888)) (node (lf 3482023) (lf 108864000294982) (lf 3482023) (lf 3482023))) (node (node (lf 1695903) (lf 119860458373131) (lf 1695903) (lf 1695903)) (node (lf 105015642841255) (lf 4832264232) (lf 105015642841255) (lf 105015642841255)) (node (lf 14832853205) (lf 128655745941568) (lf 14832853205) (lf 14832853205)) (node (lf 3244351) (lf 6272613642368306118676) (lf 3244351) (lf 3244351))) (node (node (lf 50031738740763) (lf 119852807553048) (lf 50031738740763) (lf 50031738740763)) (node (lf 106115691421857) (lf 136350985551924) (lf 106115691421857) (lf 106115691421857)) (node (lf 1099004218327990436) (lf 8265123246295321624660) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3506553) (lf 7453250307880231714852) (lf 3506553) (lf 3506553))) (node (node (lf 15235063971) (lf 126457528238104) (lf 15235063971) (lf 15235063971)) (node (lf 57729796874311) (lf 981886979388424244) (lf 57729796874311) (lf 57729796874311)) (node (lf 909361) (lf 855765302188163092) (lf 909361) (lf 909361)) (lf 126450682527755))) (node (node (node (lf 13221601413) (lf 1008906381149601846) (lf 13221601413) (lf 13221601413)) (node (lf 16040468655) (lf 125357210992668) (lf 16040468655) (lf 16040468655)) (node (lf 186922681647172) (lf 9150566945342316298294) (lf 186922681647172) (lf 186922681647172)) (node (lf 3211543) (lf 936859782294929482) (lf 3211543) (lf 3211543))) (node (node (lf 14026940553) (lf 1117009263874179079) (lf 14026940553) (lf 14026940553)) (node (lf 1414164371814629418) (lf 102259413696552) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 1843423) (lf 1026943873228472384) (lf 1843423) (lf 1843423)) (node (lf 3260743) (lf 999900282278887444) (lf 3260743) (lf 3260743))) (node (node (lf 1279039888305635348) (lf 100059182432280) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 9445602264933595545760) (lf 128655344107578) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 131407143526599) (lf 128658163056730) (lf 131407143526599) (lf 131407143526599)) (node (lf 11542921227) (lf 999900283486847014) (lf 11542921227) (lf 11542921227))) (node (node (lf 125355399856260) (lf 128657893621784) (lf 125355399856260) (lf 125355399856260)) (node (lf 8043708269824413548682) (lf 116553870278708) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 2007251) (lf 936831194992607254) (lf 2007251) (lf 2007251)) (lf 116557561364520))) (node (node (node (lf 9664798854) (lf 981886982677020730) (lf 9664798854) (lf 9664798854)) (node (lf 105564995960976) (lf 136353133035548) (lf 105564995960976) (lf 105564995960976)) (node (lf 1826967) (lf 981886979388538938) (lf 1826967) (lf 1826967)) (node (lf 3211553) (lf 7453151215494289850380) (lf 3211553) (lf 3211553))) (node (node (lf 12013756563) (lf 15705341963) (lf 12013756563) (lf 12013756563)) (node (lf 12953559227) (lf 126450682888232) (lf 12953559227) (lf 12953559227)) (node (lf 123710025212065) (lf 128657088217160) (lf 123710025212065) (lf 123710025212065)) (node (lf 3473749) (lf 8560009910810986151962) (lf 3473749) (lf 3473749))) (node (node (lf 14966595743) (lf 981884780365135896) (lf 14966595743) (lf 14966595743)) (node (lf 15235342531) (lf 15705145516) (lf 15235342531) (lf 15235342531)) (node (lf 8121032777) (lf 134705744773224) (lf 8121032777) (lf 8121032777)) (node (lf 123154362794008) (lf 8560226095687728234544) (lf 123154362794008) (lf 123154362794008))) (node (node (lf 57727649128487) (lf 15703801884) (lf 57727649128487) (lf 57727649128487)) (node (lf 990904631520952460) (lf 1035944469373550644) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 25233924200) (lf 882793497022201888) (lf 25233924200) (lf 25233924200)) (lf 116559775957003)))) (node (node (node (node (lf 1106053) (lf 9328721972) (lf 1106053) (lf 1106053)) (node (lf 8633913991695816810634) (lf 123151745187868) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 8781650092566125297862) (lf 8264979114614571089974) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 15973728446) (lf 936839991085629478) (lf 15973728446) (lf 15973728446))) (node (node (lf 1187979) (lf 116557561364552) (lf 1187979) (lf 1187979)) (node (lf 30239992635415) (lf 100067101294632) (lf 30239992635415) (lf 30239992635415)) (node (lf 122610379350219) (lf 8486511182484352008250) (lf 122610379350219) (lf 122610379350219)) (node (lf 3522869) (lf 936849886958714892) (lf 3522869) (lf 3522869))) (node (node (lf 30238247673875) (lf 15301050392) (lf 30238247673875) (lf 30238247673875)) (node (lf 12819325103) (lf 136355146301480) (lf 12819325103) (lf 12819325103)) (node (lf 15772475619) (lf 125358956970074) (lf 15772475619) (lf 15772475619)) (node (lf 3285391) (lf 7674638256163890004000) (lf 3285391) (lf 3285391))) (node (node (lf 123156108132496) (lf 1116998268757737496) (lf 123156108132496) (lf 123156108132496)) (node (lf 56629748359235) (lf 112162400288820) (lf 56629748359235) (lf 56629748359235)) (node (lf 1957999) (lf 792710509358350348) (lf 1957999) (lf 1957999)) (lf 9060286492))) (node (node (node (lf 1089541) (lf 136347495333899) (lf 1089541) (lf 1089541)) (node (lf 3288719403) (lf 112162668757020) (lf 3288719403) (lf 3288719403)) (node (lf 1728595) (lf 954875283403079734) (lf 1728595) (lf 1728595)) (node (lf 3178765) (lf 127555697967208) (lf 3178765) (lf 3178765))) (node (node (lf 2214731789) (lf 126457528541286) (lf 2214731789) (lf 2214731789)) (node (lf 828762948696850582) (lf 123151745187880) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 14832804045) (lf 125358017347648) (lf 14832804045) (lf 14832804045)) (node (lf 3408193) (lf 7453205263087864905748) (lf 3408193) (lf 3408193))) (node (node (lf 120409073901723) (lf 136347495235608) (lf 120409073901723) (lf 120409073901723)) (node (lf 106115691323553) (lf 954863188104085558) (lf 106115691323553) (lf 106115691323553)) (node (lf 61029942616103) (lf 8486511196778003169364) (lf 61029942616103) (lf 61029942616103)) (node (lf 3416479) (lf 8560226089090658467876) (lf 3416479) (lf 3416479))) (node (node (lf 12013887651) (lf 1008922871206674456) (lf 12013887651) (lf 12013887651)) (node (lf 1663051) (lf 128655343173684) (lf 1663051) (lf 1663051)) (node (lf 860241) (lf 936830095480979476) (lf 860241) (lf 860241)) (lf 136348502523932))) (node (node (node (lf 7231862348606289805445) (lf 125356540518454) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 12819226791) (lf 13690798108) (lf 12819226791) (lf 12819226791)) (node (lf 14295916741) (lf 1117018064128245814) (lf 14295916741) (lf 14295916741)) (node (lf 3408153) (lf 1044957168468295774) (lf 3408153) (lf 3408153))) (node (node (lf 7674638256168252833928) (lf 125358956036107) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 105016045559979) (lf 125356808290344) (lf 105016045559979) (lf 105016045559979)) (node (lf 1827035) (lf 9150620994035402981440) (lf 1827035) (lf 1827035)) (node (lf 3162443) (lf 828747003898052630) (lf 3162443) (lf 3162443))) (node (node (lf 2214846491) (lf 13690634264) (lf 2214846491) (lf 2214846491)) (node (lf 4765294659) (lf 981890283426496576) (lf 4765294659) (lf 4765294659)) (node (lf 1071984270166999238) (lf 1117018066946818144) (lf 1071984270166999238) (lf 1071984270166999238)) (node (lf 100064886702104) (lf 7453376409769309945894) (lf 100064886702104) (lf 100064886702104))) (node (node (lf 56628540153895) (lf 136354743648280) (lf 56628540153895) (lf 56628540153895)) (node (lf 8634058124478159274122) (lf 126450682888244) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1728691) (lf 747682209665957914) (lf 1728691) (lf 1728691)) (lf 126452897726504))) (node (node (node (lf 352267) (lf 128655343173643) (lf 352267) (lf 352267)) (node (lf 3959857203) (lf 1035944469373550620) (lf 3959857203) (lf 3959857203)) (node (lf 14161600663) (lf 128655343288378) (lf 14161600663) (lf 14161600663)) (node (lf 3227941) (lf 8781316788803793485836) (lf 3227941) (lf 3227941))) (node (node (lf 46731190509587) (lf 128658296627302) (lf 46731190509587) (lf 46731190509587)) (node (lf 1564735) (lf 123158993305640) (lf 1564735) (lf 1564735)) (node (lf 123710025113761) (lf 1035947767908483144) (lf 123710025113761) (lf 123710025113761)) (node (lf 3391835) (lf 7305658335394219212826) (lf 3391835) (lf 3391835))) (node (node (lf 12819095703) (lf 1116992771199516696) (lf 12819095703) (lf 12819095703)) (node (lf 1613893) (lf 125358554054740) (lf 1613893) (lf 1613893)) (node (lf 136904835916005) (lf 134702523645972) (lf 136904835916005) (lf 136904835916005)) (node (lf 136348502523928) (lf 936857586492899398) (lf 136348502523928) (lf 136348502523928))) (node (node (lf 1333122667058085924) (lf 105564659515420) (lf 1333122667058085924) (lf 1333122667058085924)) (node (lf 6376005711) (lf 125358956036148) (lf 6376005711) (lf 6376005711)) (node (lf 16712016057) (lf 999887087334047776) (lf 16712016057) (lf 16712016057)) (lf 123156845821963)))) (node (node (node (node (lf 1597573) (lf 116553870114827) (lf 1597573) (lf 1597573)) (node (lf 97318390292621) (lf 136347495333916) (lf 97318390292621) (lf 97318390292621)) (node (lf 6510223439) (lf 7822284278442500816950) (lf 6510223439) (lf 6510223439)) (node (lf 17249018049) (lf 101166479376426) (lf 17249018049) (lf 17249018049))) (node (node (lf 1695889) (lf 15301926984) (lf 1695889) (lf 1695889)) (node (lf 11437512784544503578646) (lf 116559775957032) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 122610245001371) (lf 9150620990736868098106) (lf 122610245001371) (lf 122610245001371)) (node (lf 3522871) (lf 5682272796012252938260) (lf 3522871) (lf 3522871))) (node (node (lf 10256632915856606773254) (lf 11543052312) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 7084410014100092207262) (lf 11543314484) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 15772442787) (lf 128657894506592) (lf 15772442787) (lf 15772442787)) (node (lf 3391859) (lf 936849888300892192) (lf 3391859) (lf 3391859))) (node (node (lf 123158188531856) (lf 123151745351704) (lf 123158188531856) (lf 123158188531856)) (node (lf 12027736542807803314182) (lf 125356539822132) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 131407411994831) (lf 1044912088491556876) (lf 131407411994831) (lf 131407411994831)) (lf 116553869918219))) (node (node (node (lf 2483200005) (lf 864791188308672523) (lf 2483200005) (lf 2483200005)) (node (lf 3154468903) (lf 125356808290332) (lf 3154468903) (lf 3154468903)) (node (lf 14295916739) (lf 1117004869988712502) (lf 14295916739) (lf 14295916739)) (node (lf 3293453) (lf 891820487486259268) (lf 3293453) (lf 3293453))) (node (node (lf 5436088337) (lf 981901273039798283) (lf 5436088337) (lf 5436088337)) (node (lf 12886417590) (lf 864791188308672552) (lf 12886417590) (lf 12886417590)) (node (lf 53332690034719) (lf 8265096213702441074752) (lf 53332690034719) (lf 53332690034719)) (node (lf 3522881) (lf 828752501322055700) (lf 3522881) (lf 3522881))) (node (node (lf 981886983952621706) (lf 11543314456) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 106115557171361) (lf 128655075672118) (lf 106115557171361) (lf 106115557171361)) (node (lf 108203214782563847118798886) (lf 128658163007572) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 13691314187) (lf 828759099599880230) (lf 13691314187) (lf 13691314187))) (node (node (lf 29139809902627) (lf 1117009263874179096) (lf 29139809902627) (lf 29139809902627)) (node (lf 120410416455883) (lf 954868679756480564) (lf 120410416455883) (lf 120410416455883)) (node (lf 1657385142991847472) (lf 693636815114158102) (lf 1657385142991847472) (lf 1657385142991847472)) (lf 11543863336))) (node (node (node (lf 581639) (lf 128655075401782) (lf 581639) (lf 581639)) (node (lf 3288719401) (lf 15301410844) (lf 3288719401) (lf 3288719401)) (node (lf 14832803989) (lf 7822284280641524072506) (lf 14832803989) (lf 14832803989)) (node (lf 3277083) (lf 6051198665889813790732) (lf 3277083) (lf 3277083))) (node (node (lf 1812127763) (lf 125359359058016) (lf 1812127763) (lf 1812127763)) (node (lf 105015911276699) (lf 954868679756480552) (lf 105015911276699) (lf 105015911276699)) (node (lf 1827023) (lf 15302492232) (lf 1827023) (lf 1827023)) (node (lf 3342667) (lf 936849887629803542) (lf 3342667) (lf 3342667))) (node (node (lf 2080595991) (lf 15301247000) (lf 2080595991) (lf 2080595991)) (node (lf 5570617411) (lf 13691617352) (lf 5570617411) (lf 5570617411)) (node (lf 1071983720075411622) (lf 136355147186296) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 105562444922904) (lf 8560226090190170095654) (lf 105562444922904) (lf 105562444922904))) (node (node (lf 127005875364007) (lf 102258474024988) (lf 127005875364007) (lf 127005875364007)) (node (lf 112713566560397) (lf 123158993305652) (lf 112713566560397) (lf 112713566560397)) (node (lf 2007253) (lf 909811796251590682) (lf 2007253) (lf 2007253)) (lf 136348770959400))) (node (node (node (lf 1400971) (lf 105562444988480) (lf 1400971) (lf 1400971)) (node (lf 12550856883) (lf 125358956036124) (lf 12550856883) (lf 12550856883)) (node (lf 2040021) (lf 128656552181818) (lf 2040021) (lf 2040021)) (node (lf 3326247) (lf 7453178237092054122508) (lf 3326247) (lf 3326247))) (node (node (lf 46732801155093) (lf 136355146457208) (lf 46732801155093) (lf 46732801155093)) (node (lf 34638576148527) (lf 981901273039798312) (lf 34638576148527) (lf 34638576148527)) (node (lf 17248821457) (lf 1035951066443415624) (lf 17248821457) (lf 17248821457)) (node (lf 3162463) (lf 7453250302382673575962) (lf 3162463) (lf 3162463))) (node (node (lf 35736342749213) (lf 954865381221548056) (lf 35736342749213) (lf 35736342749213)) (node (lf 125907840311491) (lf 125358956707930) (lf 125907840311491) (lf 125907840311491)) (node (lf 136355080093924) (lf 1103509462792863776) (lf 136355080093924) (lf 136355080093924)) (node (lf 11542953995) (lf 1044949475108126800) (lf 11542953995) (lf 11542953995))) (node (node (lf 10994520702000933650442) (lf 119858310889500) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 6375989319) (lf 125359358738484) (lf 6375989319) (lf 6375989319)) (node (lf 2105533) (lf 792723703497883684) (lf 2105533) (lf 2105533)) (lf 126455381057638))))) (node (node (node (node (node (lf 548871) (lf 100059182432267) (lf 548871) (lf 548871)) (node (lf 102815948431523) (lf 100059182432284) (lf 102815948431523) (lf 102815948431523)) (node (lf 16040730831) (lf 15705342004) (lf 16040730831) (lf 16040730831)) (node (lf 17248936159) (lf 765703205245239334) (lf 17248936159) (lf 17248936159))) (node (node (lf 1206980094371930122) (lf 1008911876090232843) (lf 1206980094371930122) (lf 1206980094371930122)) (node (lf 837769598262853778) (lf 128657893621788) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 52232909905995) (lf 8486457139288823463994) (lf 52232909905995) (lf 52232909905995)) (node (lf 3178801) (lf 7674566187574735667212) (lf 3178801) (lf 3178801))) (node (node (lf 10000416900) (lf 102258473926680) (lf 10000416900) (lf 10000416900)) (node (lf 12953575611) (lf 1117009263874179112) (lf 12953575611) (lf 12953575611)) (node (lf 1859683) (lf 136354743648328) (lf 1859683) (lf 1859683)) (node (lf 3408225) (lf 6125057710773940551712) (lf 3408225) (lf 3408225))) (node (node (lf 53330676293661) (lf 128655343173656) (lf 53330676293661) (lf 53330676293661)) (node (lf 125908377182341) (lf 15705342124) (lf 125908377182341) (lf 125908377182341)) (node (lf 131407411765419) (lf 134705745166440) (lf 131407411765419) (lf 131407411765419)) (node (lf 100059182235659) (lf 8781587036667273412678) (lf 100059182235659) (lf 100059182235659)))) (node (node (node (lf 1204363) (lf 15301246987) (lf 1204363) (lf 1204363)) (node (lf 103915460010125) (lf 981884780365135900) (lf 103915460010125) (lf 103915460010125)) (node (lf 123709085556881) (lf 954863182198407222) (lf 123709085556881) (lf 123709085556881)) (node (lf 3260675) (lf 1044931879700856880) (lf 3260675) (lf 3260675))) (node (node (lf 1433735) (lf 136348502523976) (lf 1433735) (lf 1433735)) (node (lf 105015777091751) (lf 136350985551912) (lf 105015777091751) (lf 105015777091751)) (node (lf 990912328639266970) (lf 1008911876090298432) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3506491) (lf 7305604288900155785236) (lf 3506491) (lf 3506491))) (node (node (lf 153933775577108) (lf 4832165912) (lf 153933775577108) (lf 153933775577108)) (node (lf 175926222913568) (lf 15302230068) (lf 175926222913568) (lf 175926222913568)) (node (lf 128108474179749) (lf 128658297159782) (lf 128108474179749) (lf 128108474179749)) (node (lf 3424633) (lf 8560289137286418513952) (lf 3424633) (lf 3424633))) (node (node (lf 11208532131) (lf 116561923440664) (lf 11208532131) (lf 11208532131)) (node (lf 1035941177349128326) (lf 102259413696564) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16040911023) (lf 747678911131074580) (lf 16040911023) (lf 16040911023)) (lf 123151744991243))) (node (node (node (lf 13221568645) (lf 954863185889493046) (lf 13221568645) (lf 13221568645)) (node (lf 11879702699) (lf 954868679756480540) (lf 11879702699) (lf 11879702699)) (node (lf 14698569923) (lf 8265123229802647207990) (lf 14698569923) (lf 14698569923)) (node (lf 3260687) (lf 999907978054975558) (lf 3260687) (lf 3260687))) (node (node (lf 14026940557) (lf 1035944471588290644) (lf 14026940557) (lf 14026940557)) (node (lf 16644571321) (lf 1035927976698888232) (lf 16644571321) (lf 16644571321)) (node (lf 123710025195727) (lf 8265123235300205346880) (lf 123710025195727) (lf 123710025195727)) (node (lf 3162439) (lf 882806691967041556) (lf 3162439) (lf 3162439))) (node (node (lf 15944730714125) (lf 15302230040) (lf 15944730714125) (lf 15944730714125)) (node (lf 141300197630113) (lf 1008908582655885370) (lf 141300197630113) (lf 141300197630113)) (node (lf 131407277777095) (lf 8486511200076538052698) (lf 131407277777095) (lf 131407277777095)) (node (lf 9328361496) (lf 891813892429758502) (lf 9328361496) (lf 9328361496))) (node (node (lf 94569074278532) (lf 1117012562409111576) (lf 94569074278532) (lf 94569074278532)) (node (lf 120410416439491) (lf 128655745876020) (lf 120410416439491) (lf 120410416439491)) (node (lf 679987) (lf 882787999464062998) (lf 679987) (lf 679987)) (lf 4832165899))) (node (node (node (lf 79174032212100) (lf 954865381221548043) (lf 79174032212100) (lf 79174032212100)) (node (lf 864788446912544912) (lf 123158993305628) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1728711) (lf 9150449853951027707962) (lf 1728711) (lf 1728711)) (node (lf 3440925) (lf 7010429357724455305228) (lf 3440925) (lf 3440925))) (node (node (lf 10403111059) (lf 1117015860944044043) (lf 10403111059) (lf 10403111059)) (node (lf 855787295844155546) (lf 119852807815208) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 193520556818464) (lf 1008922871206674504) (lf 193520556818464) (lf 193520556818464)) (node (lf 3375445) (lf 828750302701420570) (lf 3375445) (lf 3375445))) (node (node (lf 6375858207) (lf 864791188308672536) (lf 6375858207) (lf 6375858207)) (node (lf 15235326147) (lf 15704883272) (lf 15235326147) (lf 15235326147)) (node (lf 66527500755017) (lf 16443179144) (lf 66527500755017) (lf 66527500755017)) (node (lf 116557561364504) (lf 936849889374634032) (lf 116557561364504) (lf 116557561364504))) (node (node (lf 8486322024707295297670) (lf 123151745089564) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 990906280989769924) (lf 981901273039798324) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 206716307161192) (lf 792721504474628128) (lf 206716307161192) (lf 206716307161192)) (lf 102266125246522)))) (node (node (node (node (lf 548883) (lf 102263909990452) (lf 548883) (lf 548883)) (node (lf 129205167022243) (lf 13690634268) (lf 129205167022243) (lf 129205167022243)) (node (lf 14966972615) (lf 837769591081353270) (lf 14966972615) (lf 14966972615)) (node (lf 17181819070) (lf 882796795557085222) (lf 17181819070) (lf 17181819070))) (node (node (lf 774698310208405636) (lf 1116998268757737483) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1387137825643986964) (lf 1117019159478976540) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1558297154224275482) (lf 8486484160886587736122) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3424565) (lf 8560036924712169029644) (lf 3424565) (lf 3424565))) (node (node (lf 116558232961156) (lf 116553869918232) (lf 116558232961156) (lf 116558232961156)) (node (lf 105015911309487) (lf 125359358738472) (lf 105015911309487) (lf 105015911309487)) (node (lf 15772459235) (lf 128657089200212) (lf 15772459235) (lf 15772459235)) (node (lf 3539297) (lf 828753601639006240) (lf 3539297) (lf 3539297))) (node (node (lf 123708011454623) (lf 981890277923356696) (lf 123708011454623) (lf 123708011454623)) (node (lf 1026937276495052932) (lf 837769590141796404) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 130857655943338) (lf 693631317556019212) (lf 130857655943338) (lf 130857655943338)) (lf 102263909990428))) (node (node (node (lf 1597587) (lf 126453166161972) (lf 1597587) (lf 1597587)) (node (lf 846771849111306380) (lf 1116992771199516700) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1008921229322190992) (lf 1035927976699035702) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 3514795) (lf 111063023550538) (lf 3514795) (lf 3514795))) (node (node (lf 1695919) (lf 15302492171) (lf 1695919) (lf 1695919)) (node (lf 100617327796375) (lf 13690634280) (lf 100617327796375) (lf 100617327796375)) (node (lf 14832853197) (lf 1116998268757803072) (lf 14832853197) (lf 14832853197)) (node (lf 3277119) (lf 6493974571253223391252) (lf 3277119) (lf 3277119))) (node (node (lf 85231410240267290920763402) (lf 123151745089560) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 106115691389105) (lf 837769597792239670) (lf 106115691389105) (lf 106115691389105)) (node (lf 1099005867796758692) (lf 8486484175180238897236) (lf 1099005867796758692) (lf 1099005867796758692)) (node (lf 3539321) (lf 891813892295540772) (lf 3539321) (lf 3539321))) (node (node (lf 11476983971) (lf 15705145368) (lf 11476983971) (lf 11476983971)) (node (lf 57729796874309) (lf 1008908577555300404) (lf 57729796874309) (lf 57729796874309)) (node (lf 7449944145) (lf 882786899952435220) (lf 7449944145) (lf 7449944145)) (lf 126453166161948))) (node (node (node (lf 11074183301) (lf 1008906378532012043) (lf 11074183301) (lf 11074183301)) (node (lf 11745452199) (lf 1035933474257109020) (lf 11745452199) (lf 11745452199)) (node (lf 186922681647124) (lf 8486511180285328752694) (lf 186922681647124) (lf 186922681647124)) (node (lf 3227927) (lf 1044946173352017994) (lf 3227927) (lf 3227927))) (node (node (lf 11879587985) (lf 1117009263874179083) (lf 11879587985) (lf 11879587985)) (node (lf 1414164371814629402) (lf 954865381221548072) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 15101321423) (lf 1053965470992695360) (lf 15101321423) (lf 15101321423)) (node (lf 3342663) (lf 1044936278552674324) (lf 3342663) (lf 3342663))) (node (node (lf 1279039888305635340) (lf 102258474123288) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 9445602264933595480224) (lf 1116994973712973882) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 131407143526567) (lf 1117018066544164954) (lf 131407143526567) (lf 131407143526567)) (node (lf 11543863320) (lf 1044936279760633894) (lf 11543863320) (lf 11543863320))) (node (node (lf 1026915284114751620) (lf 1117015860944044056) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 8634004080183119200394) (lf 119852807815220) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 2007219) (lf 999881589775908886) (lf 2007219) (lf 2007219)) (lf 119856096297000))) (node (node (node (lf 1138699) (lf 1008908580441292858) (lf 1138699) (lf 1138699)) (node (lf 105564995944592) (lf 981901273039798300) (lf 105564995944592) (lf 105564995944592)) (node (lf 1630359) (lf 1008908577555415098) (lf 1630359) (lf 1630359)) (node (lf 3244321) (lf 7674512144379207122956) (lf 3244321) (lf 3244321))) (node (node (lf 14161240211) (lf 15705342091) (lf 14161240211) (lf 14161240211)) (node (lf 12685107373) (lf 15704064040) (lf 12685107373) (lf 12685107373)) (node (lf 15101321425) (lf 1117009263874179144) (lf 15101321425) (lf 15101321425)) (node (lf 3490133) (lf 6494001596149522546714) (lf 3490133) (lf 3490133))) (node (node (lf 10671579287) (lf 1008906378532012056) (lf 10671579287) (lf 10671579287)) (node (lf 14161633475) (lf 136353133461624) (lf 14161633475) (lf 14161633475)) (node (lf 8121032745) (lf 1103463281961631756) (lf 8121032745) (lf 8121032745)) (node (lf 123151744958475) (lf 1044939579503476798) (lf 123151744958475) (lf 123151744958475))) (node (node (lf 57727649128485) (lf 136347495235612) (lf 57727649128485) (lf 57727649128485)) (node (lf 990906280989720716) (lf 128657088217140) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 17249018089) (lf 891800696276959264) (lf 17249018089) (lf 17249018089)) (lf 116559776407636)))) (node (node (node (node (lf 1138821) (lf 13690634251) (lf 1138821) (lf 1138821)) (node (lf 8633913990596238000266) (lf 15301247004) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 1712209) (lf 1026922981836144694) (lf 1712209) (lf 1712209)) (node (lf 2105593) (lf 999890385868931110) (lf 2105593) (lf 2105593))) (node (node (lf 1187975) (lf 119856096297032) (lf 1187975) (lf 1187975)) (node (lf 34638307581975) (lf 102266124582952) (lf 34638307581975) (lf 34638307581975)) (node (lf 122610379350171) (lf 1053965470590042170) (lf 122610379350171) (lf 122610379350171)) (node (lf 3359031) (lf 1044936278015803404) (lf 3359031) (lf 3359031))) (node (node (lf 30238650343447) (lf 126450682527768) (lf 30238650343447) (lf 30238650343447)) (node (lf 12819325087) (lf 100067101294644) (lf 12819325087) (lf 12819325087)) (node (lf 15504007363) (lf 1117012568046501978) (lf 15504007363) (lf 15504007363)) (node (lf 3457393) (lf 8560081971703559094304) (lf 3457393) (lf 3457393))) (node (node (lf 123158188531870) (lf 13690798104) (lf 123158188531870) (lf 123158188531870)) (node (lf 56630151028807) (lf 954863182198259764) (lf 56630151028807) (lf 56630151028807)) (node (lf 7449927759) (lf 101164466110476) (lf 7449927759) (lf 7449927759)) (lf 9328721948))) (node (node (node (lf 1409392645) (lf 136348770959412) (lf 1409392645) (lf 1409392645)) (node (lf 3288719399) (lf 954865381221548060) (lf 3288719399) (lf 3288719399)) (node (lf 6107603027) (lf 1008918478931623990) (lf 6107603027) (lf 6107603027)) (node (lf 3195149) (lf 130854232850542) (lf 3195149) (lf 3195149))) (node (node (lf 3288473613) (lf 15705145355) (lf 3288473613) (lf 3288473613)) (node (lf 855785096552431766) (lf 15301247016) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 1008927827197329612) (lf 128656552230976) (lf 1008927827197329612) (lf 1008927827197329612)) (node (lf 3440961) (lf 7674566191972782178324) (lf 3440961) (lf 3440961))) (node (node (lf 120409073868947) (lf 11543150616) (lf 120409073868947) (lf 120409073868947)) (node (lf 141300197744817) (lf 981884785868357686) (lf 141300197744817) (lf 141300197744817)) (node (lf 57731273252903) (lf 1053965472334872660) (lf 57731273252903) (lf 57731273252903)) (node (lf 3383707) (lf 828755801064947750) (lf 3383707) (lf 3383707))) (node (node (lf 15235113123) (lf 125358553333784) (lf 15235113123) (lf 15235113123)) (node (lf 1486230763019452426) (lf 1116994970222805044) (lf 1486230763019452426) (lf 1486230763019452426)) (node (lf 860209) (lf 999880490264281108) (lf 860209) (lf 860209)) (lf 136347495137291))) (node (node (node (lf 1105927) (lf 1035927976698888203) (lf 1105927) (lf 1105927)) (node (lf 16040452263) (lf 116553870278684) (lf 16040452263) (lf 16040452263)) (node (lf 14295916693) (lf 9150620988537844842550) (lf 14295916693) (lf 14295916693)) (node (lf 3490073) (lf 5534689831825006821388) (lf 3490073) (lf 3490073))) (node (node (lf 1204243) (lf 1035947767908483083) (lf 1204243) (lf 1204243)) (node (lf 105016045559963) (lf 1035930175722176552) (lf 105016045559963) (lf 105016045559963)) (node (lf 14967070879) (lf 1117021363334217792) (lf 14967070879) (lf 14967070879)) (node (lf 3195211) (lf 7010456384819777716246) (lf 3195211) (lf 3195211))) (node (node (lf 2214846487) (lf 116553870114840) (lf 2214846487) (lf 2214846487)) (node (lf 5033730115) (lf 1008911881190768704) (lf 5033730115) (lf 5033730115)) (node (lf 1071984270166999206) (lf 9150621011627589025888) (lf 1071984270166999206) (lf 1071984270166999206)) (node (lf 102258473893899) (lf 7674737338654227218470) (lf 102258473893899) (lf 102258473893899))) (node (node (lf 88858040197222780681601030) (lf 1117019159478976536) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 114912724082885) (lf 15704064052) (lf 114912724082885) (lf 114912724082885)) (node (lf 134155586912434) (lf 765696608175472666) (lf 134155586912434) (lf 134155586912434)) (lf 126453166161960))) (node (node (node (lf 614411) (lf 128655343837242) (lf 614411) (lf 614411)) (node (lf 3959873587) (lf 128657088217116) (lf 3959873587) (lf 3959873587)) (node (lf 14966907031) (lf 1116994970222919738) (lf 14966907031) (lf 14966907031)) (node (lf 3162407) (lf 6272586616372495335436) (lf 3162407) (lf 3162407))) (node (node (lf 46732801122323) (lf 1117019159478976523) (lf 46732801122323) (lf 46732801122323)) (node (lf 35738356244535) (lf 15302492200) (lf 35738356244535) (lf 35738356244535)) (node (lf 15101305041) (lf 128657490919496) (lf 15101305041) (lf 15101305041)) (node (lf 3440987) (lf 7674593216869081333786) (lf 3440987) (lf 3440987))) (node (node (lf 14966579351) (lf 864793387331960856) (lf 14966579351) (lf 14966579351)) (node (lf 46734143692867) (lf 128657088938068) (lf 46734143692867) (lf 46734143692867)) (node (lf 136355080093924) (lf 1103509461987557396) (lf 136355080093924) (lf 136355080093924)) (node (lf 136347495104523) (lf 1044943977549987910) (lf 136347495104523) (lf 136347495104523))) (node (node (lf 1333122667527872550) (lf 11543314460) (lf 1333122667527872550) (lf 1333122667527872550)) (node (lf 5302214727) (lf 1035947767908483124) (lf 5302214727) (lf 5302214727)) (node (lf 1153058410180968632) (lf 1044923083607834656) (lf 1153058410180968632) (lf 1153058410180968632)) (lf 123156846174304)))) (node (node (node (node (lf 1138823) (lf 116557561364532) (lf 1138823) (lf 1138823)) (node (lf 103915460059301) (lf 837769590141796380) (lf 103915460059301) (lf 103915460059301)) (node (lf 6510223433) (lf 8043645207327418089526) (lf 6510223433) (lf 6510223433)) (node (lf 17248821441) (lf 891806193835098154) (lf 17248821441) (lf 17248821441))) (node (node (lf 1302667) (lf 15301410827) (lf 1302667) (lf 1302667)) (node (lf 11437512780695877238806) (lf 119858310889512) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 120410684874907) (lf 1117021362931564602) (lf 120410684874907) (lf 120410684874907)) (node (lf 3359035) (lf 5903651739295679725588) (lf 3359035) (lf 3359035))) (node (node (lf 12282159251) (lf 3489988632) (lf 12282159251) (lf 12282159251)) (node (lf 1581121) (lf 13691617332) (lf 1581121) (lf 1581121)) (node (lf 8634112179769926238370) (lf 1117015866581385312) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3506547) (lf 1044936279357980704) (lf 3506547) (lf 3506547))) (node (node (lf 2617548835) (lf 15301410840) (lf 2617548835) (lf 2617548835)) (node (lf 12027736546106405347334) (lf 1035927976698888244) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 131407411994799) (lf 675621317093015572) (lf 131407411994799) (lf 131407411994799)) (lf 116557561364508))) (node (node (node (lf 4630683653) (lf 100064618414134) (lf 4630683653) (lf 4630683653)) (node (lf 4228243499) (lf 128655343173660) (lf 4228243499) (lf 4228243499)) (node (lf 14295916691) (lf 8043735279319965663286) (lf 14295916691) (lf 14295916691)) (node (lf 3326221) (lf 936856483760046148) (lf 3326221) (lf 3326221))) (node (node (lf 5436219409) (lf 981901276328181844) (lf 5436219409) (lf 5436219409)) (node (lf 136352328261814) (lf 100060390408232) (lf 136352328261814) (lf 136352328261814)) (node (lf 12913153249393756454942) (lf 1026937276158607424) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3547567) (lf 828753600833699860) (lf 3547567) (lf 3547567))) (node (node (lf 981886983751221386) (lf 13691617304) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 106115557105825) (lf 1116992774689718326) (lf 106115557105825) (lf 106115557105825)) (node (lf 108203214782563847118569510) (lf 1117018066141511764) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 123154362793995) (lf 7305703377987562766374) (lf 123154362793995) (lf 123154362793995))) (node (node (lf 29139809902597) (lf 1008926169741606936) (lf 29139809902597) (lf 29139809902597)) (node (lf 129206509478091) (lf 981890277923356724) (lf 129206509478091) (lf 129206509478091)) (node (lf 974931) (lf 720658412878430230) (lf 974931) (lf 974931)) (lf 9060122664))) (node (node (node (lf 1122439) (lf 1116992771199516683) (lf 1122439) (lf 1122439)) (node (lf 4362477609) (lf 126450682888220) (lf 4362477609) (lf 4362477609)) (node (lf 14295802005) (lf 8043645209526441345082) (lf 14295802005) (lf 14295802005)) (node (lf 3293467) (lf 6124985642184786214924) (lf 3293467) (lf 3293467))) (node (node (lf 10134659219) (lf 1035951068658057312) (lf 10134659219) (lf 10134659219)) (node (lf 105015911211163) (lf 1008911876090232872) (lf 105015911211163) (lf 105015911211163)) (node (lf 1826975) (lf 126457528238152) (lf 1826975) (lf 1826975)) (node (lf 3178833) (lf 1044936278686892054) (lf 3178833) (lf 3178833))) (node (node (lf 4228112411) (lf 126450682724376) (lf 4228112411) (lf 4228112411)) (node (lf 6644359235) (lf 116559775957064) (lf 6644359235) (lf 6644359235)) (node (lf 1908841) (lf 1117021365884354662) (lf 1908841) (lf 1908841)) (node (lf 9060286488) (lf 8781587019075087368230) (lf 9060286488) (lf 9060286488))) (node (node (lf 819750800901554310) (lf 105557411561500) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 121509793849485) (lf 15302492212) (lf 121509793849485) (lf 121509793849485)) (node (lf 8121147495) (lf 936833394015862810) (lf 8121147495) (lf 8121147495)) (lf 11543150603))) (node (node (node (lf 1663115) (lf 112163071459339) (lf 1663115) (lf 1663115)) (node (lf 12282388643) (lf 1035947767908483100) (lf 12282388643) (lf 12282388643)) (node (lf 2040033) (lf 1117004870257147962) (lf 2040033) (lf 2040033)) (node (lf 3457321) (lf 7674539165976971395084) (lf 3457321) (lf 3457321))) (node (node (lf 29139004465157) (lf 2684583960) (lf 29139004465157) (lf 29139004465157)) (node (lf 96111964126363120197550110) (lf 1008922871206674472) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 15101206689) (lf 128657893621832) (lf 15101206689) (lf 15101206689)) (node (lf 3211615) (lf 936849887898239002) (lf 3211615) (lf 3211615))) (node (node (lf 53328528793625) (lf 981886979388424216) (lf 53328528793625) (lf 53328528793625)) (node (lf 125908377182403) (lf 1117012565899018330) (lf 125908377182403) (lf 125908377182403)) (node (lf 16644907238) (lf 1103509463061299236) (lf 16644907238) (lf 16644907238)) (node (lf 11543863324) (lf 1044957171689521246) (lf 11543863324) (lf 11543863324))) (node (node (lf 1342097980609806346) (lf 123156845821980) (lf 1342097980609806346) (lf 1342097980609806346)) (node (lf 7449731143) (lf 1035951066443415604) (lf 7449731143) (lf 7449731143)) (node (lf 2007261) (lf 101166076723236) (lf 2007261) (lf 2007261)) (lf 15704883211))))))
set_option maxRecDepth 524288 in
private def p29778 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xe7602e839c873701741cd43b780ee0eda1ccc05d07310e8602e83a0873f01741cf41d980b6076208cc05902310ee603b83b8810701c4041408780e2021a1ddc07707751a6e394869a8ccb1cd433246758e4219d2320c7310c81188639886208d7f1cc436a46bd8d7e1af2354c6bf0d511a5635f86948cd71afc33546598d7e1962385c70d0e151be638686f88ddf1c3437746d38e1a1b4a334c70d0cd11c4638c87128da31c6436846298e6e18a2382c7370e211ac635887048dcb1ac437247018e2a1c02338c7150ce1188e39986228b931c7c2e446298e361722009c6290025189e31380128c47188c00946218c42004a843c155210d3f9603e8fe49fc301f47f04fe380fa3f8a7ecc5d91fb13f3e0278fce9fab01f47ea4fad81a23eb21e6c07f079914ae2ed852a83bf018c0ef43cf80fe0f3a1e9c07f07a5079e03181e683c7018c0f141e180c607820f2c06303c9086603e8218842301f4108421380fa084a10ac07d04293e6e03e8f9a842f01f410b43a780ca0e9a091c061024501b602f806c812301e4048408f80f2023a294c5db0a5114be2ed852e8a5b176c29644638bba118a2fbc5d90bed3e5e03d8f96827701ec09d413980f604e209fc07b027d3e3e0318f8ea113186430240df80c2037a843c07301b6050c09750858a3600ca841c3e308592ed681f8bb4a10308e405d832104c141fe02080c11f49080603a8200a0fb05b42798194a0f70bbc173507981a210b21a8c5fb0c060d2a1a4c3510bfa0d2236ec6b10db93e9e0228fa6a0ef036409281188c8f031413640938c8e024a83ac0451f6141ce0699071880a02c2810d021010941be1ad83baa0db1b2436bc7330dad41ae03e824701610f4603f83d0a0d3033c0ca43d580fe0f52833c063049202c2831c15f00e6418a832c09d015e09aa831c0dd052e0472830c09d04d919263248092a0bf117c241505d813202ac13546418c82024a38ec7350e3a1722381c4ff08611abe38a86ae8c87004c04986430c451a163818684a03701f480d505b815e10c2361c7210d8541660d4822ca0af0d3c16346cf8d621b3a82ac32f04d940868108092a0a7012c11090518352071a827d043064d413619782b883fb0b2c0fe504b80ea07f2350c7350d4140f6062903ca09317d416350478dca1ac431f463d8d0a1c0c31e5045849209b2821c7270d6d410681f896117de03ec50d503fa07e03e407e8a76a07f26ec0818918a07b088c135467f8e3219fa807c437201d18be31786eea07710cc27346f58e6a1bd2800c25f06451a7e800869e8e4f1ca439346e98e6a1ba281cc275051918ce19186330d3d40de13a828aa06b09d42f4c2cf0d3e1cdc39185e8a067101c058501f8182407a80bc099013e405a818c06102ea0aa409146818e621a02817c04500d519ee390867a8237016408d411d80b20472816cffb059d40ae39b869ea053034427f819aa04f0a2c812d0050bd118de3998636a04719e4341c7330d05407602d901ca04319043988634a03f01e4020808e8c8b191404946cb8e421b2a80ec1a303b1193e0228fa48c4b1c84327411d81261914312864f0239192e398864a837f06fc593465d8e2a197233bc7310ced196e399865aa03706a410c46438e66190a09ec07b0279406604986450c4a193c08d40df81be048a7dbc1450efd074603f8fb68393072400d81d08d0f098404986870e62190280bc049011d40560318255034e077a38bc45f021918b63168716a027007401881c69fb7011c033414180f6050234ec41f0ada3f6a318c6310d393fee7fd869ea02306c40d985d6a01f113c37785eb0c5f18bc396500d8306139a805c5df0ace179a804c12b0299401e25c841f09c93fb67f6869ea00b1c94346c7350d1918ae393862b0d6e0c8a359cfb9006518ce31986b2a007062419250018c661acc1924fff8d661a5e39b86969ffb061c192468f8d1e0c9431586b69ff71cdc3454ff984e6075414d4ff78cce1bae39486ea8de71bcc39b86629feb03b42eb46578c5e195a7f9c6f90e1a1a9a7f8c7370de53fbe3798fed8e6e1c8a7f5c2e505ce0a0c1094fe98cce3f9e394868e9fcb06dc12982129fc709441084fe1849e084a7efc4b507020f9a7eec4af078a0f9a7edc5e709ca10ce39387290e1110a6214809d08653f6630b85f69faf0064017838a9fab06a410f82109fa70c1c1724fd18bf6180c2588fd080d7017c0354fd1832e06540b5834a9f9f038c083450386d2140a7e6c07f08120da41ea4fcb81be041a690cd250ac234827e4c107005a07327e3c2ef05d13f1630d8fc385e218127e0c09d015a0652328c7150ca13efe1d38fbd8a86175a7ddc0a3015200ca7dcc1ab035a175a7dbc40b07a93ed62fa84829f6712cc1f54fb181923e9237ec7310df93ebe25983ee833b025c0528198832f067404c819698cf2d6c1778c669f5b13d47d5c40508613ea613680ab03313e9e02f80cb00d13e9602f80689f47033c1a0826c8d8f108c36387310dbd140e03f8409079913ee28184fb0c093e860b68193032a187c27686049f3b01fc1b18f9c9f3f01941b083a68807017c20183a680cf017c06680669f3b0f5c20083cc9f3706bc1084f99896618127cbc0ef02753e562b985ec9f2717842f5443f887a10fc0194f9184ee0bdc1664f8f835e093c0f341f183aa07c27c6c41f1a3d) (ReplayFast.packedGroup 6 0x462e4698ea18306368a74ec27700f61d4c3b5828d02561a2c74e8ea120560a5c16751898306049a8c3c44f230b0a348c1c6950de1460621d84a6a2ff005c01481c6a2fb429c47e517b80f201f411751798c3618428bbc26d045515062a085d6a2eb438c1174ee588da1842751c07900fa01ec73b8ee502923a8a8b9c22d22e3028404a826ca2df14342eb48b9802e00a40e648b180fe01f445c90a7116145b603f807b22a945ae17a8610a2c717848b151698d421a628b3c5e104ee458a8b2c07900f63b9c73c81491d49458e14e85eb0c6318c4397516188620faa8afc441094d4576013809f024518be317844ea2b7040c4074e7f8292050c73f51598142025413551578c060d4a8aac44109aa12a28a9c24f035e07828a8c1b5036e175a8a7c1a703c1453602d819f0c41452e1fd835b0a720e828a4c3cf07aa12bc4645147816e02ec6c8514582e20b7c09c5143819e45060b580b0a27f033c0b680b0a27b091c10d913b8352084289cc16b04960cd418e51379d2e00dc7675135886e123a899d131016201ec17450ed882218321b6c46b06da18342a683a68c7b013c0864241810618f4825401184960c72003c3fb048202e404186350d021afc1db83b9000e0044876812d209544c603e8251016144be35a8324a033016480c512d80a600ca895c1a1209544a630c860ca24f145c2eb512584ca0bc4045822ca24702bc04e81e100363e921c8c409072144860b882df04a20c72137c47b071509a6137809b04d1447e7f386b6a23b0c1413e82e28223038409c410b82220064085511b8cca1c1a7eac2531fa90e461b483a687130e2400e8390a23301341ee911786c60e2a889c43b08c544461c08462a1fb1744295852900a60d941c548f7870214b2479c6a31fce40e2474c20b1f8d238637586a291af143c2c5488b895e0f14250482d8a2600ca3fdc07300ee43bc21b86f70dd6113a3d6c82d0c36222c30c88e10ff61a9c33487ac9167445414648578a26144401947fb90ae1fec26a88d68ff720b442b86070bf201cc03a91110ff623a4479850f0bae1634138820b21f9215e459872510ad22ce416861911c2186c44586650f5921ce1e1803290af22cc46b9111105a185c47b85fd0bf23e4c42b91130bae445c43983130c2a0b8c2c288f2a22f01cc03a82d3222b17042f5511380e601d4138827d21f94446416861911c2186c445807300ee10d424986fb0cd61eb687987ac916723cc220882d0bf612841e288b2a1ef10ec25048c98882128a416c8b311921bec354882d11c212cc3fd88e921ee443e2ed8604a1ef01cc03a82ef21ed44361778604a20f410c192510384b216a2464c82d11c2440c46488d7220e22ca885c10302a1442612c8610a20f20b447084c90ff623a447985db078a181425282ef219205c430848c9905a2384039807721de11ec464510380e601dc25584b1220d20b60398077220620b435386f9221120b63d6910300e601dc416888b21e6198c7f89109916612bc25a910791ae43bc46450fb85ea0c92416d10300e601dc87d8611097220b43318ff10922235c25788b2905b01cc0388151105a040c46484b51165440e474910310e61eb403980750bb61fec7e2882d111609d487982d3220b40ac331510391d2176c30282ef0ff54406105858ca1ff1be424850fd85a621ca87dc07300ea0bd4168830710e543e610582e2a1ef21cc41690f584ea0b4a879c07300e243c60c3814ea1df10dc24950ed80ee0fec32050eb80f2030c05850e9850e439e00c81c69e0712bc2534ee1809a0242181c2cb06053b661e883d506c63eba76bc04f0399058676b815d02c13b5e76c8ed702ca3c0a76cc16302be059c76c416182c2057c770507182da0344838464b806e016405a90e50e1a192c31a50e58292020a190c23906420bfa871c5db0399438628a858aa1bf02dc01d8728a1bb12ac259813b00320242020c0410121436e12684070b51134e26990d98882128286bc16f01ce04e224dc49b1f2d435606590d3808e3e92868c4391f71433e23484a08233058c14b8118a19b110425584c50941432e0b48138a19304e409e80ef0941421628e9084a18f15342eb50c58a3e175a1b5c36d06d6175a1a3c36707150cfe1a3833f0c09430e21b848ca18319ec0eb50bf819601b285ec0d304d942ee1fa8640a173092c323433b8676181285bc619099a184285acfff06451cde0658736a167143c29450b1849a09aa857c61b0c1d42b625a8604a15716440d6850f039919c6125817920e5189e0c686710c4d42a628a8590a14f143c2c850a584ea0b32851c28b0d1a1ad419150a19f72073284fc0c3032542762fa8580844f089c302433386660b1a84dc5310afd42661998604a12f0d841c5509580620e32849c5d90c09424633e86cf0739423e2778430a11b024c380c7010981422e2088f9ea0ef0c7412c860ca0df0d541cd46df8dbe108a831c527071d40d607285d6a043189408d4fc981a206527dfc6bd06490d9e1b383650bad3ea630c84cd0c191cde0218fa48e6b034421547338bea15fa398c6830d551ca603890208e43178481a471f80ca3efa0fec07503f91c6e03b906e8e33090c8314715809e3f22389c0cf1f511c360ab907680d3019403446d5809e071a097c073025d075e02d81d6810b01c404241ff80ea07fa098c0730261)) (q (ReplayFast.packedGroup 6 0x473e2fa805f014a025c010801503361db444e919b07521c5c71551af814a1efc04b819b0fa217d402f91a31bd11f463df87d50fa211f48d751c780ca017c71683ad1c69470e032805f238546be05280970336019402f8021002a04348d7918d237204948e1cdb9075a36c28d7c021002a043405280970336468c449881301fa46ba8dcc06500c2017c6e883ad1b914636032805f1bee0eb46f747bf8f7e1f463ea91cf0ebd1efe3df85f5231a1f428d2c05f1c55389e032805f1b620ea46d7489d80be470a3e8c47d0f7e389c3ea85f50fa2009400a838f00ca017c7158e2d0752227208ac117022a190a3e8d1a5239a1f42713c7bf0bea018c02f8e0a8f7f1efc3e5c2bb10ed1efe30e87d500be008400a91d10bee474c1d68e270f7e11f408691b90f95389e03091d300be0eb46e883a91c82018c70c8025002a008c8e3919f039a0e3c702845f03d236e47138125068237da8e3c05f23a60eb403191c71c31474e032805f1c9215c402f8065004200543df847d021a1f2c07e8db0a3a320fc031805f0042005423e88931026043407e8da70f8a0754450919f1139473e20f876ca39b107c3e250a384e6428a8e5c68d0d6a472612f8326a34b15d48d291c7883e471a8d2c5752349471e42681d511bd470e8e18dab00c2017c8e2c1251b89470e02f8de8a38337340928db4a37f008400a810ca37b029404b81949b9f018402f8dcf1bea04946db51bb83d2389a8d4c68d0519468e44c875f031221ea384cfe70e111f568d185f52352463c3e2806500c6017c01280151c8a394c70a83ab0a6e38fc23e87d5233e0e3a8dcc0fd1b7146de29b8da6a353468c2fa80a9012e10c4032806300be005401191a9039a467c7228e531c2a14dc2b888a0a36b37940f68de6a367029c04b826ca3630bb41a747518f021d428d7c05f1b4546b68c19038a35709f415c51a980be46a4701806300be07ac70a51a980be394a8d3cdff03d238828d2c83f03aa22828d1c0a9012e017c8d0c4311c61467e0328063233b14342ac519b80ca017c7165193802a008c0e6518f8152025c218518d80c6018418482b6a2eb18048ba432182b20c827ddc219042609f436cc2ef05c91b0e023806a8cbf1b0c36c465d9f760e9a31dc411074d164e28a859284830f74097c3630799003680881de80030b2c31d812f00020034120463b8cbe1974342863b03fa000c0414241846a09028bec44306e2175a269c4af077a134a8b6c387009e14b28b0d1070bd944760c884270a09445e206858306e20f3a40dc2ed22391e6e3cd881b122a03f4539481b81f2040c4db479b92ba285c07d8bea8ea31d0c3b181030ea11e0640d878101fa1e6a40dc0fb01f2206a855c6f3029d42a61768604a127177c2f34fd58872175a7c0c61f1f853d3e021806a9d0316fc2e0918691eb0c248bc48bf888212841c8847890bb143c8538fd50b1521661e283ec90ab14ac2948053222d20be28782050b191f6603f807d215107c63a782f103e201fc03c801700fa08bc85587d883e307c442a807f00fa46320f8c07f00fa20bc0f890a711e920be3aa874f014200a40ef82f1012a01e403e81d5045e193c70541f18eaa07c4404c57b10ed07c645f88510e9e0bc403f807900fa21742bc90a7045a08bc12d81bb11fa21642f387250e561a3433f9037101220bc0f887c090bb01fc03e8e8110ba23d403f807d214e23aa42ec8bf014200a40ef8755014601fc03e8f4f10ba16a4853885490bb028401481df1e9e3e0403f807d0b2a163c42e4f4f83aa3d3a752c8f90aca1f7245fc07f00fa22fc2b78e818fa6429c3ec48bf8eaa157c43b889780fe01f48be88f090ef18742fb485190ee01fc00b807d005221440e648779d021d3a428d0a710ed1f9e25c84e88e9f1f9c428847f0e9e2012428c74f100a11f43bf87550146027c04a8027002e45b40ca810922ca04ac46988bf0ed6225c0c180fb0862107c75b48018c3a424a3fbc02903bd1fbe051809500fe01e48b047e380fe01f485380790056005c8c945c98b921bbc2264759a31e40e23a7c7e30e9e1fbc13b85e10eb11fce7588ea5028a39923f5c4ab10a11d6603f807d0bd61c943f587590e3a141c2c888008eb301fc03d8435086e3c0c3f9474f8eaa1d643f9877f025611ec3bf874f013e025403d87f7032a060c77351998e4a465e34690388eab1d54161519585ea42da8c9c38f07d94646146918f8d2a1cbc2f5518da14e21728c5c2f1230301e400b807d005207341174ea380f201f41164e9d84e603e41464e8185e245ea436c273051921662f085df10b1214603f807b09921292425c07d1d46212c0a281471d59212e751807900fa39840a18e80908f15bc2f3483b81fa0a3440fd18322b91e8e07e915c8eab11f43aa475980fe01ec25691808eab1d9c3ac883b0eaa1e24404884704ea0a3434986570dde113c03f8437109643348c488508ecf1e8c40f875302061d9a40fc0fb01f2207a3d1c7470f0a03f43cf47598eb2009c00b8107013e02543cf87a308fe06523d1c767012a005c7d28da3030611fc46047598eb21e3c3c28277051a1a4c377844f086e45b43d147599d3a203c139828d0d26195c377875900fe4334436915d886e113a3acc759231221ba74ec027002e041c050802903be02547d2915d013e01ec8b68e9d08fe06548c5812b1b41) (ReplayFast.packedGroup 6 0x213415b860b1c6e0ad429c85d30aba237a14bc05f1c6601846e280631c16019414b84211c5104660c6805f0126046c71883a91c56471c0cd80611b8a03640318e0b00ca0464714870d1c6613cc20f84218c1638dc29c88df11ba15720c6c05f023638c404983f3033601846e280d91bd21ce40ab80bd083e408402f80611b8a055c0318e0b00ae00843378645031a090c11e81431c521b5470e411b80be01846e2811b0ca6476c6f48157231e138427784211c65046e8ed805f033601846e280d91bd2055c08d473f8152025c841441b804a00541f2841a8e77055c06c811a8e1b059408d46b1a08617b232dc0a5012e00540c98195011e13e47c04651814a025c27c85010e1912fe05280970325106e22d838a8833107c3d2411d883e0472112c0a5012e008400a909b011d04760a487a48127019402f819b014e025c6b48e2d023a37bc04984191c8a13dc20d80b5017636647118d9f0676089220dc4f709c2017c03280611b9204946b4865b1b3d1066270805f00ca01846e4815701b2049408d86250cde194c3588d69014a025c01080bd031a196c0a481431b32376c09d90dd090a18142788e4707ea12fa049c05f00ca01846e4819b1c5a04746f7815701b2049408d86250cde463c72280bd083e06340a48d99017a017c03280611b92055c06c8125023619440318e11012e015c00a808f0832387c10e841f0836388c39f82370125106605e805f00ca01846e4815701b2049408d86250cde193434180631c2202940108075047a068c80c904b08320b240c681390286376a38cc149016a020a08ec06500be01846e480d900c6019402f8e1100c237240528097004241f40c981951c8e0d0419884ff02ca388c71c8e45046e02fc14b83f50e3204746ed873b235604e28d0c025002a12c48d35087814a025c386c6050cdb0cf40c9465b80be01940308dc902ae03640318e11014e029402b91a1031a19bc33686250cb61c3408c82931c720ca418e82c905ae421c6ed51a180ca017c0a48d99014a025c032805f004200540a191a1011d46ce00a8023044e071a846c529052b1744231419b8152025c0cd84310529389e241835f896a10e42314295852a0d7a6d9c06500be36be6f68df3075237ba6b5c7171c820ea4729468780e2015c11b80b70d0d0d7e1af8d6a8c9347640388237016e19220cdc05f03360d7c6d546d5a28a3762210c05f00ca38b41fe91d88337066c032805f0daa10846d84d9f89fa181236ac2950daa008400a84f7096204246b54d6180c2017c6e383a91b991c5e1d691d28dab0a546b087170c0a13f436a8d6b80be389c6da4d6180be008400a85dd021a358238bc71700be0eac1af8dae8e2f017c6b587170c06180400a80230bea071c7c082c69ad735ac2fa90629ad7017c38bc6d51b711c062868528884312e4032806108f2115c8df4295802a009414a838b08aa066c25c806500c211e214ac021002a1c5c14a42998e021b3214ac19b052a475c2108d6b09c20ff402f8db51b3e0f8c27f8d8b1b4602d414c4d6b884235aa1a1d1b306770d0c19d4d6b80be35aa210c19b052a0ff48eb805f075a36e48ef8381084213847da442180be367c21082989b3f01c403b8d8b07ba36ca14cc05f053201846cf816500ae42328efc29523ae0eb402f909d1b7147760cf81d691cb019403085d108f10a5647282948da71b4c1d851db89fe463a8ebc05f23ae117c6d551d780be475a8ecc6b10981475e8df8daaa3ab175423c51c38bce4014146512b847a44aa80ec23d2039469e259838aa343376c84dc2ef02710e5e11b819f0e5202141cb86390cf6076282fc31d1c714156812886c9b77166c3074db7804a00542ee85db071d239622f91be8dab11ec8df419b83360d7e0108015020d0d76392868d10d9066e0cd829580ca017c6d8419b8336091623f87be8337017c6db86d508ca133402f8dab11ca463c6da91c307e60eb414a819b21361cfc12288de8337029404b805f017a02fc6d18da90682066a14ac06100be367c052809702c6055c6d691a71b45091602f8dab0532018c6d380611b3e358402b8245052a36ec13885408533017c0318da7014e025c12182371b5a41546d442958c8a1b2c1d0800f06be0d7408e829920bd091629c82450c8a1b2c1d0800f06be0d7408e8299052a417e2f386290e45237629088dc8dab017c270841f0daa35ae8c78db480131b3436586510c8a002408d46d589c2107c054809700ca017c36a84311c8907d6348867f03e91b5682f841f23421efc054809700be008401184311ad6380c31e845d0daa3f1416351d3875638fa8d0c0a9012e017c20f91a08e931d247ca8774a0bf02a404b843120bd4746286852aa37746ec70c51cf8bda0ecc369c6d30e59417e02f841f03761efc82f8e3f0756394c831c5810afe14342964ee98d1a0a42742c025002a418a111c5272325072e2938223039539ee73d8ee9028e3a1273dc149028639ea8e6c439096a44428d7c3c50b1508961128266a34f0cc40cd519b814a008409d51998e4a1a341454dd3a33217b26c7c7d51b46362c0a28da08fab1f546c881471ba51f560a481431b1d1f4605280970336227239ec05f00e201dc39e8d9707ba38ba3dfc7d50f7e1f442fa91af239e11f48cd80a7012e018c02f8025002a0ea47058e2b071e4734293826d234d))) (q (q (ReplayFast.packedGroup 6 0x186430842978a1a1552130c5610ade2bb2112c0cb04d9088e5e98ce9020629720e0cdf71b3a37443258db8833b0674683856f15d506762b8856d162501060608040833710ec251418d82e6044208ec5d706ce046e28c8032822f0d5c1dd40d985da0ba2054c5470c7502962c39148812706bc7f04057819201b201ec0e72061009628d83c30b15008e10582288043172c2e8901104920782009c06100be004c0118093004a008401e8d631b7e476c0ce8d611b9a46e406c8fb4807b066c009806100be00f46c68149004a02a404b84190862373201ec05f002601846b180250046024c8c78d611b9a106c1a185b91b8500860128013012602a404b802106ea10c46b04021804a46f4030805f0026024c0cd80a9012e36fc6e380211b9a10ac39f83d71b1a372c01b83f706b61c6431a86bf076d008602f801300c2066c20f80211b1a08946de81430f49008608e819a802b12d423140138026066c011809301e6017c00a812500ae0084052841709fe13f427784f71aca37b40c688e50756379c08d803d0b0246cc296403d80be13fc01e40a58336004c00a8125004201940308db309e60cfc0cd80230026005409280210ca236ca01ec03d1b21015e02f85f51ad6105c8ed811b075637b2010c0f30152029404b87bf090610e423184b5032a10ac6d940158026008c049819b004a005402b8482802b03cc052809700be008400a843908c612d425681950e8604ec04887d480af017c2fa918f1ad5009623d82608027008c0cd8375002600942af85f500ae04940e04057804600942fa855f00260dd4049819b022e015c0e0d1cf0ee9045e01180250446476c2fa855f00260dd4053806300be0ecc70a8e030da21cac7d185ed1c4a07a43ed4115886e113202bc5f501e602a404b806300be015c6f28df30e7e0a5c6c88de7006e451c01e848308560e0408b81c0807b017c0318de500ae13842778dcf02ca0ff432440258026024c0cd8115007a0094054809700be11ec8de84311be500960128015071e467c031805f02360e5429b8e1523b637921cac8c701fa20aa08dc05f1ca6476c6fb403d848a0dd401280150eea0e541c784830ec6046c01e4395822a004c23d876d0e9209be396870b09d5045608a819b024a09bc3a4872d0e16138424184550026019403084e5097211e2137c47d04c31d440cd4115833604943b6847f033604943b68025002a1dd423d838f022a046e2ef919f0ee504560cd81250eea11ec3b18375007b17ac39286e900ca01842668479086a1132009c19b004a00540098125083e1db4137819b007a0e043a8403d8336004c092841f0eda009400a847b071d004e6db819b004603cc02f811b002646f48c68d910bea106c1a184831bce02fc01e91cd022907068c98de2822b13c4011403d80be018c6f28237004a00541c685271bc600f40cf81e9038219cc33a86770d12075c1308293063e0b0206cc45b0c09004e08d80930046066c8d080130a0236dc8434013804a0054137805f231a004c01e86528027017c6c883dd1be20d6c03b80631bca36dc8c691a10bea0d0c6f38237017e0fcc20b80d900ae16047ef85271bc6067c0f480130c46045433c81d68237066c049802302360e5c1ca8381237a13c68c685f50b0246321cac397004a066c04980230236116c01b80d9002a0e3423e8394833b0d140ce439580e236dc031805f237a37948c6852702c6378c6f3819f046e07a40e086730cee45341ca81d8872f066c049802308f6046a0b1c33b058d045e0cf823703d202141cb8639022e430208dc0b9006e020420b8db700c6017c02b8025002a0e2c0b183db0cb619bc742866d1bca378c08d84f1068637d46f3816503d20e5a08dc3db0a0a13148cd8781023519b605280970cd919be6db8025002a0e2c32d80a5012e4634336c5010cda3e6232dc4830bea46f48c64163804a00541c58417014a025c7d98483032a17d48c6401387e636dc06c805f00ae37c46c8918d00ee0d6c20d8e850686378c6f3803d033e02fc11b801320321b3c0b28163229637d46f5860b1bf1194e1118de28843127409d433f8b9a11e214bc0a9014e025c2fa90bd0862160413584f70397176c7c0418d8152029c04b805f1aca42f421884f70675046e02f87d50e85046619384eb0e161aea011c05f00c23714011805f033603cc08c889d012646941d491db1c61008e08c819b01e6227405280970326046c18f805f0232066c079889d1ace476c71880231bfe024c1f980631c1646842798e330cb605946cb833f1c4207a434340238232066c07991c71d0a008c23d87d08047471c2938e8508b6017c6b3811b002a008c7c081ce823704640cd80f3237a227208cc0930336018402f80150046371406c811b1c620ea41f991c71c560a5c0b284211c42046401b803d1b2e072c6ff41198cde194c02f819b00c2371406c811b1c62024c1d48e2b0232193431b818d238e018c70580570daa3a146ff819f0c460d6c71783dd1b2e02e404246d5814a025c23d81948cdf017c0cd80611b8a036408d8e3101260fcc1d48e2b052e05942108e21031a359c0528097004a00541c5845b067e064a329c05f0126046c71883a90e7a38aa210c05f00c237140318e0b046e02fc39e9018852f063402f8093023638c41d48e2b238e018c705806500c238cc279841f052e) (ReplayFast.packedGroup 6 0x49262e981ab24914aae0b780e702454aa60b88140a1cf00b487352a786c600ca952caff03aa34d2951c25104310dbe1b783cc8d1f1a3c14544898d421c7424482cea54309540f0529f881e0e9a3e2c013250e1f1294ed28f0bad4a1e9438dfea53703ac2eb5299875a38b294bc4651f714a56287859120a214aa947c27f251d4a4e23485d6a50f4a1c7105291880e10aa947c28100654a36202842aa517004c3e2528984ae0782943c1e91c154a1607e85df201d4a0e22282810bad4a062ea82b0a4ff0a1c1b3527d80a2043281ac0e3206949d693a8e20a4f7110c1b94c4f84ea09cc60a4ac5989e159456252799ace13a293bc12108f149d60f68e0a97672ecc55481d5171d49ce09482dd24621242938c447079d49be18990b6a41f0c1c85b504b862a483c1714427884e109405843d187a2412a08dc5d70a2e046a936c37b08c549ae2e3848ea4d3411c21152678ba61552932c4dd0c19460e8c18450a47f48fc3454fd384e63f4a931c1890231498632c870ea4bf1a3432a525d83aa14f292dc6170d0e49662098610a4af12e487d8610a4ab11f45e652538312251a928c0490219493e12b800ca49b09cc41d524b81fa4612924c52900a6071a329c50d0ca5491e12990aea48b165417a8686a487097c5a843d188160f42920c4430bad48fe7f8848e99b3107c66c523d84be2a7a91dc59523fd48e615e8fd8a46f0dd408a519b84e2466a7f5c3071fd548d622085d68d83095c0ef46218c421b041bc5233891e48c625c8610a45f0c14324522d803600c41c5522b8bb645ba622c5e10bbe3112914c2730bc20a6a913cd4b086e34e23afc0130ebd489690a82e2a447107c5e55221881610348ff521f8ada15bc556521d8ada2f5a90dc61b0c09486617282e700fa485290bc07b00fa0b9a90ac283050a00ca7f5c2e700fa3faa825cfcd07a2412c23c5213860e0d32860d0c107d948461f680c708613fae30d83071fd60b9c907c2530c1d1b5617186d50bad48361b183cea41715b42f647638ec6123a7f0c4350b8e3f82904c2710515481e289850d0cb93f867f08462a40b3ee40e3520384fa0c4c172520184fa0c4c17151ff8c2e18328b5c5fb22d547f66e685eca3f7061c27351f9967a3a744a451f7830605328fac5190bad47ce1c183ee9b3b061c6ce51f18ba60b8a8f7c27d0e8519b613980f90cda05428f6c4ad087647ae029804f08c547a62ec827d0bad18ae31585e6a3cf09f417551e581fa113a8f1c1df0ab14786029838ea3bf03f470a51db805a084a8c2d18508a5476615d82b08e0b1c1439151d783760dd43f151d386860b5c3084b9f8bbe2e7a673cce70ae62bfa416c52f0a560e1441651cf893e175a8e3c0fd1215450e8a18f92a37b02040a951b98de2196409351b384e60a2a8d5c2ed1001469e176827d060a0b928d2c1031c29468602580909c2b3a0470a519f86e2147a8cdc1bb0515464e20083cea31f0c4c308518d8ec611428bcc27d224d45361b48409079d3fbe7f790eea2973f1c17181710275450e1399198a20b4414339511f880210c288dd039051a09cc60b50e5830e06044e450dda00a17b2860c3d508020fba42cc8591499426e0c38918a1270bc44005087830e107c275508385ee358a83ec6170c21229e00988a690f7004c43d48a580262292827d0630a5d412e0568122a087091c10c5021805e00740864fe5a06e460c2264fe181e60a327e9c0fd05193efe82785ea9f6b03f48074fa386e20f527cdc3130c293ba630d860c9d0b10341298e849d9b0dc41b185289d0b086401883d49c7315848494e2986ea14a270ec16f01ce04ea70ac5eb0edb1c9434686e90ed9380e0dd8df986ea14b26fac0d1086137c68cc85ec9bd70c1c8bc4de58e4e17b26f1c40d22fa0f5214bc575052d1c062ba87009b9f17d46f44dcd9dd21c926d9c1031b65372e01982851b9311142eb4dc781ce11e26e2c445023e11e26dfc10301fa24226dec5d1023e03c26dbc11f088a03c26d9c18710da367e88f83269b3b0c9c82185e69b333f9c37b4d9781f6403a6c8c01d039905a60b4834e9b1b13ac219c4330bd935ae87a8ffb206d35a638586bd09d6359e2dc83269acb3efc378435d86ba3e4a6b1d1071f2535861c288e5838a14b246fc169016123767f3886c918f06ec148489d81fa040c48948138026204a449c253203608c242cc183132121367658eb109c63b32415c1030fc51e5600987948fc7114c3edd18305211f4600988928f7f061c0a647a5830e13ac88d814c8f0306bc12782188ee7026c04c8219005a04e23b6c44f0ec7171c146400184720002052c40d01490c0e05d90e4847f08fc1814039807202123a4c4af10b11d0e2ee8fd4810702e4041473f8496450a0fec23f03f91cf61fb871a822f0fc408b442182e6108238cc0370e311ce625987e280d3032c034470d85da3f4a280c61b0a0100862a28020893705cc24d46d58b0a3f92343c6170c1d19de1278f9a8ceb0f441e7843b06c6118a339c07300ea43d2337c41304a602c2336cfe90519196e07982908ca715d423585548ca3069c0ef464984fa0ac2280c3090c1d13f612481e489ef00b400c81cc89e300b41759011088204ea22ac1a703c5106e1e690a68833174c2ac44178a1e14aa1cec5d505690e5e1aa839c872b103412985870b510d0e26a88c8867f)) (q (ReplayFast.packedGroup 6 0x3762aa80d9014200a40f380dd0262386c29988ea81bb0374098c53711d50376050802903ce027c01380dd0246370206ec0a10052079c2618e170c1601f4703807b1baa3834165815d01ba04c4015801707760eac4788e0f08fa0e3a1ddc8a9108211f43b08815249a2252098c07f1c260d6c1fb807b1baa04c433086dd0775130e03d8dd502ba01fc709835b07ee122c26186ff0dae0eea3dec07d00f61ef23e9c07d00f641ea3dec2ed05cd00060a28000817f40ac97b40b7813e01e405b8d95228e02fc8148d9a816f02dc05c80b51c4a40a46f345558abe23bc133c5150aa903663e988f10abe3f6403c80a1012a005c03e80290abe03643e581cd1c0245dc13387bd03de388a06cc531014201f4014807b0abe077c2ac85d31c2203643aa4e11814200a40ef8e11002e4db403e8e1f03d6417c811901ca0bf01f470f81a300f6376c050809f225607f4164905e8fa74dbc2b287d2a6e31104254536f8fae028400b802903c238440f5936d839a38020fac1f5051d4dae018802f050d4cf6286933c852b12d41c0829511ed47ce01784471e064c5c25044c781160bbc1178231040e034c8f98032877b0ef426384a0a6d3143c017820b050a44048538fc7081a04dc1e6536780fa01fc85348e5870e23929b2c20b05de008c9b1c22f26c30314048535f8a26070c47b42e185c2175a9aec4d50c194d6e4a6896b020624128bac5cf0c0200a403e801700f24ad48ba874ea04b178481291b2a6b3176c2ec8580a6af176c02281cd035207243009355a0fe3e9c11653538416206a9a8c23703b14d3e1f18ee0a5af178496b534d94f203f450e534b8c7611e29a4c5150b194d1e47a913f0a014d1625a8800a4bb178c92e534382da37aa909c30724b641f434382ed0c36484a968c2e109361b52909d2d124254d0628a933f8b36163299ec24f0ab94cee0798dd2831b063425052f58bae157480892f48aab166c2aa53398b2a16f284ac01b21294bd612a82ad03bd4b064e48771047e176c28692f5135214a41be8385128a273495e8f3f0b364c2401992c1049d4cde2cd8500a66b03240ca46538ca647fa97ad2f50aea10e424152f58aea273c2af850d0bda1c9434685db0bae09c44d4895b1be24bd40dd88f713694bd644e828ca3774b04019513f882644fa803c59b23fd3d6626f861085cb05cc1724f3f8b36155a746c1d525e9381680386108be746ec70240039eae3d6479f80031d190cce2f98332a663069c76b46718bba12b4302465fa3fe19c434343b78c0608b21abc357076e197c1bc51cfa39e0ba2995c5e1108d108610582e705c6174c07684210b213a0e998932b1d0519e633c86370071039607080e509454cce2648deaa66305247415259a4b216a28adc25304313e0e2f181d521f118ce7c882f70c653d6e30d92cf0c213d567c18f550a663d6a7c1c5370a6a3e0a753cea71cd521a68ad88689d6700747d24ea79d6605147534e839d06050c73c532b828e3b9a589d32f26562c4a997c56f0ac22c42996c04524094cae2b28d5a8fef1fdc0585329a1ce041a993d01103c14c9681a8106a6474544108532182e20b7c864531f835e15240f0531da2a23f8a98dc5e50b0110b604c80ad08594836200920ca62b006498a531984ee0b3a98bc1730271370e6e18da89cef01d40398e76839f14940e75315805e0e3293fc031005e49fa989c1251cc94c46066806ca61b14342ba852a849f06bc12781de81d74c340f280eb0156048a822c0cb20893f2e0218fca853f016402d829ea61f0f1478146db8956132425146d384ae079235fc4ad0685073e02981ce8d03145c1d1855887f7183426a83b988160f32100c6d30bcd001e02992a6800b3fcc247400384760fec003800500060edc0ff86850db5001e11d80bf07f6001c04286350d021afc100812b07714c3680881e2842b0fdc1ad8398836f085410881b70b154c2e073842086730ce41968604a613143c2c652fba5f61ad20cdc4ad03354c1e91884e6a60b0bd491853038a2a4402980cfe902994bfe05f8326a5fb161c1e752fb8d424bda97cc10310d94bde13a82cea5eb09dc14d503ba076402a979c44109aa11e2978c1251bed4bbe031806125db174c15a462984ea18a2317c62f0bcd43e613b82f70535226617790f886070c1c857423f8026226201bc0370605057e0af823e8e77049439d52138c36484a742c5871d09008e1778022807302dc01c51098c2e442295dc4ab257513c614184f0801301640044d9f9b3e40e2975c26504c602c2966c61909564b32974c1811fed4426884860ca5cf169c30750dba1b6184a972c10320714b8e0689032a5c316dc19352dfa0124b767f49038a5b7183c129904b05ce03b409d52d983224b3a96bd1070bcd4b5607c9190a5a70ef42504ff7886e03ec2278ff720114b461a5913f849a44fa967c30d061602c2966c4c90a09484e1769212a59708c4117826304314b262c686770ab94b1e03c807f07d94b1603d807f094d4b0e08f82b48e370fe4245871aa5834a3c6e452bf8baa0aca6e1c1251b854af628981c30a554aee26288c8a38b37a48e28daaa57340dc5a052b786fe10f423152b580f601f417452a780fe4a9a172c17905c9099e04a80a104cd4ace16382b0a5634a3c91a52af848e09342c652958a1e14ac94a92ad80a614a2041c03b0105) (ReplayFast.packedGroup 6 0x10440048e730002015c72d805f1b5a02c4119825704a6096472f8e611cce07b40d1800f0a62076433d86892101003e0aa8e7500d2398c0048e73001e368206ccfa522461f32007c0cd0805002e1238da48013055473a80091cd602a400e806a8013055473a90bf1cc623f49888e6f1b62015c72d80d91cae055c02c83f300124c4c361902f1cd239741d4800b0c8a1b2c70f8e230e66397a005c0750f8e39840f48e5f0a92454a004c0571cb6036472b93111cde36c485f8e6311fa0fcc0ab800911e2003a004d0bf1cc623f406c8e57262239bc1f980571cb6055c6d8800b11e200220aad0bf1cc64c4444a40d98cfa015c72d829902b639c423b8e6b01b2055473642999c1a11bc1fa86af1cc6435473486cd1cd60ea41aa8299073123ae206824d1b251abe7078dad1ade1abc7358e6500da048c035809d08ea0a9400e871e8d5f1abc47546cd80ae396c2718e0c8d5f0fcc47e8db107520d54732805d00ae396c7078dad024640c41498e6707321b3436586af0c8a0c8403989de9c470fcc1d4906e9c3f0fcc03686c300d6026c734801b07520d540f085310735386e287852c9c2f048c15292928e07034420387029bf7034c6fd4e139dd24482708c58722b5383e6c5801900d538362368e709c13086436c82129c0f153c2eb42eb8db2024c1754e018b0a175a6fec24d016209b420988f480d310446d6824d1b26005c03447338a6214dc3998e729bf70934819400980120e626d8c0bd1b61379e27184c09b5b36b46c54dc1a2a208626d8ce5b00ae362a6d6c09900d909ae1358e629b4b086c13546cf84ae10442d4467da62239ba201ceb308050e5e33e86cf072d36862dd8e6e87ff0ffc7374d9b8aa2175a6cac54b22460e9a6c9c05f019602c256fc159047219024efce59059204e2492c36722591ff62dd8e7281b323c405e805d07e201dc85f8e6311fa0364322815902b6399c73885b30ff923f61198235046e08ec7308e5f263e39d2478c3a911d71b0c73448a3835e069c45188b585e208ba451c1af034e411411548958b6639ba1ffc5bb1cc50e7e1ff839e90970f5c906415582ae055472b930b1cb11ff63058e748fef14e41aa83ff07411fce47992f68fbb10e49a547d79d061fca3eac4670bad1ea617787a88fa71f4c3ea89fb01fa27c23eac0f901f62c823e9c9411202040c49b47cf9d063ac23e6c01d074d1f2648f892b020623fa3e0c2c70565003e80c8009001e0e623d7ce351c1607ac6ff47a99f8e05c41714797922e29d407e8a188e8f49d471a455582e6125c09e41c189fe1cc40e0855503da37043258d928aab370c2aa8d950292245a398d1b51bed1b7692481c88cbb4c4426145f38cba17ca330c0f909fd197632e81890306277a32ecadf0302279a2f9c92f124a061c47f44ff9b5213fc6dc459381da04e227fc1ed1b4d130e2f984ff098637f427fc5f303de07ac70444c383da37ea1ddc3a91c8107f60c3900882c30bb47f54001800205842b787c882c315b4000415d886e03ec227410d9f263fb47c840b78fb223ba00fc4b507024b1a001c275107500060fe80030056009c00b80290cba11f400b80270212007c04f809509860664050807900fa00a42af8767000217dc2fe826d07760432000c01f012a0284136801f057a130c00b802702121d9c0ae80951f4a027c0cc800300f200a403d810d039a11bc233846b24560a840b08da11b4636a405b8dad0002362a086c017012a3e94086415d813e02540cc807d10963ab43a3879303121ea2086c07d00f208ac03d8da11b463edc6c5401f8056000c00f809500fe009c00b807d005201ec2af87cb10ee043c7d2875505d24864233846b08fa09c419784a9021a05743b381c709fe36940f78da889ff1f043a587cd10761f3a261c47f03f9120617692b4885f0c2485b43f79fe6124a0fec8a90ae21f720afc07f00fa164a087c2f105da1d3a06cc6cb0429000e26180290142078436e815f01b24d9c0518027002e16a47528131021e1204086842f000613fc1fb81fc885f1f5c2b888a2821f157c09887cb014602849b385a90052078404f809500f2009c00b807d085e1fbc1db84b50332043c33087fc885f00a405081e10146025421788b50007000c3988e1a8ef709f495a400380fa1dec03f8f5500f201ec29a853300063bd23bdc77b0a6a14cc79c477b9ec614dc79d47318a6e392a36ec4c30dba057a37fc07d00f609f47e343f780f201ec3ea91b707ed1b7605080950abe09b43e58ea48987057c06c855f0a1a15649b388fd0abe3f6430b82a705461844232922a877708b40e3415f81b2157c0af83bb09864562330c07900f61b7429b86611b611b7603c807b1b4e19863ea877e8987130c0f883070fa5130e8b883ba87ef39ec75343bb87760fdc261815d060e19820aec07900fa0572330c55f247220122aace230a6e3822261c0a1013e07c418e43f781b20284014855f07ed0eee06c936711fa036405080290abe0eec1fbc50d23c50eee3439367014602842d441fd8ef61ebc2b5879682bf025400f809f014602843fb919c81b304c406c415d85de08b2098c095002e3e9206ec07d00f60c4c8f340d981ba155406c88eb11e214cc29b82930142005c03e802900f6157c7ec81e1039a37ec7038dd51c3606840988e0d02be1cc40fe41318552182c6e084c31c2d)))) (q (q (q (ReplayFast.packedGroup 6 0x4c0278ccf19269a03ec07c8bf09e3326f448d810312c53c561638ee6816b02d404245bb85ee4c622d7c5af1e2a16c479245af8b7616bc78c4ccf85de40646675123a6220fba88ec57b0bed43de12f90ed883e1e9285dcbfd142e061c5e150458c02366c15c50198882180c30085fd09aa4d741a1861120320c64250840d21ae160c8228478999f0bbc17886030bfa13546678342a1374b74752509182062422840ceb120f717d475c50778312060451d506f9c2a417e82f8a3701fa241a82fc10301f225f246ec8dd0ccd41162a685a8999f18440b88dac939b1804472932492c325846678a8703022732819c90b204f290c0c48a5a83cf3e3c0f382572611408e88b84a0a03b46945185019888213541a186110bae05c42c9500d9fd622fa216c42d02713fce95d84c5219614127f5c46d21ae23227eec44109aa4d7435f8c0d21ae11e445f859b22993f6e5d88c85147a469464d4fc78b9e17546e04fb789ba43b27d5c2ad0c1d3dbe70784a69ec703b409f42018ada0802073c28101cd0eee1d683ba87830f048f9442185de1082367c0d31d09154e2a986ce9e7f12d493643bd89560ef273bc5151e7d073e0d681ce965712cc5954e4b8c32392a606c4ad21ed30060388e7697f3031c9a74bef862a4b6a278c2f1259506be0d784f097c70c2c9234bd78a22481a5e3c27f23e92cae30f911c9437030c04846b3809e1aca24ec04d06c60f741c6433786560cdc30241d1893a074212ac25503c925864b08183031229424b0d09b132520c6219900c8f4b061c08c46518f4a303490e89610f4a30344188c010ca22f1c0c485ed0e5a1c2c59547a58f4a2f8a01ec4d5068641f401e88be8f4b286c4188c010ca22f1c0c38bd7083e13ac38386e912c211f45f780fb02ba1e945fc8129095e0d0a7b0c50b0c41388e30d8e228ca3194450d4c078bc63a32328cbe310623004328870712c2060c595c4eb083e2f5a328c65117de1ba460385db16563f142578bf902ba2582328c5dd17c612d47e28b2a852f0a5c8ce91d104ae19427aac18909cd05fe0bf87288373076c0dc4f3989664222418c4cd10612e8628688f69063186441884b317c520ce0b8813c90633ce47aa8ba111ea2f1c308860d05ea096418d8831106648748b0817b0a0a109c5f14f5592c242dc17a8f55178e358c0c08a1a9eab301c0e58b2a83b342dc0ec8fa89e7710347d44f3988fe303277ac5750f953ace08184529d4f27842b28a5e9d4b040c0a64e85880e10c226dce850162136c7ad4e8589b216847744e7b8b36438273ac5150a320862739c0e9050d383622f8e0c9ce316048b7857e9cdf4dac1b54e6d841e06e2735c3070b361a1a147c275051d39a6236907c9ccf11b447a4e6585660ad412a93269c47388c3084e63860e388c6f54e6189aa37aa72fc5e3053523c6857858d05ea23c272ec2770e39396e26a84411115396614c85d1261d238647092f68e9303e407e8a468427143c14c8e1b0e9206a402582210425395e2a486d29c97133c712c5a50c19388e30d834d069644fc3074e1f8d421bd493582ce9c1f04e409f8173094138360289021071d36c60168031245a20b41c747978f2e2fb65f680fb0206257a5f6c9b901f22fb26d6d0770c21369620083cc8333025404f81989b430bbc1059369229506360c6915e9b1701240484d6fa4be40e2588c591045e10341204aeb9622158c57542178062084410b8253004934be10582ef045d0dc61b883d291fb09d481348eb860e496a073d1a710360c140739153057100561c18014912b23ac5f988eb112a178462385010bbe351c47e86150bca0b1c69782b308e648ac6a24d2f91d622542f08c470a02331c4df8b0904be09f46458a7b13bf060407c8d9e91fb23ac58488eb112a17846238501198e0c4c64582f50bbe351c2e0825f0646352435a93490d4223c60fd82cc91d722547d448a39ede3d841658f0087d708ac118860305de3a141f54895912a228c6a485e11896133485b88f505ea33244e2916103022a02049c0930571228e44a856d19ed22562ef859b1a8e11ec6978a7f17ee270c07c8e148ffb137c93b47cd805e007408347c781f603f450a47338d9a29bc07c8be68d9b03ec07e8a128d8f40fc4b046af85da0d32344c173028119f6944858c8c8b145428785768043176430e87cb23b20acc1a580212525100e28d924080d3018c03443ff81a63eaa1cdc27325a90e660818397a35a114a1adc20b0b210a661e285908427023c04d80c71fba084a135c0c7011d076612c914082af042c8e240bd817a42ea0aac04d254d01a60d38924801f086c13440099b1601a42988157001209ac731400982ae01a4298800f1cd6055473a80091ce6000402f8dad03b239bc2038fdb016239a412b825307560d5472f8e6103da424480e41d980121ff2034c0091ce601a40078e6b001239cc0ec8e5f0a6e055473a800100be36b41358e630b7607b473784071fb602c47348253075639841cb901c84d7003c73581551cea0024739800100ae396c02f8dad1bf609344758e6f016239b46d883f3075a104c1ad8e710736138c36342338dc6108a0ecc1551cea0024739800100be36b412b928902ae02c42038e6f114616ec1354157801239cc034c0cb019a0ffa007c0091ce6055473a80691cc6003c0668da0801f055473a80691cc6) (ReplayFast.packedGroup 6 0x4c1427348738e164c1a407d0a71a6d1f3e24785bf0b6e179a363c1870d6a1aec33286f50e1643c424884e901721b1a3b8d2fb0649159e3968d690e5d08fe2b38771047d16e6396870b0b7213aa3b8c18901e6179409684830c0610e423182f1025a065c16386c31bd1159e3b8818504ea03cc6678911121624543e7890f0ace1e5c28688ff1f2a15cc3928df10dd206ec6fc81148acf159c8058df10e4a06ec48c86e9101748dc70d47cfa39a24323b8c23f05e204b40cb818501ea03cc66782ef0c0217f408180f9030e1dc43e7880b138204ac0c389710bca2744407851513a5203e941813f1e291f3e07980f5030a08fc08180f9199e1dc43af818705e204b40cb85e505de180c30085fd1016203c28682c7090610e495b874311ca3d8c77387cf025601e494e896c901f03cc5f691cd1359202e2b3903b260a45823b8c99f133247344cb423f830a03d4079812d199e0bbc2fe823f113a202c4b789b5137e26743b8891302564b044e5900b0e4a1a8497b82f50c223d64236813d0d622722405c12d113a03cc30180f914e210e42318a850702299a358c6030872118c3008387256e4a3c2eb80f110ad061609682ef05e204043418185147603e44c0418585de180c178810101e60614341843908c61e2c2b686b08f1728cc07c89788d6317b4396870b0d62260c1c0897a8d63062407c84eb083e28ca341c2ef025a2ebc5048ba70c9b061c0d1c41f0ada36320c2c2f105de0404667812d0bfa06145d78a09175a2eac0c3843703460dd422682fd8de21ba435e870724ae47ea0d1c2ef030a2ec4177818501ea1d8c177880f101618045da8ba90a1e068a0c2c2ef01ea1d8c66785e50c0206140818a390f161e3c21b89dd0ade3f6c2f687250dd228fc51a844d0a1e0dd40d1d2830a5a35840e1887310b9061617782f102020bbc51b812d1906061c567856f0d62472207ac2f105de03d4080812d052617f40d18a3b120e3e4c0c4872d1ac61c2c17a84e71eb206120d1c2f105de03d40808293025a17f417e81a3175d0bf617882ef01ea0404149812d0bfa03e44c081a3830e068a14fc6bd25c108f625c81a58b7213a20d1cf931ac61cb417a870b1eb247ec0c2c4b91b5904065188ba501f225da07ac2f1025a068c11e8ccf04ee17842f587250e461cb435086e90d2e1c2c14f864d01ea040c0808bc1177e20445dc812b086e045434e841f26320b4c72e8359097612f427582fd034a0614321464d85e229245058a4d14a204548a182418a1e380a11ec12d199e0bc40d182770bc20a4c07985e505de180c2fe85eb0e4a1a84522843908c608f40cb82c10c9a1a0c43d916526320b4c17a81fb1eb21844307813d082611b42d18e831dce3b540588241024a022c85389aa948b17842f5872d0e161c943508cbd1976291c095931919460bd470246839326194496a8a508c9b04ac5df92d5131d08f65238a4d222229120d1c2770bc20bdc7c98d6322c61c94391873b0d421a5c3268f9105361a0c11e81a303fd1d9e5db8767148140660958d3102062fea7f6cbfb201228726ded1970d6935962e98dbc91c304ac459c10321351e7e2cf90e08f0b04ac91f9038800b04ac21b800526311d9e0818c888ec72e3c50f810318251d6639989b3020625623a8cbbf12a23fdc5de47298e52417c4a7472981f203ec5d546c787e21ca20a6c14d0cce198c7f38ff10ec5189e09580f925ba0532166c16b1eb104b680c847b08fe333c17782f10c0617f409682cd0c4e040c70a84cd0c220bd436389c71312457409588e08d8f040c70a8ccf05de06043638c910e8340e4373c6930cae049a363c181020635948ae4627a32a189c4d989bd12fa266409592f70d461c9c9054627830203e41bb8c8925be34c21bbc3250d6a1adc346872711650b361668bcd17e2255c266861103020bd42b69160859b0b343a88f1901f61d9c266860d0c2225644a7895304b20bd4095862706ee0c6c4a693191fda3e4a313c437089a1bbc396900b0f2e166c363437786ea25542138505213e0fba166c2cd129e2eb426686110302057417a8d64859b1384266861105ea0b345fd92e912c50b36166889512b217ac0c09106859b457409586e70dde40ac3969115059d04b680c847b08fe333c17786030bfa1e540968a13143a28445048a0d099a18343088259059a4574377872d24150b36481920b05ea1e1439786bd064a05ec0928a0f0a0a109c18d9167140d04b623f8795203211ec66782ef0c0617f40968a3714f2295c487879f099a1834308827504b20bd41bb86270bd61c94397868d0d421af414582cd064a0c8c0dd81fb02f6049412d850522c608ac2038a25018e0c6c05846278bbe1e5c2cd8a7686ef40e434a872f241504b6270812d1506244451c88950d9a1d62096c12d20de2902096c1a1025a3c620d0d1ad22b904b613a84e11c2a041407e80f7099a18443a2874112160bd490587250e5e1a3437486bd05160454192832306ee02ec35082cf059a04b40d08626a03311ec23f8ccf05de0bc480c8a4714a6282c8ef8908a03311ec2fe912d2032469465d898d18ba03e4266861104ea04ac81c82f5205944b623d847f177e2ef45e4895117721334306815d0dde1cb48058bc52257166c328501988f611fc2fe8ccb198a3c64633915d099a184409586e705ea02fa792d0390302)) (q (ReplayFast.packedGroup 6 0x10e40968c990d6217f4522828d04e248ac64d47518d6204b407a8ccf053e16e443987508ecf4b740fe47519392352a399c6b1025a03d4667829f0b720bbc3998c99192232240c387510d6a0c9c12f8ad88ea31ba48ae47338bfa40e434586931fe240ac3348733025621cc6a546839b3e1a0c1924733a5ee1efc17a8d4b244e48ca358c12d01ea333c14f85b905de17f408180f9139e061c358876720321dc417a860f0b36350a358c5b901f2333c07a829f01e6271c177898902561de43ba812d139e061c2fe87710d3e0bd44ba86110f26275423686b0853f0a7c3a885b90e6604b417887e31756040c07c8ba897572eac23e81a119792eae0d090390d2619a48048183175311f44c647e38e6616e414f812b0ea204b43f189c925ba1efa4e4d0390d2619a4804818125811f8e2dc8751025a040c07c847d136a11f43a885b901f2040c399829f025604b466782ef05e2061c4cc89c90d3e296c4b5429f8ea216e4399812d05de0bc43f1829f020603e423e897c853f2ea414f857519250a7e23e810b1906065c4c0915d03021bc414f8eb89753061c5d4847d0216065c75c89c912f231ac0ae829f0de1272620f89c8975315d40c38c7102322b523f1c10118c64c34380847d03760dd43f18c5c8ea316e409682ef05e21d445d78ba5030e2e9c08c8aa8935b2f445e68953030e3fda3a8c7330b7204b4178875117a22ee40c389531fee49523a8c5b9025a333c17889ad178211f44a881830ea126b6178812d0b7226b45fe930d08fa042c817819712b606140c08da2935b04b42dc873321ee26b252dc793032e3b9c2fa8eec935b2ad40c3891f1fee11f4558469f85ee1a7c2dd47338b7204b466782ef05e21ccc62f8bbf198e244e4c78741830603e43a047338b7204b466782ef05e2244c0cb89ad030203e43994a4f95a240e4522c68d12dd1cce39981271ade32324d6c2f1025a333c2dc8197137e061c4e0930d08fa042c81787591b45244e5f987c7830e2acc08c8bce8b73333c2dc8911199e16e407a8a8305e229240968a7b0312065c53e8733a61a11f4085902f0e66368a2dcc0f5025a16e450a8a8912262a14986870108fa06ec1ba8a710f8e1f8a2dcc2f105de03d42dc89ad14c6246c0c4811913dd26b62fe82f105de03d42dc89ad148a11f44bbc9e314ae25dc4874a458896291438386e9022a45741ba87010f3529162258a39148a12e4374915d200e40fa522ca39097225bc803891894733d54272841f121526b6506890313b625de0c4811984be107c08c48958c5a4ce22dcca311416294c13a8a0b121220ec2dbc47d148d16d62f091c286ef0d847db83a681eb16d407a837720721a54397920b0b6a0ddc07a812d05e217f42db85b910e640e434686b5112a400c4854895a0721a4c38582f50c2212e481984e690e740e434686b50d261c2c2fe8a388b73333c17885b706ee03d45218ca512ce262a2dbc5b506ee09d407a8ccf0b6e16e40958895232116e60968a5a8b6f16dc0968ccf19e116de2da80f506ee40e4345902b04ea0b3c17a90f51fe216dc09685fd03f6184425c8491076a429c67f45b7825a33ea1bbc5b708720bbc09683770bca18046498c970a1e31e41c088f7239a14a47e78e708b6f16d4177812d06ee03d470a8c8286ef16d407a83770b6e16e23e7c25f1b3916de1778e150b6e28da2dcc37705de16d407a82f11c2a31721bbc2ef01ea0bc41bb8a310b7231942ef85eb0e5a195c2e0d18912ed16e617882ef025a0ddc51880f50bca065c4bb818318c616e41638eb08b7314344e6437785de04b42da80f50bfa16e41bb9077120d0dde1bb82f50b820a3443986928b8317042f588730e5916e62da80f50b6f061c2db83271f7e1ad42e091a88b6f16dc0c385b90bd9172625c91fa8b6b17240968ccf05e203d417785fd0b6a253c4ac895b12a204ac0c387bf0cd619a438786bb064a0c9c341c2f5047a18422dac2ef0b6a0bc43418ba48b6b17240968ccf05e203d42fe85b517822fcc0c0812b2012199c33186690e4e3fc435d8325064e0bd430884b90f9d16d62e480f50306259c66782f1177e26b42e485b5139316dc3d2496783064024333866b0e4e1c3c2f685b509d517260968a1505e2282c48181890b9103d607a812d103317942414793827e03bc01788188b93487c4d6418597d21f1c4ad40f5999e061407a80f305de180c11f8b9d0c060bbc667812d01e60614409843908c617241bd879310333d8c09e8e1d015a05cc93b8171208a0e9a3c9c65108720054231837b0fde4a3c3ae8d650e851d7694780330a3a1d0a2e4c60305de333c07980f5030a2f7c11fc8130872118c95b91cd070e2e5440c85c8830b03d40798ccf05de0bc4301823f148a061421c8463256e0e1c3ae887b0b92288407c89668ebb1e4c07c875c8b9310e494787432456215c6b2813d015a05cc1d39276830b0bc411f81850a0f1d244c6418585e2333c11f8103149210dc522818504ea27240dd85070abe17b439286e9022a0dd470d8a508a0f14bc8e8852b06ea293c28385df0b9127260818185206e1a5439789c90bd9291611f82f1132203e452646c78d8e472251ccffd05ea48c451c4a3f8bbe15a42f34a39830e49e251ac187239125be38386b5031225bc80149cb8afe105a4e4c56d0ade27824d6c5ed0e5a1c2c2fe916112df) (ReplayFast.packedGroup 6 0x52674b81491e3d1b9e00182308d8f3ba418e468380e201dc73e44998bae0dbe24c840b06dd0fc617782e2810b0fc42119047010919be21f84628cb349048dd454b8c324b9a260c5d7088f11242238032891f42f4057811888a318f493e852c889b0f9477043f986b6103488042fd8096073217dc51d0412163216ec40d25f903666ca854b0062036404d81e0853f01f4337423f82e20b742c9417d813202b4218414d8bba42b2099c13309ae2322096c60f227e184208cc0d3086103fe39e906d042903d610593088103132419f403b86324b9a001c2ef025a03d408c8081000600ec5448a4101fe29e40a6817d0312246a0bec0f320721a3435a86930e162a242fe8682829b2a348e68a6c81ff333c00180f500762a0c21b814d0dde05f407f821f86ea11320bec003007603d45368a8d1522143c6b0829f151e1ed43dc82ef1482020430081c310ba27bc1e18033047e4a0c517414d8d26046400182ef01ea00ec5208275053e2a34548828b0376272a07fca8d1c362a4201dc12d01ea333c001808102320bbc01d8c9901fe03e44e740ff9a9640e43498669201206044e7403b81ea333c001808102320bbc0c3803b029a03fc8e58b0c829b0464040803b0206061c2fe82fd22b903fe9728c90807702040c3812d01ea000c08c829f05de0bc4300803b01fe065c4c482c701f23ac40a686e70519053621c827104e630647328fcb1bd103fe001808101ea333c08c80ff161a271c080c25f13bd03fe08c80810256061c0968ccf00060bbc17885fd0ee20bd47ac813d032e3c5201dc081030e03d4667800302320bbc2fe8d31119a3224583812b0ee20bd417d82f901fd000e0408119053e04b466782ef05e211f401d81010006087c1fc817c81ff184425c814d01fe1b1a0bec187137225f4495817d133204ac4b5856b14b50fe60c388e1043e040c0c3819702163ac40818187124626144bc856b20f5087e0c380f903fa065c085821f0f461bc432c9188843f321c56787bf18d507f607c876682fb061c139817d03fa25f20bec4370206461a001c03b08fa02044bb811901020bbc14f847d00760404001817d07f2087c37686e90c5a1c1c48b856b1472107c12f84b9247616f210fc2ef0232020414f847d00760404001817d07f2245c2b58907022a0dd448a841f04be24642878e1b0376087c81b858d112a1a421fcc1890f4603f48dc400393ba23fc00189e282fb242c52b883b04ea28ca080c0810076333c096829f08fa0464178810114fe27940be8a58847f0bdc7c1869b0d6e40020beca6f032e042c488818901fa1efa080c03b05de11f408c8ccf020232043a089b2820300ec0408ccf025a0bbc14f811905e2040c0c385fd08fa065c0858eb1020217d475c817d149e1d043df8c8e82fb270c2b5892c820331b44cd8a4525c900ee667812d05de0a7c23e808102320bc401d8c8b161229ec69692e50d1a1ad44df8181239100ee23e803b192a28ec6418103032e042c4c0818115a61efc637403b807629c444e81a0807704ac01d810101f226d2080cf25136900ee095843702062384972817d0d161a4c7f886690dde43bc247910b08a20fe401d80b509821bf431a4081823203d40968ccf05de0bc4301810118c2331c5258cd1025611f465e92e5020610dc34586931fe219a437790ef221611441da808106ea0fb465941018202333c17882ef18be2924489811882030bc407a823f19a60bc407a829f020208fc6628cd719720e042e0c57f216508fe17882ef01ea040411f812d199e046423e8c5d025617044c680f90306065c08587931d3d170617882ef01ea0a7c080823f08fa31740958cc1023230742f185c125ee1a8c34d8e8d15b9170617a81010bfa0bbc14f847d05e21a1c6678f59027a317407a823f025630746608add0da615940ea8ef10b6f17d477c423f8b6e294a080c2f102320bbc0808dbf03410406080915d0de2196411f86f10d2a36fc81c85c1146108fe3d1909122b904660968ccf05de0bc411f847d02322ef45df8a0b17822e944a8818583063fda08cc2ef047e11f40968ccf05e21f8c08c818483fb04ac34f418595662aa4558891f0be63fda08cc5fd04be04640c281fc82332ebc0c38119174d061612f8181064e1ad4332818112ea2fcc0c2900892eb060408c89ad179d07f64a7895b12b2061c09583270d6a199435086f503fa11f44ab913521de12e41da879b0ca2184485382f503f60b423f1c7e313b521ce17b90b51f051f8e0968a151206062408c8a0c8f7f15ac8404751977e282c0958ba48d6316ec8b48f8281df04fc09e8e1d01de00bc05683a708f108fe0968ccf01ea0bbc17886030d6228745e48c03030e08fc38384e9083e2f6211fcbb7143a2fec0958bc91806061c33286a10dea3fb42dd913501e62fc411f8c088d630bc409684b90bfa03d46678bfb1806184417a8a1d1792061c89782ef176e287409586a10dea0b3c16885c703f6124c1da8651214e302214fc5fd0d620a7c2dcc4b92256183214fc0f5053e0bbc3588bb70b72333c5fd812b05e22f240968c03030e1d4470f912e8eeb05cc09e47518bfa0bd4895860e8e671a8c375915c8d630bc407a829f0d62319c2dc8ccf199604ac2fe873305ea4bdc3538cd70b36183487084b9076a43fa399c60f0b36335a358c29f01ea0bbc3a887331312))) (q (q (ReplayFast.packedGroup 6 0x2b8c2ed80010abe0e141be8e1f148a01a473b8aee9e2b358c286855f0a513bb626a90d8884b10942824ee78ac22ae2570c56115c13b5629286589d1b026c770424983c2092411442618ada0982194c32921313a1e28683871b39064e0c985048997132c2824e838bb6143c9414e7d8be613ac497467da2a619f2738c11f0571398e8d0822c9cbb0e1c712ca450e8538162e98e049c4740bc361852e9c3f00042af882d8a5e0df44164e05a49214aa701c31b09a218426fec4ab0c0937ee95f93269bf310e423c4de58336102c0c641b7836e163a6e5c46d0571063621d84ad0319370e86b9370812709f418291a7103638740494db18bba10ec2eb4d9d8bba10fc5f64d95863202c26c6c04904610c3e1878311016135be001822e85fb08a417e822c8aa317442a884789ad323d420985008d5f0c143574d658b4e16940584d638bca0672683ca450cb1046e221811a80470cbc0114d058796162a175c27d02ee05cc17582b899f7387415c4cdd86d61c7a654c30705da23d428092d110352d8e85584928447496430740db8446036c2ee8cdd16c6297625a8fc48acf10e408d422381b611f4111819d1a0e32a452e8cfb0bda061c2b34d0389aa403267fc5fd0c1d33ce2cd861483270274056819299d3137405840ff891603fa667c61b066a04b2659c3090e9e2b62647c4d10b52184a646c4dd1c4932069548f59028131c693f838c8a970c642a54597878a39ea111c47b01b7036c111859718e239ac6824c7181b6088c183859720fa1a1c47582ed0c363d6426a8bef0b5210845b147db8d8a471a2cbc59719d11b5624d813b050a1b52337c7db22b9004e009866e853f004c14f46ed80261bb244ac0131129130600984c0888f004c22348cd8026233232cc0130cb11d76009875c8d67004c359412d802604b2633c0132425076600981d889b7004c26d4c658026388a631c0131b61046e009811a82ab004c0aa492580262492003c013000d30b60098dfa9833004c6fe4bed80264a7242bc01310ad131e00984c697a7004c6e54bad80264d1a5d5c0131eb5197e009865e9753004c9124b0780264baa56cc013259d2aa600992d894b7004c9714a4f80264a9a525c0132561109e0098426948b004c9474a4180264852416c01310590476009811c9473004c835499f802644c244fc01322651cfe009873e9137004c875471d802641c2310c01320e502c600980b08067004c019443f802610fa111cce91952267c111862119f6165c30b85d901b62d8c66e896f221a1ba4257915d19e51b1608180fb12a51a160c083268c4311fc2cbcd0717a6477c4cf453b89921b6c93884a48a17153423c450985ea12fa246d0c9094911c626a88f486f3004c7258f5a81b7337406d8e5b1a090b3e17a92f684f711c499142518432456c128860e84f3145496440db81b633a20ffc59b11e1036e5b181ff01b6176466e82f11e7231c46798a5d19f606144cf41ff99d231c46798ca917a629744cf818111c1036e67480db19e6341c6828bd303fe30b4280859b1a064a144cf41ff97a617847da899e81b733a46828cf318e2341c65480db1a06067473d83b5086e07fc25c848d1bca1bda0ffc59b0c2a0bd45e98275148217b206dccf318e2341c21b889f113615842ef862f0bce1c9437486f501b604542cb803f06ae28e424940db8bbe10dc31785e70e4a1cac35086e90e22045401f82790b8a142c28483791ec21b1406d8685059e0b4c17c81fe84f31c7429d827b04f20d543104a418e4a1a841678a3982562972518d01b045928be13385031cf527be17883529393174c305858c9373082c8f8835a935b0e1c8b68462933b267416f930e933b0f14305858e92ef222c2e8897485b3004c9b3850f10260b641094975895e0f1414c932109490b6614c8385041e0b6426049238afe21522c1c4ab099217442508583107d232645085d6914f061c4ce48a18026421243dc59b260520fe2649128902712bc30247d1862a168c307479591924aac45f475f8b361832398c4ad1fb912fe26a907c848b12bc1e2888b094a112409c406389aa4d747f5859b117d018616f813c80270914009405f81e6470a009c8a70ebe004c02f883f0bc21e541cd881280bf017c184875f0026018403182b904e2204c25f85df0fa2228225fd2d50f29029e258908880cb125c308405f80ca412402f4097895a444a02fc06300be4a2c053809704da1d7c032887b00c2097c16384bf0e6225d46e144c5898a22fa452c0fd23191f4649188a48b6b09cc2da47c58c32183a032c9ad12ee03cc12288a71026019470a87d080cb21ec4098245114e004c23d91a300ca1f1441f49ad848a229c43d817b002601944d6883e80cb018c03082b725de0bd4009806500c60c948b086b70abe1c9c2ac85eb0bbe22824d6c8130f8b3e4c39786bd22860c9c0dd825b0f89261622f927c92ef018402f91c50ebd02fe804812b017e198a3e2c06300be1f124bac47d237d248e03280630a2a237e2cd855c919b0bb418392171cc522569678e2287770eec729485d8ba617542ac924f24cd20ee2c5859104a64c8a3f1c2511f8d0eee1dd8e488f7f09dc13a8b9a8f73166c32947b5870212d484647678a26069c295463185ee3a343188a3e8e7b1cf40a381451d6d1cf600481431d0d1bb603d88de8c973c8c74d864b1da1) (ReplayFast.packedGroup 6 0x13bc2138319067d3b9677282b8a0bf145482f8cf2a36b0e4431d858e8a1717442858614a35b29a441889aaa353097c5ad4fbd8a2a166c73b8fbd0ab9468e3d4813aa32f0df482750c59f724312709d34119e6166c7095191a6824c7467951878b46168405851738fb62eaa8b7d15104a145a630d830b25cd459e1978222a2cb166c8b1c24f2691457e2f98f1ea2b30b4c877914d83f645061da90a69f7f177c7df4a2d8b3639ec8a08fc48d3f061c34f462b8c5628b28a5c1e3215a1d9a832d0651b25334e6aa8a8d030e334a8a3c5c90335450624a8ee8a27f0c3409c51358abe42cc7f64c8f8c3602ac056830d191d2f8e5f1913a9f7f097c7df431d8c32166c9a4875f0f8a081418e4a89951239da24cc5150ebe126473d4fb3884e3eca899c3850a5944c688485a8a1ff43fc06d512f8b22162c2d1913aa12b3e0c1b190a69ec33d842c8431d89a20c721b3d09506ce147a860c01d0036168c2d08211079a1642239c44508e640c4308508d827a05c40b986109f4716842c54d05a6ca012469749a99352265a135d0c1009209ac04783e7013a3e8a10bc8a1042e00ca668d08d00fa2284682803293ff06244ff4357883e0d5a544c6772681294e11f8cf292eb12b468145838992160c4ba833e93ff06044ff499599a226540c48a88932b26546688a52a25b0b8c0b882e8a2570e44845858a939f273c48d4dd19ba236e2894d2ab08da066a88fd11f07d9445628d8217842e440a889d02f1fed3e369b182289edf1644848858a8ceb3e3467143c7887a12b48888f6f078e19d2668c183030233424e7c9cf030e26524c5c56d13a9229e453898aa22300bc25683cb1edd441e2d09264a2070f0c2c8440b88163ba23ecc7d921c9227e03c807f012a028c44f5101a0ca046287fc5771fed0f4e1c4908487a30f4401783d28a87150c3ea50f78916393a875cfa9080e40ea872c5150235436e3ea85588237372408d8032a1b30e4431d88d6882b14543a143a5874a105286bc02f071d42f620f8af49ba34bc46e8504995b2412285ac42920f526a620f89a8a15b093c72b9308a1573f7c06d509f80a60e3284dc4b507d9426670d8a4f214d42461298210a11b16342c7807f114142161dd80daa10301440844fc980a20e3a27dc4fb1f911c5e1c48fde832b026c055819487771c5c1dd507b9c6238d41d78e2a9fef3fdc71a4fdf9c5a3f7c718453b895614ea821c57510ed3f7e1d48e2a9f2b04ac77f4f3f849a16a2701d2a1056933367e08df49847107c0c180fb09d649840934a5190ae3892382c7050bcd28b614a801f070212d495b90c10096004c9af808f013a031c1ea8fde93db318c2558081099220fc246840d079e14ec4c9c02f02710206189808092e701f403c917292930a541c0935f038a004a48ac1bb204921668ad87e30c1d195e17b900082870bdc2dd814325ad18ae1c08096814f3fb40538973184617b43968657145a06047018650814f21644a48859132624cc7f685e10bce1c8c34b87250d1a029c4c382f70c561942053c85912323fb42f085e70e4a1a3405389bb25f21942053c2ef0bba029c7f685e10bce1c9434685e5058a21644c989330ca246cc0dd872f0d7a25840cb8ccc90b321647f685e10bce1c94346891490b321640018fed0bc2179c39786bd0e4a1a343288e9d10da27b481f85dd2392029c4b048599fda17842f387250d1a21645284e0381f2049a5abc18316ad36fe28687428c5717848d9862b03d248a2674c22f208608c2283cdbf0a0d3336193825b03d208a41278f0e978b07545e247db89be33a2362c6c50fb6283248ad07b0ca1216674e865089972454872885919990db67db836c862312ac26542eb86220baa659c307196518c62ef863082b700a40ad4de787ea379a030c17100c126e617789b8878312bc1e04c638c32380a5f7c5111f291a0e03986828fc70b6c3f1443d887a3cfa588cb110b19008615d8020898f02542634adf81562fba14bc575052d0e6e2f0839a82b7006c63140bb81762b7a05ec15b0179379e0ad8de69753485c5d44915949a24540c48a84a0f747e45014de59ee63ddc1d48f7c831b00740468051218104460c683cf015a04446f24ffd8baa3ff436d50738b4a225244fc43107d10c5618b8315113d41c685784dd15b141be1838222947328e4171506d8bd63efc392825b0cca46f4118506b8ac215bc4f5505f8936175a824d0db069d411e0c184eaa08b101420386c6a07742dc8818fa882ef310c5ce91a5145105d60bb81750c2131462f085df18a121762e7885c973f17845cf44cb831e132a819c09b032940b60278032a04701a46214fb589563ed2731ce630451406e081918497f32fe411850198ac2297a806c0690ac230ba805c5dd09623e02803c0c30459400e16188cc9ffb132411f833e8dab05cc36a45678bba159a38bc7171c7a0ebc7224ff7a53238c226bc439095a12842538db109ae164a7f6c56d0ade2bba7eec5db1e713f6e85b84cd16562b627dac5d10992408c41f4f9586fa14a27c1d309214e3d862d083cc8493454c1244109a06a04227adcb0703220bc41a74f558066215c9204ee78ade3b9a78ac2231e2a183a792cfb908e60ae278ac25705712b862b78ae0917f135425688be80d301a41304e8786fe3a1a70fc3810a5101a678a856d0ade358c2ed850d2506)) (q (ReplayFast.packedGroup 6 0x1b3636684d50d7e294c20a431d90f60c7272ec4b905ea33ca712c79b1d9d362e70a90229a0b177c2f08a2a9953147473648598876444228cc1b510b106e628c81b88623187c18849c98a36440a4cec0951eb50b662ed82d8898f12d426342db85b627224bbc99d12ed1cce08187329327264c8c94721840e358c3904ab38c36441a390c721040e10bc47a84b9235a346237fcd6911ea0bc49a986ff10360bac5838203156608c2390c20715ee32a41038d2305e2186c1038bdf1a0a20bc3388c7b116229a461c8d15265604ac39287210d420bd487a8f59220e07ec687cb070451341630d83071a4632de21086109953081c5b54c198b363ea23e2c59b0f8926be8ef8d3c9123082c9b28cd11a0a006400e80971122174c8d188e891230d6c1fc83cc905f29a48d28d0c894b15bc55143b384b20d3a1b2d36b22f9084603d807f0949081e103837f042245dc286852d0766176c1b288e51b390d961bf850d042214b410383b30bb622441b2850d0a5a3f5c2cd933f1cf620bc88c8003135e08c4830812e935f166c9ae844109aa17ec679914509450d96001922d19d201341b28f8c91230dfc28682110a5a0ecc10385db04fa0bbc1a3804d045e08c4101826d0132480c91a827d1f2e48aa108c211076613145b643fb9fbe2242108cb6d1c360dfc20b83b30bca48b428685db0b364cfc73d836307f617f44d782111fc6135430a49af84fa0c4c82f92028f03047c7324085817202123bdc0491b151b36256897509aa3bb48f791171f350dfe1d9837f098a11ec1038b6d0ca2349c00185df12c226bc65b8a6b01f241b2262d3671c363a0c10c44c18206290a1bfd1c321820dfa229c4ab1fd61312216c453022a1b343ac891086ff343c328849914d50b96895847884330e1c1bf8a50840f130421683b31c4a14343bd82f104ca098c2968ee1045e01f4103922d0432140447a8c1904fa0b92103c2f1045e01f4286852d0bb623941bf8207148a13c43c0915108b232a2228d03508a13896260842d0766186c1848501049a49621b2d22d07160d941b091790f02456c2ae44c187661304286842d0bb61dec1788229046214b4751804d1c4a36761bf8a451fa9081e1038d9c9c4b48b41c58e8d06ca45e2088c111012d2a6e23682b6837309fc0dc477b885a2db2260c42d0766179454d82f104521dec17884c09a3b15fc2954a9b885a0ecc2f2857f0c360c2428082230136095c03684c31535336e18292a28ef715fc82792bd1d191306118881b040e039c176877b060a09f42ed824919f61304026904e898b12ac262442d87664d9c70d850f085a0dfc72e4ca9866e0cec158442d9032386c21683b30a1e0e1c9b3837f1c4910b61d99367085a167e30f83090a0235a46318f5b230d16761848c64885b187c70d84170bca167430182ed0422386c7eb92bb085a3fca2cec5db1c36105c2f291c719520846287857f245a46fc2ce859f025e08442c84ca98bb60ecc54ecca9234d27e62ed8fc491bf09dc169476d991a45ca24cc1031d021db42f343b3893230ec24c83b31a1e470c2f085e70e4a1a3446f849925f229aa46fc4990ca1150e081918325f112662f284170afe0ecc2a1849911be176c51685db096e3f1246fc4990766105c85685e50afe150c46f84b713f112662f284170afe386c1d98fd7245a150c2ed861f153a33441438498953b150c1d98a9c94cf032c11843b38bca413c1ba847b238617b439586d114ce30dc1d98c2494cf24fc2a18fbd14ce09cc8e185ed0e4a1a8417885e5209e0e1c7c681fb0bb6347452a8ce1082e082c2bf8c6905a604ac5168cda9a3b470c2f6872b0da2179482783750767107c1d94a679f7a09cc8e185ed0e4a1a8449f854305e2179482783871f1a11ec5338d1d03f6176c20b820b0afe31e4169812b145a344a7decb950bca413c1ba8fbd238617842f3872b0da22f2c91183b29f7b11ec5ee41118f9a0442559c61b060e0d3c7e09343113527e62ed861b2152426249fcb1f073727e449f839b16652a7670d8fd7245a143c2ed920f156642622a1c5e5014e150c54e8e1b00060e047ee84829e070bbc1058b10888f0f1414c82090066111c7fa8f029d6713440584a9d814e386c2a18a9d19a34d940268d2e953b47d454e80a71c36143c2ed922d1fae2ace1439234953b150c05391f5153a10ec28788e50bb646ec2cd91651f7a082466880ed0d7d2a7605385430a1e23949b2897523e9150e05391d9082e42b42a188df8bb646ec22084d51f7a33cc16d91908a87029c70d91f5070a0df48ec8ba1082e09a485685e5057e0dd428793672386176c8dd88df153a4a1c869809b0a86119c7594a9d8bda1c9437491f115662a728fad1d9014e105c85691f38a1e472c46f4eb394824c8a559c1151d662aca8f8c9e5022a278a8f1c9f716624be458e51d9814e430620b85e50afd426670d850f245a3f5c8df85a32182084484c51cb8a8e140c46b4d8b9f1a362c04d821899f733ec36c4e8d89e23a3410c51c78c3e37f28e1c55f082e3fb28dfd30911ae0844057812ea18f15048639084a35308245884aa7a3522a9a260c857098146f6307861108ca381a704d2a3048e3822239d28108e60ae2891c6c3224545de03e8079012a02848bb40ab81560c6c11151bb8b364c228dcd367230d46de18d8d94a247180c83f912289df) (q (ReplayFast.packedGroup 6 0xb2447c8a8f216e355c0c388b31a8207f46a888591ab507f6605830119aa07f44eb4321a5ca1a2c81592f7025204ac95d8d50860334a41908301193a2e2c47c8d5b1abe143c6b0889904162724520432186020c1c64e4301951e2e2c6ad85db05e2186c6058d5f1a52143c409814d1aa23504095828f0e6643d40dd81fb05ff2c4470d415381f23a740c18152848707ec8a08492841b149c1c441bf8a92095c8a740859efa44dc7bc80851d2d05be2c184c9096618642e68601094620fc308817104b20ef4213808b0ee64b34067822c81e317442e980f0807b12bc01e41699bee37bc1d68df282cf051474b40b59036083c99b80b50a1e176c176827d23b2469c18282b90bae05bc91a8f96816b417403482ed266e493c9a990230af2072405a8d7f243502d699b82ed1036083c13e91d9060a0ae4927905d26a6408c99b857902d20bb430280691036083c13e91d9060a0b2418f8293245e0cec1a280b51ea63d0478883210d5618dc01c8e8f20fe386205ac069052602d47b582370cf23a6483f8e3a816b01a41498243016a0bfc0b3815908da3c9a05ac1c900d20a4c35686ab0cf618dc8ee8237098606fc78b907f016a3a420b4d05d00d20bb440d820f04fa4cdc8ec820d09024d4c8d38305052617e46c48d8302d2090c18086ad0cf608dc6b690651b090c0603483051b120b2418f8293060141769a9902320ba176c5c4524f8bfe41769a98a9c82d341740b451978e422c527aac5e5232e081a781c5db1ea9334628786588533143c1058e1b1e060a646685249832e3ac2923c8eb1bd6185c2ec8f3f247f11ac14b4f3f860e0bb465b860f1bd648ec79f809b1f420d3a91dccb7044548de07e896f1dd71a343748eeaa3cb03e40c192de9dd70a342e391e499ff48041898cfe96b33bac5ac454b9c96318c2a580b0a46717547ef82a508f139ce0e281c3006506ae0d58e72a463030c8d0519b84ae4c9c70385490546217211bc23703d247720ebc19f03d219e411b81d6a27b067c33c81e926a10896301822f0462091c1124e3380da01ac04c8019024538be029804d19d137667178e33091637626f6cded075637ba790c61b16ed3c6e47485d306b50a3e13a812b051e1ccc1da82d303f6429a6ccd19b0e850a3e081812b051e36648774f138bb625dc287820b1ac2272452088e90f523e5c2eb4d7b8bb63e62576c003023208c22d5caef24622bb42bf8581268239ec2cd8ae31e4235ec789904f07ae16ac78e4f13a27a16b47894d7ba4622bb42bf887b15312bb69188af11e3e3fb4576819d0b3635ea576d23115e23c6c576523193c2249c23e8ae501f6042c758508ba06a18f278dc55f00d23fb458991c308aa35ec8598f0f211614dc78d4d7b9e3e3c8491890b311ae0d8c20b93090352014c2878f1f000235ec5e9913ca46316c47895229819a03041f443d987b21812913c16b02da41f2912c205045d42e667490b9045141860579060a1af006486b521da2fa0f3290cd07f14ce01b2125c24b0d0d485612a86d30d0d409e81381830302329a909c57716263c7a906c05d1c59481e367865ea3f32d649298b80a2af0e04297437f852a0dfa7e8cfd1226317ec8ab4f298aea17da775c25f154516be2d78f231e5216cc78b4ea9830e13aa73fd13123fd1cf639e8eeb0e7a39fc75451f5a5424a2434351f19c3633a28ecd15325420b8a8e3c5db06fa0e142908d06a37f0bc419a9006905b4af401981c5105946be00d81c5070a023470d84f08f0329143c080329dc707141c3904e8c97192c77151ad8a26070c2965007a00e398a8d1cfb91f1946462579092a307176c2878d61088d36762ed85211b3936de1408db689df13bc96651778376386a055c61b015544b621d912ca2cb0e04827512d8bba47b4902467d8a1e46ba0d3c1a70cf9216621d84ad0a1e36c442c89ad1489447e294852b00a6196288cc37d070a29126cec3871b393fa6177920282a73fa40a951119a82040c54742cf82520b3a881cb7902062812869c59b04f1035604580d48b3b0bc42ce50ada23e10a26fdc5d91bf60ada84cc12b17f541b609592f6815714041848d690156088c79f90330691417e14092c2a04709f418282ed00413fd63e6843c878708b411881a919b50dce28a83a307860dec1b94ff384fa22627eac27d1f7a0bbc825831304453e368a88f8c9f7b09f418988989eb71f6c47a41b7877e06da770c577077513be63184ee9d1b005c015838f258d3a0625a89c906f60f0c11083ec877b12cc96283bd0161192618986489cdb175432c4d95878600ca6c8c43b1ac71364969443f887e2322697cd150d653486012858d041e00ca68ac0311b2134369a0824f1ced0c56177820b1a5e023404589c900f229045d4912d062a461c1df858e996b177452e4b77860e32da534c61f220e3f6a4dcca0309322dda4bbc3c506b626e42e88976935700bc09d46cd840e348c1038bdf1ac629a46908d190e4232d48d28d0d0d9a34545ef8a6916d6224463d81fd1355358e1038d63040e1c8465a8a691a42346461c80a7234a34340c392d705ee31ec4488b6a9a43081c5ef8d21040e01a4534847b09323432690c20717be1c8453480a7187217946ca8c191a4216d26cac10308f63432654c2831951133e30c84ce94a7000c179477b8ef633a2267cc63230e183430784cf1b29) (ReplayFast.packedGroup 6 0xc49b46df89664432362c56d12a5093e127901504511ade4c990c88d370b0c15090568cc332cc85b4641809e4ca231fc8690f1d18de956852a82cf3c040b38f1e8c6b09f467d459983ca454c8f3441ba026414420d42cb82560b2a29ec46d219d0ba630085cf05d114e60c8818f22d2392c0584537a12a44d227ac0fb01f22e5a0c5c18b25fe13aa25ec12b23f6061c87884bb097a0c9419382f921bd138e37b86a322b109ee30d85db0b3645a413d875e894b0b0c20244238a1e0d6c0e181c526d20f2c019440583aa00e213dd1bb04f609e21fac5d10a4a118a1aec35d164e2f7c3288beb07ea3ef443d8977173e2fd43cd900e87eb0d745d88bdf17d619444ae8a17080a0fd49748e5b17e9101650b879b1052257472d8bf512ce29a45fe435d905e108c252835d080a3ef418a81bb228625c48ef8c42894b26bc4e9435d8f360d746c58dd28847251c8ef8b74880b260c8ef8c8487ef177c382853c87eb2f0c65f91df13210f5603e807f0b2104265f4810919060f5465e89b515fe097c4ef8a70821304241898b73021209f444c8d3687ab0f5408442f785761672084cd3302122fa211dd02f243104260848d3682873e3c27e82288213342c6208109254a452c4da850f16e63584538810b00d603e46d3410982860bdc2ec8aff16e623045f48d370a2a424c6858a711a661c049868575052e35845f783db08ce01ac084879f0b2226d411d821b0cc10c8e380930d052e014c84b4233846636e217bcc4115fe32f412f8d3305ee2fa40a190a304e606ec191930d0d6e34d4952869b1cbd0bde5b9814305ea0bdc6418617196e34da1efc1c51e050f560a182bb118216745b941439a720f5462085e116e62fa469985db07ea320c6858a7119ce409482a85e703761c943508143197a0bc47e284af1a5a04ac87a81fb045e0f7c40743f597d20f546208d3916e60fd40dd902515fe3fb42b4887b1a690fd65b982991a6d0f5669b8be91a7201a41ea8c8307ea166c69a85df0bce1c9434690370376272c69943f587aa320c5f48d331a16235c1da930903f6143c2ed8b73118219f40128d6114e234b4522812b0bae43d421a83f687ab3ef45b9416b82d64cd219fcb59067e09a416385811ed10e7e25986cc867f12945c442df899220fc12c833e84772fb40064239a0e23ba211acf5d1f1614e47c241739ebe14dc7c340f1813e05cc078803284671764292908a842b0b7c951416589ea4a3208bc405211d02f624283d48177104c0584087914e242a041c8b91a5d00e6705803900d901669348082807300e437e8f4708463a2c70587331e96032c79e88f900ba1ccc7a583f30e26032478780cb1e7a01c405d86350ee100e602c803880c3119c66e40599e9a1ccc7a584e300c100e67a680591e8e108c745803900c33c3c0648e0a807301c402e87331e960fd43da80b300c202f43998f4b07ea1ed470580cb1e7a08e411a8f431e6e059437186e10d9618dc01c82151e9100e605980391e5606a470882df022e021a05ecf5110b23cf4067805d017a1ccc7a583f50f6a02cc2cc82330f6a1b2c1cf40bd9e1e01c43998f4b07ea1ed40598061817a1b7a02cc6411e9a1ccc7a583f500b218fc372816480b33d3402c80611e920da404a8e0b0196032479e8f0f047608d47a88f3705ba161c7e680390e3212bc7958ebf01ca06a48164117828a3bc2030c7331e960fd40b286e10dae18dc0308f3d0196382a030c7331e96360411c823b046a3d0c7a88f3708463a2c01c8f2b035201847a280531c1603244b086c51e1d018608b8485091601847784961813a02541b08033074e153481a405980b2190674584238182382a0b2c7b50e663d2c059842280b31ccc7a58f4d07ea1ed4059807108de3b6c02c81650c821b7a47cc5b31ea11ed63da86fd8e663d2c2358e0b1e9a032c06080c91e7a3a2c78787710c6a1bf46f346c78132026c04a8a41148a1b1a42cc7330b663d2a3dac7331e96382c7a383a90d863d123b8c039205e3caa399c0cd1c151c4e3058f428d8b1c6475f46c18ece1b02356cd770c09160e2c186ab9cb6134c26a8e7e86fb48b48d642d98376470a109c21305b20df48c182f28cf317f452984d523a5160e2ec87010a1a446491a44f1861a3d62240c0f30f6a41021dec6c51332295c07c8bcc8643105c8ab904106410d164f18ab101f224aa190c52f23a2105c95e85db068a0bc4302832107ca098c83784f0868b455c085852f082e388c2ed834505de35ec190871312c2368a1a2d1d10a5e455c0858375082e388c6dc83450ae215947538ceb18e60e645ea4345868a12041de8b030ac62b92240c9e10ac627aa1dec3990ca10d16566856315ad0c8630283e504610c062ed850f20690b2e972868b1fe240ac877914d21e907f65c581fd193a23e46948d5f1e26356a0fec30119aa07f462b82f718162a3c1658d57030e1a7c192812902561ad435d8d510d1a1c2c81c914722210b2e547830119aa07f462b82f718160b2c2dd812902563544264819b064235020fecd5f03fa0bd45478c0b068a0b2c8368d5083fb07f46058a8f059643d40958d51068b2e2c16488f91ab634a41e091828597302c3518fe7207240dc69480f3222206ec14a8d5a83fb0c0466a8c0b03f607f454790b71aae061c3b88d29025204ac72c8d5083fb0b2c1808cd51816)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x7ca223cbdd088e2ff209ac43b096a36442ee82ef1fd248048bc8137026a080c26380b0888f19445e0844717fe2c9455a825f142a14346b085db104a166c9a08e7b091a165c43d87b905f607ec1da803317e603946019035025618cc0fa8b9b02123fbc22944478a6213245fe8bdd088e11241c085c08893300c59285db0a6220940848e390e4a1ba4328850f1ac20f0416f8bf2888f2c945fe8bdd142a13240728bc1104a185c55a825f088e2e6c224865117e6143c399810925d20012264cbfd17ba2c944128f130ca1111e2238bc08957185c7ea449f8ad6388c70c43038d66473213dc59b060609ea246c59b0049114e03485ec82bb0bc42f387250dd2176c30d800517ba05344098109142a05745f94449904a160a223c87301c90e1e287801d070e23947c18e1b227644bc05783cc87830f0422344238bba1f741e4d36b0805024e183860f1bd6166c26a809285c3126c170430f88460a6216fc57f1c52045216bc20f037108ce5f7882c83f30c3c51c41d9a4ba491460340e581ca042463781d9193215b45d78499147507665a382df01ca042464981d90aea4c343808baf1302388c07e823283b307e46308baf192a2b4c649886f13020bdc0ec41f995a60b7c16b825f130207e433f86b90d0a28ea16fcc6f0ae22b4a16bcbaf147606ec16b8c9905be324c637930d192a15ac56942df81ca042451d810319260b7c1e48e231b710f260dd8a3b05ae326464980e50212040c16f8ad3168e31e41e485f10006443c2578c8b22ba1bc435e869525f2305415d898118c241dc8e443c99b5641fc85f86e686f317d476542df81ca042a16bc0e50212324c8e18499175d0396649847d193203940dd82c1a2ca081a072cbaf08fa32646378ad30ae60b0464a85df0bce1c943468c9301ca196c1bf40e5968e2ebc23e8c9918de2b4c2b982c1192a177c2f387250d1a0a2c1388c930386071407285db10de334464b42c188fa32646378ad30ae617b4392868d175e11f464c8c930a1a12940dd886f052203cc63c8b4703eb12d44a440e588fa32646378ad30ae6324c60a85e10bce1c9434681f5192a143407284a483eb11f45d78ad3192632642b48c150a62325c48a90c083b330540ea853103b20b0c64b914b0071076660a856503aa313c23e810901fa07d40dd918506ea386c64b416f8aea48e2072c1bb23662eba040c47b09560d0c040816f099218640ec875f014e1fac16f84ef18c6392c41f85a71136152c1bc918f095612347fe849f0ee648ac1e48b8681030b7c23f81d9107e169c26486190ebe18443f584410db604a40b88427259a05ec78c844901022a445a78b2d11662de2040c16f08fe132430c861105be1b6c072808105ae0b046ba8f98889311fc30c8f1902de03942558449010244341608d7488930b7c25584c9088218640ec875f107e169c3f586110db605c42138e4b259a226c0b780b106f21dcc1e4c67904590b7e86681d91c96132430c875f0a7618444f6816f02e236b416b80a722423ed47fe847f239e176c69240e583b203942868ffd1b62042a072c4ab099203940ec883f130a0f247fe81070216010c2ee843b05be431a1e4c4c9181a042a16fc1d9107e169c26486190ebe18443f586db02e2109c16f4379819e034c96641d986f2132430c81d886f31324255879486231b3469242df8f9a464a0ecd18f08a502e61638e0280b302e402c416f8fd60b7c0b7819103b105be96682df2666132430c84ab02de026459583110ebe1adc29d431189564ccc681416f85be05bc33042df815a132499984ab1e7612320b7c4c926661fac30c84ab05e2443c2db844902de128416f80ad08020f242068139259a184c016801914360cd495184f704550b7e25584c90c324ccc2db844909421fac0b782f10622184416f883f09b62aa42c38265259a031c116416fa66612ac0b78fc4862312ac2648619266616dc22484a105e20f3c017813921960264188837920911126224913f0c2116de30c84ab0db617347e144a591ee081a216c0b5058e1922002c6e112aa25742ed8005096a1d9a002c005085a12063dc8650885b255400289530dc2176c30d896324161cb438589371f8a12cc4ad841f0b721392002c6e112aa176c00284af0ecd00164af8955000a258c71c87250dd2255c4ac842d22ba0dd42bf90b309010016002825b12be1b844aa89030bb6186c3a9891f126e3f148c882f1096625644ad85bd129e423409585b70b3a3194898894d242a0c3427d895303aa107c77b400592ae129400286e1094a25543169191126d18b63708955120612942de894f12b204ac30d908d12be176c3a9891f126e3f14259895b0b6e16744a6921512a6075477d841f1dde1b3c77b45b7923e257c37186e10576253490a81d50b6d16f637085db0c3623ac79f8936800b1b844aa89030b2a47fc34385010ca212e417a8307129a19f44a7800512b112964af89631c721cac316896312a6257c2ef86c50dc2176c328850f0ee2256c20f869d0b7a12e42ca88f50b1a3e3c25247718dc2255425987679f8a24da2e0c5c10ca11b864a8895512a6257448f890304be1b847ee90ed12b51cce0a684b5139a252238cc76723e91c4e30b918f062609f46e547058bea00e237ec2bd0dcb485420244738c2e47a4189827d08e5129648f84a512991b8e2b2891e8dc3) (ReplayFast.packedGroup 6 0x42fc33a84291ca5020e3a1850f0a3a105400184390bba1d9c37e847b08fa11743b0833b066e020c12482b08ec3143c083804f008601246b781970afa1d8237ec0030872177437e477199f2021c5ec8c771a0247945314767882a11f42ee84390e86117405c811f0a1e1474001876705724cc41244767865239923b0c2c722a62c4c3d7915e8dfb3a8c3e686b31b1a041a0bcc47d003201ac23d819709ee047c14085dd01720b1c37e82b31b8a05e4371c6cd0ea637a20bcc17909ee00b400184dd0dc502e608f8281005a02e43e04753932a273a3a5c98b010d1bf622282811b36417a371c23105fa022c4cf46e18bb6446476a46db89aa370c97946d59f8e08b2362d2a3000642e2360d2930565030e6b488f50c36176c1788b07045a0d3c0618fa08d730b0c632416d95662eac11c85a30fb502ee0b680ba8d6f2e044a3818314011aae128822c8d4b026c82d468f883e411a33cc38f009a08c2337c6d31f1e163227ad35b09ea289407e8a06839712cc0e5466181d2372232dd2170ea913f6202825509fa0d2a313c9b117ca345c3138c7e810b3fdc042462d9b9a211a309d03901c909ae7fa826a8497093412545f1a44e40a22e0d243007916f62618dd10ae507b60cb85f1007907ae2de85c083d307b40f48f0d03de3c420f4c1eb03d23c5a0f6cf091e0e07b478545f18be605a22e0c9011276061c4a245bd93fe2d5c4fa45b997de34522dbc4bf08e24aca2d3c05f0b4e11fc07245a7930e25ec02f89831cb625fc2d38e1b08fa06ec483897d000a1ca433745a780be185c4c1897b1cb642344bf8087083e143c48385d906ea0e044be9081022a1ba449c8707000613ac302817b07c20f9439e4583a4420f3a02fc05f13050b662f082d880bf262400285a70b6e16e44b282730bc2017c4be91a5120d017e1c0805f0b0516e630c8d7b000624e22dbc5a712ca00144c48207037640942b680868b4f25ec4c48005120e24e400189871fba3a0c2878d61234a041c2c1897c85b33f9c39391b305b2179a043c005010e26944d1876101b6265c49e8f1312f209d448589a30a1e169c8d289988b4f129470f81bb0abe37c2043c0870b6e25a48118979000a268c06d8997127a464484984b50b4e242a2dbc087000a268c06d893d21263c844bc85b70376265c8c884b51216266c14789988b6f021c4d180db0ae61ee44d0893d21260bc4149921503aa00e43b08e1b0b6e08c49128265065e1f6c83e45b787ca265a043c0871346036c3dc89a105261bf42b945998bfa463c18987d123d211cc24d8598810f24f44b480050bb2268c30b8fbd12f216dc4cb80db221e3ce4257814d010e242c4cd88e1133116de4d18fbd12f2036c2878617000a1d8448589970e66084c2d3c9990596266a2cbc2f102990d161a280fb01fa276a2b9c9310582176c494891d00063ce2160c929058215cc2cb892f007a107c2fa85ef1256176c3a58933123a000c8878813125a1f248ae86e90e0e441c73e84eb112a05ec13291308b2f23fc2b9892b1266105c85981bb06ea20ac002457388fa0b0649a8573058206ec49489350ae600142d387250d1a165a2d5c1bb01e60a5410345a78bd617b42f080691241165e32d85838702389a2b9c935125600148d288fe8ad737b46fb44c9903e21b2187d367061d10ee72b86c086e710e41b940ad815a13221e3c43b078d112630f844882cb03440b241f5803e07d229fc4af1ac514ee36a877481df1dd407744efa3e639da264c0af20890f1e01783c6889302644ce423d820610dc0958785260a1fca0d2c0f923ed00f60d284ef15d2278401e88cd159a249c556848d0bb2060c07c92df15ce2b8c2578fc5153100f606d803d047a12320d2c0db007a12340d2823d8bea105c57741a589de2ba44f08adb030e065c2d5403d93c212340dd8aad099200f423f8ae8807b069455f91b30d1a1ad4349870b04e6036c2468449047a2b6c24680db15322bbc5718f2108fa00f45668ae505962b9a11ec1870d1e0c9c17a823d20f9069624682bb124e2b6c07c818105221a4c346870b0d6a0c9c19282f520fa12e427781a515d113be23f848c89b73b345e944c993c22ab40dd84c909b62b9408182910d261a34377848d0c2e4574573808108e22ba4493896f15b513264f08aad0376132457284db88fa1232264cabf23661a4c377848d0206185c06d8f2922ba2b9c3558ae2891b1234571449f90f641448dd448d81b62bc42468aad1532176c4f091a514ba2b92246c48d15d2036c7ee80031531017e89a805e891b13845748adb124e06240cb82c70b5511263dc8aee83ff33b48d28a6083e713dc09d415d89320422033c447164a209432880670d4a05745ff851503fe0bdc73581f282bb2ff45928447104a057460182f702ba300c328853122962ad45cd81d500722f442fa849e82bb019c3958e3880cf2ad403381ff17fe05745fe8b9b0ca207548a582c3007107fe3288c0302ba2e6c5928ab526561c94350887b088e2ff428781f381ca1efc0ff415d98061944223815d266e2ffa0aec069088e2c942ef815d17f9019e2238651164a0bc45ee9345021228548c88bf30c3a209417b8b9b17fa1ee45bb91af156a2ffc8a580e5211a2f442b285e303aa04ac3df8ef909c61bac40581bb0a4e3bcc0f98ef700ce37520f9c5650e2219fc1d4853f0b66)) (q (ReplayFast.packedGroup 6 0xd7c21e80030872005427784b5013e025423e80830bba1d0c28f91511ade08a41f181631fed063623d80950852036c04a809f0106000c21c85dd0e860d9c0c6836b0549063604f8743012a020c00184390bba0eec277801d054904d61b590111b36147a088c09508fa027c0418003087217740888135003600740248d6f19d247bc28f818d1b364bb415c8cdb058d063609a801b01060254001804919d208c46b7820300860144088917b08fa37e4175862120c6421209ac111000645ec04a847d013e020c21c85dd0e8604d40c690110066147c07081dd0aa21174302860905663eec0b18228831b044404f82b90e864bb400185dd08ba0ccc3024135813e1d0c08880030bba00c428b845d0c0a04d4976809f00060d8209ac003013e1d0c28b80310491044608f8083000610e42ee8135022212d47f580e7020d0446088877a826b028c23d8121023e000c8bd847d026a3f2c3e68107009208c4834818d0bf612d435786e2831b11ec04a847d031a1b342148310831b000c02482310242047c8bd809f0106063426984c703f104d604f8743023e025404184390bba0aac818863507e212b429e915108de45f48cf855b026a0b72077c4292109039e25a818c8147025423e8580812b028c001917b012a047c10c80e6812b000c04f8743014602542898439245603bc22d910f06c3092417ec333057103be05180e788fa413a051c09f0e86149404a8511087248ac23e808300060b1c0518463012e17ec0738e730142459c75140e781ce03bc6db40a3812a11f4163845d13f1025604f87430a22144c21c922b08fa000c2ee8e65023e0bf425884b5012a3b8c3c04095802e0254051813122f62f5c215852507f50bf62ee809f087248ac732811f0e86000c17e846307ea45ec10c42fd8bba027c21c922b1cca047c23e8ee3020d0a9628f90c50223006c7c6409f88fa174c1b081110a5223941bd847b0502020c001806b085215fc04f82c712e629441d181699fbe338204fc11106c2174c472837b013e0a040018439020e118c09f826304ca22c47ad413f8bf61a6c898411188fa0dec0b4813f04fe0734025808304fa40bc38a8361022211ec04f82930ee20ee41528581033a10a433a864a827f09f4140808306c2044409f847b013e10e436682fd08c6041c0248581033a10a433a8f231e0a3a6c0a2c14515210bf613e808306c2044423d86cd0ee209fc0018ce920fe0bf41dc82c70b02067415843b98b0242d217ec5fb04fe09f404180030a320bf21bdc361050209fc13e80830176041c1af4361850209fc1dc83c700f200cc10c837b20fe11ec1b0847d1a2a1c8421485810cea0674729436188fa0ee413f8281078e01e4019821908f60d8483f837b058e10a42c084d79fee036a1e3c47b04fe0ee413e80830006117c67483c7239a10f445c8a44878f09fc14083b9149e09f404f800308be116c2ee847d010610e47078605078e086430d8972878f10a40b486750e7a29aa0b4c27102d10ee613f827d0106000c717409f813e11ec2e988e5002e065c5d683b88177000c21c808d002a013c674409f88f6065c04f80bb0b390c460ce85bc817711f4188827f0502027c01980030176053415183411f623454390858109862bea1dcc27f04fa020c00184390bba0bf40ca8dc08623027c00180bb029a0a0413e85d301060864296923106220d040ca86d48623167404fc003013e11ec8348ea282ab07348bd40bb88f617742fd8fc5032d020e0aa80830502041c05d42058afe14a20cdc07f1b29055605d8051009e012423d8155096a426c1f783bf15d9055623e80830176013c2e9916d062102ee041828104fe09f42e98439078e007400a80bb040a135c04b91ed02aa11ac6b7819b228a0b7430a42058176020c2e98439078e0054281858b082200740548a2f074d05a603486cd0bda06ec8cc8bde8177020c1e385d311ca10e400a847b0176014c02280db08523f7c84e83ba8177020c2e983c7003a10e400a86890c4e081423e827d002e11ec00186cd02d20224020804d08c617ec3b8821d0772162c9488fdf054a0a8423c80bb1b5e0d3c3a943b98772369491946279ec216320b4c3c7000608c40b4845b217e01520b4c439078e0054041827d0d9a1a2423e85d311ca11ec00185dd08c61dc40238627032e05a2313c231067610a42c08ff682d30f1c21c8463008e11ec00a808304fa1b3423e86890ee2174c472801d00061d4c37e858b0c4e05a237ec3b923aa0a946f44689810609f42568feb25e51316140827d0d1249dc0a043c7810609fc1408003078e45ec019843d098a11f418841699cf605a2313c6cf17f105a62bb816889df41fc5338fa487ab189c53643c78106174c1ea80830ba609fc140827d087200cc74083c70dfa118c2fd847d0ece13bc29447859fbe471404344ef8afe13bc2cd8faa8ecf09fc0e646fd810609fc1408219039916f633a8f7c8b0b0c6c7ac451b8516019a041c47d010611ec3a1850f082a065c163857d16260cde2658f1e810711f404187430a36143c28e8415000610e42ee8337004e006408f84f7049215f4589806b0f020ae419783310b790cde3a1850f0b0a22e419b826502d90cde287851d00060cda2c2c47d010611ec20a8743000610e42ee917b11920054287851d0afa2c4c158833785fa161428042b18e42) (ReplayFast.packedGroup 6 0x11c3a180ff050d011e287804681ff009c23e804f08f61d0c957912b01d2475426f84dd0c0e0ffc6c9858d21fe086c4e540f19f7214748d440e784b6010404485dd0096013c02883c908fa11ec001859b2682057c20a851505f607ec10d821d006619840769035013f0b140cb84ef238a1f5c2d389090c66241204cc0410096014402785dd01120f2423e847b000602643a1809f0b364d040af82fb0436087401984ef0cc203b481a82c5032e47141af87d70d9a246a04fc04b08f6013c23e80510bba0f2404480990e860104001843912ea0b140cb932506be118c21491a30c4e17ec143821b220e03a427783a70f0902662878515008f19145898043858a065c19b40418112014423e804f08f6012c21c85dd0036006414385d7082a01043b08014808311f4027804b00a2006c00c82870bba022421c85d70a1e036c322847b0852010469286cd00a60afc83d4041811210e4022804700860104112846281131774025804f00a20f2423e80030c362acc0a68671011a05b404c8265079a39ec04f8089070e08c406d8053008a0b0c2be835309f641ea04fc5dd0096013c02883c91566000c30d8671029a0f3473d83a7011a05b4132847d08f6027c214822d1f06010406d8c711dc1027e04f804f00061774046816d0c36053433880a31566014423e804b079a00cc73d83a701ce10e42ee860b1c0203a421140e79cf6099446b80db18e2073411884ef018e3b8204fc04f0006023423e804b0d71023600b809e80a3013c790804f041621ec02580030872014425a814d1cb60c544e491eb175246d4304808d1bf10146027820b10f611f423d804b0872177444882c500a210a407380f10bae100c3d48da10c8a46d409d80db16264c546f240f18bba10e47dc804f0ba60a147e7823f06b6001c23185fb196d039e001804b009e21ec028808d041623a478d82e70a060b6c6fc408d8416387447482e7050a0c5c0914051a25222fa027c47d0023012c0018011014e186c0a6804f09aa37ac398404f8022012c05380030c360534458804b0872000c00880a70c3605341e886cd1fda11ec2ee804f038a01ac16188cd18ca42348b7830d061646fc214835304ca2c1c11c90730fb610442bf8f7f1eee3de47fb80ff1e01013e0258011014e000c30d814d0d9a177421c8fb9039a036c00880030096029c30d814d0d9a11ec029804505860ee2008c47b0006004430d814d0852012c21c80030022186c0a680e70e62023400d8019050e32042ee847b009e0b0c33a8eff1d962a4409a89d8809f175c30d916f003a005c00d800300a2013c024804323e208ac28f8265218e08e2073c0110096400a046c04b0586023205dcba913560b9a046c0030022186c0a6847b08721774466916f0e624234046867508520d4c9b08eff01e2051474a408d80060b348349006802311ec02582c5032e1d4c078804b058a11ec0cb875301ce023403d84390bba12d47fa80bb0022041c0198e0f239a0d7c7dc9151093a35ba008cff5096a4aac23d8753032e10e42ee802d01c203b48e6835f0bae147c08884d302664bcc26a8eed0e3e1534285884b002216ba088c775027a05c428540bb9fea01ec23d81970ea6290405d80e1023902ee2ee84390bae159c42b9212811b11ec21c801b0032007407884b5070602ec04683ef23d6131c85640e788f61d4c0cb804b058a1afc08880e7024104d607c811e81cf11ec07380f08243044423d8753032e012c1628439002a03c208fd099176d04768e68d5c822311ec0258753032e0b140358de881e310a433a8f1c81df416411840d385860d4a062c2910ca1028e018804c813f00a49b38154809b147410486268097177421c8083013e0254026804b1a2a4312025c04d012a11f404f8083000610e405180c508f6014c02780450096005406984290b02036c83d83bb08de0ae419783c281a70b1c2c0819d1c69031621c85dd012a428402640a38872027c2ee9127009a025405184b5213e10e40418095009a027c2ee87430a8a028c25a84b1026a40bc07740a38bba013421c8fb9012a47ac0e6404d812a11f404f808308721774088847b02c6028c062804d06be000c11d80d3033a0ac42619196809b03140b1809f0872177402680d39c0e1402026c16301460314298809508fa000c04f811108f610e42ee8681009a12d400a917b01a6417c08e40d3800645ec1948e7102390136390838d009a10a40ce867505623d7479a8f6d227a3a6a062c09508fa044404180c506be1b346ae40c588b6000c8bd8163013e025421c85dd018a08c4026817902390316001917b0bba034c3028163043a06e404a849d009a031483f80a3013e044423d847d087217743a19127023a0e3408f83e3024206340e880f108d6419c2ad41d1813e1d0c2a881ec831b13741d241218a9a153c0c640d388720444001917b0146058c04f809508fa020c2ee8d6f048e1d0c89386051b82034c7f4831303a2142c7cd811f0242445c2638d6481a7091c6e08bc703ba07b46cd82c70d8609b406984d683db156c23782fd25d907762a6854f03ba1ff47f48eed0275077608f8db7042a0ae20d9d16f0626183a0b1c09508fa15f404a816301b5063616387af03d9058e0c6800308721774088843d0106025404f87430a3e454411481b3096a11f40ee846f02c64bb20eec18d0222))) (q (q (ReplayFast.packedGroup 6 0x1c94332805f0ffe0bbc09a908911c643cc3d8409980a23fb42f6405f80a2017c04c88470bce15b401e409980a202642f085df0f5a04cc40393370ca104ce02885df0f5a178404c8133026e20e418390af0b36216a099c133026f014402f8452826719cc35386f900a217842df813300e601dc2498848826702640288133026e17842ef87ad09aa186c3af885a826f014402f85ea826711c404c41218ce6207207fc8270ce621c2073c6f50d4201cc03b80e7024219cc07f41218dea1a84433867301cd03fe877886a81cf01cc03b80e680bf1c94350809900be03fc09989f9026a3c8428786a100e601d4090880711be203209ac6f5026a236425788b6826b01cc03b90ef0082232a099c8ed104e19cc790887082431a84339868d0cca0144039807110721e348d9910b03761294433411390ca07d443340ff8ffe01cc02887250cca01c43fc87e10a1e03fc25287df0fda041e885877c81ff1c9434681bb23661f7a07dc27b2181039e40e90ef1041017e02f809881c71944339887480bf017c3ef865100a201a403788f50b3e12e4033800510621e0a02fc72501c61a84339805100d2179403780e710ea23d425c87e50b3e039402f88310f19039e2ed82ed04fa206c8d38305016a186c28088f52096496428682e081c71a84413867310e202d447640998fd2038c39286a10132039c7de888c81c70144229809990221fa441e8051014e01bc44482d90d46039c789887e80a3026407180510fd1038e02887df01c6014403980710e9a060407c814b0cd21aec8e487ba81c71df4028c0e308fa041c028809900e601dc03880fb104220443c18067103a10dc0c38b6281f7041c071861700a2176404c807300ee01c403a80ff032e042c07d88bd021222043b290f3030e054c07c91e50cc62d8c74f8ead1d6a21144338ff1086a49cc1058de3036503ee07d88d1110a48dc3b440fb80e601dc03880fa81ff01443d0879d01fe1d12083c47f01c5014602880e3013202043c1881100ce43cc0c386690d7643ec25f405180a2038c04c807300e2041c08986170242218417786711102442c08188dc8243041c09080e321e6061c33586690e1e1aec19282f50b9241f2090c113020e01cc03881330d2619a4090815082670484436411380a2038c040811301ca213c18984be8227038c23e80e30c2e014404c811310c2219c91b87568227038c30b85d905de443425781131085041e02880e30f1a185c1778671020d044e9018497231d041e04c879101021e9c07186170f3a48dc3a2405180a2041c3c186730d4202043d380e30c2e25bc3a241078226020403381070243020403380f90edd044e02880e300e601d48798663205614241684051890a026403980510f22204433986a70cd206943ad411190ca0c3c45740e3900623ec07181130cc640ac088887912ee22ea089c0e30132223c3db90f30102239a071c7b70132223c46d812121e6239c08987b700e601c4071812180e601dc3318ff121de200c02088ce823b03f408440c180de02c40398075180203046eb40e790c219cc4084099813211fc073411388f6233a073c8fb01ce200a07dd0ef0de6442a073c7b70132187c038807505e2402c46780e70d4e044443c820b01f637f41748d71106a04dc92881031ae503ee3db807300ee01c446d90ef0df619ac07140e78f6e01cc038866901c7442c41a409981c6026407380fb0eed0446339883481f7038c04c80e711b620d407f88cf0132038c07388db106a01c42ee80890f6e054c8f2885f153a21e2073c11101f6039c23e876481cf03ec073807700e6047424884930b8e16fc2e18435097218742ec847d1bd63ba447a907d10ce211417a84890d320a7408988cb08f2441c2cd83c9074d047603986fb0cd6069423e879c81f71fec08e800501f61e0a08ec07700e643bc37b86eb0ff61e8c0818744822301c4410876908fa22f407e810710d6408c42481530f41041e479867281ff03f43fd40e788fa2072071c07300e2026407188351cc221e433986a70cd21edc88588cf0bba12b47e2880281c7038c3c1807300e201d40028183029e198c81580e7101a0b4c13b8471100d03c62a4928881c7186c03780e30efa0bc417b86710f0e1e743a280e70f1a3f4c7fd867281cf0c1c25f40e380e6038c256909323561d343f291050349038e039807101ce0544071866681cf040c3f691911155038e3758fe700de21b414685c7089e211417b87ec813301bc039807111ce019c3d387f505ee213c336876e80a322140408886809f12bc7e2404d8c26019a023d1c11be501062ee804b009e01441e4847d0006010404c8ea3008e166c20a90e105f600cc07680e30d7e0134281835f009e011c20a8041009611f42ee80510792022400180991d4614542cd82fb0066198407686bf009a4384071850308d633cc363847b032e0b14138838107ba08c43eb81bb0c9e4714002874b1be2246a026d3410b36099c99e8580808f01444ba8003009e026475180410096177404483c908fa11ec1628197008e1d0c992804d006603a403580e708b644ac30291d509ba181c2c58f9d079a0e0487f40e788f610e41af8463085217ec3c29107074d01362ee804b009e01441e4800308720134078835e8133012c028804f0bba022423e847b000610e404c80e712ea03c4162845b0c0a) (ReplayFast.packedGroup 6 0xbfa0d2c17f198a05e60bc847f021105fe60e8bbd04e6069466085e502fd06960d28cc5183a1784651856d0bce1c9435080a7177a06cc17a934103f6429462e887b16a506ce2cd86150f8a12e434e8108834b05bc65f418d9c36235c7418207070a293a0bfcadd197e14c4662857f147e1c94346828b0376105c661417989c226346518109148e2ef43a481830d1e042c0cb8eb10e0e17d43468cc3197e231c20b4163978a2e420b0c109088e039407e839682ab3e9c86a852e82a718dc8284151a266081a0a7c3131b75051617785db04160fe41ad8f13239e487209dd02f0d8614b2096c1c51ac2081a02fc61b05da37ac0b083071cc22b7c26f813b23b6017a067d30d0a1a14b430185db0c364354067814f040e04b43078ee9065e05442308459028a11dc97a4151825e11b40a2412d8c061434067814f040e14b486a861b211a4c342cd812d02a204bc6c78a9082a3180c28680cf0a5a435498684611b1e2812096c59b0a1a14b429586030bb6030c674854108b248b2067c61b066a033c096860f22f642c20a7c50d11ee12cc9868482825f176c22840c3829e030c097414f85e245ec2e78fc50ba614b4295861b0baa0bdc2fa924708b63194186814b07ca0f6c118822f160e3e8c8b7414b9fae48b4143412f8ba63472061c2f122f6174c296861b0b9e1754097930d02960c2447a827d04fe3a1c8b780c309a2120a0a5d30d0ba614b4097861b0296400c28c414b8ba614b409785d50b9e45a4006814b0b4a0bc48bd822904ca45ca0a5c2f122f6186c2e9860f0aba3ba43f1830d081e343a097c5cf1f8a186c73d8a2d220e0f6c09740138026190a0a4c0130c4505168e280508287012c2414137a0563fc4095824321e904d622a8142826746b470d92a282430bb436e82e2822730b432f41118e4a1a3403940e196c203845e78a59234a01046724107a4de029a07fc1f3234d038e1f586cc81c333e4060c0e1063e038c15e80c081c7038401e8bcf08fa33944cd80fd01c6185c91b90b719e1038e5e782f5062640046de8c6c81c311fc06d8ca501c223d4184850105763bd4055846d0b4637ea070c0db01c233d43dc8cf681c3266c06085f518522f3c23e8ce501fa00f4298856503aa4854065c10b1d810306614803d01b6185c79486e519e902ce91e8b548133107c931408f86ca0f3202ec0fd1dd5016631e85dd0d6500d601a806d01923c7c0658f69013a026c83f8e971b0e01ac8178f4f003600747998ecf074e00dc2988639227a189401c873b03be3b7c15784751b3500d603680c91e3e032c7b480cd1efa02cc83f8e971eee01741f9806b1e9e1b0c01a8ecf1ee637940a48087007a016412e817e811b41fc17890bf205e08c203bc03d1bea0eea03ac32b061a09940468ad9230e102c2c7407380ce313c28d407191ae1254302406f95921584563405f827a04ec00c80ba80a327644d88051138e001402f85a71236252c4ea85db0a1e0b2c6b0932503ea26f202fc9d50ef23c4c4a54051888213544d8888b13b101260ca871c802b0cc40cb401380a2004c392845300261c9404c8051002a01242f085e70abe15843d6851500be470c31b849e80bf014402480130e4a17842f385610f5a005404c887b0ff101263e1805100261c9451f87ad002a026443d932b0fc10056009872500a2005400987250d320264028805f0092178487c85e703a6157c73b85610f590126009872500a217b4403807500e635ac0dd80512386214a00acf931071004e08887df0d4219cc00987e5002a004c07186a1013201240dd80ff0702386a024c6a10ce6112c346829101e6044c07f401580261a8433988648027038c37a868d0222012400981bb05220a2c07985c7012e01cc03b80148027004c36680508093004c088805101c6012410387f880931a340dd81cf236647bc42140138222038c009804907020722024c0e30d1a004c0dd829101e60a2c2e38111012e1fc437a807300ee124a009c0e3096a026434680130706386c7f08049078a1bd40834049896a1a341c18fe10dea426c0248097020d005624987f0802701bc34680e3002a02642ee8013006200bc21f401381c604440908013052a1fe2009c06f0132004c107803300e601dc0708071203e37742ee80990b1240d2038c06f0132083c01980e100be0c7c02885e500e601c43418e790b1247bc162401384e61714028809900de004c060808f180203844508033094a0512060c09900de01cc03b80751dfa164407088a0811f026403783bf07ba386c429813300660384047901701360302009c2730b8a12d40378295026a04dc1ee8013028b04cc429413780ee01d479682891d8504d603880751d120a24004413380a201a404c806f005a32a428e81b91a42074c3d6859507ed0486088805f00a2038c346831f0bca0a340798295067d00562ea8271051a03cc21e80151481044602080e2820f01cc03b849311a9039e14c81bb05220a2c079827103ea0c3c6d040e38d42026403780e301ce22ac09088671e26230a073c0e30dea01cc03b90ef01ce041c46a809912ee1a8407f410780e61994038881722161e62073c07700e61bd487780e30d42026403785db0a1e041c6b080e6820f026440b88ad0ce60442073cf130782039a071c7ed0fbe01cc3328071020d026604c87250d42038c47685db0132)) (q (ReplayFast.packedGroup 6 0x9945188230814b0124000850f027501d683f8fa7076d0006067804900020294003861b04ca030c00580751fda0c2c81e8335065e08bc04b908d018a059c3eb8523025d03160528001061a0354003861b018a17846828789191a2c1a062c00701aa08bc00080a504ca030c00580751fda17b4392868d019e06ec06240cf8112001a061c00101aa08bc0528007061a0124178917b160e02b430d8097040e42340618e1b0b2e470c19a832f09ba042c2f687250d1a4104426804c81870124003826513f2025c22688b5019e030c11990c10a263822052c001045e012400389f905e20294103822904620f9409940c5818a3fb432891b311fa1d8a062cfed0bda1c9434680c4814b179406a861b000e0bc4069800705e2000406a824f014a157c7f68e7704c102961178001000e01240e182f1061a0c2c05292a3045a3f0444d40a58c36025c117908d000205ec003804903760bc4751830d061603544fc85db0a1e3f0427d80e311360edc25c804107921d7c77484b71ce602941f4844503560b92000c0d50092001c4fc85e500020b0c1a840e383a204442f64001800e0994131861b0c1e18440718049045e03541788f590fb60a7c03d802b00f201fc00088510eaa45ec45181190152149c1f483fa845f035411742338bca3472117c5e52005035606a8049000e27e404b8095096d08ae2bf823281ab186c00385971031001e04b804901aa001c11580fb8c56190407d422b9fda05ca112c61b1af612cc7ed84cd216e0cb421241ab83564a6a10ed1a5182503ee5d084a5096a0dfc1c0826a800f001c28085a3009209ec2f280d51396453c47a830926ce143c2ed857f0a5218dc36e8f250dc1001e024827b0bb6025c2f2861b000e0bb41838deb0c1e14ec386857f1c09001e024800701f500d62f085df188a2e7c24c8a2a800f012413d80070bc2177c59d40078c36001c30882f501aa012404b821d0a1e09ec130912f037644542f2803501c2089459485e70e461a5c5498b17180e2c62112d025165e2cd414789f2806b143c2ed90d90afe14a41eb83db065200d2003c049000e176c94b421d8092001c2ed90d0843715fc70f40078092143c10d827b225e179422280070409086e024850f0bb643a42eb42158a1a467484b852881ab025c06a8049040e2f8c8098f8316d908461b28f8283e7414431341d18866139a07fcb0701c71844209860e81ab179405bc8cd00be02d41614049812e186c05b80ff05e201241838cb70c362b7c837404981fe012430d82f1029a0d72024c0490a020742024c0b72636012406a86cd01c6050e83a8d150c76427c84240e3880e41e206ac049016e179458980ff05e24c6c06d861b01aa0d046c38f390d9e462c01a82cd1f6e2c1a06ac0ff00920bc475180d51f5a101c0688baa81ab03fc02485e501aa23d4279814281ab02dc06a8411072218ec7cf83e70bfe39ba06ac0b70bca2c4c98d80db0bca0b0c01a4049816e179407f82f12636186c0f9804901aa16a46b4841101c6034a0eed1e10cf1038e30d85e51626036c8b3803481ab077407f85a101aa1b3407188b9160d038e07f82f10c360d3c18481d081ab168407f81dd0092186c17881f3012e05348c58b0701620d3c06a912501160c242c380e307d247849ab927e83bb186c27840498c3603fc17881f3080e077402484d104130c3430841f3849a0eca0eec40701fe02dc024820903e203fc0248209084e074636681bb03b9012607f80b70bca2c4c17880970c3604642188ea3069e031c02482f5046206ec62881f30bce40140e840ff964e03fc59c80ff016e09cc6288a0125aa251a07fc45311ea1cb4385842f09722e0435b84e6809323d4184861b00920d3a01ac0351fed02de07f859b016e2e1a07fcfa901fd02de07f8e4b22d202dc104c2f10612318c22491810161080e7259169060e37ac3de84491d6502de05b82f101fe392c2f2861b0a72034c0fccb0704ca07e207fd169263603fc10182f5060e0c3410482f11a1a08442d280b71a4602c458391250116224a108c61b0c1a45a405b8d2318a619442f082730bd61c8c34b829b03a6155c73a91250fb50826101830726362a245c3420381fe036c2f2861b0c1e166c7f685ed0e5a1c2c10190031fda17b4392868d22361e6c6918cb5170d03fe99b820881274cdc47a861b01260bac07f86fe841317940a18b868407285c002868f00cd07e62688baa83e72e745fa8a17176209dc09585e883db305c74e8a3c83a340dc8a18c16812f135430d8e6103a2184418682450d9a06ec04b88f503bb2f7c8a18c3883a339840e881dd012e348a0eec61b095e3f1410885cd0a7e128c3088ad90ee644920e8c097170d073e58f9037168507368aa86db0b260db491a41b98bb60d9420683cf222e0b742cd9235236a06ac97941b39c02235a0b9c9b90ca1025e04b85e50102120a04bc61b012e081c0a68ba105da25d204bc4ad0bb6186c854861b036605cc04b41b3a3da12b44fc932882e70e04398416382e614d42998f5680cb08fc03240ef82c62aaa039c68d00e61ba433280ef143e304c24c8b8e81df40dc5cb8a07173212f408a40919cc6456c00d809101dd0516287814482f332fc2ed81a511062ef46618cb116a6143c6b08fbd148e0f0462e8cbb04ea04ac0bc8cc508a61c9434686a1051643d40dd81fb0006) (ReplayFast.packedGroup 6 0x282c503810d141221ec4f8408b80ce46ec0fd80010b36114c392872d0e5e3a0c350870b0d7a022c20f84eb09ca12e43af8cf31f3617ec17a91450686023c0c3900113b5023e5d2875105a1022e0338a0d177228d401e40898ca207fc01a800100c6114c396870b1fda0224229872514ee017448c408982ba4694843817880d300d4084850f0bca114c39586d10e4a1a340348b45164240dc0dd852d16be0dd420f83b10726434c4e540758b4206da02fc2710cb101262728049218500ee22987250d1a081c0dd81ce806b000401d85e500ea00d493782f31fba0cfa01ac0010bca018c01a8c190aee2c4c08582c51c4900d603a80630c3235ec000803b05e6022401a805e81134d0416a87c480bf00ec04080e10ada017c591849913f9017e040803b16e100d601d805f16be10dc01a91350ac2406480683750a862f5201ac0350bce1c9434691e280bf018c860856d007606ec02f856d006a00ec21b87d30c5d01d603a803b163d01d603a926f00760e6a03ac6cd0076020485b8fa904b244ec5b680750a6e2daa03ac03b0d9a06ec86e81ce807700ec03a8c630c32441c85b84cd00060c6404484b30e723f742678427011614147d78fb30e7e0d8c0ee4089a16e0bd403a803b1f7a1864040908d01461b3400084530e5e1af4392868d010a2abc8008bba810b06ec1459037052209c4079863f1b6e0f7c63d403b80ea114c392868d0002021401d86cd0376194481b8c7c807742dc18c8003099a318c30c84b31fba022401d8427032640ea044c4b31d1900ee72586190076318c040854b084e022c76c8fb2810b0004083407580ea00042f28063063a02145898c51010202245f58a1717ea365c00240898f3616d2042c17700eb018c287812f0112023c0428075140d023e044800100c60c748a585e5057e00e486081bb0a1e04bc812807513b6075450c40758002018c18e86190bca0afc86081c326ce176c040807509663c4c113857f211a3a5c76781471e0102260318001063a0982042c00100c60c7486081bb010a1a543978089158e15bc01a8846811317942ef85e7147e01ba042d367206e0a44145876304e2051203bc17f15c240945108c21157a040c2ef862c80eb079c15f803917c22e540ea8aae80c70004053405f9642409459a4049883a0d5a003c0491bd6001c0b2805708fa23342fa8deb2046017c235924707a5012602b807500c6059402484f3000e186c05581f1199e01dc111860b1c6238842d98e3680ef489c819407580c613cc02480070c360cc40ca822280c723d483e833100c644e419685d90c3601d47e8860480eb41f41988fd9009247fc47a8057221207943819139065a01d41068801250e13e471890bd007901d68ff804911ea07c483e833100ae018c5d584110e06001c0b44063a3fe44240248007013a16a2024d2270c3645a403191ff11ea41f42d2832d22720cc403a8fd91e520324068804880c745a403180770bb2119400640778f9601c62a4850080c7018c15d83091535018e279922700c61a1c92d873500ee359404285f5019211ac8ce80712109021691380771aca032430d8fd91e5201262a3804901b501de2ec861b0052005c013847d0eaa0a1c43b8f29068e151c02b90aa80eb02c47518cb280c7186c1988f2901b613cc214805708d6012623e8716800f186c00391690a2a1d7c99b859b00921764031846b0ab9018e73d836f00190126003861b0b36183c183800102f64d741ea4007800e01240008d248093001c30d92270092408c18387bd0fa237ac46692150c1e333c8c38a5b09e617d479080c90392130c06d8aeb217a394a024c0070c36012415d911c809301242d192270b42001c0f886d3199e461c52d81910192018c19885f520fa050c261846b00ee01c623e838880c7001c4044049800e186c34383312239001e30d85db0092001c28088d70d0e47fc9108307065a01c40474007a6ce01246679227000e143c2d085a3113602140318c67060e17d420b863720a20482031c0070092489c9b38ccf0b46168444d80850bb6186c03a860506720cf483e850f0bb6018c232846d264e4c8c41d82b7042101d628785db0c3611f425b807508e248d40dc814b0a5902162ed861b05e227e4790822d072a11f403ac1cd096d012600384290a1e000430d81fd0cea15fc20b8529034e0ddc02485a100ea022424140758a1e18dc20b85db1c0a48d420d404982c608d2005c3450581001e9b380a48003186c2f28049000e27e400081cb0962002c276818f032202448dc850f0ebe248c46b400b80ea012400389f9000214341cf81c50386072c2ed800b1162046a005c007009227e4000839f001601d4725808503860bc42f28287004e07e409f4085885e000203ac00b000e01244fc8001073e07140e184b10396138404b85e50afe098405d830901864a8c03a80c50a5214441b88fa921d640ec31d809d0586042c8d08084818b176c292838b02964902061d0fd0bb6143c8598855212a052c0d940bba16e0002005c007009227e4000839f038a186c1788097060e3c8410191b1191e099400580ba8123001c0248001039627e417884ed032223d49078fa9216e44e404840a5832205b2000c001045e012430d800705e2179483f80a5018615fc95e81550d55030e0528049000e000483f822f05e245a4286812d1f4a)))) (q (q (q (ReplayFast.packedGroup 6 0x3c4c6b08c5b078208f407040498026185c29885d904be21cc039805f01420bd4343907d013e01245198db301c9012688682ef247601241298adf00ca0b9a039c0db04be21cc5d380730ca102868ca805e813f33b42108c6a812f004c30b85d91726309c511809718560204070823d181e44342598c24812f309c5c98a230206036c60d825f108228d40c38c250d6a367c3468c0f1e2619445308c3125f233b2042c01308fa0212047c531242a075420280910bea3d3c70c40858026036c01e85650a6202140449215011e2e4c0ea80390bea0ef4065408f8026021406d85310112491c90a89f9007a15941de810b011e02460ea84050bea3b02047c0130c2e288c6138c0f047a03042578c2481170cbc2fa84fe8113185c17b830901424d9c11140858026185c0428b1d16be27dc0818b6716ba12bc070823d09922d0405a8b30810b2c7400991ab0a620ef468180e1168206845af4077a446019a034d0250b5616d2009c01300ee2d9a009c0db0026143c042806908a61c9434680251b321292042c06900de2c72041c47b0049004e0098b3100ef01a4037c0410049004e037803d00d24cac39786bd0cae15bc2878013094a06ec8128b1d00e62e9a009c01300d101be246806900de143c2b78077177240942da81bb094a13040bc4077800201a2039d3671e262f2a037c001183501a65ec8a6300d2036c684806f1a02020467c82cb08f633ba037c0db1a12143c2ed8069059222a45b4806f19c635841e0406f80de32bc5b48d0901b601a467c812b05961a7c6778083186501a663b806916d101be5b48ce31a123c8463b80db0bb6186c1788bd914c6013c0a68cf9047a33ba034c8a901b634247898ce280b7016c012847f1a7d016e5f5810900d2310c06d805b136d01a64db8b0100de01a40bc406f804a34fc46282f716e901a669e8b7517d63ef4642810114e5017e2f190011ffe3fe202dca73006b3a74384868e804b0d74009c035002600948d28650806b004c03184530e5e1af401a800102f200940848a3516090096009865114ee004c03180250002179402d831304fa4acc8a9920119fe17f412b925880b7004c03180250bca15fc00084530e4a1ba43468fed14a6477c70a8bb5206e06ec827852b06ea056c2e9811502e6092436285b712210126177904b2475004e0128035000200cc009810902f22c045398d3b0ad2177c3e740138066000402d85e5004a004c15f91a514522a2c52689e90c62101451e8a0104aa078c0d888988027016c019805f0026469451e401388a61cbc35e872d0e161c9437a86e90d1a1c8c0198001006a016c012903720724b940dd810501ee2a2c5428a4d0f5627a436685df037a062c80091c91cb6056417c8a7d086e0454024862909760d64009405f800217947de833e80b700d40008033004a2adc85d8bc31f7e3012019c0010066114c39786bd0e4a1a342f280350a1e009486081a70376016c81b828b04e2017c037810900d228dc51a8ace80df017c0198025218206ec02d84530e4a1a34000828b04e20a442f290370a1e069c39786bd020601bc4ee900105ea4aca037c03308a61c943468025218206ec02d80010a1e0a2c13885e5034e01a618992b280bf016c01290c103760004019817908a61c94346903700020a44081901d1f7a27d202dc025218200cc229872f0d7a1c9c9b3850f0bb600d4000806700b604b40e18fbd00d205e45d28bbb07822efc3a8805f09c501a601984530e5e1af401a80670e5a1c2c03489db1d52061c6b34069800200cc229872f0d7a00d403385e500b63ef4287812d004a1c9437493670bb647240c38a11141e0f0416f8a1280c30dd4102405b95262c6c51a89f080671794000802500660afc860914b007206ec034806f00b6018413a82611be101be2f282bf007201dc07740699766450c10e8a1e80b700d401290c10376179402d9037228609d43468df10d6a41ac0378a351589016e287812d000200d401280332296179415f803900b643040dd93670bb6019c77385ed0e4a1cb4397870b0d7a01a45ca83c100e501a632b9083030e276a019c03300024d9c1418145004a1794287866f057e43041308039037601a2019c50f26ce176c01990a7010a18dc26d40858bca00942bf406980c2409427a91fc80c32ca458b81d5152500ce012820b0a1e1794860857f02a500961ae85db0a1a02242cd815f2376235c0458033267a0da42048025041e2f4c0a886370376157c6f8827100c100961ae80890b36235c8dd8033267a102401285db151201a47f1846b19e501a60da8060806700941ae80890002166c04591bb0a1a176c22987250dd200cc0348085178e06a421a821f0a59021633b84530e4a1a342f2818d1fc606ec90492b28067166c0a78f9b0bfa0b84901402586ba02242cd808b0a1a235c0af85db01ea04b417d803308a6341c32c818d0e4a0f2c01283a3088613143468084806702242cd82fb06ba143409680f50002022c8dd81fb0bca00d409788d702be176c1e48d0d00061f64019855f04e203a40768df103761b3429683dd0dce096c04f408b8bca0d74044803500ce0004286812f0b3646ec045933d0726023c90f85ed0e5a1c2c0488b911772178420f869d040213ac25c837502f6384c70d82bf20a61f5a048c18722c239740e8408f86ba02248dd81fb0002) (ReplayFast.packedGroup 6 0xc9417a80e120fa107c3f3404380be023c0108b99183e311c5618a350d6a1a343748c4b1892010c61f8103052209048c6403380be023c010808b00d200cc5cc8c1f188e31348d28a35187e1ad4624868d0087039c59b4033811601a402f80a30042010c052803300cd0296995872f0d7a00840528a35177d029601080330085028e04580690042017c6658bfb1a96097c51a8db30d6a2dfc698868d01ce353a045c021011e029c6a9406980be023c01080a3177e332c60f91a5008606940458068814703840518c470c9a3132051c0e10042029405180431a9d02965fd80670bc215b42f38187083e09ba051c0e1161a00942b68068813f01a4012405f811e00845098a2700be2a0c053804313ca00ce2b780690065017e0478a2713ca2a0450980211492185c53e87b914fe017c4fe82f5196d023e01e8313011e09f404f8d4b0d0e41f40528b7a813f023c04f83130146061c0558d531fe62dfa055c03d01c2107c189827d00421a1c83e84b909d21c3c35e8327016602967f483f10c6a12ac2a782e081470c4c5408ff313f9027e189802119923fcc5aa408f804a012c07084530e5a1c2c0108b5516f6421c4fe4021804200040474087807a1b7a024d3671d06143c21c84b5135a1d72010c04900421dac17b89428043012415d847f08fa042c04390230f96024c051809f0f263d8c41980208147004c53d841f06f202869888daa813f36ac83f80570fad021e23e8a1308fe019c00280870025024e07c80fd14dd023e047842f0091023e6a58bfb011e32440498a82812f0bec0cd40938e820142047cb7f009209f418291a71fe6387430d88f524de3c5424d922b0125012600080491a9e01240008b7f0092000468b804900022fec541808f0396352c1788c4d04e6038430d841f029a34c4586828d0ae21a4434987110dde1c2c22784e50b8612e477485951aa649743af81fc811f03cc08181f51a61022e2b6801280e342cc1ed9294809311fc23e8013009201c40028911136625b44e0875904e615cc2b8841f25f2406c348868b0d260dd438886970dde1c2c22784e50b8612e43808deb138607642d3407188fa004c0388a13010f308c5f34071802601c44f28035158501c623e801300e2289c5378a7d04e603f492583750ae2023c3808a7e80e31d648c486550d1a01744368c3e809311f4009806714f6311c08489bf1a8a040c139924b16120dd42b88701011e351a021c043149a1784009856d0bce1c943468bc31d3a2642021c2930bca01c42988025009211ec2bb804280e301c42af8293014e343499740718bc2179c392868d00e2021c5458e9d13a1021e14980a7204a06ec36685e10bce1c94350868d0bca4d040fd8f91010e07b42d34087862a0cfa038c02500822c9a024c531265d01160668116807b01c4300803d0bb6072402290e303524d5201ec04900e200f4300907f0462021a042c109113a019a039c0cd1d0901c69ac808b1ad900f60388073007a172c9ac846f0ab101ce038808500e6173c82682b480e30214039803d00e202140e9807304b6176404b83410556022c6be8d79013e01442b984530e5619fc0fb409f8bfe18042fc81251ada1cdc35640978bb617640ce8d868117176c2ec819c810b01cc8ba803d010a098c13285f90ed902162ec85db0bba00945c440738bb2176c2c0819d00e500f62ed85d90af2176c2ec8b13010a361c19785f91eb2021402480871b0e0cbc01e85f901fd021e2ed85d9171102162ed85d9162601ce1638d8680931774012403d8bb6172c03e807f0b2223ba009c01308fe00f423e8012807b036c01e80730092004c0428bd519d633d404380fd034231cc2558b64810b004c039850d0aea176430b8fd9010a436c15391bc810b15d47ec82a1054641f4235919c807b01cc00980db0c2e00f47948441097e0a84915403d81b6004c0428073007a012467e8bd519d602242558a5f195631cc081818704be367a042c07301b6004c02480851dea2d92042c2690b82021c0858197077a409c75740738092004c30b8073010a2f546558cfd010e48dc23e8cea810b004c06d816f00e7004c024847d010e01cc0428b6480e7004c06d86170e020a5c32987b91e521b0c2a98072810b01246178ceb17aa004c02485d9249a03040278cde80e7004c06d861708fa00f42ec8701247e14348408611077a022a032c53109f90126042806516a202140328013009211fc6534049810a0124032801301b614c42558c5b010e2ee443e86170bb2328452191e50182204c1098cac80cb00f404280650d6a021c8e4900105ea42dc813406580ca0124298868d0dd201cc5b38b1d01b6021c04b8b5f114a03f41ba91770521025e06d850f163a004c30b814d11ee16640dd92b880e7019402480130a6212ac039809701b635840098a0d174e205433286170bb2021c3998181077a402432883c1179d025e02480650026036c29884ab00e6143c328407381b600f4039850f14c231d4080808680e7004c37480db0c2e17646b0807318ea218c1e080e10e661e2c8ae8c6a80e7036c3469037207206ec47b83bc80cb004c024853116ba12ac6348bcb007a021c0808a548093004c23e80491662021402480130a6200f490a85c104d215940ea87051e81012600980db007a021430b85d9012e01245dc887d02f2290c6568ca10a1e)) (q (ReplayFast.packedGroup 6 0x12c78980590a1e358408b811f02ea03fc07d804f0d6203e47418024810705d407f814f00ba19440ac804b1e2603ec2878d6100b219f4041811f019a1bec35485bb02e503360a7805d0ca205640258f1300b219f446b83b5023e00848778041019905d60a7805d0ca205640258f1301f6143c6b080590396019c08b89f9004212d40668185000105ce74180f882df396c010416d8ad6004a0b4c17502450486090858280a3135401040018002014208fc001023d059e00081fc82cb0004881416380022e220afc001154d05760008d2482b7000444b4159800220da0aac0011a21054e0008c3c82a300045b7414f80022f920a6c0011971052e0008d1e8293000453641478002281207fc001179103ee0008bb681f300045d140cd80022fc204fc00116f1025e0008b84812b00045ad408f80022012040c00118fd01be0008c8880d3000459f406380022bea02ec001165901660008a1c809f000455d4049800229e201dc0011a55004600080510022350c01d8d591522308c009403b88f600040248cd70076483c64f404b8002013a024c0010ca2012402e831304fa013436c81291522018c6ac81870096350c75286690d760162025c04d00960172031c05d24de012202ec001009201746ac86191a56021c5c6405d80021944548801118b2350c97c868d0d6a016651a8b14809b00045c64049800201340248d58809b000464f86511522061c0088d4325ca2384459868d004204a435a834309aa45ac192401180020042024c001193e11ec01dc0010102008430c8651152208f46a1401180222e3201ac27d015500969b3822a800301bc024804d006a17942b78001004a0cfc28790c1034e086c02c809f166610b401d40598bca0124000833f004a0134287821b163d0126034804d183201349b3808f1d0614540248417216618dc10c80590dc244640ed812680b3017406782a304290126024820700b2018c8f6802480c701241038059038a007400d804d011e14548e58627004a47bc848827880b30124103804d011e145404a806300b207ca04ac5e5012a120a041c09711ad0126026808f00920092031d0131ea901261b9804880b3148c8bf9013019901360128041004a01345c380fb16d9013601280010bca44b43669165067d00d601a806f154900d603480350a1e00948f78062806b01a402c804d0026009403184530e4a1cb4346870b006a27740009087159500d681b81bb0069016601280411525013602c808f08a61c94346808300ce279c07c804c8173051c4ed4059811e09f407f85e5000200940a48381003e413c02591cd1b7e02e421c901300b105260128149155e1b340dd808f08a61c94346829101f303e42b9414988f6279a07fc00113d22adc04784530e4a1a3407f8ad5207203e449840ff961e2bdc25985e501fe0cfa01ac035040d051e81c89dc814b1284010404f809e02946ae404f9712013c7908d5c809f051c0278d24828f302464d82f10c3600845468d25029a08f469f40ff85de038a052c0ff09c22e240528e5b1a4902965468c09008234fc0818021014a3ef42648c5481ff35545c4800301fe3492061c4b3018505162a280aa82873f241808984827f0d143e4413382921b22096c081004100f601e9204824f00f486d4121807a0d92027c03d009d046e01e86c0822f00f41e04115807a466a088c03d07b1043601e9326820f00f488f4105807a4a4a080c03d21c903fe01e8f3881ef00f46cd40f5807a385a077c03d124903b601e854081d700f43ea40e7807a2fb2071c03d2111038601e92f481b700f499640d5807a03aa069c03d2505033e01e8346819b00f452540cb807a40d2064c03d035d031601e833a818700f47c040c1807a42a205dc03d2021003601e800c816b00f47e240b3807a3ee2058c03d0c0902ae01e85d6814f1ca451b80fd141102965468cd318124b7c64d40a38546106204cc03d0ba239b2049d3671171023e0128063811e40bc23d806280ef01043204063802601a404780990ada018c04981bb0bda1c943468077228640dc0738c1080ef1794161842900ee38c204cc93f0127023c03485e5070244d4049862b1f9e115c161922b0afe38d2049c03d0a1e024c771932503e9024e7fa90e7007a007c21c8302811f01a4031850f094a0092045c4af004101a60418001004a004c0208b8123f2068a02fc43b22c501760098429212e444a021cfdf002500ce2b1801280430084021803308fe0142021c05f0049008602f8043004200945fd402180d21d640218021004a332c698818100ba195409340698086284c541805f01263854537405f88f600ca021c47f006500d68e1933b052900ce01a80330042010c5df8a491226317a021c03500861f1c5094043806600d4021803501c2279412f80991221010e0c380e1083e1e94275825f0e0e1a345688b0b153e40e497280f315fa07d45794035806626fc0108cc700ce29ec0728101161100ce0198d4511a62dec6898f131a9100ce021805f004203840198bbf006a263a019c03301c2017c021808f0042022c29880690af648e2034c05f008603840518035138a017c02180e10066028c0c380690d1a46cc0dd841f00420a6405987a48147208c5fa865117b63c4c591408b81162fd42408bf6811700d44e1808b1a9a21ec5be408b804205ba034c6b50e0e) (ReplayFast.packedGroup 6 0x44287812f119a04ec02e80a71b55017600080110a1e04bc09d93672086187402e8a7513f60bc417b8dab00ca13d202ec0010022143c09793671fb2410c01280150c3a050402c80fd0f2e1f4c17882f700ca241202cc00108fe00540d0837902de10a2012c001002211fc0128059150a143c0978085027636aa02cc001002211fc08480150206018446680e525ca1a4c377844f086a0e641ba861d047a009402e80672086386c02f850f00b2069c61b84051a35019e000847f0022042400a8103119a039497286930dde113c21a868b20560e641ba861d047a009413a8fd900ba386c287805901b6404c21488f10152010a02ec00108fe004408480150c3a08f41cc83751a32017407d808b019a0202030c001004a11fc00888cd01ca0054084861d13ce08f40b78af4804b000423f8025150d013e000801502f6001c05f8096804b000402782f108fe004446680e5002a042430e8103047a4b9404b8693000e1bbc1a6844f05ea0c2421a87f302420092027c00108fe2e0a01fc117088a371a019c125006605c403040339c8e390c2458dda805f11fc00040198aca024200ac00108fe019c0a0801508da23d4328800100322adc00a84690c3a143c055802781d205a200cc00100660054236846f08d211fc008803f0f9638cc9558e491ca639546f0817d07fa048c06f802d004e006401780e91b7202ac02390d71c820d54027853102020e8436486d70e36393c2009148809f000400a803f0f9611fc0198e331ca605f409180df1b7211a407480ab008e13dc01380d5012a1972023c0010f9638cc008850d01aa38643cb81d509e900fe000847f00ce0054236846f08d200442fa8047241a38c4716817d009e048c06f80e91b5600fc82180d50f2e101427a403f8002035c2fa80110c3a447486b84f701da05147158dff1c6e00e41aa87f7007e067c099404f9cce0052023c0111e9e015c988808d0fa62132019c0010abe1f2c00a846f08d200cc42e922b016d0056000847f000a027c15d8047032a00547e08057009e0304000833d0bea187472980d10e6a1c7401086ed0222049404540c1827a000423f804700ae0044085813f199a36d2023c001000a11fc0338047013e17d4008810b0182374406281831b4604f409f40c5827a276a061c0010bea11fc21483e10041030600082bb0bea11fc0338005217e40bc988806b00da006c04d81df0182060c4f840c18022042c0f4813f1d6d027e0008011021618742fb809f238a4c44000810f06f1027e000847f00ae3334718404780020044085800508fe187417880470182333471890bf013d0306000861d238a42fc4f74047800211fc0238057199a00042fa8011021602e409f8db4817304f4729404785e200440858005017208ec02340b9800217d4002847f08524c448498dd107c200cc38080b7827a2ada019c033027a2ae2052c11d00cd0086000801121261f4c00080c50f960044085909310020cf401080a51b5204f42d68ed2816b04f46dc4021800200448d5909310020cf4085861d027e02d405b89e313b602e40d0868b2056008205bc5731d422a8205ac011027e15cc08580e51d422772052cda309fe10ec35b403d80a600f204fc16b069502569038000810f2a8c35b81e8810348442144069829e3912031c06302b205c471e40639c82004c724406182ee377a025c0951c5901267168747091e0252020c0010bea00ee6ec80fe8003004400084830076030c024842f0e9e0894025403b89061864000803b010e010201dc483000212cc52980e28043014401d802080b3022c28780fb1c3602941f68221214d012600084b30c32030201dc2cf0c21009602880688003056c0ae803b02a2143c02c800101020d6c43d936901f205ca000c059025a052c0128061009205340ba800101fa06246cf404980c2054401280490291016601d815d004a052402c8081002204aa02cc151007605747de887b1e42054c15f805902ce1014031406180220552024c44b25ca1a2c7f8803b016a01240ae850f00c20e6204bc08b0169025671a81711c61023e0098e2c80ef3ae475d85b11d5d01a609480fe80bb022c07d83e6809b143c9b38106808302dc026801100ba05940a3808f0082058c0a88069052206ec70d8417238e0b5c4e54069812a1a3435a815f0d0a0002020c06900ba010403b8011028e027c04b809502be36ca03bc069025a004404f816509910106020805d002201dc04f84c900d101de0288dea808301740b2801188fa012c23e8011239a0102008c0770022117c70d401188fa00420bbce4d09163942057c1411a3101be0a09046809317ec73d875f10f60ed425c80af0092430c037412b85960552020c04102a101268618491025601220bac14d04be018a0b9ce731a39029e05385a6824b395487b8de0821f3b740928f1c814b03ec0458f6f021e02940169316819b1684066860c804302240288020823f186c05a808b0aaa082408f40138752004a0b8c3ad002505661d78012829f0eac0094141883e004a09ec571002504e624284b6823f121409e4117890a0502010c4a30041043e253802081ff12a401040fb878a008207cc3cb0041033626c8020815f1254010408988820082041c171027101d6057807480bf3bd4044405980be452a027c10f0cb5009632880830b36059c0a7805d02b2))) (q (q (ReplayFast.packedGroup 6 0x11bc01882b706d246dc914801d1351001e03a902f217e41fc003803900da01ac04d801b01e20784045806f0a8a11940704007805e00a401080070026012a003c02f0052001c010404b800a0a4c7b28f2f03ae3a4a004c02f009600a401080091e9e013c763400980ea40bc85f907f1e9e0364004404b821636aa018c0750062151c235808a805b1374203808a8013002401c4027800a11a41ce401d814a10a400e802101fa3362006c011011e050406b8944801300141498ec50012075c75e40078022042c0718ec6800b0014030801108de001c03a8059001a010c86b8168801b0184003800508d211bc017801102fa1a940568123001a435c27b8045250e0242003c005005e009c0be8123005a1a94237801100c2077c025800700d1012e002802f004e05f409180e900c2041405686a5005a077c0088523250e01a2013c00508de0184025804300b21484013810480c338cc00240458086333400c4029808a01cc045401d8852488c0104005802200bc00a80e500ca04f400e84f5010a05040109311015a055c002809f04be3da43d2805900c2245c3e984050052078a00ec10b027a3b3c030801c81cb00bc034c10b00ca04fc0488eb0802b00bc3cd810b008e0052018d29f00d100a6018802d005246b4739837d0dce000c1f280b081c705040424077812204fc03b40df81020a840554049809238fa06dc2a301ed01a631d808a809301a47294025a04200947e44007800e0122000c24b0001035e003816081ab001c8b840d1800e17c400040cd89560002065c00703d5031638c8000818711cc00040c18e26000205fc7b9000102e69868000816f001c32340b5800e4182057ce7f000102b6003848e81533ca400040a7800e294a050c00712e5027e0038506813b39a40004097800e0662048c0070be502369108000811747fc0004081a0fa000203acfd9000101be343800080cf185c0004065800e065a030c5750001017e003826880bb001c15e405b8bea000202cc5ef000100de8fa8000801f001c0074021800e004401b8ecb00420014283857304be3d9c85f8e30808f001c26540378022042a011c9851c1a148406540219c6241fc74a80571e3a3d3c361902f00da42fc7658f711e62026c7b3810f006e38cc237846d0c720a4c7ba8f7b08d21b2c33d835507fa0e8411b8531021a00e200cc0011b9e05b200ac001000e11fc924400b800602c2003c00100b2008c00c8011005e042400382bb002a002c61a8a250042022c8f28c13248e2cd2005c0010016001c008810b00b2008c00c802f021217d402d8141027a388c05c80c3199a14a40238dd080b7002c008810b003200bc02e8a650042180c02d89fa80bb004402c8019005e042402e80148017000402c8023003200440178109000e0aec00a800b1582278c02ec86d0d261c2c0374059803200444d380010046001c15d8019002225ac2b9802f021217d400a890f0042022c4a08065037646cc34586930e1626ec92390b30b4e0f841ed8141027a04dc7c4848709c9008e011801900222dd4178810b0f36016a011c01900222c02010c001000e17d40104019802a006408180fd121a00640008011002a001c2fa82bb0046424c045903f0f3610dc92390b3082e029c1ba81bb1fc9008e00887d28033000400385f505760044017801900462ccc54a8b39167a2fbc859814300bd008e00080070bea005413984c9230a0dd4011808b00432004891802080472dac8598b6c8033000400380110bea424c00a80230992042c139918506ea022c01782bb00b24af402e90b303c6349c00c8af880b3016457b40238002001c15d801500c2022c0d0915d0de21a54146829104e206ec0328c53182e008c44c40658002001c2fa861d064101860008007057617d400a8c3b1872105c8eb90b280bf388c05a405d8002001c15d80110645016e00080070bea08ec05a4059885202bc00080070bea04f405c8f4f1da100766d586c3262201b40358ec71d96027400e8013074e3b22027c0131d910096290812e800f00040128141009e001c7ec8011119a042c5a487d3170e016402d404f804a01740a0804e80bb000423f842921260f8444f82f700e9013e003801500ba004402d810300c9001e0008025119a410c0a08007009e0bc402f813503e201d4000904300ba004446680150072019c0818061159d01d600082f118ca0c34466847f0c3a044c0568df513dd019e008806582163b2a030c01500221d8c08181d5190d013e00380250282005402e8011119a013c5a680611689013e000847f220210a40039043119a2d3454b8b4b00ea37d41a4830904aa10145974007804a05040088007009e042c3e980a0809f00040278fd880c3143c081812f1d95013e000801102161f4c1bc40078002009402e814120860044466847f0c3a0bc402f910f026a07c463282f5061a013c00389ef02262c1c0308139019a30ec2028af880c301744668097023e3e52003c001002a05ec00384eb012e1c1c350906c809f00041788c65061a0bd402e80110c3a042c3cb8ecb009e018202ec0010022233402e8065004a3f640a0810b00b628f43cd805880bb0174032c0112082000401281410022042c23f8fd90c3a0de40be8ccd0f66280c030c11313dd01760008fd9004a0044466847f0a1e04bc02e89dd13c60504005805880bb) (ReplayFast.packedGroup 5 0x19c01684290d4a10c406385290b7217440d6850d001a02bc11180c100a24a8c05e83ed076e00545524003803600bc0338525003a000c21483e1001d0076069801701ba09f418980c3019203ba001c005003614940698017003e045c0058053003a40bc02d800308ce119401940038036149400f8053002200bc03380b3007a000c050910f0dc204e200fc00500a2022406f401d80fe02341b180bd0112039a005c0050022016c03390b3017e143c06280c300164af49168071001f029c058400b800a02fc02d850f21663a0c00b80f50036014c03383770126004401781c7009a1b8400591d502720142000c0050036004402d805f01aa000400781c5257a0264006801f003a42cc28785910dc2215200fc6810a1a039a00ec00500b6017c95e801b038a03540178095000202d4817801100ce02bc111846b0542001c37080ce8037001402d84170036017c00080b7000602e495e80cd19d1006e002805b082e019c00d800301724af411480cd04a1006e002805b082e0074040846b08ca002400d401d800a016c20b82a700372a9471184c2802f019c2c24013805e0194085879b0026368a00ac0650216032c3e98eb91d5e00540f78eaa802b40bc6d14013805e011a006c005021a036c004c005054e04540374007800a016c0318048800b001c361800700ea001400480131b3a019c0548015006e48b405d91530a421194006802107ae00b42c880ae801b001c033801301520ddc002801500ea00dc05d80091b3a00bc232852104fe046c18d918f011200fc91691530a4e37641ee8d6f00190056003801300ea00140048d9d0a4200bc00a84290042008c09d89a9003a36aa00ac005000e01d400480130a42446408282b48027004400a4009800e005c015800900220e3a004c00900f201f403d800700ea00bc3f7801f01aa0edc01280970fae1dfa004c02b002e001c008838a800f00440178005001203cc0038013008610a4352802d023210c4063889f003600a41898031005e05f4214806708ca022401f80271bb100c6002802f001203cc0038013008610a4352802d023210c4063889f003600a4156807501760514950402980ea0014040806f08da11942a481bf056602ec2d48055050209f437382168037001400d809d056d006e017800520be001c00980430852227c0168431018e0464022800900361f4c0238e730dcd006e01780050c92001c00980430852019c00d8027814e044200dc00520be19240138007002601d493d808325da11b40204013800e019c002836d08ce11ac018803501a602041b480830075001e004802f00ea019c0028131005200840038fb701b2)) (q (ReplayFast.packedGroup 3 0x64000802d0862031c05682930156002413f80a3001a3b5c00ac1c10121003e00585d10ba600240078dcb0101003e002800b0012001c017802d0862031c05680d100b64c440088293055211e4305855b0216070403b400d800a002c02d80072622034400c802f015a130c0484007800a002c02d802f00ce001c83f8057217e40bc00d800f0ba2174c0048ee506260032007c0050016001c817801b217e015c83f805b005e003c0408465006a0024006400f800a002c003902f003642fc02b907f00b600bc18982a7001b029c118808680170014033846b06da03ac150808080030014001800b0002006c008805b005e) (q (ReplayFast.packedGroup 1 0xa4c0039311005a03440568431018e006400780d301ea00042ea846501020a9c093810b00290006002802f000e003c069801701ea002c02d931101a2) (ReplayFast.packedGroup 0 0x500ba004400080030d86004a000c0050016005c008805b005e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29778 : (runProg 6 (evenMask 217) (s29778,get4 s29778 0) p29778).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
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
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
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
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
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
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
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
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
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
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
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
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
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
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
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
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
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
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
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
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3973 := (m.poolC true [11, 13] [2] 0 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4097 := (m.poolC true [13, 49] [2] 0 0 (by decide))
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
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4143 := (m.poolC true [19, 35] [4] 0 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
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
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4489 := (m.poolC true [35, 49] [2] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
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
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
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
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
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
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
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
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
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
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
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
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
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
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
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
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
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
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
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
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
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
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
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
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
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
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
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
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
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
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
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
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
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
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  intro h4 h28 h30 h46 h54 h56 h64 h76 h78 h84 h90 h100 h107 h108 h120 h127
  have u4 := negOk (f:=f) (i:=4) (fun eq => h4 ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u43 := (R u107 Z2189 107)
  have u44 := (R u108 Z2242 108)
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
  have good : Claims4 f s29778 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4240 u22 22) u53 53),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z1047 u22 22) u53 53),(R (R (R Z4931 u22 22) u50 50) u78 78),(R (R Z1047 u22 22) u53 53),(R (R Z1047 u22 22) u53 53)⟩,⟨(R u71 Z2007 71),(R (R Z5399 u53 53) u90 90),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u126 Z3206 126),(R Z6799 u4 4),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z247,Z4431,Z247,Z247⟩,⟨(R u121 Z1277 121),(R (R Z5032 u53 53) u78 78),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u108 Z2280 108),Z5543,(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨Z3517,Z6934,Z3517,Z3517⟩⟩,⟨⟨Z458,(R (R (R Z4734 u22 22) u76 76) u78 78),Z458,Z458⟩,⟨(R Z1575 u63 63),(R (R Z5151 u50 50) u84 84),(R Z1575 u63 63),(R Z1575 u63 63)⟩,⟨(R u108 Z2499 108),(R Z5691 u100 100),(R u108 Z2499 108),(R u108 Z2499 108)⟩,⟨Z3754,(R Z7360 u28 28),Z3754,Z3754⟩⟩,⟨⟨Z770,(R Z4819 u76 76),Z770,Z770⟩,⟨Z1755,(R (R Z5292 u22 22) u50 50),Z1755,Z1755⟩,⟨(R (R (R Z2718 u84 84) u100 100) u120 120),(R Z6410 u28 28),(R (R (R Z2718 u84 84) u100 100) u120 120),(R (R (R Z2718 u84 84) u100 100) u120 120)⟩,⟨(R (R Z4058 u78 78) u90 90),(R Z7768 u28 28),(R (R Z4058 u78 78) u90 90),(R (R Z4058 u78 78) u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4283 u90 90),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1108,(R Z4953 u78 78),Z1108,Z1108⟩,⟨(R u56 Z2049 56),Z5438,(R u56 Z2049 56),(R u56 Z2049 56)⟩,⟨Z3317,(R (R Z6829 u4 4) u28 28),Z3317,Z3317⟩⟩,⟨⟨(R u71 Z325 71),(R Z4494 u100 100),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1368,(R (R Z5066 u22 22) u84 84),Z1368,Z1368⟩,⟨(R Z2342 u125 125),(R (R Z5587 u38 38) u100 100),(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3591,Z7055,Z3591,Z3591⟩⟩,⟨⟨(R u107 Z538 107),(R (R Z4753 u76 76) u84 84),(R u107 Z538 107),(R u107 Z538 107)⟩,⟨Z1614,(R (R Z5198 u22 22) u90 90),Z1614,Z1614⟩,⟨Z2589,(R (R Z5738 u38 38) u50 50),Z2589,Z2589⟩,⟨Z3854,(R Z7452 u28 28),Z3854,Z3854⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z4844 u76 76) u100 100),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1791 u43 43),(R (R Z5323 u53 53) u90 90),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R u127 Z2865 127),(R Z6732 u4 4),(R u127 Z2865 127),(R u127 Z2865 127)⟩,(R Z4091 u78 78)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4324 u100 100),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u7 Z1145 7),(R Z4977 u78 78),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z5466,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨Z3382,(R Z6861 u4 4),Z3382,Z3382⟩⟩,⟨⟨(R u71 Z361 71),Z4564,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R Z1443 u76 76) u90 90),(R Z5092 u84 84),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R (R Z2426 u43 43) u63 63),Z5612,(R (R Z2426 u43 43) u63 63),(R (R Z2426 u43 43) u63 63)⟩,⟨Z3632,Z7105,Z3632,Z3632⟩⟩,⟨⟨Z651,(R (R Z4774 u22 22) u76 76),Z651,Z651⟩,⟨Z1649,(R (R Z5223 u22 22) u100 100),Z1649,Z1649⟩,⟨Z2640,Z5781,Z2640,Z2640⟩,⟨(R (R Z3973 u76 76) u78 78),Z7586,(R (R Z3973 u76 76) u78 78),(R (R Z3973 u76 76) u78 78)⟩⟩,⟨⟨(R (R Z887 u22 22) u50 50),(R (R Z4877 u50 50) u76 76),(R (R Z887 u22 22) u50 50),(R (R Z887 u22 22) u50 50)⟩,⟨Z1902,(R Z5345 u90 90),Z1902,Z1902⟩,⟨(R u57 Z2941 57),(R Z6751 u4 4),(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R (R Z4128 u84 84) u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4371,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1203 u22 22),(R (R (R Z4998 u53 53) u78 78) u100 100),(R Z1203 u22 22),(R Z1203 u22 22)⟩,⟨Z2180,Z5514,Z2180,Z2180⟩,⟨Z3449,Z6889,Z3449,Z3449⟩⟩,⟨⟨(R u65 Z418 65),Z4655,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1490,(R Z5122 u84 84),Z1490,Z1490⟩,⟨Z2454,(R (R (R Z5659 u38 38) u53 53) u100 100),Z2454,Z2454⟩,⟨Z3690,Z7262,Z3690,Z3690⟩⟩,⟨⟨(R u7 Z720 7),(R (R (R Z4795 u53 53) u76 76) u90 90),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u65 Z1689 65),(R (R Z5250 u22 22) u100 100),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u56 Z2671 56),(R Z5958 u4 4),(R u56 Z2671 56),(R u56 Z2671 56)⟩,⟨(R (R Z4004 u76 76) u100 100),(R Z7650 u28 28),(R (R Z4004 u76 76) u100 100),(R (R Z4004 u76 76) u100 100)⟩⟩,⟨⟨(R Z966 u84 84),(R (R (R Z4909 u78 78) u84 84) u100 100),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1961,(R (R Z5368 u38 38) u90 90),Z1961,Z1961⟩,⟨(R u57 Z3022 57),(R Z6777 u4 4),(R u57 Z3022 57),(R u57 Z3022 57)⟩,(R Z4195 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4256 u90 90),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1056,(R (R Z4938 u78 78) u90 90),Z1056,Z1056⟩,⟨(R u71 Z2016 71),(R (R Z5406 u50 50) u90 90),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u127 Z3247 127),(R Z6807 u4 4),(R u127 Z3247 127),(R u127 Z3247 127)⟩⟩,⟨⟨Z285,(R Z4447 u50 50),Z285,Z285⟩,⟨Z1296,(R Z5040 u78 78),Z1296,Z1296⟩,⟨Z2308,Z5549,Z2308,Z2308⟩,⟨Z3547,Z6947,Z3547,Z3547⟩⟩,⟨⟨(R (R Z488 u76 76) u78 78),(R (R Z4738 u76 76) u78 78),(R (R Z488 u76 76) u78 78),(R (R Z488 u76 76) u78 78)⟩,⟨(R u127 Z1586 127),(R Z5165 u84 84),(R u127 Z1586 127),(R u127 Z1586 127)⟩,⟨(R u57 Z2521 57),(R (R Z5703 u53 53) u100 100),(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3760,Z7400,Z3760,Z3760⟩⟩,⟨⟨Z777,(R Z4824 u76 76),Z777,Z777⟩,⟨(R Z1759 u100 100),(R (R Z5301 u22 22) u50 50),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨Z2764,Z6594,Z2764,Z2764⟩,⟨(R Z4064 u78 78),Z7835,(R Z4064 u78 78),(R Z4064 u78 78)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4292 u50 50) u90 90),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1124 u118 118),(R (R Z4960 u50 50) u78 78),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R (R Z2077 u100 100) u120 120),(R Z5446 u100 100),(R (R Z2077 u100 100) u120 120),(R (R Z2077 u100 100) u120 120)⟩,⟨Z3327,(R (R Z6839 u4 4) u28 28),Z3327,Z3327⟩⟩,⟨⟨(R u71 Z329 71),(R Z4508 u100 100),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1373,(R (R Z5074 u84 84) u90 90),Z1373,Z1373⟩,⟨(R Z2347 u125 125),(R (R Z5592 u50 50) u100 100),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3596,Z7063,Z3596,Z3596⟩⟩,⟨⟨Z599,(R (R (R Z4757 u38 38) u76 76) u84 84),Z599,Z599⟩,⟨Z1633,(R (R Z5203 u22 22) u90 90),Z1633,Z1633⟩,⟨(R Z2607 u118 118),(R Z5745 u38 38),(R Z2607 u118 118),(R Z2607 u118 118)⟩,⟨Z3861,Z7488,Z3861,Z3861⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4852 u38 38) u76 76),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1819,(R (R Z5329 u38 38) u90 90),Z1819,Z1819⟩,⟨(R Z2874 u120 120),(R Z6737 u4 4),(R Z2874 u120 120),(R Z2874 u120 120)⟩,(R Z4096 u78 78)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4339,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u71 Z1161 71),(R Z4983 u78 78),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u121 Z2128 121),(R Z5482 u50 50),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3390,(R Z6867 u4 4),Z3390,Z3390⟩⟩,⟨⟨(R u71 Z365 71),Z4571,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1447,(R Z5100 u84 84),Z1447,Z1447⟩,⟨(R u127 Z2430 127),(R Z5628 u53 53),(R u127 Z2430 127),(R u127 Z2430 127)⟩,⟨Z3644,(R Z7130 u28 28),Z3644,Z3644⟩⟩,⟨⟨Z663,(R (R (R Z4780 u22 22) u53 53) u76 76),Z663,Z663⟩,⟨Z1653,(R (R Z5229 u22 22) u50 50),Z1653,Z1653⟩,⟨Z2646,(R Z5819 u53 53),Z2646,Z2646⟩,⟨(R (R Z3978 u76 76) u84 84),(R Z7591 u28 28),(R (R Z3978 u76 76) u84 84),(R (R Z3978 u76 76) u84 84)⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R (R Z4883 u50 50) u76 76),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1911,(R Z5350 u90 90),Z1911,Z1911⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z6757 u4 4),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,(R (R Z4144 u84 84) u100 100)⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),Z4384,(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨(R (R Z1230 u84 84) u120 120),(R (R (R Z5006 u38 38) u50 50) u78 78),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R u108 (R u107 Z2219 107) 108),(R (R Z5521 u38 38) u100 100),(R u108 (R u107 Z2219 107) 108),(R u108 (R u107 Z2219 107) 108)⟩,⟨Z3456,Z6893,Z3456,Z3456⟩⟩,⟨⟨(R u65 Z427 65),(R Z4675 u50 50),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1498 u125 125),(R (R Z5131 u84 84) u100 100),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R (R Z2478 u46 46) u64 64),(R (R Z5666 u50 50) u100 100),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3708,Z7300,Z3708,Z3708⟩⟩,⟨⟨(R u71 Z733 71),(R (R Z4801 u76 76) u100 100),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u65 Z1698 65),(R (R Z5256 u22 22) u100 100),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2675,(R Z6002 u4 4),Z2675,Z2675⟩,⟨(R Z4019 u76 76),(R Z7695 u28 28),(R Z4019 u76 76),(R Z4019 u76 76)⟩⟩,⟨⟨Z971,(R (R (R Z4915 u50 50) u78 78) u84 84),Z971,Z971⟩,⟨(R Z1973 u118 118),(R Z5375 u90 90),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R Z6783 u4 4) u28 28),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩,(R Z4203 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4263 u90 90),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1070,(R (R Z4942 u78 78) u90 90),Z1070,Z1070⟩,⟨(R u71 Z2022 71),(R Z5420 u38 38),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u127 (R (R Z3260 u123 123) u125 125) 127),(R Z6811 u4 4),(R u127 (R (R Z3260 u123 123) u125 125) 127),(R u127 (R (R Z3260 u123 123) u125 125) 127)⟩⟩,⟨⟨(R Z295 u78 78),(R (R Z4472 u38 38) u100 100),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R Z5052 u53 53) u78 78),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R (R Z2319 u46 46) u61 61),Z5564,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3568,Z6990,Z3568,Z3568⟩⟩,⟨⟨(R (R (R Z492 u76 76) u78 78) u90 90),(R (R Z4743 u76 76) u78 78),(R (R (R Z492 u76 76) u78 78) u90 90),(R (R (R Z492 u76 76) u78 78) u90 90)⟩,⟨Z1591,(R (R Z5178 u50 50) u84 84),Z1591,Z1591⟩,⟨(R u121 Z2541 121),(R Z5715 u38 38),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3784,Z7421,Z3784,Z3784⟩⟩,⟨⟨Z804,(R (R Z4832 u50 50) u76 76),Z804,Z804⟩,⟨(R Z1764 u100 100),(R Z5314 u90 90),(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R (R Z2770 u118 118) u125 125),(R Z6716 u4 4),(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩,(R Z4071 u78 78)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4298 u53 53) u90 90),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1128 u118 118),(R Z4966 u78 78),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R (R Z2081 u100 100) u120 120),(R (R Z5450 u53 53) u100 100),(R (R Z2081 u100 100) u120 120),(R (R Z2081 u100 100) u120 120)⟩,⟨Z3339,(R (R Z6843 u4 4) u28 28),Z3339,Z3339⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4532 u38 38) u50 50),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R Z1389 u123 123),(R (R Z5078 u84 84) u90 90),(R Z1389 u123 123),(R Z1389 u123 123)⟩,⟨(R u126 Z2386 126),(R Z5598 u38 38),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3613,(R Z7072 u28 28),Z3613,Z3613⟩⟩,⟨⟨Z625,(R (R (R Z4762 u50 50) u76 76) u84 84),Z625,Z625⟩,⟨Z1638,(R (R Z5210 u22 22) u100 100),Z1638,Z1638⟩,⟨Z2613,Z5766,Z2613,Z2613⟩,⟨Z3866,(R Z7526 u28 28),Z3866,Z3866⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z4857 u38 38) u76 76),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1839 u44 44),(R (R Z5334 u50 50) u90 90),(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨(R u56 Z2885 56),(R Z6741 u4 4),(R u56 Z2885 56),(R u56 Z2885 56)⟩,(R (R Z4107 u53 53) u78 78)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4344,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u71 Z1169 71),(R (R Z4987 u53 53) u78 78),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z5494 u50 50),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3427,(R Z6875 u4 4),Z3427,Z3427⟩⟩,⟨⟨(R u71 Z369 71),Z4623,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5107 u84 84),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u127 Z2437 127),Z5636,(R u127 Z2437 127),(R u127 Z2437 127)⟩,⟨Z3656,Z7165,Z3656,Z3656⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z4786 u76 76) u90 90),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1657,(R (R Z5235 u22 22) u100 100),Z1657,Z1657⟩,⟨Z2655,Z5830,Z2655,Z2655⟩,⟨(R (R Z3986 u76 76) u90 90),(R Z7596 u28 28),(R (R Z3986 u76 76) u90 90),(R (R Z3986 u76 76) u90 90)⟩⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R (R Z4889 u50 50) u76 76),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1921,(R (R Z5356 u90 90) u100 100),Z1921,Z1921⟩,⟨(R u121 Z2961 121),(R Z6762 u4 4),(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R Z4162 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4399 u50 50),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1235,(R Z5014 u78 78),Z1235,Z1235⟩,⟨(R u107 Z2226 107),(R (R Z5526 u50 50) u100 100),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3472,Z6898,Z3472,Z3472⟩⟩,⟨⟨Z436,(R Z4688 u50 50),Z436,Z436⟩,⟨(R u126 Z1541 126),(R (R Z5136 u84 84) u100 100),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u108 Z2486 108),(R Z5680 u100 100),(R u108 Z2486 108),(R u108 Z2486 108)⟩,⟨Z3715,(R Z7322 u28 28),Z3715,Z3715⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z4807 u50 50) u76 76),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u65 Z1704 65),(R Z5269 u22 22),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u56 Z2685 56),Z6054,(R u56 Z2685 56),(R u56 Z2685 56)⟩,⟨(R Z4024 u76 76),(R Z7743 u28 28),(R Z4024 u76 76),(R Z4024 u76 76)⟩⟩,⟨⟨(R Z992 u28 28),(R (R (R Z4921 u22 22) u78 78) u90 90),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨(R u7 Z1981 7),(R Z5380 u90 90),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z3115,(R Z6787 u4 4),Z3115,Z3115⟩,(R Z4223 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4272 u38 38) u90 90),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1075,(R (R Z4947 u78 78) u90 90),Z1075,Z1075⟩,⟨Z2035,Z5429,Z2035,Z2035⟩,⟨(R u127 (R u126 Z3293 126) 127),(R Z6816 u4 4),(R u127 (R u126 Z3293 126) 127),(R u127 (R u126 Z3293 126) 127)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4486 u100 100),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1361,(R (R (R Z5061 u22 22) u84 84) u100 100),Z1361,Z1361⟩,⟨Z2332,Z5570,Z2332,Z2332⟩,⟨Z3574,Z7007,Z3574,Z3574⟩⟩,⟨⟨Z514,(R (R (R Z4747 u53 53) u76 76) u78 78),Z514,Z514⟩,⟨(R u127 Z1597 127),(R (R Z5194 u22 22) u90 90),(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨(R u121 Z2548 121),(R (R Z5732 u38 38) u50 50),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3830,Z7443,Z3830,Z3830⟩⟩,⟨⟨(R Z808 u78 78),(R (R Z4839 u76 76) u100 100),(R Z808 u78 78),(R Z808 u78 78)⟩,⟨(R Z1787 u43 43),(R Z5319 u90 90),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R u56 Z2832 56),(R Z6724 u4 4),(R u56 Z2832 56),(R u56 Z2832 56)⟩,(R (R Z4079 u38 38) u78 78)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4315,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u7 Z1137 7),(R Z4971 u78 78),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u121 (R u107 Z2112 107) 121),(R (R Z5458 u38 38) u50 50),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨Z3375,(R Z6849 u4 4),Z3375,Z3375⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4540 u38 38) u53 53),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1393 u123 123),(R (R Z5083 u84 84) u90 90),(R Z1393 u123 123),(R Z1393 u123 123)⟩,⟨Z2401,(R Z5606 u38 38),Z2401,Z2401⟩,⟨Z3617,Z7080,Z3617,Z3617⟩⟩,⟨⟨(R Z646 u78 78),(R (R Z4770 u22 22) u76 76),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨Z1642,(R (R Z5216 u22 22) u50 50),Z1642,Z1642⟩,⟨Z2632,Z5772,Z2632,Z2632⟩,⟨(R Z3895 u76 76),Z7571,(R Z3895 u76 76),(R Z3895 u76 76)⟩⟩,⟨⟨Z859,(R Z4863 u76 76),Z859,Z859⟩,⟨(R (R Z1895 u38 38) u53 53),(R (R Z5340 u90 90) u100 100),(R (R Z1895 u38 38) u53 53),(R (R Z1895 u38 38) u53 53)⟩,⟨(R u56 (R u54 Z2894 54) 56),(R Z6746 u4 4),(R u56 (R u54 Z2894 54) 56),(R u56 (R u54 Z2894 54) 56)⟩,(R Z4116 u78 78)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4352,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u71 Z1175 71),(R (R Z4994 u78 78) u100 100),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2167,(R Z5504 u53 53),Z2167,Z2167⟩,⟨Z3439,Z6885,Z3439,Z3439⟩⟩,⟨⟨(R u1 Z389 1),(R Z4635 u53 53),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1478,(R Z5113 u84 84),Z1478,Z1478⟩,⟨(R u127 Z2441 127),(R (R Z5653 u38 38) u100 100),(R u127 Z2441 127),(R u127 Z2441 127)⟩,⟨Z3665,Z7185,Z3665,Z3665⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z4791 u76 76) u90 90),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u1 Z1669 1),(R (R Z5241 u22 22) u50 50),(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨(R Z2663 u123 123),(R Z5848 u53 53),(R Z2663 u123 123),(R Z2663 u123 123)⟩,⟨(R Z3996 u76 76),Z7617,(R Z3996 u76 76),(R Z3996 u76 76)⟩⟩,⟨⟨Z940,(R (R Z4899 u53 53) u76 76),Z940,Z940⟩,⟨Z1952,(R (R Z5361 u90 90) u100 100),Z1952,Z1952⟩,⟨(R u126 (R u121 Z2992 121) 126),(R (R Z6769 u4 4) u28 28),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,(R (R Z4176 u53 53) u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4415,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u57 Z1253 57),(R Z5019 u78 78),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R (R u107 Z2241 107) u123 123),(R Z5535 u38 38),(R (R u107 Z2241 107) u123 123),(R (R u107 Z2241 107) u123 123)⟩,⟨Z3500,(R Z6922 u28 28),Z3500,Z3500⟩⟩,⟨⟨Z452,Z4704,Z452,Z452⟩,⟨Z1555,(R (R (R Z5144 u38 38) u53 53) u84 84),Z1555,Z1555⟩,⟨(R u108 Z2493 108),(R Z5685 u100 100),(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨Z3739,Z7330,Z3739,Z3739⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z4814 u76 76) u100 100),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R (R Z1735 u38 38) u50 50),(R Z5275 u22 22),(R (R Z1735 u38 38) u50 50),(R (R Z1735 u38 38) u50 50)⟩,⟨(R (R Z2714 u84 84) u120 120),Z6226,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,⟨(R Z4044 u76 76),(R Z7757 u28 28),(R Z4044 u76 76),(R Z4044 u76 76)⟩⟩,⟨⟨(R (R Z996 u4 4) u28 28),(R (R (R Z4926 u22 22) u38 38) u78 78),(R (R Z996 u4 4) u28 28),(R (R Z996 u4 4) u28 28)⟩,⟨(R u7 Z1992 7),(R (R Z5393 u53 53) u90 90),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 Z3200 126),(R Z6792 u4 4),(R u126 Z3200 126),(R u126 Z3200 126)⟩,(R (R Z4231 u22 22) u50 50)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4247 u22 22),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1051,(R (R (R Z4933 u22 22) u53 53) u78 78),Z1051,Z1051⟩,⟨(R u71 Z2010 71),(R Z5401 u90 90),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u126 Z3209 126),(R Z6801 u4 4),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R Z269 u38 38),Z4432,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R u121 Z1279 121),(R Z5034 u78 78),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u108 (R (R Z2294 u76 76) u100 100) 108),Z5544,(R u108 (R (R Z2294 u76 76) u100 100) 108),(R u108 (R (R Z2294 u76 76) u100 100) 108)⟩,⟨Z3519,(R Z6936 u28 28),Z3519,Z3519⟩⟩,⟨⟨Z459,(R (R (R Z4735 u76 76) u78 78) u90 90),Z459,Z459⟩,⟨(R Z1579 u63 63),(R Z5152 u84 84),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨Z2500,(R (R Z5693 u50 50) u100 100),Z2500,Z2500⟩,⟨Z3756,Z7367,Z3756,Z3756⟩⟩,⟨⟨Z771,(R (R Z4820 u50 50) u76 76),Z771,Z771⟩,⟨Z1756,(R (R Z5294 u22 22) u53 53),Z1756,Z1756⟩,⟨Z2757,Z6442,Z2757,Z2757⟩,⟨(R (R Z4059 u78 78) u90 90),Z7822,(R (R Z4059 u78 78) u90 90),(R (R Z4059 u78 78) u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4284 u90 90),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1114,(R (R Z4954 u78 78) u100 100),Z1114,Z1114⟩,⟨(R Z2052 u38 38),(R Z5439 u53 53),(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨Z3319,(R Z6832 u4 4),Z3319,Z3319⟩⟩,⟨⟨(R u71 Z326 71),(R Z4496 u100 100),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1369,(R (R (R Z5067 u22 22) u50 50) u84 84),Z1369,Z1369⟩,⟨(R Z2344 u125 125),(R Z5588 u100 100),(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3593,Z7056,Z3593,Z3593⟩⟩,⟨⟨(R Z540 u76 76),(R (R Z4754 u76 76) u84 84),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5200 u22 22) u90 90),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2590,(R (R (R Z5739 u38 38) u50 50) u53 53),Z2590,Z2590⟩,⟨Z3858,Z7481,Z3858,Z3858⟩⟩,⟨⟨(R u1 Z823 1),(R (R (R Z4845 u53 53) u76 76) u100 100),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u107 Z1805 107),(R Z5325 u90 90),(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R u127 Z2866 127),(R Z6733 u4 4),(R u127 Z2866 127),(R u127 Z2866 127)⟩,(R Z4092 u78 78)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4327 u38 38),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u7 Z1146 7),(R (R Z4979 u78 78) u100 100),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z5467 u50 50),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨Z3384,(R Z6863 u4 4),Z3384,Z3384⟩⟩,⟨⟨(R u71 Z362 71),(R Z4567 u50 50),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R Z5094 u84 84),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨(R (R Z2427 u43 43) u63 63),(R Z5613 u53 53),(R (R Z2427 u43 43) u63 63),(R (R Z2427 u43 43) u63 63)⟩,⟨Z3635,Z7112,Z3635,Z3635⟩⟩,⟨⟨Z653,(R (R Z4776 u22 22) u76 76),Z653,Z653⟩,⟨Z1650,(R (R Z5224 u22 22) u38 38),Z1650,Z1650⟩,⟨Z2642,(R Z5784 u53 53),Z2642,Z2642⟩,⟨(R (R Z3974 u76 76) u78 78),(R Z7588 u28 28),(R (R Z3974 u76 76) u78 78),(R (R Z3974 u76 76) u78 78)⟩⟩,⟨⟨Z897,(R Z4878 u76 76),Z897,Z897⟩,⟨Z1903,(R (R Z5346 u50 50) u90 90),Z1903,Z1903⟩,⟨(R u57 Z2945 57),(R Z6753 u4 4),(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R Z4131 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4376 u100 100),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1210,(R (R Z5000 u78 78) u100 100),Z1210,Z1210⟩,⟨Z2187,(R Z5515 u50 50),Z2187,Z2187⟩,⟨Z3451,Z6890,Z3451,Z3451⟩⟩,⟨⟨(R u65 Z421 65),(R Z4659 u53 53),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1495 u125 125),(R (R (R Z5127 u38 38) u84 84) u100 100),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2463,(R (R Z5661 u38 38) u100 100),Z2463,Z2463⟩,⟨Z3691,Z7285,Z3691,Z3691⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z4797 u76 76) u90 90),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u65 Z1692 65),(R (R (R Z5252 u22 22) u50 50) u100 100),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u56 Z2672 56),(R Z5962 u4 4),(R u56 Z2672 56),(R u56 Z2672 56)⟩,⟨(R Z4010 u76 76),Z7672,(R Z4010 u76 76),(R Z4010 u76 76)⟩⟩,⟨⟨(R Z967 u84 84),(R (R Z4911 u78 78) u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1963,(R (R (R Z5369 u38 38) u53 53) u90 90),Z1963,Z1963⟩,⟨(R u57 Z3033 57),(R Z6779 u4 4),(R u57 Z3033 57),(R u57 Z3033 57)⟩,(R Z4196 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4258 u90 90),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1058,(R (R Z4939 u78 78) u90 90),Z1058,Z1058⟩,⟨(R u71 Z2018 71),(R Z5410 u90 90),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u127 Z3257 127),(R (R Z6808 u4 4) u28 28),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z289,Z4451,Z289,Z289⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R Z5042 u50 50) u78 78),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2310,Z5559,Z2310,Z2310⟩,⟨Z3563,(R Z6961 u28 28),Z3563,Z3563⟩⟩,⟨⟨(R (R (R Z489 u76 76) u78 78) u90 90),(R (R (R Z4739 u76 76) u78 78) u100 100),(R (R (R Z489 u76 76) u78 78) u90 90),(R (R (R Z489 u76 76) u78 78) u90 90)⟩,⟨(R u127 Z1588 127),(R (R Z5166 u50 50) u84 84),(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨(R u57 Z2522 57),(R Z5710 u38 38),(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3762,Z7409,Z3762,Z3762⟩⟩,⟨⟨Z778,(R (R Z4826 u76 76) u100 100),Z778,Z778⟩,⟨(R Z1760 u100 100),(R Z5305 u22 22),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R (R Z2766 u118 118) u125 125),(R Z6713 u4 4),(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩,⟨(R Z4066 u78 78),Z7848,(R Z4066 u78 78),(R Z4066 u78 78)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4294 u90 90),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1125 u118 118),(R Z4961 u78 78),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R Z2078 u100 100),(R Z5447 u100 100),(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨Z3333,(R (R Z6840 u4 4) u28 28),Z3333,Z3333⟩⟩,⟨⟨(R u71 Z330 71),(R Z4515 u38 38),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1375,(R (R Z5075 u84 84) u90 90),Z1375,Z1375⟩,⟨(R u126 Z2377 126),(R Z5593 u100 100),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3608,Z7068,Z3608,Z3608⟩⟩,⟨⟨Z609,(R (R Z4758 u76 76) u84 84),Z609,Z609⟩,⟨Z1634,(R (R (R Z5204 u22 22) u53 53) u90 90),Z1634,Z1634⟩,⟨(R Z2608 u118 118),(R (R Z5748 u38 38) u53 53),(R Z2608 u118 118),(R Z2608 u118 118)⟩,⟨Z3862,(R Z7491 u28 28),Z3862,Z3862⟩⟩,⟨⟨(R u65 Z845 65),(R (R (R Z4853 u38 38) u50 50) u76 76),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1821,(R Z5330 u90 90),Z1821,Z1821⟩,⟨(R u56 (R u54 Z2881 54) 56),(R (R Z6738 u4 4) u28 28),(R u56 (R u54 Z2881 54) 56),(R u56 (R u54 Z2881 54) 56)⟩,(R (R Z4097 u50 50) u78 78)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4340,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u71 Z1163 71),(R Z4984 u78 78),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2136,(R Z5484 u53 53),Z2136,Z2136⟩,⟨Z3422,(R Z6868 u4 4),Z3422,Z3422⟩⟩,⟨⟨(R u71 Z366 71),(R Z4575 u53 53),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1461,(R Z5102 u84 84),Z1461,Z1461⟩,⟨Z2431,Z5630,Z2431,Z2431⟩,⟨Z3645,(R Z7132 u28 28),Z3645,Z3645⟩⟩,⟨⟨(R Z673 u30 30),(R (R Z4782 u22 22) u76 76),(R Z673 u30 30),(R Z673 u30 30)⟩,⟨Z1654,(R Z5230 u22 22),Z1654,Z1654⟩,⟨Z2649,Z5821,Z2649,Z2649⟩,⟨(R (R Z3980 u76 76) u84 84),(R Z7592 u28 28),(R (R Z3980 u76 76) u84 84),(R (R Z3980 u76 76) u84 84)⟩⟩,⟨⟨(R Z913 u84 84),(R Z4884 u76 76),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1914,(R (R (R Z5352 u38 38) u90 90) u100 100),Z1914,Z1914⟩,⟨(R u121 Z2951 121),(R Z6758 u4 4),(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R Z4150 u84 84)⟩⟩,⟨⟨⟨(R (R (R Z191 u76 76) u84 84) u100 100),Z4391,(R (R (R Z191 u76 76) u84 84) u100 100),(R (R (R Z191 u76 76) u84 84) u100 100)⟩,⟨(R (R Z1231 u84 84) u120 120),(R (R (R Z5008 u38 38) u53 53) u78 78),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R u108 (R u107 Z2220 107) 108),(R Z5522 u100 100),(R u108 (R u107 Z2220 107) 108),(R u108 (R u107 Z2220 107) 108)⟩,⟨Z3458,Z6894,Z3458,Z3458⟩⟩,⟨⟨(R u65 Z428 65),(R Z4676 u50 50),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1499 u125 125),(R (R (R Z5132 u50 50) u84 84) u100 100),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),(R Z5667 u100 100),(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,⟨Z3710,Z7302,Z3710,Z3710⟩⟩,⟨⟨(R u71 Z739 71),(R Z4803 u76 76),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u65 Z1700 65),(R (R (R Z5262 u22 22) u38 38) u50 50),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2676,(R Z6010 u4 4),Z2676,Z2676⟩,⟨(R Z4020 u76 76),Z7703,(R Z4020 u76 76),(R Z4020 u76 76)⟩⟩,⟨⟨Z974,(R (R Z4916 u78 78) u84 84),Z974,Z974⟩,⟨(R Z1974 u118 118),(R (R Z5376 u50 50) u90 90),(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R Z6784 u4 4),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩,(R (R Z4212 u22 22) u38 38)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4266 u90 90) u100 100),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1072,(R (R Z4944 u78 78) u90 90),Z1072,Z1072⟩,⟨(R u71 Z2023 71),Z5421,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u127 (R Z3261 u125 125) 127),(R Z6812 u4 4),(R u127 (R Z3261 u125 125) 127),(R u127 (R Z3261 u125 125) 127)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4474 u100 100),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1341,(R (R (R Z5057 u22 22) u84 84) u90 90),Z1341,Z1341⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z5566 u50 50),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3569,(R Z6994 u28 28),Z3569,Z3569⟩⟩,⟨⟨Z493,(R (R Z4744 u76 76) u78 78),Z493,Z493⟩,⟨(R u127 Z1592 127),(R (R Z5181 u50 50) u84 84),(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨(R u121 Z2542 121),(R Z5725 u38 38),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3789,(R Z7434 u28 28),Z3789,Z3789⟩⟩,⟨⟨(R (R Z805 u76 76) u78 78),(R (R Z4834 u53 53) u76 76),(R (R Z805 u76 76) u78 78),(R (R Z805 u76 76) u78 78)⟩,⟨Z1765,(R (R Z5315 u90 90) u100 100),Z1765,Z1765⟩,⟨(R Z2771 u125 125),(R Z6718 u4 4),(R Z2771 u125 125),(R Z2771 u125 125)⟩,(R Z4072 u78 78)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4300 u53 53) u90 90),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1129,(R (R Z4967 u78 78) u100 100),Z1129,Z1129⟩,⟨(R (R Z2082 u100 100) u120 120),(R Z5452 u100 100),(R (R Z2082 u100 100) u120 120),(R (R Z2082 u100 100) u120 120)⟩,⟨Z3341,(R (R Z6845 u4 4) u28 28),Z3341,Z3341⟩⟩,⟨⟨Z334,(R Z4535 u38 38),Z334,Z334⟩,⟨(R Z1390 u123 123),(R (R Z5080 u84 84) u90 90),(R Z1390 u123 123),(R Z1390 u123 123)⟩,⟨(R u126 Z2388 126),(R Z5601 u38 38),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3614,Z7075,Z3614,Z3614⟩⟩,⟨⟨Z638,(R (R (R Z4764 u53 53) u76 76) u84 84),Z638,Z638⟩,⟨Z1639,(R (R Z5211 u22 22) u38 38),Z1639,Z1639⟩,⟨Z2619,(R Z5768 u50 50),Z2619,Z2619⟩,⟨Z3868,(R Z7529 u28 28),Z3868,Z3868⟩⟩,⟨⟨(R u65 Z853 65),(R Z4860 u76 76),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R (R Z1844 u4 4) u44 44),(R Z5335 u90 90),(R (R Z1844 u4 4) u44 44),(R (R Z1844 u4 4) u44 44)⟩,⟨(R u56 Z2888 56),(R Z6742 u4 4),(R u56 Z2888 56),(R u56 Z2888 56)⟩,(R (R Z4108 u53 53) u78 78)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4347 u50 50),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u71 Z1171 71),(R Z4989 u78 78),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R Z5495 u50 50) u53 53),(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨Z3430,(R Z6876 u4 4),Z3430,Z3430⟩⟩,⟨⟨(R u71 Z370 71),Z4624,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5108 u84 84),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u107 Z2438 107),(R Z5641 u50 50),(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3658,Z7172,Z3658,Z3658⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R (R Z4787 u76 76) u90 90) u100 100),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1658,(R Z5237 u22 22),Z1658,Z1658⟩,⟨Z2658,(R Z5833 u53 53),Z2658,Z2658⟩,⟨(R (R Z3988 u76 76) u90 90),Z7603,(R (R Z3988 u76 76) u90 90),(R (R Z3988 u76 76) u90 90)⟩⟩,⟨⟨Z917,(R (R (R Z4890 u50 50) u53 53) u76 76),Z917,Z917⟩,⟨Z1922,(R (R (R Z5357 u50 50) u90 90) u100 100),Z1922,Z1922⟩,⟨(R u121 Z2962 121),(R Z6764 u4 4),(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R (R Z4168 u50 50) u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4403,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u57 Z1239 57),(R (R Z5015 u50 50) u78 78),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u107 Z2228 107),(R Z5527 u100 100),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3488,Z6899,Z3488,Z3488⟩⟩,⟨⟨Z440,(R Z4695 u53 53),Z440,Z440⟩,⟨(R (R Z1547 u78 78) u90 90),(R (R Z5140 u38 38) u84 84),(R (R Z1547 u78 78) u90 90),(R (R Z1547 u78 78) u90 90)⟩,⟨(R u108 Z2487 108),(R (R Z5681 u50 50) u100 100),(R u108 Z2487 108),(R u108 Z2487 108)⟩,⟨Z3733,Z7324,Z3733,Z3733⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z4809 u53 53) u76 76),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1706,(R Z5270 u22 22),Z1706,Z1706⟩,⟨Z2686,Z6122,Z2686,Z2686⟩,⟨(R Z4030 u76 76),(R Z7746 u28 28),(R Z4030 u76 76),(R Z4030 u76 76)⟩⟩,⟨⟨(R Z993 u4 4),(R (R Z4922 u22 22) u78 78),(R Z993 u4 4),(R Z993 u4 4)⟩,⟨(R u7 Z1984 7),(R Z5390 u90 90),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u108 Z3116 108),(R Z6788 u4 4),(R u108 Z3116 108),(R u108 Z3116 108)⟩,(R Z4224 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4274 u90 90),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1103,(R (R (R Z4948 u53 53) u78 78) u90 90),Z1103,Z1103⟩,⟨(R u56 Z2036 56),(R Z5431 u100 100),(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨(R u127 (R u126 Z3294 126) 127),(R Z6817 u4 4),(R u127 (R u126 Z3294 126) 127),(R u127 (R u126 Z3294 126) 127)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4489 u50 50) u100 100),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1363 u28 28),(R (R (R Z5062 u22 22) u38 38) u84 84),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2334,(R Z5575 u50 50),Z2334,Z2334⟩,⟨Z3575,Z7029,Z3575,Z3575⟩⟩,⟨⟨(R Z515 u43 43),(R (R Z4749 u76 76) u78 78),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R u127 Z1598 127),(R (R Z5195 u22 22) u90 90),(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨(R u121 Z2550 121),(R Z5733 u38 38),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3833,(R Z7446 u28 28),Z3833,Z3833⟩⟩,⟨⟨(R Z809 u76 76),(R (R Z4841 u76 76) u100 100),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1788,(R Z5320 u90 90),Z1788,Z1788⟩,⟨(R u127 Z2862 127),(R Z6726 u4 4),(R u127 Z2862 127),(R u127 Z2862 127)⟩,(R Z4082 u78 78)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4316,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u7 Z1139 7),(R Z4972 u78 78),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u121 Z2115 121),(R (R Z5460 u38 38) u53 53),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3376,(R Z6854 u4 4),Z3376,Z3376⟩⟩,⟨⟨(R u7 Z342 7),(R Z4547 u38 38),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1427,(R (R Z5086 u84 84) u90 90),Z1427,Z1427⟩,⟨Z2403,Z5609,Z2403,Z2403⟩,⟨Z3618,Z7081,Z3618,Z3618⟩⟩,⟨⟨(R Z647 u78 78),(R (R Z4771 u22 22) u76 76),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨Z1643,(R Z5217 u22 22),Z1643,Z1643⟩,⟨Z2634,(R Z5774 u50 50),Z2634,Z2634⟩,⟨Z3915,Z7577,Z3915,Z3915⟩⟩,⟨⟨Z864,(R (R Z4864 u53 53) u76 76),Z864,Z864⟩,⟨(R Z1897 u53 53),(R (R Z5341 u38 38) u90 90),(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R u56 Z2897 56),(R Z6747 u4 4),(R u56 Z2897 56),(R u56 Z2897 56)⟩,(R (R Z4123 u22 22) u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4355 u53 53),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1182,(R (R Z4995 u78 78) u100 100),Z1182,Z1182⟩,⟨(R u108 Z2173 108),(R Z5509 u100 100),(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨Z3443,Z6886,Z3443,Z3443⟩⟩,⟨⟨(R u1 Z392 1),Z4643,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1484,(R (R Z5115 u84 84) u100 100),Z1484,Z1484⟩,⟨(R u127 Z2443 127),(R (R Z5655 u38 38) u100 100),(R u127 Z2443 127),(R u127 Z2443 127)⟩,⟨Z3668,(R Z7217 u28 28),Z3668,Z3668⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z4792 u76 76) u90 90),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u1 Z1672 1),(R Z5245 u22 22),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2664 u123 123),(R Z5855 u50 50),(R Z2664 u123 123),(R Z2664 u123 123)⟩,⟨(R Z3999 u76 76),Z7622,(R Z3999 u76 76),(R Z3999 u76 76)⟩⟩,⟨⟨Z958,(R (R (R Z4905 u78 78) u84 84) u90 90),Z958,Z958⟩,⟨Z1955,(R (R Z5365 u38 38) u90 90),Z1955,Z1955⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6772 u4 4),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,(R Z4182 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4422 u100 100),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u57 Z1254 57),(R Z5029 u78 78),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u108 (R u107 Z2269 107) 108),(R (R Z5536 u38 38) u50 50),(R u108 (R u107 Z2269 107) 108),(R u108 (R u107 Z2269 107) 108)⟩,⟨Z3501,Z6925,Z3501,Z3501⟩⟩,⟨⟨Z453,(R Z4715 u53 53),Z453,Z453⟩,⟨Z1556,(R (R Z5146 u38 38) u84 84),Z1556,Z1556⟩,⟨Z2495,(R (R Z5687 u50 50) u100 100),Z2495,Z2495⟩,⟨Z3741,Z7331,Z3741,Z3741⟩⟩,⟨⟨Z758,(R (R Z4815 u38 38) u76 76),Z758,Z758⟩,⟨Z1743,(R Z5285 u22 22),Z1743,Z1743⟩,⟨(R (R (R Z2715 u84 84) u100 100) u120 120),(R Z6310 u28 28),(R (R (R Z2715 u84 84) u100 100) u120 120),(R (R (R Z2715 u84 84) u100 100) u120 120)⟩,⟨(R (R Z4052 u78 78) u84 84),(R Z7760 u28 28),(R (R Z4052 u78 78) u84 84),(R (R Z4052 u78 78) u84 84)⟩⟩,⟨⟨Z1023,(R (R Z4927 u22 22) u78 78),Z1023,Z1023⟩,⟨(R u7 Z1993 7),(R Z5395 u90 90),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 Z3202 126),(R Z6793 u4 4),(R u126 Z3202 126),(R u126 Z3202 126)⟩,(R Z4235 u22 22)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4248 u22 22),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1053,(R (R Z4935 u22 22) u78 78),Z1053,Z1053⟩,⟨(R u71 Z2012 71),(R (R Z5403 u50 50) u90 90),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u126 (R (R Z3210 u118 118) u125 125) 126),(R Z6804 u4 4),(R u126 (R (R Z3210 u118 118) u125 125) 126),(R u126 (R (R Z3210 u118 118) u125 125) 126)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z4439,(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨(R u121 Z1280 121),(R (R Z5036 u50 50) u78 78),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2295,(R Z5545 u50 50),Z2295,Z2295⟩,⟨Z3524,Z6939,Z3524,Z3524⟩⟩,⟨⟨Z460,(R (R Z4736 u76 76) u78 78),Z460,Z460⟩,⟨Z1580,(R (R Z5153 u53 53) u84 84),Z1580,Z1580⟩,⟨Z2504,(R (R (R Z5694 u50 50) u53 53) u100 100),Z2504,Z2504⟩,⟨Z3757,Z7390,Z3757,Z3757⟩⟩,⟨⟨Z773,(R Z4821 u76 76),Z773,Z773⟩,⟨Z1757,(R Z5296 u22 22),Z1757,Z1757⟩,⟨Z2758,Z6526,Z2758,Z2758⟩,⟨(R (R Z4060 u78 78) u90 90),Z7825,(R (R Z4060 u78 78) u90 90),(R (R Z4060 u78 78) u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4288 u90 90),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1116,(R Z4956 u78 78),Z1116,Z1116⟩,⟨Z2058,(R (R Z5443 u38 38) u100 100),Z2058,Z2058⟩,⟨Z3322,(R Z6834 u4 4),Z3322,Z3322⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4498 u53 53) u100 100),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1370,(R (R (R Z5069 u22 22) u53 53) u84 84),Z1370,Z1370⟩,⟨(R Z2345 u125 125),(R Z5590 u100 100),(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3594,(R Z7058 u28 28),Z3594,Z3594⟩⟩,⟨⟨Z547,(R (R Z4755 u76 76) u84 84),Z547,Z547⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z5201 u22 22) u90 90),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2596,(R (R Z5741 u38 38) u50 50),Z2596,Z2596⟩,⟨Z3859,Z7482,Z3859,Z3859⟩⟩,⟨⟨(R u1 Z830 1),(R (R Z4847 u76 76) u100 100),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R u107 Z1808 107),(R Z5327 u90 90),(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨(R u127 Z2868 127),(R Z6734 u4 4),(R u127 Z2868 127),(R u127 Z2868 127)⟩,(R Z4094 u78 78)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4331,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u7 Z1148 7),(R (R Z4980 u38 38) u78 78),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z5468,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨Z3385,(R Z6864 u4 4),Z3385,Z3385⟩⟩,⟨⟨(R u71 Z363 71),(R Z4568 u50 50),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z5095 u84 84),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u107 Z2428 107),Z5615,(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3639,(R Z7118 u28 28),Z3639,Z3639⟩⟩,⟨⟨Z654,(R (R Z4777 u22 22) u76 76),Z654,Z654⟩,⟨Z1651,(R Z5225 u22 22),Z1651,Z1651⟩,⟨Z2643,(R Z5817 u50 50),Z2643,Z2643⟩,⟨(R (R Z3975 u76 76) u78 78),(R Z7589 u28 28),(R (R Z3975 u76 76) u78 78),(R (R Z3975 u76 76) u78 78)⟩⟩,⟨⟨Z909,(R (R Z4879 u53 53) u76 76),Z909,Z909⟩,⟨Z1905,(R Z5347 u90 90),Z1905,Z1905⟩,⟨(R u57 Z2946 57),(R (R Z6754 u4 4) u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R (R Z4142 u84 84) u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4379 u38 38),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1222,(R (R Z5002 u38 38) u78 78),Z1222,Z1222⟩,⟨(R u108 (R u107 Z2216 107) 108),Z5516,(R u108 (R u107 Z2216 107) 108),(R u108 (R u107 Z2216 107) 108)⟩,⟨Z3452,(R Z6891 u28 28),Z3452,Z3452⟩⟩,⟨⟨(R u65 Z422 65),Z4666,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1496 u125 125),(R (R Z5128 u84 84) u100 100),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),(R Z5664 u100 100),(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,⟨Z3696,Z7295,Z3696,Z3696⟩⟩,⟨⟨(R u7 Z723 7),(R Z4799 u76 76),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1694 65),(R (R Z5253 u22 22) u100 100),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u56 Z2673 56),(R Z5970 u4 4),(R u56 Z2673 56),(R u56 Z2673 56)⟩,⟨(R Z4011 u76 76),(R Z7690 u28 28),(R Z4011 u76 76),(R Z4011 u76 76)⟩⟩,⟨⟨(R Z968 u84 84),(R (R Z4913 u78 78) u84 84),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1968,(R (R Z5371 u38 38) u90 90),Z1968,Z1968⟩,⟨Z3071,(R Z6780 u4 4),Z3071,Z3071⟩,(R Z4199 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4259 u90 90),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1064,(R (R (R Z4940 u78 78) u90 90) u100 100),Z1064,Z1064⟩,⟨(R u71 Z2019 71),(R (R Z5413 u53 53) u90 90),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u127 (R (R Z3258 u123 123) u125 125) 127),(R Z6809 u4 4),(R u127 (R (R Z3258 u123 123) u125 125) 127),(R u127 (R (R Z3258 u123 123) u125 125) 127)⟩⟩,⟨⟨Z292,(R Z4455 u53 53),Z292,Z292⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R Z5045 u50 50) u78 78),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z5560 u50 50),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3564,Z6964,Z3564,Z3564⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R (R (R Z4740 u38 38) u76 76) u78 78),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨(R u127 Z1589 127),(R Z5170 u84 84),(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨(R u121 Z2535 121),(R (R Z5711 u38 38) u50 50),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3763,Z7412,Z3763,Z3763⟩⟩,⟨⟨Z780,(R Z4828 u76 76),Z780,Z780⟩,⟨(R Z1761 u100 100),(R (R Z5308 u22 22) u53 53),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R (R Z2767 u118 118) u125 125),(R Z6714 u4 4),(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩,(R Z4067 u78 78)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4295 u90 90),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1126 u118 118),(R (R Z4962 u53 53) u78 78),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R (R Z2079 u100 100) u120 120),(R (R Z5448 u50 50) u100 100),(R (R Z2079 u100 100) u120 120),(R (R Z2079 u100 100) u120 120)⟩,⟨Z3335,(R (R Z6841 u4 4) u28 28),Z3335,Z3335⟩⟩,⟨⟨(R u71 Z331 71),(R Z4523 u38 38),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1378,(R (R (R Z5076 u84 84) u90 90) u100 100),Z1378,Z1378⟩,⟨(R u126 Z2380 126),(R (R Z5594 u53 53) u100 100),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3609,Z7070,Z3609,Z3609⟩⟩,⟨⟨Z615,(R (R Z4760 u76 76) u84 84),Z615,Z615⟩,⟨Z1635,(R (R Z5206 u22 22) u90 90),Z1635,Z1635⟩,⟨(R Z2611 u118 118),Z5761,(R Z2611 u118 118),(R Z2611 u118 118)⟩,⟨Z3863,Z7506,Z3863,Z3863⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z4854 u38 38) u76 76),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1824,(R Z5332 u90 90),Z1824,Z1824⟩,⟨(R u56 (R u54 Z2882 54) 56),(R Z6739 u4 4),(R u56 (R u54 Z2882 54) 56),(R u56 (R u54 Z2882 54) 56)⟩,(R Z4103 u78 78)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4342,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u71 Z1165 71),(R (R Z4985 u50 50) u78 78),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),Z5486,(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨Z3424,(R Z6869 u4 4),Z3424,Z3424⟩⟩,⟨⟨(R u71 Z367 71),Z4581,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R Z5103 u84 84) u100 100),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u127 (R u107 Z2433 107) 127),(R Z5632 u50 50),(R u127 (R u107 Z2433 107) 127),(R u127 (R u107 Z2433 107) 127)⟩,⟨Z3647,(R Z7134 u28 28),Z3647,Z3647⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R Z4784 u76 76) u90 90),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1655,(R (R Z5231 u22 22) u53 53),Z1655,Z1655⟩,⟨Z2651,(R (R Z5824 u50 50) u53 53),Z2651,Z2651⟩,⟨(R (R Z3983 u22 22) u76 76),(R Z7594 u28 28),(R (R Z3983 u22 22) u76 76),(R (R Z3983 u22 22) u76 76)⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R (R Z4885 u53 53) u76 76),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1919,(R (R Z5353 u90 90) u100 100),Z1919,Z1919⟩,⟨(R u121 Z2952 121),(R Z6759 u4 4),(R u121 Z2952 121),(R u121 Z2952 121)⟩,(R Z4152 u84 84)⟩⟩,⟨⟨⟨(R (R (R Z192 u76 76) u84 84) u100 100),Z4392,(R (R (R Z192 u76 76) u84 84) u100 100),(R (R (R Z192 u76 76) u84 84) u100 100)⟩,⟨(R (R Z1233 u84 84) u120 120),(R (R Z5010 u38 38) u78 78),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R u108 (R u107 Z2222 107) 108),(R Z5524 u100 100),(R u108 (R u107 Z2222 107) 108),(R u108 (R u107 Z2222 107) 108)⟩,⟨Z3470,Z6895,Z3470,Z3470⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4679 u50 50) u53 53),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u126 Z1530 126),(R (R Z5133 u84 84) u100 100),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2484,(R (R Z5668 u53 53) u100 100),Z2484,Z2484⟩,⟨Z3712,Z7305,Z3712,Z3712⟩⟩,⟨⟨(R u71 Z740 71),(R Z4805 u76 76),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u65 Z1701 65),(R (R (R Z5264 u22 22) u38 38) u53 53),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u56 Z2683 56),(R Z6022 u4 4),(R u56 Z2683 56),(R u56 Z2683 56)⟩,⟨(R Z4022 u76 76),Z7725,(R Z4022 u76 76),(R Z4022 u76 76)⟩⟩,⟨⟨Z977,(R (R (R Z4917 u53 53) u78 78) u84 84),Z977,Z977⟩,⟨(R Z1975 u118 118),(R Z5377 u90 90),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R Z6785 u4 4),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64)⟩,(R Z4215 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4268 u90 90) u100 100),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1073,(R (R Z4945 u78 78) u90 90),Z1073,Z1073⟩,⟨Z2024,Z5424,Z2024,Z2024⟩,⟨(R u127 (R (R Z3263 u123 123) u125 125) 127),(R Z6813 u4 4),(R u127 (R (R Z3263 u123 123) u125 125) 127),(R u127 (R (R Z3263 u123 123) u125 125) 127)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4476 u100 100),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1355,(R (R Z5058 u22 22) u84 84),Z1355,Z1355⟩,⟨Z2323,Z5567,Z2323,Z2323⟩,⟨Z3570,(R Z6996 u28 28),Z3570,Z3570⟩⟩,⟨⟨Z496,(R (R (R Z4745 u50 50) u76 76) u78 78),Z496,Z496⟩,⟨(R u127 Z1594 127),(R (R Z5188 u53 53) u84 84),(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨(R u121 Z2544 121),(R (R Z5726 u38 38) u50 50),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3823,Z7439,Z3823,Z3823⟩⟩,⟨⟨(R (R Z806 u76 76) u78 78),(R Z4836 u76 76),(R (R Z806 u76 76) u78 78),(R (R Z806 u76 76) u78 78)⟩,⟨Z1768,(R (R Z5316 u38 38) u90 90),Z1768,Z1768⟩,⟨Z2825,(R Z6720 u4 4),Z2825,Z2825⟩,(R (R Z4074 u78 78) u100 100)⟩⟩,⟨⟨⟨Z35,(R Z4307 u90 90),Z35,Z35⟩,⟨(R u7 Z1132 7),(R (R Z4968 u38 38) u78 78),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2083,(R Z5454 u38 38),Z2083,Z2083⟩,⟨Z3372,(R (R Z6846 u4 4) u28 28),Z3372,Z3372⟩⟩,⟨⟨(R u7 Z336 7),(R Z4536 u38 38),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1391 u123 123),(R (R Z5081 u84 84) u90 90),(R Z1391 u123 123),(R Z1391 u123 123)⟩,⟨(R u126 Z2391 126),(R (R Z5602 u38 38) u50 50),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3615,Z7076,Z3615,Z3615⟩⟩,⟨⟨Z641,(R (R Z4766 u76 76) u84 84),Z641,Z641⟩,⟨Z1640,(R Z5212 u22 22),Z1640,Z1640⟩,⟨Z2620,Z5769,Z2620,Z2620⟩,⟨Z3875,Z7559,Z3875,Z3875⟩⟩,⟨⟨(R u65 Z854 65),(R Z4861 u76 76),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1871,(R (R Z5336 u53 53) u90 90),Z1871,Z1871⟩,⟨(R u56 (R u54 Z2890 54) 56),(R Z6743 u4 4),(R u56 (R u54 Z2890 54) 56),(R u56 (R u54 Z2890 54) 56)⟩,(R Z4114 u78 78)⟩⟩,⟨⟨⟨Z87,(R Z4348 u50 50),Z87,Z87⟩,⟨(R u71 Z1172 71),(R (R (R Z4991 u38 38) u78 78) u100 100),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u108 Z2164 108),(R Z5497 u50 50),(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z3433,(R Z6881 u4 4),Z3433,Z3433⟩⟩,⟨⟨Z386,(R Z4627 u50 50),Z386,Z386⟩,⟨Z1475,(R (R Z5109 u50 50) u84 84),Z1475,Z1475⟩,⟨(R u127 (R u107 Z2439 107) 127),Z5645,(R u127 (R u107 Z2439 107) 127),(R u127 (R u107 Z2439 107) 127)⟩,⟨Z3661,(R Z7178 u28 28),Z3661,Z3661⟩⟩,⟨⟨(R u7 Z707 7),(R (R (R Z4788 u38 38) u76 76) u90 90),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u1 Z1663 1),(R Z5239 u22 22),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2660 u123 123),(R Z5841 u50 50),(R Z2660 u123 123),(R Z2660 u123 123)⟩,⟨(R Z3992 u76 76),Z7612,(R Z3992 u76 76),(R Z3992 u76 76)⟩⟩,⟨⟨Z926,(R (R Z4892 u50 50) u76 76),Z926,Z926⟩,⟨Z1923,(R (R Z5358 u90 90) u100 100),Z1923,Z1923⟩,⟨(R u121 Z2963 121),(R Z6766 u4 4),(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R Z4170 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4407 u53 53),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u57 Z1242 57),(R Z5016 u78 78),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u107 Z2230 107),(R (R Z5528 u53 53) u100 100),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3491,Z6900,Z3491,Z3491⟩⟩,⟨⟨Z447,(R Z4696 u53 53),Z447,Z447⟩,⟨Z1553,(R (R Z5141 u38 38) u84 84),Z1553,Z1553⟩,⟨Z2489,(R Z5682 u100 100),Z2489,Z2489⟩,⟨Z3735,Z7325,Z3735,Z3735⟩⟩,⟨⟨(R u71 Z748 71),(R Z4811 u76 76),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1712,(R (R Z5271 u22 22) u50 50),Z1712,Z1712⟩,⟨Z2694,(R Z6130 u28 28),Z2694,Z2694⟩,⟨(R Z4042 u76 76),(R Z7749 u28 28),(R Z4042 u76 76),(R Z4042 u76 76)⟩⟩,⟨⟨(R (R Z994 u4 4) u28 28),(R (R Z4924 u22 22) u78 78),(R (R Z994 u4 4) u28 28),(R (R Z994 u4 4) u28 28)⟩,⟨(R u7 Z1986 7),(R (R Z5391 u50 50) u90 90),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u108 Z3117 108),(R Z6790 u4 4),(R u108 Z3117 108),(R u108 Z3117 108)⟩,(R Z4227 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4275 u90 90),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1105,(R (R Z4950 u78 78) u90 90),Z1105,Z1105⟩,⟨(R u56 Z2038 56),Z5433,(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨(R u126 Z3303 126),(R (R Z6819 u4 4) u28 28),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4490 u50 50) u100 100),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1364 u28 28),(R (R Z5063 u22 22) u84 84),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2336,Z5579,Z2336,Z2336⟩,⟨Z3579,Z7037,Z3579,Z3579⟩⟩,⟨⟨(R Z519 u43 43),(R (R (R Z4751 u22 22) u76 76) u84 84),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1600,(R (R (R Z5196 u22 22) u90 90) u100 100),Z1600,Z1600⟩,⟨(R u121 Z2551 121),(R (R Z5734 u38 38) u53 53),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3835,(R Z7448 u28 28),Z3835,Z3835⟩⟩,⟨⟨(R (R Z810 u76 76) u78 78),(R (R Z4842 u76 76) u100 100),(R (R Z810 u76 76) u78 78),(R (R Z810 u76 76) u78 78)⟩,⟨(R Z1789 u43 43),(R (R Z5321 u50 50) u90 90),(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨Z2863,(R Z6729 u4 4),Z2863,Z2863⟩,(R Z4083 u78 78)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4319,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u7 Z1141 7),(R (R Z4973 u50 50) u78 78),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 Z2117 121),(R Z5462 u38 38),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3378,(R Z6856 u4 4),Z3378,Z3378⟩⟩,⟨⟨(R u7 Z343 7),Z4559,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R Z5089 u84 84),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨Z2405,Z5610,Z2405,Z2405⟩,⟨Z3619,(R Z7085 u28 28),Z3619,Z3619⟩⟩,⟨⟨(R Z649 u78 78),(R (R (R Z4772 u22 22) u76 76) u100 100),(R Z649 u78 78),(R Z649 u78 78)⟩,⟨Z1644,(R (R Z5218 u22 22) u53 53),Z1644,Z1644⟩,⟨Z2635,(R (R Z5775 u50 50) u53 53),Z2635,Z2635⟩,⟨(R Z3931 u38 38),(R Z7578 u28 28),(R Z3931 u38 38),(R Z3931 u38 38)⟩⟩,⟨⟨Z866,(R Z4866 u76 76),Z866,Z866⟩,⟨Z1899,(R Z5342 u90 90),Z1899,Z1899⟩,⟨(R (R u56 Z2903 56) u64 64),(R Z6748 u4 4),(R (R u56 Z2903 56) u64 64),(R (R u56 Z2903 56) u64 64)⟩,(R (R Z4124 u22 22) u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4356 u53 53),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u56 Z1189 56),(R (R (R Z4996 u50 50) u78 78) u100 100),(R u56 Z1189 56),(R u56 Z1189 56)⟩,⟨(R u108 Z2175 108),Z5511,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨Z3446,Z6887,Z3446,Z3446⟩⟩,⟨⟨(R u1 Z398 1),(R Z4650 u50 50),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1485,(R Z5117 u84 84),Z1485,Z1485⟩,⟨(R u127 (R u107 Z2444 107) 127),(R (R (R Z5657 u38 38) u50 50) u100 100),(R u127 (R u107 Z2444 107) 127),(R u127 (R u107 Z2444 107) 127)⟩,⟨Z3670,(R Z7252 u28 28),Z3670,Z3670⟩⟩,⟨⟨(R u7 Z716 7),(R (R (R Z4793 u50 50) u76 76) u90 90),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u1 Z1674 1),(R (R (R Z5247 u22 22) u38 38) u100 100),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R Z2665 u123 123),(R (R Z5858 u50 50) u53 53),(R Z2665 u123 123),(R Z2665 u123 123)⟩,⟨(R Z4000 u76 76),Z7625,(R Z4000 u76 76),(R Z4000 u76 76)⟩⟩,⟨⟨Z961,(R (R Z4907 u78 78) u84 84),Z961,Z961⟩,⟨Z1957,(R (R Z5366 u38 38) u90 90),Z1957,Z1957⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6773 u4 4),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,(R Z4184 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4424 u100 100),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u121 Z1274 121),(R (R Z5030 u50 50) u78 78),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u108 (R u107 Z2271 107) 108),(R (R Z5538 u38 38) u53 53),(R u108 (R u107 Z2271 107) 108),(R u108 (R u107 Z2271 107) 108)⟩,⟨Z3506,Z6926,Z3506,Z3506⟩⟩,⟨⟨Z456,(R Z4716 u53 53),Z456,Z456⟩,⟨Z1564,(R Z5149 u84 84),Z1564,Z1564⟩,⟨(R u108 Z2497 108),(R Z5688 u100 100),(R u108 Z2497 108),(R u108 Z2497 108)⟩,⟨Z3750,Z7337,Z3750,Z3750⟩⟩,⟨⟨Z761,(R Z4816 u76 76),Z761,Z761⟩,⟨Z1744,(R (R Z5286 u22 22) u50 50),Z1744,Z1744⟩,⟨(R (R Z2716 u84 84) u100 100),Z6342,(R (R Z2716 u84 84) u100 100),(R (R Z2716 u84 84) u100 100)⟩,⟨(R (R Z4055 u22 22) u78 78),(R Z7761 u28 28),(R (R Z4055 u22 22) u78 78),(R (R Z4055 u22 22) u78 78)⟩⟩,⟨⟨(R Z1044 u22 22),(R (R Z4929 u22 22) u78 78),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨(R u7 Z1995 7),(R (R Z5397 u50 50) u90 90),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 Z3203 126),(R Z6795 u4 4),(R u126 Z3203 126),(R u126 Z3203 126)⟩,(R Z4236 u22 22)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z4255 u90 90),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1054,(R (R Z4937 u78 78) u90 90),Z1054,Z1054⟩,⟨(R u71 Z2013 71),(R (R (R Z5404 u50 50) u53 53) u90 90),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u127 Z3245 127),(R Z6806 u4 4),(R u127 Z3245 127),(R u127 Z3245 127)⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),Z4443,(R (R Z271 u22 22) u38 38),(R (R Z271 u22 22) u38 38)⟩,⟨(R Z1282 u90 90),(R (R Z5038 u53 53) u78 78),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2306,Z5546,Z2306,Z2306⟩,⟨Z3545,Z6941,Z3545,Z3545⟩⟩,⟨⟨(R (R (R Z487 u76 76) u78 78) u90 90),(R (R Z4737 u76 76) u78 78),(R (R (R Z487 u76 76) u78 78) u90 90),(R (R (R Z487 u76 76) u78 78) u90 90)⟩,⟨(R u127 Z1583 127),(R Z5155 u84 84),(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨Z2507,(R (R Z5696 u50 50) u100 100),Z2507,Z2507⟩,⟨Z3759,Z7398,Z3759,Z3759⟩⟩,⟨⟨Z774,(R (R Z4822 u53 53) u76 76),Z774,Z774⟩,⟨Z1758,(R (R (R Z5299 u22 22) u50 50) u53 53),Z1758,Z1758⟩,⟨Z2761,(R Z6562 u28 28),Z2761,Z2761⟩,⟨(R Z4063 u78 78),Z7826,(R Z4063 u78 78),(R Z4063 u78 78)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4291 u50 50) u90 90),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1119,(R Z4958 u78 78),Z1119,Z1119⟩,⟨Z2071,(R Z5444 u100 100),Z2071,Z2071⟩,⟨Z3323,(R Z6837 u4 4),Z3323,Z3323⟩⟩,⟨⟨(R u71 Z328 71),(R Z4506 u100 100),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1372,(R (R Z5071 u22 22) u84 84),Z1372,Z1372⟩,⟨(R Z2346 u125 125),(R Z5591 u100 100),(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3595,Z7061,Z3595,Z3595⟩⟩,⟨⟨(R (R (R Z572 u4 4) u28 28) u44 44),(R (R (R Z4756 u76 76) u84 84) u100 100),(R (R (R Z572 u4 4) u28 28) u44 44),(R (R (R Z572 u4 4) u28 28) u44 44)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z5202 u22 22) u50 50) u90 90),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2602,(R (R Z5743 u38 38) u53 53),Z2602,Z2602⟩,⟨Z3860,Z7486,Z3860,Z3860⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4849 u38 38) u76 76),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1814 u100 100),(R (R Z5328 u90 90) u100 100),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u127 Z2869 127),(R Z6735 u4 4),(R u127 Z2869 127),(R u127 Z2869 127)⟩,(R Z4095 u78 78)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4332,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u71 Z1158 71),(R Z4981 u78 78),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u121 Z2126 121),Z5481,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3386,(R Z6866 u4 4),Z3386,Z3386⟩⟩,⟨⟨(R u71 Z364 71),Z4570,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R Z5097 u84 84),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨Z2429,Z5625,Z2429,Z2429⟩,⟨Z3642,(R Z7129 u28 28),Z3642,Z3642⟩⟩,⟨⟨Z657,(R (R (R Z4778 u22 22) u50 50) u76 76),Z657,Z657⟩,⟨Z1652,(R Z5228 u22 22),Z1652,Z1652⟩,⟨Z2645,Z5818,Z2645,Z2645⟩,⟨(R (R Z3976 u76 76) u78 78),(R Z7590 u28 28),(R (R Z3976 u76 76) u78 78),(R (R Z3976 u76 76) u78 78)⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z4881 u76 76),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1908,(R (R Z5348 u53 53) u90 90),Z1908,Z1908⟩,⟨(R u57 Z2947 57),(R Z6756 u4 4),(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R (R Z4143 u84 84) u100 100)⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z4383,(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨(R Z1229 u84 84),(R (R Z5005 u38 38) u78 78),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u108 (R u107 Z2217 107) 108),Z5519,(R u108 (R u107 Z2217 107) 108),(R u108 (R u107 Z2217 107) 108)⟩,⟨Z3454,Z6892,Z3454,Z3454⟩⟩,⟨⟨(R u65 Z424 65),Z4667,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1497 u125 125),(R (R Z5130 u84 84) u100 100),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),(R Z5665 u100 100),(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,⟨Z3707,(R Z7297 u28 28),Z3707,Z3707⟩⟩,⟨⟨(R u7 Z725 7),(R Z4800 u76 76),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u65 Z1695 65),(R (R (R Z5254 u22 22) u53 53) u100 100),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2674,(R (R Z5990 u4 4) u28 28),Z2674,Z2674⟩,⟨(R Z4012 u76 76),(R Z7692 u28 28),(R Z4012 u76 76),(R Z4012 u76 76)⟩⟩,⟨⟨Z969,(R (R Z4914 u78 78) u84 84),Z969,Z969⟩,⟨(R Z1971 u118 118),(R Z5374 u90 90),(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R (R (R Z3092 u44 44) u58 58) u64 64),(R Z6782 u4 4),(R (R (R Z3092 u44 44) u58 58) u64 64),(R (R (R Z3092 u44 44) u58 58) u64 64)⟩,(R Z4200 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4260 u90 90),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1067,(R (R (R Z4941 u38 38) u78 78) u90 90),Z1067,Z1067⟩,⟨(R u71 Z2021 71),(R Z5419 u100 100),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u127 (R (R Z3259 u123 123) u125 125) 127),(R Z6810 u4 4),(R u127 (R (R Z3259 u123 123) u125 125) 127),(R u127 (R (R Z3259 u123 123) u125 125) 127)⟩⟩,⟨⟨(R Z294 u78 78),Z4463,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5049 u78 78),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R (R Z2318 u46 46) u61 61),Z5561,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3566,Z6969,Z3566,Z3566⟩⟩,⟨⟨(R (R Z491 u78 78) u90 90),(R (R Z4741 u76 76) u78 78),(R (R Z491 u78 78) u90 90),(R (R Z491 u78 78) u90 90)⟩,⟨Z1590,(R (R Z5172 u50 50) u84 84),Z1590,Z1590⟩,⟨(R u121 Z2538 121),(R (R Z5713 u38 38) u53 53),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3764,(R Z7413 u28 28),Z3764,Z3764⟩⟩,⟨⟨Z794,(R Z4830 u76 76),Z794,Z794⟩,⟨(R Z1762 u100 100),(R Z5313 u90 90),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R (R Z2769 u118 118) u125 125),(R Z6715 u4 4),(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩,(R Z4068 u78 78)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4296 u90 90),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1127 u118 118),(R Z4964 u78 78),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R Z2080 u120 120),(R Z5449 u100 100),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨Z3337,(R (R Z6842 u4 4) u28 28),Z3337,Z3337⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4531 u38 38) u50 50),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1381,(R (R (R Z5077 u38 38) u84 84) u90 90),Z1381,Z1381⟩,⟨(R u126 Z2382 126),(R Z5596 u100 100),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3610,Z7071,Z3610,Z3610⟩⟩,⟨⟨Z620,(R (R Z4761 u76 76) u84 84),Z620,Z620⟩,⟨Z1637,(R Z5208 u22 22),Z1637,Z1637⟩,⟨(R Z2612 u118 118),Z5763,(R Z2612 u118 118),(R Z2612 u118 118)⟩,⟨Z3864,(R Z7524 u28 28),Z3864,Z3864⟩⟩,⟨⟨(R u65 Z849 65),(R (R (R Z4855 u38 38) u53 53) u76 76),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1830,(R Z5333 u90 90),Z1830,Z1830⟩,⟨(R u56 Z2884 56),(R Z6740 u4 4),(R u56 Z2884 56),(R u56 Z2884 56)⟩,(R Z4104 u78 78)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4343,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u71 Z1167 71),(R Z4986 u78 78),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),Z5489,(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨Z3425,(R Z6872 u4 4),Z3425,Z3425⟩⟩,⟨⟨(R u71 Z368 71),Z4583,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5105 u84 84),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u127 Z2435 127),(R Z5634 u53 53),(R u127 Z2435 127),(R u127 Z2435 127)⟩,⟨Z3651,(R Z7135 u28 28),Z3651,Z3651⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R Z4785 u76 76) u90 90),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1656,(R Z5233 u22 22),Z1656,Z1656⟩,⟨Z2652,(R Z5826 u50 50),Z2652,Z2652⟩,⟨(R (R Z3984 u22 22) u76 76),(R Z7595 u28 28),(R (R Z3984 u22 22) u76 76),(R (R Z3984 u22 22) u76 76)⟩⟩,⟨⟨(R Z915 u90 90),(R Z4887 u76 76),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1920,(R (R Z5355 u90 90) u100 100),Z1920,Z1920⟩,⟨(R u121 Z2953 121),(R Z6761 u4 4),(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R Z4160 u84 84)⟩⟩,⟨⟨⟨Z194,Z4396,Z194,Z194⟩,⟨(R (R Z1234 u84 84) u120 120),(R Z5013 u78 78),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R u108 (R u107 Z2224 107) 108),(R Z5525 u100 100),(R u108 (R u107 Z2224 107) 108),(R u108 (R u107 Z2224 107) 108)⟩,⟨Z3471,Z6896,Z3471,Z3471⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4680 u50 50) u53 53),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u126 Z1535 126),(R (R (R Z5134 u53 53) u84 84) u100 100),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u108 Z2485 108),(R Z5670 u100 100),(R u108 Z2485 108),(R u108 Z2485 108)⟩,⟨Z3713,Z7321,Z3713,Z3713⟩⟩,⟨⟨(R u71 Z742 71),(R Z4806 u76 76),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u65 Z1703 65),(R (R Z5266 u22 22) u38 38),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u56 Z2684 56),Z6030,(R u56 Z2684 56),(R u56 Z2684 56)⟩,⟨(R Z4023 u76 76),(R Z7739 u28 28),(R Z4023 u76 76),(R Z4023 u76 76)⟩⟩,⟨⟨Z983,(R (R Z4919 u78 78) u84 84),Z983,Z983⟩,⟨(R Z1976 u118 118),(R (R Z5378 u53 53) u90 90),(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R u108 Z3114 108),(R Z6786 u4 4),(R u108 Z3114 108),(R u108 Z3114 108)⟩,(R Z4216 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4271 u38 38) u90 90),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1074,(R (R (R Z4946 u50 50) u78 78) u90 90),Z1074,Z1074⟩,⟨Z2030,(R Z5425 u50 50),Z2030,Z2030⟩,⟨(R u127 (R u126 Z3291 126) 127),(R Z6815 u4 4),(R u127 (R u126 Z3291 126) 127),(R u127 (R u126 Z3291 126) 127)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4484 u100 100),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1358,(R (R Z5059 u22 22) u84 84),Z1358,Z1358⟩,⟨Z2325,(R Z5568 u53 53),Z2325,Z2325⟩,⟨Z3572,(R Z6999 u28 28),Z3572,Z3572⟩⟩,⟨⟨Z499,(R (R Z4746 u76 76) u78 78),Z499,Z499⟩,⟨(R u127 Z1595 127),(R (R Z5193 u22 22) u90 90),(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨(R u121 Z2547 121),(R Z5730 u38 38),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3829,Z7442,Z3829,Z3829⟩⟩,⟨⟨(R (R Z807 u76 76) u78 78),(R (R (R Z4838 u38 38) u76 76) u100 100),(R (R Z807 u76 76) u78 78),(R (R Z807 u76 76) u78 78)⟩,⟨Z1771,(R Z5317 u90 90),Z1771,Z1771⟩,⟨(R u56 Z2831 56),(R (R Z6721 u4 4) u28 28),(R u56 Z2831 56),(R u56 Z2831 56)⟩,(R (R Z4076 u78 78) u100 100)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4308 u90 90),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u7 Z1135 7),(R Z4969 u78 78),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u57 Z2089 57),(R Z5457 u38 38),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3373,(R (R Z6847 u4 4) u28 28),Z3373,Z3373⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4539 u38 38) u53 53),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1392 u123 123),(R (R (R Z5082 u50 50) u84 84) u90 90),(R Z1392 u123 123),(R Z1392 u123 123)⟩,⟨(R Z2396 u78 78),(R (R Z5604 u38 38) u53 53),(R Z2396 u78 78),(R Z2396 u78 78)⟩,⟨Z3616,Z7077,Z3616,Z3616⟩⟩,⟨⟨Z644,(R (R (R Z4768 u22 22) u76 76) u90 90),Z644,Z644⟩,⟨Z1641,(R Z5214 u22 22),Z1641,Z1641⟩,⟨Z2623,(R Z5770 u53 53),Z2623,Z2623⟩,⟨Z3881,(R Z7568 u28 28),Z3881,Z3881⟩⟩,⟨⟨(R u65 Z856 65),(R (R Z4862 u50 50) u76 76),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R Z1894 u38 38) u53 53),(R Z5338 u90 90),(R (R Z1894 u38 38) u53 53),(R (R Z1894 u38 38) u53 53)⟩,⟨(R u56 (R u54 Z2891 54) 56),(R Z6745 u4 4),(R u56 (R u54 Z2891 54) 56),(R u56 (R u54 Z2891 54) 56)⟩,(R Z4115 u78 78)⟩⟩,⟨⟨⟨Z88,Z4351,Z88,Z88⟩,⟨(R u71 Z1174 71),(R (R Z4992 u78 78) u100 100),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u108 Z2166 108),Z5501,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨Z3437,Z6884,Z3437,Z3437⟩⟩,⟨⟨Z387,Z4631,Z387,Z387⟩,⟨Z1476,(R Z5110 u84 84),Z1476,Z1476⟩,⟨(R u107 Z2440 107),(R Z5648 u53 53),(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3663,Z7179,Z3663,Z3663⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z4789 u76 76) u90 90),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u1 Z1666 1),(R Z5240 u22 22),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2661 u123 123),Z5845,(R Z2661 u123 123),(R Z2661 u123 123)⟩,⟨(R Z3995 u76 76),Z7613,(R Z3995 u76 76),(R Z3995 u76 76)⟩⟩,⟨⟨Z938,(R Z4896 u76 76),Z938,Z938⟩,⟨Z1951,(R (R (R Z5359 u53 53) u90 90) u100 100),Z1951,Z1951⟩,⟨(R (R (R u121 Z2964 121) u123 123) u125 125),(R Z6767 u4 4),(R (R (R u121 Z2964 121) u123 123) u125 125),(R (R (R u121 Z2964 121) u123 123) u125 125)⟩,(R Z4172 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4408 u53 53),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u57 Z1248 57),(R (R Z5017 u53 53) u78 78),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u107 Z2233 107),(R Z5530 u100 100),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3498,Z6920,Z3498,Z3498⟩⟩,⟨⟨Z450,Z4703,Z450,Z450⟩,⟨Z1554,(R (R (R Z5142 u38 38) u50 50) u84 84),Z1554,Z1554⟩,⟨(R u108 Z2491 108),(R (R Z5683 u53 53) u100 100),(R u108 Z2491 108),(R u108 Z2491 108)⟩,⟨Z3737,Z7327,Z3737,Z3737⟩⟩,⟨⟨(R u71 Z749 71),(R Z4813 u76 76),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1714,(R (R Z5273 u22 22) u53 53),Z1714,Z1714⟩,⟨(R (R Z2713 u100 100) u120 120),Z6162,(R (R Z2713 u100 100) u120 120),(R (R Z2713 u100 100) u120 120)⟩,⟨(R Z4043 u76 76),(R Z7752 u28 28),(R Z4043 u76 76),(R Z4043 u76 76)⟩⟩,⟨⟨(R (R Z995 u4 4) u28 28),(R (R (R Z4925 u22 22) u78 78) u100 100),(R (R Z995 u4 4) u28 28),(R (R Z995 u4 4) u28 28)⟩,⟨(R u7 Z1990 7),(R Z5392 u90 90),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R Z3119 u123 123),(R Z6791 u4 4),(R Z3119 u123 123),(R Z3119 u123 123)⟩,(R Z4228 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4276 u90 90),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1107,(R Z4952 u78 78),Z1107,Z1107⟩,⟨(R u56 Z2047 56),Z5435,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u126 Z3306 126),(R Z6822 u4 4),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4491 u50 50) u100 100),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R Z1365 u28 28),(R (R Z5065 u22 22) u84 84),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2339,(R Z5582 u53 53),Z2339,Z2339⟩,⟨Z3589,Z7053,Z3589,Z3589⟩⟩,⟨⟨(R u107 Z535 107),(R (R (R Z4752 u76 76) u84 84) u90 90),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨Z1606,(R (R (R Z5197 u22 22) u38 38) u90 90),Z1606,Z1606⟩,⟨Z2556,(R Z5736 u38 38),Z2556,Z2556⟩,⟨Z3840,(R Z7451 u28 28),Z3840,Z3840⟩⟩,⟨⟨(R u1 Z814 1),(R (R (R Z4843 u50 50) u76 76) u100 100),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1790 u43 43),(R Z5322 u90 90),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨Z2864,(R Z6731 u4 4),Z2864,Z2864⟩,(R Z4084 u78 78)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4322 u100 100),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u7 Z1143 7),(R (R Z4975 u53 53) u78 78),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u121 Z2119 121),Z5465,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3380,(R Z6858 u4 4),Z3380,Z3380⟩⟩,⟨⟨(R u7 Z344 7),Z4560,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R Z1442 u84 84) u90 90),(R (R Z5090 u84 84) u100 100),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R Z2423 u43 43),(R Z5611 u50 50),(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3620,(R Z7097 u28 28),Z3620,Z3620⟩⟩,⟨⟨(R Z650 u78 78),(R (R (R Z4773 u22 22) u38 38) u76 76),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨Z1646,(R Z5220 u22 22),Z1646,Z1646⟩,⟨Z2638,(R Z5777 u50 50),Z2638,Z2638⟩,⟨Z3947,Z7581,Z3947,Z3947⟩⟩,⟨⟨Z878,(R Z4876 u76 76),Z878,Z878⟩,⟨Z1900,(R Z5344 u90 90),Z1900,Z1900⟩,⟨(R u57 Z2940 57),(R Z6749 u4 4),(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R (R Z4126 u84 84) u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4363,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u56 Z1200 56),(R (R Z4997 u78 78) u100 100),(R u56 Z1200 56),(R u56 Z1200 56)⟩,⟨(R u108 Z2177 108),Z5513,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z3447,Z6888,Z3447,Z3447⟩⟩,⟨⟨(R u65 Z415 65),Z4654,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1487,(R Z5120 u84 84),Z1487,Z1487⟩,⟨(R u127 (R u107 Z2446 107) 127),(R (R Z5658 u38 38) u100 100),(R u127 (R u107 Z2446 107) 127),(R u127 (R u107 Z2446 107) 127)⟩,⟨Z3689,(R Z7255 u28 28),Z3689,Z3689⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z4794 u76 76) u90 90),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u1 Z1675 1),(R (R Z5248 u22 22) u100 100),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2666,(R Z5864 u53 53),Z2666,Z2666⟩,⟨(R (R Z4002 u76 76) u100 100),Z7626,(R (R Z4002 u76 76) u100 100),(R (R Z4002 u76 76) u100 100)⟩⟩,⟨⟨(R Z964 u84 84),(R (R Z4908 u78 78) u84 84),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1959,(R (R (R Z5367 u38 38) u50 50) u90 90),Z1959,Z1959⟩,⟨(R u57 Z3020 57),(R Z6774 u4 4),(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R (R Z4191 u22 22) u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4427 u38 38),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u121 Z1276 121),(R Z5031 u78 78),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u108 (R u107 Z2274 107) 108),(R Z5540 u38 38),(R u108 (R u107 Z2274 107) 108),(R u108 (R u107 Z2274 107) 108)⟩,⟨Z3512,Z6927,Z3512,Z3512⟩⟩,⟨⟨Z457,(R (R (R Z4733 u76 76) u78 78) u84 84),Z457,Z457⟩,⟨Z1574,(R Z5150 u84 84),Z1574,Z1574⟩,⟨(R u108 Z2498 108),(R (R Z5689 u53 53) u100 100),(R u108 Z2498 108),(R u108 Z2498 108)⟩,⟨Z3752,(R Z7357 u28 28),Z3752,Z3752⟩⟩,⟨⟨Z765,(R Z4818 u76 76),Z765,Z765⟩,⟨Z1746,(R Z5290 u22 22),Z1746,Z1746⟩,⟨(R (R (R Z2717 u84 84) u100 100) u120 120),Z6394,(R (R (R Z2717 u84 84) u100 100) u120 120),(R (R (R Z2717 u84 84) u100 100) u120 120)⟩,⟨(R (R Z4056 u22 22) u78 78),(R Z7766 u28 28),(R (R Z4056 u22 22) u78 78),(R (R Z4056 u22 22) u78 78)⟩⟩,⟨⟨(R (R Z1046 u22 22) u53 53),(R (R Z4930 u22 22) u78 78),(R (R Z1046 u22 22) u53 53),(R (R Z1046 u22 22) u53 53)⟩,⟨(R u7 Z1996 7),(R Z5398 u90 90),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 Z3205 126),(R (R Z6796 u4 4) u28 28),(R u126 Z3205 126),(R u126 Z3205 126)⟩,(R (R Z4239 u22 22) u53 53)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29778 ok29778)
