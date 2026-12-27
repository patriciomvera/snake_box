import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1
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
private def s37314 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3473729) (lf 57349) (lf 57349)) (node (lf 6375612447) (lf 9371864809538799108124) (lf 6375612447) (lf 6375612447)) (node (lf 96114251527134608588390430) (lf 5460866824533992112136) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 15504007331) (lf 127555698196516) (lf 15504007331) (lf 15504007331))) (node (node (lf 79790579942186610048679940) (lf 3449251) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 55528894275589) (lf 139646433312808) (lf 55528894275589) (lf 55528894275589)) (node (lf 46734412161093) (lf 7231871349203642138632) (lf 46734412161093) (lf 46734412161093)) (node (lf 7449960551) (lf 7453376422963449479230) (lf 7449960551) (lf 7449960551))) (node (node (lf 5435957261) (lf 139646432870411) (lf 5435957261) (lf 5435957261)) (node (lf 103915728511141) (lf 1117018059967332404) (lf 103915728511141) (lf 103915728511141)) (node (lf 936861435992506508) (lf 1044928581433901068) (lf 936861435992506508) (lf 936861435992506508)) (lf 141303956300009)) (node (node (lf 100615985488019) (lf 702645108243398680) (lf 100615985488019) (lf 100615985488019)) (node (lf 1387137825643986964) (lf 9371900864724097204300) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1728663) (lf 936849887629803542) (lf 1728663) (lf 1728663)) (lf 3260687))) (node (node (node (lf 1597573) (lf 3195211) (lf 1597573) (lf 1597573)) (node (lf 14966841503) (lf 1144000075715657756) (lf 14966841503) (lf 14966841503)) (node (lf 35738356162593) (lf 6051198663690790535176) (lf 35738356162593) (lf 35738356162593)) (node (lf 9003074085041039229092) (lf 999900283486847014) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 1155211) (lf 112159246352395) (lf 1155211) (lf 1155211)) (node (lf 56628540203047) (lf 864785693569187884) (lf 56628540203047) (lf 56628540203047)) (node (lf 1026937276964839556) (lf 936849886690279432) (lf 1026937276964839556) (lf 1026937276964839556)) (lf 1144045712428351662)) (node (node (lf 14027202705) (lf 105560230330379) (lf 14027202705) (lf 14027202705)) (node (lf 7449485359) (lf 112162400469046) (lf 7449485359) (lf 7449485359)) (node (lf 14027448519) (lf 7305586274501646270484) (lf 14027448519) (lf 14027448519)) (lf 1720444884563640414)) (node (node (lf 101715094462601) (lf 7527136356769936703512) (lf 101715094462601) (lf 101715094462601)) (node (lf 105015642841239) (lf 14227947604) (lf 105015642841239) (lf 105015642841239)) (node (lf 16711852185) (lf 7305631313796454940698) (lf 16711852185) (lf 16711852185)) (lf 3277083))) (node (node (node (lf 4630585349) (lf 3244383) (lf 4630585349) (lf 4630585349)) (node (lf 725166411895472272) (lf 125351036878888) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 106115288670369) (lf 6272568599774962565128) (lf 106115288670369) (lf 106115288670369)) (node (lf 135805324288167) (lf 7674737340853250474026) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 112711552966797) (lf 94567328481320) (lf 112711552966797) (lf 112711552966797)) (node (lf 26940786663433) (lf 9150611975841031946284) (lf 26940786663433) (lf 26940786663433)) (node (lf 1477224663142154248) (lf 1044949471886704648) (lf 1477224663142154248) (lf 1477224663142154248)) (lf 2007219)) (node (node (lf 14161207443) (lf 1117004867103031372) (lf 14161207443) (lf 14161207443)) (node (lf 16040583343) (lf 116561118134336) (lf 16040583343) (lf 16040583343)) (node (lf 14027440332) (lf 7674638249566820237332) (lf 14027440332) (lf 14027440332)) (lf 17249018049)) (node (node (lf 10671595675) (lf 125354526933016) (lf 10671595675) (lf 10671595675)) (node (lf 136352328261814) (lf 126459138850916) (lf 136352328261814) (lf 136352328261814)) (node (lf 120410617757850) (lf 7674593220167616217120) (lf 120410617757850) (lf 120410617757850)) (lf 3326247))) (node (node (node (lf 13221798021) (lf 3441003) (lf 13221798021) (lf 13221798021)) (node (lf 12013854883) (lf 589864) (lf 12013854883) (lf 12013854883)) (node (lf 6644359235) (lf 7010483398720960593928) (lf 6644359235) (lf 6644359235)) (node (lf 136355080093924) (lf 891820490707484740) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 1433745) (lf 139646432772107) (lf 1433745) (lf 1433745)) (node (lf 26941055131685) (lf 136347495497780) (lf 26941055131685) (lf 26941055131685)) (node (lf 44535388921925) (lf 7674512144379207122956) (lf 44535388921925) (lf 44535388921925)) (lf 7986798647)) (node (node (lf 117108525670533) (lf 1106026) (lf 117108525670533) (lf 117108525670533)) (node (lf 864788446912544912) (lf 14630469704) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1794259) (lf 7674539171474529533974) (lf 1794259) (lf 1794259)) (lf 3383707)) (node (node (lf 103914654638235) (lf 94568469331996) (lf 103914654638235) (lf 103914654638235)) (node (lf 104465551409306) (lf 134705744773128) (lf 104465551409306) (lf 104465551409306)) (node (lf 14967070879) (lf 1044949473497317408) (lf 14967070879) (lf 14967070879)) (lf 3309873)))) (node (node (node (node (lf 548869) (lf 3195205) (lf 548869) (lf 548869)) (node (lf 4228112407) (lf 9371900838335818137628) (lf 4228112407) (lf 4228112407)) (node (lf 12953575583) (lf 6124949611188743929864) (lf 12953575583) (lf 12953575583)) (node (lf 195719848542276) (lf 1071984265669754916) (lf 195719848542276) (lf 195719848542276))) (node (node (lf 79791760605869320014209030) (lf 3187075) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 125905692565637) (lf 954857684640104492) (lf 125905692565637) (lf 125905692565637)) (node (lf 97926681079912863791333380) (lf 1044926382142177288) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 8523735143) (lf 7674737355146901635140) (lf 8523735143) (lf 8523735143))) (node (node (lf 3288604689) (lf 12214255623) (lf 3288604689) (lf 3288604689)) (node (lf 103915460010125) (lf 7527136373262611120182) (lf 103915460010125) (lf 103915460010125)) (node (lf 1695823) (lf 8781442889593360089100) (lf 1695823) (lf 1695823)) (lf 17249018041)) (node (node (lf 1253401) (lf 864774695634141208) (lf 1253401) (lf 1253401)) (node (lf 34638307581975) (lf 125358016593996) (lf 34638307581975) (lf 34638307581975)) (node (lf 2023623) (lf 7674701301061115166742) (lf 2023623) (lf 2023623)) (lf 3227925))) (node (node (node (lf 1597575) (lf 3211601) (lf 1597575) (lf 1597575)) (node (lf 35736342732825) (lf 918828887084204072) (lf 35736342732825) (lf 35736342732825)) (node (lf 175926222913568) (lf 7010429355525432049672) (lf 175926222913568) (lf 175926222913568)) (node (lf 56631493189671) (lf 7305793449980110340134) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 1155085) (lf 83571943735320) (lf 1155085) (lf 1155085)) (node (lf 88859811120685952352403462) (lf 1116987273641525292) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12027628456416746422278) (lf 7305766411889671651336) (lf 12027628456416746422278) (lf 12027628456416746422278)) (lf 202317522141232)) (node (node (lf 1812111379) (lf 116557292929096) (lf 1812111379) (lf 1812111379)) (node (lf 4228243495) (lf 9371927874227233570870) (lf 4228243495) (lf 4228243495)) (node (lf 14966972619) (lf 828750302298767380) (lf 14966972619) (lf 14966972619)) (lf 141304358887615)) (node (node (lf 101715631349909) (lf 864774698452910104) (lf 101715631349909) (lf 101715631349909)) (node (lf 135801968320663) (lf 9371972926716181774420) (lf 135801968320663) (lf 135801968320663)) (node (lf 6376087627) (lf 891813891624452122) (lf 6376087627) (lf 6376087627)) (lf 3244321))) (node (node (node (lf 2483200005) (lf 3514795) (lf 2483200005) (lf 2483200005)) (node (lf 864779649611399312) (lf 100060390408232) (lf 864779649611399312) (lf 864779649611399312)) (node (lf 7121298999747529801888) (lf 7305586267904576503816) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 127008828350631) (lf 1071957878195994672) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 253969) (lf 105557411561483) (lf 253969) (lf 253969)) (node (lf 1333091880732491784) (lf 12214255668) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 99739700883462732043010058) (lf 5534689831825006821388) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 1859795)) (node (node (lf 1220629) (lf 14630838362) (lf 1220629) (lf 1220629)) (node (lf 35737416622121) (lf 9371927879724791709760) (lf 35737416622121) (lf 35737416622121)) (node (lf 14027440272) (lf 127555698065428) (lf 14027440272) (lf 14027440272)) (lf 3195139)) (node (node (lf 14698127515) (lf 139648178307096) (lf 14698127515) (lf 14698127515)) (node (lf 136352328261784) (lf 15435907174) (lf 136352328261784) (lf 136352328261784)) (node (lf 745501) (lf 7674638256163890004000) (lf 745501) (lf 745501)) (lf 3162411))) (node (node (node (lf 188423) (lf 3408241) (lf 188423) (lf 188423)) (node (lf 8338730055520019054755) (lf 14227767336) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 15235326147) (lf 7674566185375712411656) (lf 15235326147) (lf 15235326147)) (node (lf 16644907238) (lf 1071964475802632260) (lf 16644907238) (lf 16644907238))) (node (node (lf 1695883) (lf 11543830572) (lf 1695883) (lf 1695883)) (node (lf 1351106279510458404) (lf 14227767348) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 5167996941) (lf 7305586270103599759372) (lf 5167996941) (lf 5167996941)) (lf 16712130743)) (node (node (lf 954846693886673028) (lf 16643981323) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 105564995960976) (lf 868424) (lf 105564995960976) (lf 105564995960976)) (node (lf 14698569875) (lf 1044923084546768918) (lf 14698569875) (lf 14698569875)) (lf 3260681)) (node (node (lf 88521223348365) (lf 10469408796) (lf 88521223348365) (lf 88521223348365)) (node (lf 12953559213) (lf 1103490770423824406) (lf 12953559213) (lf 12953559213)) (node (lf 17114587295) (lf 7305658340891777351716) (lf 17114587295) (lf 17114587295)) (lf 3473717)))) (node (node (node (node (lf 286739) (lf 3211591) (lf 286739) (lf 286739)) (node (lf 10805829783) (lf 125354795368476) (lf 10805829783) (lf 10805829783)) (node (lf 140200686117023) (lf 7231754255613330292744) (lf 140200686117023) (lf 140200686117023)) (node (lf 128108474425541) (lf 7305703377987562766374) (lf 128108474425541) (lf 128108474425541))) (node (node (lf 83572078723204) (lf 3383707) (lf 83572078723204) (lf 83572078723204)) (node (lf 125355399856260) (lf 1144008871808237612) (lf 125355399856260) (lf 125355399856260)) (node (lf 125908377247941) (lf 7231916385199915925512) (lf 125908377247941) (lf 125908377247941)) (node (lf 61030076833839) (lf 1044949475913236548) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 10805715085) (lf 105557948628999) (lf 10805715085) (lf 10805715085)) (node (lf 8707655931444491223180) (lf 8486367065097252634678) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 7449747535) (lf 936849886958714892) (lf 7449747535) (lf 7449747535)) (lf 2105581)) (node (node (lf 18143619751945) (lf 10200875032) (lf 18143619751945) (lf 18143619751945)) (node (lf 11437512780695877238806) (lf 139651667968076) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 14967005335) (lf 7674737329858134196246) (lf 14967005335) (lf 14967005335)) (lf 3227927))) (node (node (node (lf 1335443) (lf 3277139) (lf 1335443) (lf 1335443)) (node (lf 10625612834976808796176) (lf 1026915279751708712) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 106115691389089) (lf 7674512142180183867400) (lf 106115691389089) (lf 106115691389089)) (node (lf 13208400242012121219110) (lf 1044943976341749798) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 81000834017453136398098442) (lf 83572212711448) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 127005875364007) (lf 119858310889516) (lf 127005875364007) (lf 127005875364007)) (node (lf 12027736546106338197510) (lf 1044942874816839688) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 974899)) (node (node (lf 3422740499) (lf 126452897726536) (lf 3422740499) (lf 3422740499)) (node (lf 11879702695) (lf 136351656640566) (lf 11879702695) (lf 11879702695)) (node (lf 16040845519) (lf 7305649324896429572116) (lf 16040845519) (lf 16040845519)) (lf 140203773386943)) (node (node (lf 10805780617) (lf 9150503878454858579992) (lf 10805780617) (lf 10805780617)) (node (lf 9076626847213796245654) (lf 14630600794) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 52232909905995) (lf 7453376403172240179226) (lf 52232909905995) (lf 52232909905995)) (lf 3195173))) (node (node (node (lf 10000343173) (lf 3457381) (lf 10000343173) (lf 10000343173)) (node (lf 2886000675) (lf 105557948629032) (lf 2886000675) (lf 2886000675)) (node (lf 9445602264933327044768) (lf 5903651732698609958920) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 135805189808295) (lf 7453376415266868084784) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 385031) (lf 112155286634507) (lf 385031) (lf 385031)) (node (lf 90068884478223274941366282) (lf 981890277923356724) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 120410282221763) (lf 6124985642184786214924) (lf 120410282221763) (lf 120410282221763)) (lf 2040053)) (node (node (lf 83417800140907063963435012) (lf 1117012563684425818) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 3288703017) (lf 1026926275271098432) (lf 3288703017) (lf 3288703017)) (node (lf 5704933395) (lf 7674728321559367811092) (lf 5704933395) (lf 5704933395)) (lf 3293443)) (node (node (lf 1286173) (lf 1143997876692402200) (lf 1286173) (lf 1286173)) (node (lf 12819259563) (lf 139654620758136) (lf 12819259563) (lf 12819259563)) (node (lf 1567302153985949724) (lf 1071957877122252832) (lf 1567302153985949724) (lf 1567302153985949724)) (lf 3309867))) (node (node (node (lf 1237127) (lf 3539313) (lf 1237127) (lf 1237127)) (node (lf 29140078338083) (lf 119853881704488) (lf 29140078338083) (lf 29140078338083)) (node (lf 14161633475) (lf 6493992579054663139336) (lf 14161633475) (lf 14161633475)) (node (lf 1630363545429098538) (lf 936859785516154954) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 1433759) (lf 105557411659787) (lf 1433759) (lf 1433759)) (node (lf 97318390292645) (lf 14630469684) (lf 97318390292645) (lf 97318390292645)) (node (lf 130305886871749) (lf 7674566187574735667212) (lf 130305886871749) (lf 130305886871749)) (lf 2023655)) (node (node (lf 30238650343447) (lf 17046790270) (lf 30238650343447) (lf 30238650343447)) (node (lf 1499315) (lf 126450951569480) (lf 1499315) (lf 1499315)) (node (lf 1531270608053633044) (lf 828753600967917590) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3195149)) (node (node (lf 846764701413228692) (lf 105563585773596) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 35738356211759) (lf 1103490771497566246) (lf 35738356211759) (lf 35738356211759)) (node (lf 7181475939) (lf 1044928583044513828) (lf 7181475939) (lf 7181475939)) (lf 3522871)))) (node (node (node (node (lf 1106053) (lf 3342663) (lf 1106053) (lf 1106053)) (node (lf 12819095707) (lf 139648446742556) (lf 12819095707) (lf 12819095707)) (node (lf 17114325167) (lf 1044912088490803208) (lf 17114325167) (lf 17114325167)) (node (lf 130307766132901) (lf 882806693175001126) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 106507) (lf 3539327) (lf 106507) (lf 106507)) (node (lf 30239321546787) (lf 819749697295401004) (lf 30239321546787) (lf 30239321546787)) (node (lf 1026937276964839618) (lf 855785093397463048) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 139654017630382) (lf 8781650089261079969866) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 11879456905) (lf 981890277923356683) (lf 11879456905) (lf 11879456905)) (node (lf 1433647) (lf 12214403126) (lf 1433647) (lf 1433647)) (node (lf 6375989319) (lf 1044943974596919308) (lf 6375989319) (lf 6375989319)) (lf 1941693)) (node (node (lf 101715094462613) (lf 774702705905336344) (lf 101715094462613) (lf 101715094462613)) (node (lf 105015777091751) (lf 8412697198885266473044) (lf 105015777091751) (lf 105015777091751)) (node (lf 1108007568218308758) (lf 8191291199919214952470) (lf 1108007568218308758) (lf 1108007568218308758)) (lf 3490073))) (node (node (node (lf 1089541) (lf 3391835) (lf 1089541) (lf 1089541)) (node (lf 88521223381137) (lf 105557411659816) (lf 88521223381137) (lf 88521223381137)) (node (lf 141300197744801) (lf 5682272789415183171592) (lf 141300197744801) (lf 141300197744801)) (node (lf 135805726957799) (lf 1044931881982099498) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 112711552868493) (lf 85766739034123) (lf 112711552868493) (lf 112711552868493)) (node (lf 1035927981531652230) (lf 126455380754476) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 44535120453701) (lf 8781541966586139164680) (lf 44535120453701) (lf 44535120453701)) (lf 1666396739890462770)) (node (node (lf 12013707411) (lf 13690830859) (lf 12013707411) (lf 12013707411)) (node (lf 12819226795) (lf 12885491776) (lf 12819226795) (lf 12819226795)) (node (lf 5436465225) (lf 7305658332095684329492) (lf 5436465225) (lf 5436465225)) (lf 1153061708313116862)) (node (node (lf 1269787) (lf 8412697165899917639704) (lf 1269787) (lf 1269787)) (node (lf 136902151184567) (lf 9371972930014716657754) (lf 136902151184567) (lf 136902151184567)) (node (lf 122610245001371) (lf 7305649331493499338784) (lf 122610245001371) (lf 122610245001371)) (lf 3211559))) (node (node (node (lf 11074117765) (lf 3424615) (lf 11074117765) (lf 11074117765)) (node (lf 11476967587) (lf 1026926274868150312) (lf 11476967587) (lf 11476967587)) (node (lf 5033730115) (lf 6051252706886319079432) (lf 5033730115) (lf 5033730115)) (node (lf 9076843046387410583718) (lf 1071984266475061296) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 81605370723245044590002182) (lf 126453166161960) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 11611234467) (lf 119852807815220) (lf 11611234467) (lf 11611234467)) (node (lf 981897982156300426) (lf 7010429357724455305228) (lf 981897982156300426) (lf 981897982156300426)) (lf 8121147495)) (node (node (lf 117108525670547) (lf 15301959780) (lf 117108525670547) (lf 117108525670547)) (node (lf 4362477585) (lf 112157300195400) (lf 4362477585) (lf 4362477585)) (node (lf 1745107) (lf 7674755343157132083220) (lf 1745107) (lf 1745107)) (lf 3449251)) (node (node (lf 18143888187405) (lf 85769020833820) (lf 18143888187405) (lf 18143888187405)) (node (lf 104466222563498) (lf 1103463281693196296) (lf 104466222563498) (lf 104466222563498)) (node (lf 12913288357382577569822) (lf 7453376406470775062560) (lf 12913288357382577569822) (lf 12913288357382577569822)) (lf 3522861))) (node (node (node (lf 40133852209157) (lf 3252619) (lf 40133852209157) (lf 40133852209157)) (node (lf 55528357437477) (lf 16643981352) (lf 55528357437477) (lf 55528357437477)) (node (lf 42336097181763) (lf 6272640657369000624136) (lf 42336097181763) (lf 42336097181763)) (node (lf 15906676909) (lf 1071971072872398928) (lf 15906676909) (lf 15906676909))) (node (node (lf 1187857) (lf 425995) (lf 1187857) (lf 1187857)) (node (lf 95119232770189) (lf 15435874356) (lf 95119232770189) (lf 95119232770189)) (node (lf 114912724033677) (lf 828753600296828940) (lf 114912724033677) (lf 114912724033677)) (lf 25233924214)) (node (node (lf 10256632915856606773254) (lf 136348770959466) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1466515) (lf 139646433312840) (lf 1466515) (lf 1466515)) (node (lf 14295802005) (lf 7674638250666331865110) (lf 14295802005) (lf 14295802005)) (lf 3326221)) (node (node (lf 1302559) (lf 1144000075715379228) (lf 1302559) (lf 1302559)) (node (lf 69823216672815) (lf 1103496271069052996) (lf 69823216672815) (lf 69823216672815)) (node (lf 15504023779) (lf 1044931881579446308) (lf 15504023779) (lf 15504023779)) (lf 3309887))))) (node (node (node (node (node (lf 90117) (lf 3522881) (lf 90117) (lf 90117)) (node (lf 2080595991) (lf 116558702215196) (lf 2080595991) (lf 2080595991)) (node (lf 11732696719070564040734) (lf 5534653800828964536328) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 1035953273856082082) (lf 7305766427282834440228) (lf 1035953273856082082) (lf 1035953273856082082))) (node (node (lf 79791760533807327459983364) (lf 3473785) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 88253503491431971867082756) (lf 819749693805723692) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 55530505183301) (lf 7305658325498614562824) (lf 55530505183301) (lf 55530505183301)) (node (lf 8523735147) (lf 7674737351848366751806) (lf 8523735147) (lf 8523735147))) (node (node (lf 2214731785) (lf 100060390408199) (lf 2214731785) (lf 2214731785)) (node (lf 97318390243469) (lf 1144039658134208564) (lf 97318390243469) (lf 97318390243469)) (node (lf 1062963875027697804) (lf 828759097855049740) (lf 1062963875027697804) (lf 1062963875027697804)) (lf 16712130745)) (node (node (lf 12282159251) (lf 7084252369413516525592) (lf 12282159251) (lf 12282159251)) (node (lf 169328347742228) (lf 119860458373196) (lf 169328347742228) (lf 169328347742228)) (node (lf 1827015) (lf 127555698081814) (lf 1827015) (lf 1827015)) (lf 3293455))) (node (node (node (lf 1138823) (lf 3244363) (lf 1138823) (lf 1138823)) (node (lf 1318945) (lf 94561490010152) (lf 1318945) (lf 1318945)) (node (lf 175926223028272) (lf 6124985639985762959368) (lf 175926223028272) (lf 175926223028272)) (node (lf 9003074083391570215076) (lf 127555698212902) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 1269899) (lf 1105931) (lf 1269899) (lf 1269899)) (node (lf 88858040197222780681601030) (lf 9150449846254446313516) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1630279) (lf 999900281473581064) (lf 1630279) (lf 1630279)) (lf 7449747505)) (node (node (lf 7674638256168252833928) (lf 1144019866924613643) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 3154468903) (lf 116560447045686) (lf 3154468903) (lf 3154468903)) (node (lf 14966989007) (lf 7674521155976508391444) (lf 14966989007) (lf 14966989007)) (lf 1720444884563640382)) (node (node (lf 10268893321) (lf 7822284261949826400280) (lf 10268893321) (lf 10268893321)) (node (lf 100617327796375) (lf 136353669906516) (lf 100617327796375) (lf 100617327796375)) (node (lf 16644735128) (lf 828753601236353050) (lf 16644735128) (lf 16644735128)) (lf 3326235))) (node (node (node (lf 1409392645) (lf 3277151) (lf 1409392645) (lf 1409392645)) (node (lf 864779649745649816) (lf 136347495333928) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 141300197695665) (lf 6493929528659879837704) (lf 141300197695665) (lf 141300197695665)) (node (lf 128108608413863) (lf 891813893100847152) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 6346382602072256233604) (lf 9060122664) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 26940786647049) (lf 9371972904725949218860) (lf 26940786647049) (lf 26940786647049)) (node (lf 1477224663142137864) (lf 8781587002582412951560) (lf 1477224663142137864) (lf 1477224663142137864)) (lf 2023651)) (node (node (lf 12013756563) (lf 14228185172) (lf 12013756563) (lf 12013756563)) (node (lf 1450033) (lf 954868681233039424) (lf 1450033) (lf 1450033)) (node (lf 114912791199888) (lf 1044931880505704468) (lf 114912791199888) (lf 114912791199888)) (lf 141304291852480)) (node (node (lf 120407194837147) (lf 126454038577176) (lf 120407194837147) (lf 120407194837147)) (node (lf 1116998273120780440) (lf 15301689444) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 999919527894007962) (lf 7305676353091263610912) (lf 999919527894007962) (lf 999919527894007962)) (lf 3408169))) (node (node (node (lf 7231862348606289805445) (lf 3457387) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 15235080355) (lf 139646433034280) (lf 15235080355) (lf 15235080355)) (node (lf 13356277955) (lf 7231844327605877866504) (lf 13356277955) (lf 13356277955)) (node (lf 136355080093924) (lf 909834889216999492) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 1695889) (lf 94561490010119) (lf 1695889) (lf 1695889)) (node (lf 26941055131661) (lf 139646433034292) (lf 26941055131661) (lf 26941055131661)) (node (lf 5436448843) (lf 8191020978444014092300) (lf 5436448843) (lf 5436448843)) (lf 17114800375)) (node (node (lf 702645114753925252) (lf 868363) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 105564995961004) (lf 1117012562409111624) (lf 105564995961004) (lf 105564995961004)) (node (lf 1728707) (lf 828750302432985110) (lf 1728707) (lf 1728707)) (lf 3178761)) (node (node (lf 86322065875085) (lf 774704904928591900) (lf 86322065875085) (lf 86322065875085)) (node (lf 1581245) (lf 1103463281961631756) (lf 1581245) (lf 1581245)) (node (lf 140202699612367) (lf 1071984265401319456) (lf 140202699612367) (lf 140202699612367)) (lf 3375413)))) (node (node (node (node (lf 155659) (lf 3227973) (lf 155659) (lf 155659)) (node (lf 6375596055) (lf 119857237147676) (lf 6375596055) (lf 6375596055)) (node (lf 17114341567) (lf 6493884492663606050824) (lf 17114341567) (lf 17114341567)) (node (lf 195719848542244) (lf 828755801064947750) (lf 195719848542244) (lf 195719848542244))) (node (node (lf 684626317392527492) (lf 3219847) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 94569074278532) (lf 981879282806980652) (lf 94569074278532) (lf 94569074278532)) (node (lf 117111747289283) (lf 828755799051681800) (lf 117111747289283) (lf 117111747289283)) (node (lf 7449927727) (lf 8191246189211708604484) (lf 7449927727) (lf 7449927727))) (node (node (lf 5436088337) (lf 12214919222) (lf 5436088337) (lf 5436088337)) (node (lf 130303739076749) (lf 7822284278442500816950) (lf 130303739076749) (lf 130303739076749)) (node (lf 5436465227) (lf 882806691430170636) (lf 5436465227) (lf 5436465227)) (lf 16712016057)) (node (node (lf 18143619768341) (lf 83567715876888) (lf 18143619768341) (lf 18143619768341)) (node (lf 65424633159703) (lf 126457528238156) (lf 65424633159703) (lf 65424633159703)) (node (lf 1630359) (lf 7305793441184017317910) (lf 1630359) (lf 1630359)) (lf 3293461))) (node (node (node (lf 1204363) (lf 3244369) (lf 1204363) (lf 1204363)) (node (lf 35736342700049) (lf 954857684640038952) (lf 35736342700049) (lf 35736342700049)) (node (lf 106115691421881) (lf 7231790284410349322248) (lf 106115691421881) (lf 106115691421881)) (node (lf 61029808136231) (lf 7674728331454972461094) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 80999653353768227677749252) (lf 918817895927611416) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 100617059360931) (lf 112161729380396) (lf 100617059360931) (lf 100617059360931)) (node (lf 98531217785703672605851654) (lf 7674701293364533772296) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 202317522141232)) (node (node (lf 3422724115) (lf 119852807815179) (lf 3422724115) (lf 3422724115)) (node (lf 7449468967) (lf 125356540198966) (lf 7449468967) (lf 7449468967)) (node (lf 16040714443) (lf 7305631310497920057364) (lf 16040714443) (lf 16040714443)) (lf 141304358756543)) (node (node (lf 10805780629) (lf 10201137176) (lf 10805780629) (lf 10805780629)) (node (lf 7010591510958326464662) (lf 1117009263874359380) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6376087579) (lf 936849887898239002) (lf 6376087579) (lf 6376087579)) (lf 3277089))) (node (node (node (lf 4630683653) (lf 3375461) (lf 4630683653) (lf 4630683653)) (node (lf 1335331) (lf 918834384642424872) (lf 1335331) (lf 1335331)) (node (lf 9445602264933595545776) (lf 7453160220494521352200) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 135805726941383) (lf 7305766433879904206896) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 385041) (lf 9060286504) (lf 385041) (lf 385041)) (node (lf 1400875) (lf 105557948629044) (lf 1400875) (lf 1400875)) (node (lf 99740291179273090748661770) (lf 5682263784414951669772) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 1859763)) (node (node (lf 29139004497941) (lf 14630871130) (lf 29139004497941) (lf 29139004497941)) (node (lf 3288719401) (lf 125357211287616) (lf 3288719401) (lf 3288719401)) (node (lf 14027423888) (lf 7305766418486741418004) (lf 14027423888) (lf 14027423888)) (lf 3227907)) (node (node (lf 14698143899) (lf 1026904285038542872) (lf 14698143899) (lf 14698143899)) (node (lf 12819341483) (lf 136354877866086) (lf 12819341483) (lf 12819341483)) (node (lf 696397) (lf 891813892027105312) (lf 696397) (lf 696397)) (lf 3195179))) (node (node (node (lf 319495) (lf 3441009) (lf 319495) (lf 319495)) (node (lf 1351717) (lf 116555346772008) (lf 1351717) (lf 1351717)) (node (lf 13624729795) (lf 8191075019440519381000) (lf 13624729795) (lf 13624729795)) (node (lf 16644907236) (lf 936857586492899398) (lf 16644907236) (lf 16644907236))) (node (node (lf 1302663) (lf 11543863340) (lf 1302663) (lf 1302663)) (node (lf 1351106279510458380) (lf 116555346772020) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 44535388872717) (lf 7674521151578461880332) (lf 44535388872717) (lf 44535388872717)) (lf 17114783975)) (node (node (lf 954848892909928580) (lf 16644137080) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 105564995944592) (lf 16643981384) (lf 105564995944592) (lf 105564995944592)) (node (lf 1744981) (lf 7305649325995941199894) (lf 1744981) (lf 1744981)) (lf 3293449)) (node (node (lf 103914654638229) (lf 7084369465202851627036) (lf 103914654638229) (lf 103914654638229)) (node (lf 12953559197) (lf 1103490770692259866) (lf 12953559197) (lf 12953559197)) (node (lf 1144036915530023070) (lf 7674593222366639472676) (lf 1144036915530023070) (lf 1144036915530023070)) (lf 3522869)))) (node (node (node (node (lf 548883) (lf 3227975) (lf 548883) (lf 548883)) (node (lf 12819112095) (lf 126454307012636) (lf 12819112095) (lf 12819112095)) (node (lf 12819292335) (lf 7305541231908302716936) (lf 12819292335) (lf 12819292335)) (node (lf 128108474425509) (lf 7674638259462424887334) (lf 128108474425509) (lf 128108474425509))) (node (node (lf 83572548509830) (lf 3408255) (lf 83572548509830) (lf 83572548509830)) (node (lf 1026915284114751620) (lf 7084369473998944649260) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 117111747289221) (lf 7305703361494888349704) (lf 117111747289221) (lf 117111747289221)) (node (lf 140203773452495) (lf 1071984267817238596) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 11879456909) (lf 105562176553024) (lf 11879456909) (lf 11879456909)) (node (lf 8707709976289488486540) (lf 918834384642572342) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 5302214727) (lf 127555697999884) (lf 5302214727) (lf 5302214727)) (lf 2105533)) (node (node (lf 1261021641035644936) (lf 1026904284635398168) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 105015777091763) (lf 1026932872340865100) (lf 105015777091763) (lf 105015777091763)) (node (lf 14161600663) (lf 8191246163922941165590) (lf 14161600663) (lf 14161600663)) (lf 3277079))) (node (node (node (lf 1597587) (lf 3391829) (lf 1597587) (lf 1597587)) (node (lf 10625612834976808763408) (lf 94565113888808) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 141300197744825) (lf 8191020976244990836744) (lf 141300197744825) (lf 141300197744825)) (node (lf 131407277777123) (lf 1044949473899970598) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 81000834017453136196747268) (lf 1116976279532273688) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 819750800901554310) (lf 981879283881033772) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 15503777987) (lf 8781532959386884407304) (lf 15503777987) (lf 15503777987)) (lf 811091)) (node (node (lf 5570224147) (lf 136348770959432) (lf 5570224147) (lf 5570224147)) (node (lf 12819243183) (lf 139650191573046) (lf 12819243183) (lf 12819243183)) (node (lf 8781650092566125297862) (lf 7674584206371291693076) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 1153061708850118878)) (node (node (lf 12416458905) (lf 116558433779736) (lf 12416458905) (lf 12416458905)) (node (lf 9076653869361651826838) (lf 136354072559706) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 52232909840411) (lf 7674737332057157451802) (lf 52232909840411) (lf 52232909840411)) (lf 3227941))) (node (node (node (lf 11074084997) (lf 3539301) (lf 11074084997) (lf 11074084997)) (node (lf 3422871587) (lf 918839882200645672) (lf 3422871587) (lf 3422871587)) (node (lf 9445602263833815416992) (lf 6125012661583527231496) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 9076870068535266394310) (lf 7674737344151785357360) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 385055) (lf 116557292929064) (lf 385055) (lf 385055)) (node (lf 10994736874783114616842) (lf 12885426228) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 120410416439491) (lf 6272559594774731063308) (lf 120410416439491) (lf 120410416439491)) (lf 2007269)) (node (node (lf 83418980732527781374738436) (lf 1144034161448697946) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 4362477613) (lf 9371972915721065496640) (lf 4362477613) (lf 4362477613)) (node (lf 6107586627) (lf 7453376399873705295892) (lf 6107586627) (lf 6107586627)) (lf 3318163)) (node (node (lf 18143888236565) (lf 9372062965723380514840) (lf 18143888236565) (lf 18143888236565)) (node (lf 12819259547) (lf 1117019159479009382) (lf 12819259547) (lf 12819259547)) (node (lf 1826911) (lf 7305766425083811184672) (lf 1826911) (lf 1826911)) (lf 3391789))) (node (node (node (lf 1368199) (lf 3359091) (lf 1368199) (lf 1368199)) (node (lf 55528357404707) (lf 1144034160575987752) (lf 55528357404707) (lf 55528357404707)) (node (lf 15235375299) (lf 828752500516749320) (lf 15235375299) (lf 15235375299)) (node (lf 1630363545428901930) (lf 127556906319946) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 1695903) (lf 9060286516) (lf 1695903) (lf 1695903)) (node (lf 97318390292621) (lf 1026940568519524404) (lf 97318390292621) (lf 97318390292621)) (node (lf 112713566560397) (lf 828752500785184780) (lf 112713566560397) (lf 112713566560397)) (lf 16577781943)) (node (node (lf 84022336846697872777953286) (lf 125351439925259) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12282388643) (lf 1117019159478976584) (lf 12282388643) (lf 12282388643)) (node (lf 14295916741) (lf 7305658333195195957270) (lf 14295916741) (lf 14295916741)) (lf 3244301)) (node (node (lf 846764701413228684) (lf 9371810766343270563868) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 35738356211743) (lf 134704134553680) (lf 35738356211743) (lf 35738356211743)) (node (lf 6778806339) (lf 828759099465662500) (lf 6778806339) (lf 6778806339)) (lf 3162431)))) (node (node (node (node (lf 1138821) (lf 3457353) (lf 1138821) (lf 1138821)) (node (lf 14966579355) (lf 1026906484061798428) (lf 14966579355) (lf 14966579355)) (node (lf 17114325151) (lf 5534689829625983565832) (lf 17114325151) (lf 17114325151)) (node (lf 128108474179749) (lf 891813892429758502) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 221195) (lf 83571943604235) (lf 221195) (lf 221195)) (node (lf 56628003282983) (lf 8043645201829859950636) (lf 56628003282983) (lf 56628003282983)) (node (lf 954875284410613892) (lf 882806691161735176) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 131407076245678) (lf 1071984268219891786) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 14026940553) (lf 12886007872) (lf 14026940553) (lf 14026940553)) (node (lf 3288719403) (lf 1026920777310076982) (lf 3288719403) (lf 3288719403)) (node (lf 7449731143) (lf 1044949472155140108) (lf 7449731143) (lf 7449731143)) (lf 140753864851644)) (node (node (lf 88520954929289) (lf 864774695634239512) (lf 88520954929289) (lf 88520954929289)) (node (lf 105015777091735) (lf 9371927890719907987540) (lf 105015777091735) (lf 105015777091735)) (node (lf 2040021) (lf 1044949472826228758) (lf 2040021) (lf 2040021)) (lf 3162395))) (node (node (node (lf 872488965) (lf 3342685) (lf 872488965) (lf 872488965)) (node (lf 106113677893785) (lf 112155286732840) (lf 106113677893785) (lf 106113677893785)) (node (lf 106115557171377) (lf 5903633718300100444168) (lf 106115557171377) (lf 106115557171377)) (node (lf 131407277777095) (lf 936849888971980842) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 95118293049477) (lf 10470088732) (lf 95118293049477) (lf 95118293049477)) (node (lf 8486322024707295297670) (lf 11543593004) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 40136939708425) (lf 7674755336560062316552) (lf 40136939708425) (lf 40136939708425)) (lf 2023669)) (node (node (lf 14161191059) (lf 13691347020) (lf 14161191059) (lf 14161191059)) (node (lf 16040452267) (lf 105560230395968) (lf 16040452267) (lf 16040452267)) (node (lf 5436448841) (lf 7674593213570546450452) (lf 5436448841) (lf 5436448841)) (lf 1148553160883421374)) (node (node (lf 10404098780955983101962) (lf 981868288764755992) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 136901614297241) (lf 9371981937213971415130) (lf 136901614297241) (lf 136901614297241)) (node (lf 122060489244874) (lf 7674584212968361459744) (lf 122060489244874) (lf 122060489244874)) (lf 3227943))) (node (node (node (lf 13221601413) (lf 3457383) (lf 13221601413) (lf 13221601413)) (node (lf 12013838499) (lf 105560230330408) (lf 12013838499) (lf 12013838499)) (node (lf 5570601027) (lf 6125039683181291503624) (lf 5570601027) (lf 5570601027)) (node (lf 9076870068535266164902) (lf 891817192172601406) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1187979) (lf 7113867275) (lf 1187979) (lf 1187979)) (node (lf 11745452195) (lf 589876) (lf 11745452195) (lf 11745452195)) (node (lf 981896882577490058) (lf 7231790286609372577804) (lf 981896882577490058) (lf 981896882577490058)) (lf 8121147447)) (node (node (lf 86321931657349) (lf 15436144742) (lf 86321931657349) (lf 86321931657349)) (node (lf 91880723694654925561987088) (lf 1117004865827602504) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 14698586323) (lf 1044949472692011028) (lf 14698586323) (lf 14698586323)) (lf 3482023)) (node (node (lf 2214830101) (lf 1144000075715117084) (lf 2214830101) (lf 2214830101)) (node (lf 104466222563482) (lf 1103464381204840456) (lf 104466222563482) (lf 104466222563482)) (node (lf 1576329145188204574) (lf 7674737335355692335136) (lf 1576329145188204574) (lf 1576329145188204574)) (lf 3178801))) (node (node (node (lf 40133852274697) (lf 3375481) (lf 40133852274697) (lf 40133852274697)) (node (lf 55528894308389) (lf 17046683688) (lf 55528894308389) (lf 55528894308389)) (node (lf 46734143692867) (lf 6494001586253917896712) (lf 46734143692867) (lf 46734143692867)) (node (lf 15906480301) (lf 127558248497246) (lf 15906480301) (lf 15906480301))) (node (node (lf 1140957193) (lf 1138740) (lf 1140957193) (lf 1140957193)) (node (lf 130303739125925) (lf 868404) (lf 130303739125925) (lf 130303739125925)) (node (lf 130306155323533) (lf 7305658327697637818380) (lf 130306155323533) (lf 130306155323533)) (lf 25233924214)) (node (node (lf 10268893331) (lf 139646433312779) (lf 10268893331) (lf 10268893331)) (node (lf 169328347856932) (lf 1144050653250650184) (lf 169328347856932) (lf 169328347856932)) (node (lf 1098995421161226388) (lf 1044931880639922198) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 3162383)) (node (node (lf 2214846491) (lf 112160655638556) (lf 2214846491) (lf 2214846491)) (node (lf 69823216672799) (lf 1103496271203270726) (lf 69823216672799) (lf 69823216672799)) (node (lf 15369789635) (lf 8781442902787499622436) (lf 15369789635) (lf 15369789635)) (lf 3350935))))) (node (node (node (node (node (lf 155653) (lf 3547567) (lf 155653) (lf 155653)) (node (lf 4228112411) (lf 8412670146501176623132) (lf 4228112411) (lf 4228112411)) (node (lf 12953575607) (lf 5903588682303826657288) (lf 12953575607) (lf 12953575607)) (node (lf 1876069) (lf 7674737337554715590692) (lf 1876069) (lf 1876069))) (node (node (lf 79791760605864921497911300) (lf 3506553) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 88255274378863047984037892) (lf 864785690750517292) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 55530236715013) (lf 7453232278088559411208) (lf 55530236715013) (lf 55530236715013)) (node (lf 7449960527) (lf 1044943977952362558) (lf 7449960527) (lf 7449960527))) (node (node (lf 3288473609) (lf 100064618414134) (lf 3288473609) (lf 3288473609)) (node (lf 130304007577765) (lf 1144040757645852724) (lf 130304007577765) (lf 130304007577765)) (node (lf 1062962225558880396) (lf 7305703363693911605260) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 17249018089)) (node (node (lf 12282224791) (lf 85772107743256) (lf 12282224791) (lf 12282224791)) (node (lf 1499191) (lf 8412697194487219961932) (lf 1499191) (lf 1499191)) (node (lf 2023647) (lf 1071957876451164182) (lf 2023647) (lf 2023647)) (lf 3326223))) (node (node (node (lf 1204359) (lf 3342667) (lf 1204359) (lf 1204359)) (node (lf 35736342749213) (lf 864785690750451752) (lf 35736342749213) (lf 35736342749213)) (node (lf 175926223028256) (lf 6493920521460625080328) (lf 175926223028256) (lf 175926223028256)) (node (lf 9003074085041038983332) (lf 1071957877524906022) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 1400971) (lf 702645106632753159) (lf 1400971) (lf 1400971)) (node (lf 88859811084653856798556166) (lf 11543314476) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 56629748359235) (lf 127555697967112) (lf 56629748359235) (lf 56629748359235)) (lf 24696963152)) (node (node (lf 1204243) (lf 112155286896647) (lf 1204243) (lf 1204243)) (node (lf 4228243499) (lf 119858981978166) (lf 4228243499) (lf 4228243499)) (node (lf 16040730831) (lf 1044917586854330388) (lf 16040730831) (lf 16040730831)) (lf 1720444884563509310)) (node (node (lf 12416393367) (lf 105563317338136) (lf 12416393367) (lf 12416393367)) (node (lf 105015642742935) (lf 139652204838996) (lf 105015642742935) (lf 105015642742935)) (node (lf 1794139) (lf 7305658335394219212826) (lf 1794139) (lf 1794139)) (lf 3178785))) (node (node (node (lf 2483134469) (lf 3318163) (lf 2483134469) (lf 2483134469)) (node (lf 864779649745649808) (lf 139646432870440) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 141300197695649) (lf 828744803935240200) (lf 141300197695649) (lf 141300197695649)) (node (lf 131407143526599) (lf 936849889374634032) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 7526974222789667537028) (lf 100064618266664) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1333091880732508196) (lf 864791188308672564) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 1663051) (lf 1044957168468213768) (lf 1663051) (lf 1663051)) (lf 2023635)) (node (node (lf 14161240211) (lf 14228217940) (lf 14161240211) (lf 14161240211)) (node (lf 26941189365801) (lf 9371900858127027437632) (lf 26941189365801) (lf 26941189365801)) (node (lf 114912791199888) (lf 891813891221798932) (lf 114912791199888) (lf 114912791199888)) (lf 3162371)) (node (node (lf 10537361555) (lf 10201415704) (lf 10537361555) (lf 10537361555)) (node (lf 136351858475160) (lf 136354743648356) (lf 136351858475160) (lf 136351858475160)) (node (lf 745557) (lf 828759099197227040) (lf 745557) (lf 745557)) (lf 3424553))) (node (node (node (lf 1105927) (lf 3285391) (lf 1105927) (lf 1105927)) (node (lf 12013887651) (lf 13690830888) (lf 12013887651) (lf 12013887651)) (node (lf 13624713411) (lf 7305631303900850290696) (lf 13624713411) (lf 13624713411)) (node (lf 15638249700) (lf 936856486981271620) (lf 15638249700) (lf 15638249700))) (node (node (lf 1302667) (lf 864785690750451723) (lf 1302667) (lf 1302667)) (node (lf 24741897609229) (lf 13690830900) (lf 24741897609229) (lf 24741897609229)) (node (lf 44535388921869) (lf 1044916486805815308) (lf 44535388921869) (lf 44535388921869)) (lf 16712130791)) (node (node (lf 7822122132367603810436) (lf 1138794) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 97318457409680) (lf 1144034160575987784) (lf 97318457409680) (lf 97318457409680)) (node (lf 1728659) (lf 7305631311597431685142) (lf 1728659) (lf 1728659)) (lf 3211529)) (node (node (lf 103914386186389) (lf 819740897712701468) (lf 103914386186389) (lf 103914386186389)) (node (lf 1548461) (lf 1103490769752735756) (lf 1548461) (lf 1548461)) (node (lf 140202699612319) (lf 6494001601647080685604) (lf 140202699612319) (lf 140202699612319)) (lf 3391797)))) (node (node (node (node (lf 286731) (lf 3342661) (lf 286731) (lf 286731)) (node (lf 6375858207) (lf 8412697168098940895260) (lf 6375858207) (lf 6375858207)) (node (lf 140200686117047) (lf 828739306377019400) (lf 140200686117047) (lf 140200686117047)) (node (lf 1603336999258325028) (lf 7305676356389798494246) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 684626317392527492) (lf 3416479) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 125355869642914) (lf 11543150636) (lf 125355869642914) (lf 125355869642914)) (node (lf 125907840311491) (lf 7305676339897124077576) (lf 125907840311491) (lf 125907840311491)) (node (lf 8523735087) (lf 1044943978355015748) (lf 8523735087) (lf 8523735087))) (node (node (lf 5436219409) (lf 12214255627) (lf 5436219409) (lf 5436219409)) (node (lf 6936768500368374268044) (lf 105565330604086) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 5436465223) (lf 891813890684928012) (lf 5436465223) (lf 5436465223)) (lf 9445854497302812360888)) (node (node (lf 13745439023113) (lf 918817891967893528) (lf 13745439023113) (lf 13745439023113)) (node (lf 11437512784544503578662) (lf 13691076684) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 2023575) (lf 7674728322658879438870) (lf 2023575) (lf 2023575)) (lf 3162391))) (node (node (node (lf 1335435) (lf 3260753) (lf 1335435) (lf 1335435)) (node (lf 87045020344130017658339344) (lf 981879282806915112) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 106115691421873) (lf 7305577260705321746440) (lf 106115691421873) (lf 106115691421873)) (node (lf 65427854647335) (lf 7453376409769309945894) (lf 65427854647335) (lf 65427854647335))) (node (node (lf 81000833945388945089052676) (lf 10201653272) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 127005338427555) (lf 116559775957036) (lf 127005338427555) (lf 127005338427555)) (node (lf 12027736542807803314182) (lf 1044939576281907208) (lf 12027736542807803314182) (lf 12027736542807803314182)) (lf 24696717360)) (node (node (lf 5570207763) (lf 1105992) (lf 5570207763) (lf 5570207763)) (node (lf 7449600047) (lf 126456051843126) (lf 7449600047) (lf 7449600047)) (node (lf 14966972615) (lf 1044923084412551188) (lf 14966972615) (lf 14966972615)) (lf 140204310388927)) (node (node (lf 10268876937) (lf 112160387203096) (lf 10268876937) (lf 10268876937)) (node (lf 9076653869361651925158) (lf 125358956118106) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6107586635) (lf 127555698114586) (lf 6107586635) (lf 6107586635)) (lf 3326241))) (node (node (node (lf 4630814725) (lf 3391845) (lf 4630814725) (lf 4630814725)) (node (lf 2617548835) (lf 12214255656) (lf 2617548835) (lf 2617548835)) (node (lf 9445602264933595545760) (lf 7674521149379438624776) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 135805726941351) (lf 7305793455477668479024) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 647185) (lf 4832165899) (lf 647185) (lf 647185)) (node (lf 58826892337187) (lf 918839882200645684) (lf 58826892337187) (lf 58826892337187)) (node (lf 99740291233317385788735498) (lf 5903624713299868942348) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 1728691)) (node (node (lf 46732801155093) (lf 1026940568519524363) (lf 46732801155093) (lf 46732801155093)) (node (lf 4362477615) (lf 12885770304) (lf 4362477615) (lf 4362477615)) (node (lf 1728595) (lf 1044939577087213588) (lf 1728595) (lf 1728595)) (lf 3252619)) (node (node (lf 14698111123) (lf 9371972893730832941080) (lf 14698111123) (lf 14698111123)) (node (lf 12819341467) (lf 16643981418) (lf 12819341467) (lf 12819341467)) (node (lf 696349) (lf 936849888300892192) (lf 696349) (lf 696349)) (lf 3244331))) (node (node (node (lf 581639) (lf 3457393) (lf 581639) (lf 581639)) (node (lf 29139809902627) (lf 1144030862041055272) (lf 29139809902627) (lf 29139809902627)) (node (lf 14161600707) (lf 1044923083607244808) (lf 14161600707) (lf 14161600707)) (node (lf 61030076604459) (lf 999907981276201030) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1433735) (lf 94565113888779) (lf 1433735) (lf 1433735)) (node (lf 1351104630041640972) (lf 1117009263874179124) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 114912724082885) (lf 7305604284502109274124) (lf 114912724082885) (lf 114912724082885)) (lf 2089207)) (node (node (lf 954848893111279748) (lf 17046757502) (lf 954848893111279748) (lf 954848893111279748)) (node (lf 1466419) (lf 17046683720) (lf 1466419) (lf 1466419)) (node (lf 5704933445) (lf 7674584207470803320854) (lf 5704933445) (lf 5704933445)) (lf 3326217)) (node (node (lf 103914654638221) (lf 819740898920677404) (lf 103914654638221) (lf 103914654638221)) (node (lf 12684992669) (lf 1103490771094913056) (lf 12684992669) (lf 12684992669)) (node (lf 1859683) (lf 1044926384021225508) (lf 1859683) (lf 1859683)) (lf 3359031)))) (node (node (node (node (lf 548899) (lf 3260743) (lf 548899) (lf 548899)) (node (lf 14966595743) (lf 10469851164) (lf 14966595743) (lf 14966595743)) (node (lf 12819292319) (lf 7453115184498247565320) (lf 12819292319) (lf 12819292319)) (node (lf 125909316706469) (lf 1044931881713664038) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 83572548509828) (lf 3441023) (lf 83572548509828) (lf 83572548509828)) (node (lf 125355869642884) (lf 819749695013699628) (lf 125355869642884) (lf 125355869642884)) (node (lf 125907840311429) (lf 7674638242969750470664) (lf 125907840311429) (lf 125907840311429)) (node (lf 140203773452463) (lf 1044949476047454278) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 14026940557) (lf 105557948629003) (lf 14026940557) (lf 14026940557)) (node (lf 8707709974640019669132) (lf 954863182198407222) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 6375989323) (lf 7674728317161321299980) (lf 6375989323) (lf 6375989323)) (lf 2007277)) (node (node (lf 1261025489527668744) (lf 83569997578264) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 101717107957927) (lf 9371972922318135263308) (lf 101717107957927) (lf 101717107957927)) (node (lf 16577716423) (lf 1044943975268007958) (lf 16577716423) (lf 16577716423)) (lf 3293463))) (node (node (node (lf 1597603) (lf 3473749) (lf 1597603) (lf 1597603)) (node (lf 10625612834976674545680) (lf 1116987273641295912) (lf 10625612834976674545680) (lf 10625612834976674545680)) (node (lf 106115691323553) (lf 1044916486537379848) (lf 106115691323553) (lf 106115691323553)) (node (lf 128108608643271) (lf 1071984265803972646) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 95118293082253) (lf 85771235426332) (lf 95118293082253) (lf 95118293082253)) (node (lf 1035923583015338118) (lf 9371927868729675431980) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 15503843527) (lf 7674737322161552801800) (lf 15503843527) (lf 15503843527)) (lf 811059)) (node (node (lf 10134659219) (lf 13690830855) (lf 10134659219) (lf 10134659219)) (node (lf 16040468655) (lf 9371972910223507357750) (lf 16040468655) (lf 16040468655)) (node (lf 1712209) (lf 1044925283435839508) (lf 1712209) (lf 1712209)) (lf 1153061708850118846)) (node (node (lf 12416393353) (lf 954846691000483864) (lf 12416393353) (lf 12416393353)) (node (lf 9076653868811560468630) (lf 139652607492186) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 12765570287405265141786) (lf 8781559990880253329434) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3309861))) (node (node (node (lf 13221568645) (lf 3359079) (lf 13221568645) (lf 13221568645)) (node (lf 3422904355) (lf 981890277923356712) (lf 3422904355) (lf 3422904355)) (node (lf 1597507) (lf 828747002958528520) (lf 1597507) (lf 1597507)) (node (lf 9076870068535266394278) (lf 1044943977012838448) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 647199) (lf 1105960) (lf 647199) (lf 647199)) (node (lf 10994736874783047434250) (lf 1026926274868150324) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 8043708269824413548682) (lf 6493920523659648335884) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 2007253)) (node (node (lf 86321931657363) (lf 15301640199) (lf 86321931657363) (lf 86321931657363)) (node (lf 4362477609) (lf 981896874993221704) (lf 4362477609) (lf 4362477609)) (node (lf 6107586579) (lf 7674737328758622568468) (lf 6107586579) (lf 6107586579)) (lf 3326211)) (node (node (lf 18143888236557) (lf 864776894657396764) (lf 18143888236557) (lf 18143888236557)) (node (lf 12819194011) (lf 9372063008604333998182) (lf 12819194011) (lf 12819194011)) (node (lf 69825364451359) (lf 7305793446681575456800) (lf 69825364451359) (lf 69825364451359)) (lf 3440941))) (node (node (node (lf 1630343) (lf 3391859) (lf 1630343) (lf 1630343)) (node (lf 55528894275619) (lf 15301640232) (lf 55528894275619) (lf 55528894275619)) (node (lf 8338874188302428700867) (lf 7674584199774221926408) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1630361895557480490) (lf 999913478834339920) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 1695919) (lf 425991) (lf 1695919) (lf 1695919)) (node (lf 130304007577771) (lf 1144034160575987764) (lf 130304007577771) (lf 130304007577771)) (node (lf 130305886871693) (lf 7674584201973245181964) (lf 130305886871693) (lf 130305886871693)) (lf 2023607)) (node (node (lf 10256524826167014998022) (lf 1117018061242564708) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 12282388627) (lf 1144040757645852744) (lf 12282388627) (lf 12282388627)) (node (lf 14295916693) (lf 7674593214670058078230) (lf 14295916693) (lf 14295916693)) (lf 3260685)) (node (node (lf 846763051944411276) (lf 10469572636) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 69823350956087) (lf 16443572408) (lf 69823350956087) (lf 69823350956087)) (node (lf 6778806307) (lf 7305703376888051138596) (lf 6778806307) (lf 6778806307)) (lf 3244351)))) (node (node (node (node (lf 1204357) (lf 3490121) (lf 1204357) (lf 1204357)) (node (lf 12819095703) (lf 9371972895929856196636) (lf 12819095703) (lf 12819095703)) (node (lf 9371810785588483047582) (lf 5682263782215928414216) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 130307497435301) (lf 909828290939273254) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 352267) (lf 9060024331) (lf 352267) (lf 352267)) (node (lf 56628540153895) (lf 105564659515436) (lf 56628540153895) (lf 56628540153895)) (node (lf 1026932878448541828) (lf 891813890416492552) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 139654017433774) (lf 1071984268622544976) (lf 139654017433774) (lf 139654017433774))) (node (node (lf 11879587985) (lf 1026926274868150279) (lf 11879587985) (lf 11879587985)) (node (lf 3288719399) (lf 100062672257078) (lf 3288719399) (lf 3288719399)) (node (lf 7449862223) (lf 1071984264059142156) (lf 7449862223) (lf 7449862223)) (lf 2089087)) (node (node (lf 101715631349911) (lf 10200973336) (lf 101715631349911) (lf 101715631349911)) (node (lf 101717107859607) (lf 125358553464916) (lf 101717107859607) (lf 101717107859607)) (node (lf 1745049) (lf 1044957169407737878) (lf 1745049) (lf 1745049)) (lf 3195163))) (node (node (node (lf 1409359877) (lf 3162463) (lf 1409359877) (lf 1409359877)) (node (lf 106113677893777) (lf 119852807651368) (lf 106113677893777) (lf 106113677893777)) (node (lf 106115557171361) (lf 6051207670890045292552) (lf 106115557171361) (lf 106115557171361)) (node (lf 131407277777063) (lf 127555698245674) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 112710479093893) (lf 85769020735499) (lf 112710479093893) (lf 112710479093893)) (node (lf 26940786663461) (lf 136350985551916) (lf 26940786663461) (lf 26940786663461)) (node (lf 44535120453641) (lf 1044946173351772168) (lf 44535120453641) (lf 44535120453641)) (lf 2007267)) (node (node (lf 10403111059) (lf 1026932874555457612) (lf 10403111059) (lf 10403111059)) (node (lf 12819226791) (lf 112163071557696) (lf 12819226791) (lf 12819226791)) (node (lf 5436416017) (lf 1044926382947483668) (lf 5436416017) (lf 5436416017)) (lf 17249067257)) (node (node (lf 85232590831888008332066826) (lf 9150566928849641881624) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 136902151184537) (lf 1144034160576118874) (lf 136902151184537) (lf 136902151184537)) (node (lf 122060489244826) (lf 828753601639006240) (lf 122060489244826) (lf 122060489244826)) (lf 3260711))) (node (node (node (lf 11074183301) (lf 3359083) (lf 11074183301) (lf 11074183301)) (node (lf 15235063971) (lf 1116998268757737512) (lf 15235063971) (lf 15235063971)) (node (lf 5033746499) (lf 6493974564656153624584) (lf 5033746499) (lf 5033746499)) (node (lf 9076870067985174806694) (lf 936853188446388286) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1187975) (lf 9329000488) (lf 1187975) (lf 1187975)) (node (lf 783720904639398026) (lf 125351037042740) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 981897982089117834) (lf 7305577262904345001996) (lf 981897982089117834) (lf 981897982089117834)) (lf 8523800679)) (node (node (lf 117108525703317) (lf 15435874315) (lf 117108525703317) (lf 117108525703317)) (node (lf 106114751783085) (lf 14227767368) (lf 106114751783085) (lf 106114751783085)) (node (lf 14295916739) (lf 1044957169273520148) (lf 14295916739) (lf 14295916739)) (lf 3514795)) (node (node (lf 88521223397525) (lf 6715389547731715719196) (lf 88521223397525) (lf 88521223397525)) (node (lf 104466222497946) (lf 134702523547656) (lf 104466222497946) (lf 104466222497946)) (node (lf 14967070927) (lf 1044943975939096608) (lf 14967070927) (lf 14967070927)) (lf 3211569))) (node (node (node (lf 40134926016521) (lf 3408249) (lf 40134926016521) (lf 40134926016521)) (node (lf 55528894341157) (lf 1117018059967332392) (lf 55528894341157) (lf 55528894341157)) (node (lf 55530236715075) (lf 828753600028393480) (lf 55530236715075) (lf 55530236715075)) (node (lf 130307430383788) (lf 130857454469230) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 2214731789) (lf 136348502523956) (lf 2214731789) (lf 2214731789)) (node (lf 103915460059277) (lf 16643981364) (lf 103915460059277) (lf 103915460059277)) (node (lf 130305886822541) (lf 7453232280287582666764) (lf 130305886822541) (lf 130305886822541)) (lf 25233924214)) (node (node (lf 10671562903) (lf 1144050654123114616) (lf 10671562903) (lf 10671562903)) (node (lf 169328347856916) (lf 116561923440716) (lf 169328347856916) (lf 169328347856916)) (node (lf 1827027) (lf 882806692101259286) (lf 1827027) (lf 1827027)) (lf 3211535)) (node (node (lf 2214846487) (lf 8412634117704157593628) (lf 2214846487) (lf 2214846487)) (node (lf 11732417495893667069982) (lf 134705745281094) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 15369789603) (lf 891813892295540772) (lf 15369789603) (lf 15369789603)) (lf 3408193))))) (node (node (node (node (node (lf 286725) (lf 3178821) (lf 286725) (lf 286725)) (node (lf 6375596059) (lf 954848890023739420) (lf 6375596059) (lf 6375596059)) (node (lf 12953575599) (lf 6051162634893771505672) (lf 12953575599) (lf 12953575599)) (node (lf 55531981545509) (lf 1044949473765752868) (lf 55531981545509) (lf 55531981545509))) (node (node (lf 79791760605869319544422404) (lf 3539321) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 125905692565667) (lf 918828887084269612) (lf 125905692565667) (lf 125905692565667)) (node (lf 97926090784102505085681668) (lf 7674593206973476683784) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7449960495) (lf 1044949475510583358) (lf 7449960495) (lf 7449960495))) (node (node (lf 5435957257) (lf 100060390408203) (lf 5435957257) (lf 5435957257)) (node (lf 130304007577741) (lf 1144050653250650164) (lf 130304007577741) (lf 130304007577741)) (node (lf 1062963875027648652) (lf 1044931879968833548) (lf 1062963875027648652) (lf 1062963875027648652)) (lf 141303956185273)) (node (node (lf 6715326495144419672198) (lf 83566373699608) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 30239992635415) (lf 981896876067078220) (lf 30239992635415) (lf 30239992635415)) (node (lf 1826967) (lf 7305766419586253045782) (lf 1826967) (lf 1826967)) (lf 3195157))) (node (node (node (lf 1335431) (lf 3178833) (lf 1335431) (lf 1335431)) (node (lf 35736342749209) (lf 94562832187432) (lf 35736342749209) (lf 35736342749209)) (node (lf 1441187619047604256) (lf 828743704423596040) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 1892455) (lf 7305766428382346068006) (lf 1892455) (lf 1892455))) (node (node (lf 1663115) (lf 702645106632753163) (lf 1663115) (lf 1663115)) (node (lf 88859811120685952419553286) (lf 94565114118188) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 56630151028807) (lf 1071957875511640072) (lf 56630151028807) (lf 56630151028807)) (lf 24696963120)) (node (node (lf 1543675923) (lf 112159514787912) (lf 1543675923) (lf 1543675923)) (node (lf 7449468971) (lf 8412697182392592056374) (lf 7449468971) (lf 7449468971)) (node (lf 13893198023) (lf 7305604288900155785236) (lf 13893198023) (lf 13893198023)) (lf 1720444884026638398)) (node (node (lf 88520954912905) (lf 8412580072309605793816) (lf 88520954912905) (lf 88520954912905)) (node (lf 135802505322647) (lf 1026937270387376212) (lf 135802505322647) (lf 135802505322647)) (node (lf 6376087635) (lf 7305703371390492999706) (lf 6376087635) (lf 6376087635)) (lf 3211553))) (node (node (node (lf 4630618117) (lf 3342687) (lf 4630618117) (lf 4630618117)) (node (lf 864779649745617040) (lf 864791188308672552) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 141300197630113) (lf 7231799291609604079624) (lf 141300197630113) (lf 141300197630113)) (node (lf 131407143526567) (lf 127555698294832) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 7527046280383705464964) (lf 100059182333963) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1333088032240467976) (lf 100060390408244) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 58829979623499) (lf 1071984263790706696) (lf 58829979623499) (lf 58829979623499)) (lf 2023603)) (node (node (lf 7748434236364146507923) (lf 116555346771979) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 35737416622125) (lf 119859653066816) (lf 35737416622125) (lf 35737416622125)) (node (lf 114912791199888) (lf 936849887495585812) (lf 114912791199888) (lf 114912791199888)) (lf 3187075)) (node (node (lf 120407060603027) (lf 136349643374616) (lf 120407060603027) (lf 120407060603027)) (node (lf 1116998273120780440) (lf 139653278580836) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 745549) (lf 7305703374689027883040) (lf 745549) (lf 745549)) (lf 3457321))) (node (node (node (lf 73735) (lf 3375473) (lf 73735) (lf 73735)) (node (lf 15235113123) (lf 112157300195368) (lf 15235113123) (lf 15235113123)) (node (lf 14161584323) (lf 7453205256490795139080) (lf 14161584323) (lf 14161584323)) (node (lf 136355080093924) (lf 127556503666756) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 1433739) (lf 981879282806915083) (lf 1433739) (lf 1433739)) (node (lf 26941055082509) (lf 1026932871938015284) (lf 26941055082509) (lf 26941055082509)) (node (lf 42336231399437) (lf 8781316788803793485836) (lf 42336231399437) (lf 42336231399437)) (lf 2040055)) (node (node (lf 954848893111279762) (lf 16644104312) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 864788446912544912) (lf 15301640264) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 14698569923) (lf 7674566193072293806102) (lf 14698569923) (lf 14698569923)) (lf 3227913)) (node (node (lf 103914386186381) (lf 85766739230748) (lf 103914386186381) (lf 103914386186381)) (node (lf 1548445) (lf 1103489670912180246) (lf 1548445) (lf 1548445)) (node (lf 17114587343) (lf 828753601907441700) (lf 17114587343) (lf 17114587343)) (lf 3424565)))) (node (node (node (node (lf 548875) (lf 3162439) (lf 548875) (lf 548875)) (node (lf 10805829787) (lf 9371927859933582409756) (lf 10805829787) (lf 10805829787)) (node (lf 140200686117039) (lf 7010393326728413020168) (lf 140200686117039) (lf 140200686117039)) (node (lf 195719848296484) (lf 828759099599880230) (lf 195719848296484) (lf 195719848296484))) (node (node (lf 79174032212100) (lf 3359103) (lf 79174032212100) (lf 79174032212100)) (node (lf 1026915284114751620) (lf 1116987273641361452) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 125908377182403) (lf 828759097586614280) (lf 125908377182403) (lf 125908377182403)) (node (lf 69826438324327) (lf 7674755369545411149892) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 9731940489) (lf 1116992772475125814) (lf 9731940489) (lf 9731940489)) (node (lf 8707709976289488486564) (lf 8412580088802280210486) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 6376005711) (lf 909828289194442764) (lf 6376005711) (lf 6376005711)) (lf 2105589)) (node (node (lf 18143619768329) (lf 954846689523728408) (lf 18143619768329) (lf 18143619768329)) (node (lf 11437512784544503578646) (lf 136353133035596) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 14967005383) (lf 7453376400973216923670) (lf 14967005383) (lf 14967005383)) (lf 3211543))) (node (node (node (lf 1597579) (lf 3342673) (lf 1597579) (lf 1597579)) (node (lf 10625473221738958618640) (lf 11543085096) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 106115691389105) (lf 7453151213295266594824) (lf 106115691389105) (lf 106115691389105)) (node (lf 13208400242012121219142) (lf 7674737338654227218470) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 81000834017446539126980612) (lf 10201686040) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 127005875298467) (lf 954857686116761644) (lf 127005875298467) (lf 127005875298467)) (node (lf 12027736546106405347334) (lf 7674728314962298044424) (lf 12027736546106405347334) (lf 12027736546106405347334)) (lf 974947)) (node (node (lf 1812127763) (lf 125353386082376) (lf 1812127763) (lf 1812127763)) (node (lf 11879702699) (lf 12214681654) (lf 11879702699) (lf 11879702699)) (node (lf 16040714439) (lf 6493992585651732906004) (lf 16040714439) (lf 16040714439)) (lf 140204310257855)) (node (node (lf 12416393365) (lf 918817893981454360) (lf 12416393365) (lf 12416393365)) (node (lf 9076653869361651925142) (lf 126458467762266) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6107521051) (lf 7305793443383040573466) (lf 6107521051) (lf 6107521051)) (lf 3178789))) (node (node (node (lf 9463472261) (lf 3424613) (lf 9463472261) (lf 9463472261)) (node (lf 2885984291) (lf 1026920777309929512) (lf 2885984291) (lf 2885984291)) (node (lf 9445602264933595480224) (lf 1044917586049024008) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 131407143297191) (lf 7674728336952530599984) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 385035) (lf 112155286634503) (lf 385035) (lf 385035)) (node (lf 10994466657705893576714) (lf 954868679756480564) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 120410416455883) (lf 6051198665889813790732) (lf 120410416455883) (lf 120410416455883)) (lf 1108019663920054450)) (node (node (lf 46732801187861) (lf 119853881704459) (lf 46732801187861) (lf 46732801187861)) (node (lf 35737416605737) (lf 136352327729216) (lf 35737416605737) (lf 35737416605737)) (node (lf 6107603027) (lf 7305793440084505690132) (lf 6107603027) (lf 6107603027)) (lf 3260675)) (node (node (lf 8043492070650799079562) (lf 1116976278525526040) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 12684976283) (lf 17046683754) (lf 12684976283) (lf 12684976283)) (node (lf 630813) (lf 127555698163744) (lf 630813) (lf 630813)) (lf 3260715))) (node (node (node (lf 1122439) (lf 3482023) (lf 1122439) (lf 1122439)) (node (lf 55528088969251) (lf 14630469672) (lf 55528088969251) (lf 55528088969251)) (node (lf 15235342531) (lf 8781370829800298774536) (lf 15235342531) (lf 15235342531)) (node (lf 1630363545429098570) (lf 127556637884486) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 1695879) (lf 1144008871808172043) (lf 1695879) (lf 1695879)) (node (lf 1351106279510409228) (lf 1144030862041055284) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 114912724082829) (lf 7305631306099873546252) (lf 114912724082829) (lf 114912724082829)) (lf 17114783927)) (node (node (lf 30238247673875) (lf 17046683659) (lf 30238247673875) (lf 30238247673875)) (node (lf 3691421747) (lf 1144039658134208584) (lf 3691421747) (lf 3691421747)) (node (lf 5704818709) (lf 1044925283570057238) (lf 5704818709) (lf 5704818709)) (lf 3178765)) (node (node (lf 720662262378037388) (lf 100066027552796) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1564735) (lf 134702523793446) (lf 1564735) (lf 1564735)) (node (lf 6913040483) (lf 828755800930730020) (lf 6913040483) (lf 6913040483)) (lf 3424567)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3293511) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10671579287) (lf 136349911810076) (lf 10671579287) (lf 10671579287)) (node (lf 17114325175) (lf 7674476113383164837896) (lf 17114325175) (lf 17114325175)) (node (lf 130307766132933) (lf 855785095410728998) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 1138699) (lf 3473791) (lf 1138699) (lf 1138699)) (node (lf 1368103) (lf 100067101294636) (lf 1368103) (lf 1368103)) (node (lf 125908377182341) (lf 1044931879700398088) (lf 125908377182341) (lf 125908377182341)) (node (lf 139654017630414) (lf 1071984267951456326) (lf 139654017630414) (lf 139654017630414))) (node (node (lf 10805715081) (lf 954868679756480523) (lf 10805715081) (lf 10805715081)) (node (lf 8707709976289488437388) (lf 981884780365283382) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 7449731147) (lf 7674737324360576057356) (lf 7449731147) (lf 7449731147)) (lf 2007229)) (node (node (lf 88520954929301) (lf 94568200896536) (lf 88520954929301) (lf 88520954929301)) (node (lf 101717107957911) (lf 119860995244116) (lf 101717107957911) (lf 101717107957911)) (node (lf 14966907031) (lf 7674755344256643710998) (lf 14966907031) (lf 14966907031)) (lf 3326231))) (node (node (node (lf 7158066364012550996100) (lf 3490133) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 106113677910173) (lf 1144008871808172072) (lf 106113677910173) (lf 106113677910173)) (node (lf 141300197744817) (lf 8781316786604770230280) (lf 141300197744817) (lf 141300197744817)) (node (lf 128108608643239) (lf 7305703380186586021930) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 112710479126669) (lf 864776894657298443) (lf 112710479126669) (lf 112710479126669)) (node (lf 1035927981061849222) (lf 125355869110316) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1035941177349128326) (lf 1044943974328483848) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 679987)) (node (node (lf 10403094675) (lf 13691314252) (lf 10403094675) (lf 10403094675)) (node (lf 11745452199) (lf 1144014369366818870) (lf 11745452199) (lf 11745452199)) (node (lf 44535523156041) (lf 828753600833699860) (lf 44535523156041) (lf 44535523156041)) (lf 1153061708849987774)) (node (node (lf 6789122479188201341064) (lf 119856968712216) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 106115288719513) (lf 1026940568922259546) (lf 106115288719513) (lf 106115288719513)) (node (lf 122610245066907) (lf 8781650062872800903194) (lf 122610245066907) (lf 122610245066907)) (lf 3162407))) (node (node (node (lf 10000375941) (lf 3408231) (lf 10000375941) (lf 10000375941)) (node (lf 11208532131) (lf 12885426216) (lf 11208532131) (lf 11208532131)) (node (lf 4765294659) (lf 7305604282303086018568) (lf 4765294659) (lf 4765294659)) (node (lf 8781695141208057757862) (lf 1044949474571059248) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 647215) (lf 1138728) (lf 647215) (lf 647215)) (node (lf 11745468587) (lf 1144019866924613684) (lf 11745468587) (lf 11745468587)) (node (lf 927853687049044106) (lf 828743704692031500) (lf 927853687049044106) (lf 927853687049044106)) (lf 8523817079)) (node (node (lf 117108257235091) (lf 15301927012) (lf 117108257235091) (lf 117108257235091)) (node (lf 3288670225) (lf 13690830920) (lf 3288670225) (lf 3288670225)) (node (lf 12470404363979179180050) (lf 1044943975133790228) (lf 12470404363979179180050) (lf 12470404363979179180050)) (lf 3350935)) (node (node (lf 15944730714125) (lf 10469310492) (lf 15944730714125) (lf 15944730714125)) (node (lf 12013887643) (lf 1144050653250650218) (lf 12013887643) (lf 12013887643)) (node (lf 1576312102422429726) (lf 7674728328156437577760) (lf 1576312102422429726) (lf 1576312102422429726)) (lf 3457325))) (node (node (node (lf 1122313) (lf 3424627) (lf 1122313) (lf 1122313)) (node (lf 29140078370853) (lf 868392) (lf 29140078370853) (lf 29140078370853)) (node (lf 1613893) (lf 1044925282630533128) (lf 1613893) (lf 1613893)) (node (lf 15906676941) (lf 127557308973136) (lf 15906676941) (lf 15906676941))) (node (node (lf 7600842271574581133446) (lf 1105972) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 103915460059301) (lf 15301640244) (lf 103915460059301) (lf 103915460059301)) (node (lf 130306155323589) (lf 1044925282898968588) (lf 130306155323589) (lf 130306155323589)) (lf 2039929)) (node (node (lf 10256632915856673923078) (lf 1144039658134208523) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 1466531) (lf 136347495776328) (lf 1466531) (lf 1466531)) (node (lf 117112149942421) (lf 7305703369191469744150) (lf 117112149942421) (lf 117112149942421)) (lf 3293453)) (node (node (lf 846764701413179532) (lf 85769021095964) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 69823350956063) (lf 1103490773510832196) (lf 69823350956063) (lf 69823350956063)) (node (lf 7181492323) (lf 7674638258362913259556) (lf 7181492323) (lf 7181492323)) (lf 3277119)))) (node (node (node (node (lf 1335429) (lf 3162443) (lf 1335429) (lf 1335429)) (node (lf 14966579351) (lf 1116978477548781596) (lf 14966579351) (lf 14966579351)) (node (lf 1581121) (lf 5903624711100845686792) (lf 1581121) (lf 1581121)) (node (lf 9003074085041039229124) (lf 936849888703545382) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 614411) (lf 100064618266635) (lf 614411) (lf 614411)) (node (lf 56628540137507) (lf 8412580083304722071596) (lf 56628540137507) (lf 56628540137507)) (node (lf 1026937276495052932) (lf 909828288926007304) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1144045712428351662) (lf 1071984269562069086) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 14027071633) (lf 1026926274868150283) (lf 14027071633) (lf 14027071633)) (node (lf 4228259887) (lf 1144014369366540342) (lf 4228259887) (lf 4228259887)) (node (lf 14027448523) (lf 828744804740546580) (lf 14027448523) (lf 14027448523)) (lf 69826438225983)) (node (node (lf 10805780631) (lf 100065759117336) (lf 10805780631) (lf 10805780631)) (node (lf 135802102669479) (lf 126458065109076) (lf 135802102669479) (lf 135802102669479)) (node (lf 2039961) (lf 1071984264730230806) (lf 2039961) (lf 2039961)) (lf 3244315))) (node (node (node (lf 2483101701) (lf 3211615) (lf 2483101701) (lf 2483101701)) (node (lf 7084274890716363292816) (lf 426024) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 106115557105825) (lf 6124994647185017716744) (lf 106115557105825) (lf 106115557105825)) (node (lf 135805324288199) (lf 7453376411968333201450) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 112711552835717) (lf 1144000075715018763) (lf 112711552835717) (lf 112711552835717)) (node (lf 22542605918217) (lf 139649520484396) (lf 22542605918217) (lf 22542605918217)) (node (lf 44535120437257) (lf 8191291192222633558024) (lf 44535120437257) (lf 44535120437257)) (lf 2007251)) (node (node (lf 12013723795) (lf 112157300195339) (lf 12013723795) (lf 12013723795)) (node (lf 16040452263) (lf 918839884214009920) (lf 16040452263) (lf 16040452263)) (node (lf 12396576851988690042896) (lf 7305703368091958116372) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 17249067201)) (node (node (lf 10404368998033136959498) (lf 9371927857734559154200) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 105565532897432) (lf 9372063002007264231514) (lf 105565532897432) (lf 105565532897432)) (node (lf 122060489179290) (lf 7305658338692754096160) (lf 122060489179290) (lf 122060489179290)) (lf 3309863))) (node (node (node (lf 13221666949) (lf 3391851) (lf 13221666949) (lf 13221666949)) (node (lf 11476983971) (lf 116553870278696) (lf 11476983971) (lf 11476983971)) (node (lf 5570617411) (lf 828750301493461000) (lf 5570617411) (lf 5570617411)) (node (lf 136904835916005) (lf 127556101013566) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 1302673) (lf 136348502523944) (lf 1302673) (lf 1302673)) (node (lf 1417261) (lf 126450682888244) (lf 1417261) (lf 1417261)) (node (lf 1679437) (lf 7453151215494289850380) (lf 1679437) (lf 1679437)) (lf 8523800631)) (node (node (lf 117108257235077) (lf 15436177510) (lf 117108257235077) (lf 117108257235077)) (node (lf 106114751766673) (lf 1144030862041055304) (lf 106114751766673) (lf 106114751766673)) (node (lf 14295916691) (lf 7305604289999667413014) (lf 14295916691) (lf 14295916691)) (lf 3547567)) (node (node (lf 88521223397517) (lf 774704902646890524) (lf 88521223397517) (lf 88521223397517)) (node (lf 103366039781530) (lf 1103496267042521096) (lf 103366039781530) (lf 103366039781530)) (node (lf 17114587355) (lf 7674755349754201849888) (lf 17114587355) (lf 17114587355)) (lf 3244337))) (node (node (node (lf 40134926082057) (lf 3424633) (lf 40134926082057) (lf 40134926082057)) (node (lf 55528357404677) (lf 1144039658134208552) (lf 55528357404677) (lf 55528357404677)) (node (lf 55531042021443) (lf 7010510420318724866056) (lf 55531042021443) (lf 55531042021443)) (node (lf 1957999) (lf 7305793463174249873470) (lf 1957999) (lf 1957999))) (node (node (lf 3288473613) (lf 139647037456436) (lf 3288473613) (lf 3288473613)) (node (lf 130303739125901) (lf 17046683700) (lf 130303739125901) (lf 130303739125901)) (node (lf 1062963875027697860) (lf 7674593209172499939340) (lf 1062963875027697860) (lf 1062963875027697860)) (lf 3080313)) (node (node (lf 12282175639) (lf 702645107438092312) (lf 12282175639) (lf 12282175639)) (node (lf 1387137825643986964) (lf 954875278302806092) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1728711) (lf 891813891356016662) (lf 1728711) (lf 1728711)) (lf 3244303)) (node (node (lf 4228128799) (lf 918820093004709916) (lf 4228128799) (lf 4228128799)) (node (lf 11732696719620923834398) (lf 134705745363024) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 15504007363) (lf 936849888569327652) (lf 15504007363) (lf 15504007363)) (lf 3440961))))))
set_option maxRecDepth 524288 in
private def p37314 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3d7e7af80d89e5b0c8c796500f8242402a806c8111043222c410500b814a0cbc07b44d9814e1362804c06701b21dec4448763010a001c14a5007823a0902802c0d90ef61dfc44488790ec6204c04180090951137605384dca00701cc19880f6a00312fc29f4ffb840a026c7fd4fff867e1a727fec3890f7d3fee0978ff987121d327fbc03b015d3fd607183689fe71d9c3e64fef8a16019c22e8fee9fe3019c7f7c4bd09553f967f280d89fdb019c25e84ae9fd714ac34e4fe986821a727f3c33b0d393f963bf876701091e163c280d89fc721e43a54fe185be0d920bac067031e05d27efc0df1fbb03c41b24fdb8cda13327ecc38505653f5e3b3882a9f5f063c7d74fd58ef6036214ac29505493f4e38583c290eb223443a86b89fa3019c15f803f01013f3e3b387de9f9b063c08182c1063a1efa7e5c1f901be03c438f84011e77107c1b447bf80ce3db442287bf054600440038f3a9edb019c3b587951ed93d7e7af82a69f93019c0c781769f8f1c7c20047f790ca1fda7a0c0d91e8208ca7e2c0df01e20da27e1c2df06c13f067b1879e9e8b005c06c8f450e911f4642287d0901721e44054fbf84b20c4a40cc7fb10313ef62178368832f07a40cb4f5b9eb603627ddc05905f23ee612c828a8efb1df406c4f4781b23d1c0dd4f8f9f1e08b27a9c2571ea53ede3b387729e4701cc79142cf813a0b3a7dacf11058a1f1c44147e5911a1f927d9c34f08513ec640186ff100a221a7d7c067020607f411681731f5b3d8c3d443819e2e0e027d5c11d06d13ea641787fb0ef13e9e3e888450eed3e9619883689eff028408983031efd3e8e43f87fe906f0cc415947c790de1f1a3aec75d106d3c8e1988f229073223441c4fa18cfe19527cfc355084521fe440887e8f071e0c06c4f9d9f0e0df2419c88d10653c9e0888f26911f224444787248117045c0cd808a9f37149407b4f998a6217aa3dbc10f0f6d3e5e038821d0736061a3e4c8890f913e5602980909f27094431582a89f2321e43dd4f8f8f521d9e43c87669f0b01ac1608f849f1b01a40ba474d80d21d327c5c11f048d3e261bd8f879e2e1bea046c05101193e1601e80808fcb1f941bd477191161dc27c1cead10953e063408bbc9eff01640614f71813a01ac1288f7105a21ee47bec88b0f953d7e7af87ba9ef701ac7b84f7983f6075406c80ad1eb71dec444876e8f6f028402780c28eaf013c02881f48ea7206406c87570f091d1e3db87bf0e8e1d4c3b188171eb53dde3bf80d89eb73d6c0424f7590f2204a7b9c7bf108a205a7b8c25105493dbe22e84b09edb020400281729ed7014c0474f6981560d6c3b887dd91161f727b3c0a71ecb147c07b4f619ec203627aecf5d01b13d8e43c87909ec31e447afc8790efd3d763c08ee102e51d3606c877f0e9a1e440bc47e18ea61f827adc00909553c9e05081e91e4d1e36444878c9e7f01a479f4f598312022a7abc069007e040c0c78f5581023ca606c8f290ec53d4e19e807307320aca3d0c8650f413cde79b87b69ea3080c0b94f4f867a0ec27a6c8890f6d3d2e037808a8f3b222c3ce480f9112203a7a4c0d90efe1d3440984a89e8f1e747a2c88b0ef93d0e3d2822e9e833ca43d24f3f825e3cf606c877f0e9a1e440ba47938f2621943de4f3b82e6020479cc78d1e6f22243b14f358f4e1e1e44587869db7029c76d4f338ea61efa798c89310bf223442f4f2f82260d9214ac7bf01b21d4c3c1428d851a007c14a4f2d84a20a8a795c35b01b21f6c794c8890ef53c9e02b80c29e4b01cc19e8f2384ae0aca436c57902d11d6e3ad886c9e43008401a828a9e3f01547604eb18a6a13fa3f8c6d71d611d7e3af87f09e3b098413186ce9dfb0fac77e475d8eba22123b0c761111d3c6e0bf83b09e3302dc28347258dae1c9278bc87d1e2b22343f2475990fe1d643ff84228ec31d8443d86fc9e2705241be4f118dae1bf2787c25d006d3c3612c8059051d3c2e36f87248fdb22443f64f09911e22443f14f0786de0df243bc8770d713c1637187348f331d743cc4f0387b60f741bb82dc8fcf22043f34f01806200cc3014eff84ce0cec16e4efd847a02dc0f9422b86b208ac2144efb866e0b722a5c677092213fa2a0c54101c6152a77cc73d0e193bde00e803309353bd612d825907bd3bce1ed83df014a096419c82dc9de3102c1ed4eef80de0464045409180de0242776c13902c53b262358ec89dd7029c293846b09b9065e0cb813502c53ba61f283de8fe722243f94ee78e7e0fa438d4ee581c603cc12041a780ea1bc425b408d80de045c0d3808c9dc72054770c8650f253b7e25b86350c7e1b3a76ec0e901de00da12ec25b04ba1b3a76dc52909b93b660d481629daf1c2c0d985a29dab14c407b4ed3822e01bc0d8808c9da306ac2d1483d911220f2124c0dd01d60912121c24901be090a767c5230a91023e037808e9d9b047422083689d9714fc4078889104d3b26053852709a93b1e291854901be17aa75fc0a708ca3afa762c5211d8701d423184b69d8301bc08d808e9d7f13b428f84d49d7b0fb438d4ebb87d61c6a75cc6fb0c163ade43e884d911a213275ac6bf0cf61c6a759c6d70cba19fc758c6fb0e463abe43d8ead9122223a755c145039d3aa636d86fc8abf15742af80369d4f0d4c3564ea584be0cdc15d4ea386a60ba2750c53b171d) (ReplayFast.packedGroup 6 0x16dc75550ef81c6038434e50ed823243ae02a808ea1d316042dd4ed9826e3b62873c209071205ca872c101008e13ac05750e3842210d412350e1a1b207a412150df82420d9286ec0c103e5192e322864b0d9d436e30186cea1b33c9c0f48057060e05b436a90cea1af11bc23686cea1ab20642544f47813a0c947a350d3866610bc86350d19fee126a866d0cd219f111c21f871aa19b0da41b580f50182151a865c521096d13ee18384faa1933e441514f37849a3f4479b82a2a18f04841b450ad823a42b2862c50f103d430e038821d01ed430621d871aa17f00ec25f84eb010642f67db80ac8333017409a819902c542ee1088441033a08fa85cc33506c942de21a90b586663eaa859c3271eed42c62d281bea15f1cfc39a50ad886a0da2855c3070e3542a621b871aa14f08140dd50a5883a0dc41ef50a3885e0ccc1b450a1881203da84fc3330442407a76ac2211da9427622b84a8a09308740389048a13708bc05687a78ee21e9a84ccff7093d425e2989096874f0e9c1d086ce9dab0d0476a50978e6241d284ad02f0101424e27580aca12300d4148508f86f63c543fe8422a11b3e34770874ea11714842a1508982221522185c70b0cd50c2618583090e35421e21983c8a10b1c2c841c6270cd14206219871aa0ff1cc434f502fa05e1d8a83ec463093541ee01a849ca0f3207c3c287631032021483bc00909513eb67d68f8c9e87207c7a1507586821a7a839cef5051541c60e8816aa0df009c145506d85be031a835c25d052541a63b38084a0cf1ae43f1506588ae12aa831c431077d13ee27d80c6a0c31bb4399505f843a417609a81868623080c0978f8c861b0c4438c830ca0b7209c29f505980b2044418481ed0185415e39883410839415630d849ea05f1e340ba5021822a13e4063501588c6127a800c7731ff73d8c7c64ff788d2119c3674ff180b20c2c27e80c69fb7081c40f4fd981023ce47a84fd580a23d2a7e6c31d057a3da607f804505ce3da27c9c7bd1dc205e27bcc18f1ea13dc638586689edf1bd41da43b38dea0eb21d5c3ab0d8e0eca3e7c7cf0fee0ff23bfc0730efd1dee086877a9ed302647b44f5f81323f6214ac06b05293d5e0358f5e9dbf03f47bc489180ea3b7a446c51320291d1e0368746911707f47ab4889820e4002440c09f1fb521e61948ffa90ef01b47c948738a2a3dba437c1fd205d219603a902082eb07f40ba486383fa3f3242ec50d1fe1216e04c8ff690b30c8c7b8485580ba0a2a042c067010902060338080810f019c043408380ce020a044c067011106ee04d81ba854701ac15140af813202ba059c09901650b4604e82d0837b026c0de41bf813606fa256c06d095912ae03684aa8157026405544cb813e132a254c06d095112c603684b0895f01b425742a980d60aa2152c06b05490a9e03582a682f301a40bc417780d205da0b9c06902e5132604f84c8815b026405640b1813202c216ac09d05a9133604f84cc85a702741694851910221da427c88110b11fbe44087ee8f8b22043e248499102213a3e9c88d0fa51d2e43c874a8f6721e43d9478990f21e2240fc8891fa91d164448744900b222440f4803900a200a3f5c8050fd51f6640287d8903b212440e484790de218a422c86f10b5206e437881a908721bc42846b991221ae241dc89110b91fee44888548ba31fec2e848318ff6211a417c7fb105d20363fd880c8f6b21143da455790ca155a404c86510851eae43287aa8e93222c3a447b1911620223aac88b0f611ae643986b88ba320ec2e845579062155a00bc755002d1d463a880168e9f1d3c00b474b8e96005a3a4c749002d1d163a280169f1f040c0338f8e9e5b01ac7964f51825e01a47a84ed980ba3b62829c10f009e3d2a41bc073106d3bfe0528efe9df7029477d4ef98da23be2828c05d1dd9413e08f8ece89ab029c26a40c78142031a310c6d30c410ace03982b289af029c26b44db814e136a15dc07305750ade03982b6856b01cc15a42b980e60ae216ec0a505b912de03a84b6830f01c40c3409380de024a062c0a10189030e05080c28c3f1b4c30f46258da61892311c6d30c4515ee36a857a8e1b1b443864eab81463aaa0e7c0a3039d413608d8f6aa09701547694ea580e63a92824c3411f35411e33b871a811701c4027808aa08b01c4108819d030d3e3e7c78080a0870b7c145504189f2151281fc7430e351f5e43787d69f0b04147c2503d888a1c6c33b828ea07701c4108819b030d1f7618f810908420d6a3e5c7dd0f9540e633d84fe9eb3013c087806f1eb1409630d849c8ef740943bd88890f4a0d4c1195037842a090281ac5eb206715842e047f9823e15123ddc8450ff111463dd88790fe91126228871308911efe10487be904b1fec4124eef80a63bba3cdc8890f3540c604c80ff05ce0114055502f824e062c0b9502d862a044c1b4502b8146086c80f478184f63ae206cc0d90f02219442185d6a0530cec35050278a5a1972812c10d0a1e0362811c78101b14086090852101ed407e090901d8a4603da7f1c0171fc61dca7eccf5b015d02560d180948f230cd41b4477f80ce0364033877f10f21e447ec8172a03710841165019813a1d32409c0d90efe21e44098feca02f203c3b1501580ce027c3a98feea0271e74408501189be15127c3c37b0dae3e1a7edc45d1fb5)) (q (ReplayFast.packedGroup 6 0x1c40378ca1253b06346c048a983121c2c1dc929d115133162cd8cc4a56b03ac06e8d9d848e0fac1204cc5998a49ec73a4d5d81de03742a49284998b4acc385818900de009400c8169198a36740c68d5c9b3b01c46ce52b38b3e22b2958c6890e414abe20f9298a55b0fd478592ab8846200c44c52a9857a325a953c019004e19dc149c67b052545ae1f6916aa54b07240f852a39e2a0df2950c1271e794a7e0c781911a4522a646188a9004a00644698169029a356a6a6c14d186923161dc88c511521c2c0128019031e06341c4859b02d234b42188d4ca53b01bc00c802725220a449418cc100e601fc4828931053a38ca94dc06f19814a6607680dd06d14a5e20583e3089d4a560398071082e4a4e1b883b4a52301cc0378cc11c660afc703528f80ea01c40378d7f193a063c6e5528d85820afc6f9528b852a4a2600a84b0a50f0b04454528580e201bc6c08ca1031e3732941c07500e617e432c528180ea01bc64e82bf1bf949fe03a806f193a0b04721527d8032009c148527b81de03742a452798ed2205425e84a90012020a883c1ff220d49de79c8176a4eb0c7414a52738e8e0a92938c6c90d9a09a2937c2dd06e249b61f283daa4d70934934c32b054941a629f90691055499e02a8090a4cb142c27084c9090e498e4058822a4c33b7425b525f8a5e12da92ec6432389496e07980e3033e091a92cc33705ea0d9292bc0e301c241fa92ac4f324a7119426a52518252075c0de524f8dde1cd2926c32101fe3dda925cf1d0565492689480c2a48f16cc0df4fa786363e9a922c06904161e0a921c56308e61b3a920c01f02c548fe19182a8a47b08240bc523b899e43da91cc10f011d48de24b805d0c4548d6295923388e6135a8b6c3e322d948c603982b5005a03da917c87d109a1822916c3e30e3548ae36c86f8a4531564913c6f50d9d48960288090a4471ad41bf52218be218228f4c6ef081a47a290fc5610b76458c2cc521d890618221c0d21d1086182c35786b507021bea90ec7e911060dfc35886faa437084c8c651618d0617c48b0866ea4331a042fb866ea42f0fb433d80c1062548561a186a6a42731f470c84bb1c3548467058e1d0cda3892907c84910d548363a0870ca4173c541bf520984f2183a903c53b0d49481605380a30b7d480e01682b2a4033ab439151ff9f5a08ca8fec14d1f3947ee36986790e35477e05080a506260c3433c91dea3f31b6c75c51f790861fa28fac36f02960df28f9c0a1014607d28f8c0a10056006c051816903e947be05380a30ab617028f6c23b078947ae01d8080a3d31cfc39b51e786d20c328f2c6330d9d478e3ad86a4a20b0fa4050801b014a00b47739105062947862fc86cea3bf006c01682908d531d6c354475f8be2182a1c7c6db071e1bf43af8886a3bb15242815033814e028c81951db847611328ecc0a1014607ca8ebc1a5030d475619b825f0569474e79c8172a3a30cc48e251cf80b6031a8e6c26504ce1b3a8e5c6cf04ce0f7a8e4c09d06361e0a8e3c53120fd471612b82b4899b144c22e84b1201a13323a2c06b049a1d128e1c51708ba18ac25851c18c5612ba8dfd13709b946f604f8515103d46ee194820d1eed0a0e15f824d050546e636e8722a36f04748dac21301ed46ce08e91b1842a03da8d7c4410862392a029c0531e9546b6447887aa357183c8d4ceb70df511be2b1859508de1b3a8d3c5f10c1946968c680f701460f7a8d1c4e509c2336a8d0c6a7233f1d6c441519d8426091a87dd0fb0951466e2978732a333047c0888ce0a32f10c41c281b3077d465601d84e50159464e2d984c89f4f0b8c7d351918ede02aa7d3c0ab1f4e0b3a8c7c1070a163cf28c6c0a5067203da8c5c33d05654626093812f1995461e3a487649e7b01a479e4ff39fe60b3a8c2c2e323070944167518180c2186c148517f84063fec3cf81baa2fb018401b517b8bfe1bcc367517981c603848bbc7310d391f2e18d835b0f960b3a8bac2b522e7007c04751638a4e458a7b0c1fd1ec205da8b8c67122df0fbc16583d886d70c1c08980c686c70dac0708362a2db10141b883d8a2d703040fb51698bde182a0b6c7410e35059e0b6801d02cd459e3418722a2cb0ce420e516388d612da8b0c60910922182250c6b50c19126624c80210941457e3ad86aca2bb016c279915b88ca126a8acc55b0af5455e04c809d226145560609153839207d28a8c55b229f12442bd514d8dea16628a5c6f5075d45261b783f5071d451e2488622a28b1bd40bf83ae8ce71a0c339514387de0f6a8a0c5fd006d44fe0b0857aa27b17f42fd8036a277156c2dd5139839244de2b085bca26b027c04e8672a2670f9438d513186a60baa897c55b225b07242de512b8daa44a61f3871aa24f177c39b512584b20b72891c09f013a447a890c87f10c1447e2f88674a23b14ac34d511b80d6205c7ba8f331eee003415251198142044407b5117803a0a2a88acefd07d603dc05081f2a2271c6427f47a7845a1e9c055511180b60312887c7711021443625590170109407610a811f203921ce03488731dc605e2885c78d0edd44260ec80aaa20f0c7c21083fca20b1b4c1485103863e1084880c7830f760ff287fc0ff09ce011c7af50fd808212ec25590fba02e020a87cc04f018940ee09e903aa1ef177487ac5610b7543ce33d8504a1e3) (q (ReplayFast.packedGroup 6 0x3c544198937097a12ec61992e30b3a250c2b886b706fa23da49bd0830e06117c07780dd00de4ba442a87030cd12156841870312ce228c22f80ef01ba01d4039807100de0194014801925b24bec42a8477258615e49768ca3188a3b442d1849f0de2317c0c486110a921974650853d0cfe14349648c990fe21cc44b6485588be420c96c80ef01ba01bc42a8c9b09724bc242ac45f21064bec96c870300de06bc42a927b195e14ec49b92810cd52156381845f035e01d4378908325f64b644b380ef01ba01cc03784b90a92321c37f88830eb619ac2fc88d50cba19fc42a82bd0d554bee96c870301de037403792e9a5d232c425c854919814ba603792c319494b6607780dd097a4b6497485491ced4b6625e870301de037403992d9258615e482a854911aa387c15f8dfea5b312f407780dd00ea152496e8c33835e30ca841c45f21064bec381807500de168c0d78c9d120a4b6297dd2fb0b3a30ca97ec3ed11d14a4e37a9292a5f7117c841870325f601d4037866b196d4bee03a806f193a06bc65b80ef01ba152465a853b126e4a0633b80250032009c316828b258e058a841c45f0af21c0c03a80732586386c73790552502235260fc87d1e2a3c1a60ec3891d05117e22f807500de30b4619845f00ea49ec6aa859d00ea01bc6168d57126201cc69c9055183a34c222fc0ef01ba117c25e92e708be49ec60f4f3f8582235260fc4bb097a307c6a84c33915a01fc46a4c1f983e49f46994c1f80e634ec60ec2bf11a92f668178fd088bf1c0c77c806f1866117c451818900e6308c0388c1b17b2309c03280290032118493d8c31126214342ce8ed7093e15f42c28c1f0c221b3c0fe810b25923cfc61483d31839117e2be858500de309c4b3927b18623be428692fb25fa420c451845f12b54bf607580dd00de042c0868c1f184a110412352fb80e201bc60d80eb01ba08240fe8c29258a307a22fc06f184e11840398c2300e2306c5ec8065070e117c61b836d23c911860378073184603b406e8329063a30a47de8c2488bf3ddc7ba84b10026118422f874d07164be21c3c62b06563ddc7ba84b10026118422f874d07160e1c97cc6f90d7221ea97bc4770bda18443048956a5eb49ec61852f3902a3dd47708f7700163e3242ac70301de03b406e806f0032009c2a48bdf18ea330c660829110aa0f2430c8ee70d394bc62a48ca0a5df17e431052ed80e601bc63e92c319014aa69548c88903b1bfc261881d110918b633586690c5317e4311413381da0374335867906c904c618e80650efa1e0c93a87491e6618b4314813102660a8c35c816f10f61be44594edf81363b7a975c3291ff94ba638180ef01ba4b0c97584bb25d14bae07780dd00ea152474a52e98a923a42973c5491ab5196e78a83828caf196c3618656a58303ac06e92c0a5cb06cc95a52e38e0601d42d1857924f64b72970c54925b94b7e73384bb1cdd4b7673592db8976399282ac0290032415296cc0ef01ba01d40f2c5491cd505ae012801903ca05aa93ec61b24f9368630d8303051d33b66768da103ae33ba676c1d903a633b296bc78d02e54b5673f88791b5d4b4e30b871aa5a301d40388d65031a34aa917c5f1245e1bfa967c89d103d4b362ac914ea5971b5c39052c987120ca47b052c78cf6030428347538ea612c2962c431048d4b0e0d785790b454b060d98246a57f117426452bd84063cfa959c7e510f94a962ce83c8a53709f4307520d81d603740c48247125d34f60378099013e228460684f3193d22a679e859d11351c0e45487031a7a24b4436c70b00de03ac06e80250032167c12388ad125e4a3c25e84b910da326a887c905193934f638188a92566166c69e510d80de329277cc06f186934f607580dd0312091c0378025003205a44968d3d1a6a35340c58c349afb0054003910c9a9b01c40378c4e9a7b01d403884bd1b2a063c6ee4d3580de31b2615c6e31df1232e1f392a48e07167c456874111521b4403a807100de009400c81890e061c2c2cd8169125a24bc95a871b119624c46158d1f0972327268fc06f193530ae25f818d1af924c603a8931097a12fc6a7493180ea01bc61684b9185524be038806f1a3d05be0b8816f1e89241625e84bf1cc123ce3b1880f0951234e88780ac919700a400c8617093d1c0e4618702918b19e477348c38dd20ee4906470383121d04454806f004a006446588f3118a12f438188c30b3605a46a688d28e0701c446284bd00de313c25c8cb100e6322438180290032009c48292830522127c63b8579057a30d464b818b088231b2482c06f118a01cc25e929b1911231603a806f196e062403a807300e201fc71888c51b2923ce373870c919724140c48073004a0064373859b125223cc0b4814d1a7a23cc4658019004e0a744989283125e0a4413d8d34a5773f443b182a1103d423e1b7908ea5730d5421450fd88ae43f2709c07500e601bc6418de9058638426f5c07300de321c6f582c31c25419e833837aa56f47dc1bd529b92160a744ad4d638f62121a68fccc51a3e309c038806f1a53062c6224d1f80e233140378c5e998b33140c781911a3d3316694818d1ac522a695988a919893e4e7c982a89abb009400c8168915322a46ae870b24f64a6c6f08071031e366a454c0eb0b3616140c480dd004a0064123927b11524adc0b48d46a56f) (ReplayFast.packedGroup 6 0x36bc06281fd09e613f46d88c25013e142c6d38f85063a3ca2649cc1300f206440a4807100de06dc45641e781ba00640f38cb8991b3edc7c24c83824e05d2632d2e900ea384c15f8df498af00648374c4981da03746118360982701bc03a8071189201e464e8c5718ca07f4093818b1f1a3d8c3d4927b196a042c11781d103b2304c085806f00ea01c462481fd024e062c7c68ee100e6320c06e80650032030c16f8d33191a0bcc29c8c9311460c748114d3380de01d40388c4903fa049c0c58f8d0f1e3df40398c830646460a654c1d9195134c606e801905f2030a695c09d04a21d22693c043195303f40564c5780ea01bc0388c49024e315c93d8cb498af4b04037807500e231242188ca9041201cc641844119260c741c48d27021a14e43a688790132315c0ef8c129a4f06cc691c0eb01ba090265cc3e5018532ce0ec909a92631b242bd407981de03742a4807888c3168c22fc5590af501e6230807900ea01bc22f8c9d193612e4650445f80f21184690893108be174c03a807100de06bc38585a30aea166437886ed1a4632cc65c895b0d1225b2659c07908c224c469081af0e16117c2e9807500e2168c2ba85990de21bb4691807300de34ac25c8c811a4e32ca695c07300de321c6618d278c56256a691c0ef01da1a7a631c07500de318c63484b918c9348603a806f196e324665884b91981315625c8c869823305c25c8c10986f324425c8c9498630f5462a4c1b80e201bc62384b9189924c60378931186120ce8cf86a488c349ec60d84bf1066117c2e980751cd635542308e94985f0e244314c2d8de21662610c2e7015d306e419807908be01d47308d4f24f601d4744850f020e06bc0388d8b183632bc0c788ac983701d40398e2900e2362c07580dd048e090421881dd25a924de2fc861e90ab220c37f4833897a01e407780dd00ea4b8403c84bb097a03bc06e85491aa201e425d84bd01de037422f85491d22174c230c4611ee11dee2eb88310f2d118603a80710de216642ba883282d703bc06e854280f303bc06e802900321dec03c849b0af205ac23084bd0a86356a230c0290032126c2bc8ef882d700a400c80790936167400c802900f205ac385849b0ae6117c2e9807500e2166437a83c480f305ac012801910aa01e214fc07300de321c0858c5a8263200c211407988c2117c3bd851902d64b0c0398071126e306c385927b1a4634ec1058c2119c213cc27e8d5908ba30946a0809f063a0b04082806526023ddc0c480791eea04c42588011053e1d32610d2c324f61c2c26f8c211a8230a60998c25a532308e22190c0984303ec01d80731a76019400c802705820c742538f5f1a660b7c30d828e983703bc06e92e6926f01bc97a446188be1dec28c816b00de12f461a893700de306c30d8c210a7a118260dc099013e30042798c2e88c301bc0398c23049a11840388c1b041601947bb87851f2220c42ed8c2d052a0aa415e8389184a49546144c2d8e3a03bc076806f0c4e1a2434f8c36926f1dec25e816b00de0c2c61a477b82d6117c03a927b126e355403a806f185a355c942870b00e23484105850f020e01cc69c80650ef641c47bb87671f2219ac30d8d31057e09347e8888b05460624695838507120f0c2188d4a8ef701d40378c2d1aae4a1428780711a4201cc69c80290032349c695877b093a186c4518d31057e222a3bdc07500e234840378c2d031e4a14105810700e634e42e9806509be1dec66e84f31aa616ec8de855b0ec641547e88d308ef701d40388d2100de30b40c792850416143c0838065013200ec8118f5f0f561dec11992af1a7d349e2d2807500de30b494280711a42082c287810700ca036406e80750032026404f809b19ba354c69381df09e60312942c07300ea34e418e83291a7e352c92ac42f253141c607780750132027c66e92551aa524de49b816a8ebb1d7437f4d5d80ea01c436486c30b31351634483f5237130ce0758025070f0f9c0e7416ba4f601d4037816b0af2309c6a284bd1a8d05ae037845f00e601c403290710a3205ac6a38ca11b02387c1058e7720aa30cc6ff92851b9a00fc15f810301021d8c407878d02ee05d40058013257612c20b5c45f20e201bc25e910d184e30cc62f810b00de30cc62f8071188a082c01480190936137c69e807318fa146476892c300ca4a3c38d8d5d02d606242cf8c552592259c09783871f1a1fc43cb88310bb54a3e0378071188a01cc63e80650e0a168c4b38189070e4b2465387f119321ca44b6507180ea35147359071186706ac619507180de01d464e928f20e2372a78bcf1706f94c0608282c1063a2fee40f8f3d0ec600140404bf797f612fc5fb52ff84a20a5297dc3231ef54bc615f8f36a5db4ba4082807500e637a467d803f05ce216c7db8080a5d30d0c1608e12a5c708247fe51ada35a3c42253c31d049a0b9c7af80af094e1dcc7c882a4887710ec86352d9857a49d263cc07300de0c7418d8c78a58700a400c86d50da6127a94ac0ed01ba0d92940c1c906e20f6a841c6ef252941c600c810300ea01cc0388025097a35fc7378e1b03fa41546fe8fd10ed21eac838822e9da300a400c849f0cee126a6ebcdcd097a372a657cdd5097a375a619c5791ab924de2bc883290ab15e40d78168906706bc6ae445f88be1c0c4b3908310aa256c36c86f910fa)))) (q (q (ReplayFast.packedGroup 6 0x11e421383ef07120eac485442780ea390c1118e5b086a246c7d8842688f3304c03a807b00e63cfc70d428381ba00a400c80c5093607445f4422581de422203dc47900f2304c095822500ea01c40d9927b08f61c2c93e8c650902063403d8d911aee35ac3bb8d87050633a4691886d03be04a46af428380e201d4039818d1ae606cc01e80dd00ca026417388a103a2052c81b82831b261ecc28791ba9143093418e8f690a6e107c3b98f9105460e141e1486d80e201d40398d73063a49ec6c881b300ca348c0ef886d1abe1e8404d82050a72408a436c07100ea07440ef90a71abd1e2627e849c8a6f0b9c0554481982601e4095822500ea11e493d847b24fa31940d9803d00e2120408380810ec61e3429b92871aee049c87391af258114de03a927b08f649f4112803d00e63844038807500e635cc08381b31136019463280810ec61ddc713831f0412207c29b850b11564bb42798e2c8903304c095807524f606cc11280731c5e4a1c729447b844a11ec0c684810eef10c4960448188f601d40398e311d2a3954742831d020e0b04971447b80ea01c46ca4479982601d423c927b046911e609580790292117c76b438f86a610a211ace8d097e3a52112c441253104ae609807900ea04ac6e582251b8e08d494a830700ea2fb4612423580ea01c46b2812700e636fc0a492d1007a0194014801919de026407d8235071e1dcc05580ad05be137c62b8db91fa209343b287490f0e11e40a98dd50ad6126a1c7c23500ea33bc07d80711aca049c0398dbf02924b4401e87670f123d8c7e8815321ce36e42b58dd31bba41548698dd5097e376a11ac07519de03ec0388d65024e01cc6df814925a200f407680dd19da0e3c6e9820906520e248738ffd0f2a0afc3dd8db907fa107c1b082df05e208d46e1438f81da037403a842f07aa370c7e1823580e601d46df8251064603ec04c80650052006416787cd0fa21d9c3a587771fa2216c6dc84df08f237748128dd4844b01e403a80710256359409380731b7e052460992d11f0a0c743b187c90f1a439c6e98225046a33bc67683d5230a370a11ac079182604ac03a8dcb044a07440388d65024e052496880731b7e3e143b1878d21ce374c3b587e10eca1d547a6831d0582041401e80dd0032030c06282df0cf60d6c20f8ddd00e601d46df8bed25a208d46dc82f91b8642147bd423585be03b4075824d1e6e0a1415283850c0a189c20e866107ca1cf438d422580ea01c46b2812702924b440398dbf1f0a1d8c3c690e71ba61d943aa87870ee2041401e806502a615ac1128ddb046a3754240847b015a34ac6778dc31f7636e43a2809f114213bc6ec423580ea00a400c849b09be13e40568cee844b01cc03a8dbf0582041406e8029003214d425f8caf1bba415424d849f1b72137c302824d015a0a1467782df05c2030c6e183d507ce07c2095c079182600f403a807300e2040c0c8927b044a21b45f580d303fa07fc6bf8d731b2235dc25f8f850582362c6ca87630eca1da43858f4d0f0e1d543d58235183a15ac0a9801102560a8c1c78966983b01c403a80731ae600a400c9055093e35ac302824d06a60a125f5cc1300f2064403a807300e22fac7178d911ca62fc60938bf697d7304c03c8191020600f403a807300e212fc11787a90ece1e240408c6517e23e146b98e2917d638c25f8c07500e2393472a8d7717d741540938be98ad6054a5f2c07500e649fc70d486d99262fac60984bf17ca089403c8191020600f40a480ed01ba01d4032802900322fa409381fd17e210bc11787a906c21e247b1916b02a621bc2b5838509360f044368e8c97e301e4609822517d612fc5f88be9024e4abc60e4bf180ea01cc5f88c9d1c612fa603a807117d2365464ec70b185130760c88103007a01d40fe8faf045a3e3c1c487a9057e39fc74287891c06054c2b5905497d7089493d8c1300f201d403980711cd638bc6c881272532107c2178c1d1f5d2f9611288ba8533049c8174225a4f6304c03c81910206037403a807300e200640e881d903a608947178d911a2e36cc0fe80c305be0a647bf82f31c0a39047e8824d06463fca14cc07100ea36440398e2f1ca632747c282c11ffa1d8c74187c907aa460c720422580f207640e88c130322040c03a80dd00e601c40328019097e2fac14c8be91afe35cc6748d8b1b2a0314061870b09e60b7c6148d8f1aee327404f850b1f0a0b043b1876b103e1f84112835a8533074403c8c13097e2fac0ec819100ea03740398019024e07f414c8bf11c3633ec7148e310e16031461484f31c2238b404f850b17ca34c41ea8c651bd2389c18f888a97cb01d40398e2d013e2fc43858c291c22383418d918e853301e409381d1182612fc5f581d9032201d414c8d0d1a322f943858c291a0a2fde8178f84853349ec609807901ba006406280c30cf60a646498bf7258630925fbc07517ee309214cccb5193a037400c80c501d600940e784bf00ea13cc2dc8e8b0a1e228c14c4cb5993a07f40c8810300ea32d429c8298996b027404f8e3f1ca20f541608ffd1d01327603a831d06520c8c72583d51c6d0a6606e801901860b7c0fe81270322040c01e807500ca207c3be8f5d0ec63df40408f8518ca0a6469882cf1c6d2fae0e981d10322040c03a80dd00e601c4032801917d633b46d28da91abe) (ReplayFast.packedGroup 6 0x7f40c48079024e0e2c8ff43938f2a1eec883438b80de0a4c099807b186e348409581b318c6107c210838b0a1a0e4c655438b80de0a4c099807b186e04ac1c580788f6b0b3c3e891c8871706cc631838b063a04240fe818925420d5444e47a7824e07647d6822e872701bc5ef80ed01d6146c28c8cc3197e471c82b86390c660e4c2be86ce82670a4c09581b3031201ec03c806f24f6318c69081fd0e1604cc94a92990c5a0b7c20f83031822010c0ec878b81fa1e9a240cee309610e2e039806f18aa3202149d27b05250a6604c809f19f90a4e03d84bd097601e401e812b0366062403982930902040c1c5878b1c6638ac3858299010230a493e8dea8f17040c25d84bd05262fc43da886d0e160a647e8878a90db040c25e803d024e4a4484a47b597e212ec25e829301ba1ed47488ff11cae0c0c62447b5897612f414981270e1649f46148bf71c9d0e2e25d84bd07161ed468a927d1a351ed60ec8103007a00640138c830f1e1dc482180aa871712f401e812700e621b43da8e330716381a436c103097a01cc67f8bd919e91ed63858103097612f4149803d024e1ed484a8c291bd51ed638584bb097a0a4c01e812707160a647c2878b985237da240c4bb097a0a4c01e812700ea01cc6578dc11bc21204678927d071636ea240c48124fa36ea240c0731b8200f403282bf049a1e2c27e84f3184a377c6e4809f08ba461c7c2438b849a0afc04c80fb1fa21d8c3c68f4d0e8a3e3425280d305490a4e9618bf885070c74124c1091e7904ae03c812b00de01ec0388249188a12f493d929c849301e4095818d049201bc03d8d1f097249ec6504249825601e40a4920d00e601bc0958079031a31f493d8ca1052631cc126910d050600a400c838b093a185c124438b825601e40c684df1a7a049c0a4892f031201ec07580dd00de019412081d1049213f42788c0d193e0404056845d1fc50a4e09580790292483400c8029025601e40c6910d0c3612740138293049301cc037812b00f2063463e8bdd029224bc0c48071256a092438d428380e601bc0958079031a31f45ee8149125e062407580dd00e2010c0258049181a326c63990591fe21c6c123824988720eac64c8389121504ae03d807900e201bc00c802702563114093927b194212e4286910d19360e2c105886d191e09240218049181a368463942498492137c141806f025601e40388c45024e49ec650807b0a1a12e464d838b041621b464787b50f1e1e1c3b88481221a01cc63e8bdd01da0374032889b1da24154639824d0e92117464f84f3219e30340808fc3015d226e0378071188a049c07580dd0ad6054c0e8859d04810926037812b00f201c4622812724f6328403d850d0972326c1c5820b10da323c3da878f0f0e12048868bdd0052006424d849d0ad6185c30d90cf18e601240a981d104910a0e3da878f0f0e04ac037807b24f6328425c8c9b00f201c462281270132000c69e8c0d09be0a0a436c06f00e231140398c7d0052006418e810d1e7a22a469e872f89be126a1c5c12b00de01ec93d8ca10972326c886807318fa01d40388ca30e06259c1c5890b07560fbc8d6896d0e621cbc65383b10c561b2c32e895a87171c0c4b3806f194601c4622807318fa01d41c4838b193246b437c896d10fa1cc4397884d194e18ac4ad92f70cb91ed6095806f00f649ec65084b91936443403c8071188a049c0398c7d00ea439c64c81e519461c0c4b391ad12da1cc43978ca70c56256c32e86cb25ee0ec4421890b11060e2c37c4481825601bc93d8ca100f6143403c8071188a049c0a481b718be226c0fe810b1ff601bc0388c4503fa01cc63e80650f523ddc11783290646074c64c8c311915089607780dd208104ae0958103020a03ec03d84bd0902391468182251b89120607780dd0a9201d403d84bd025603ec68881031bae2fcc240478b81ba00a400c849d018e0a0c30282df0f161ed4142448181da03741b48365088e10fc855412b80f612f403a8073025649ec96e8e1f1cee3f4493e8dfe88f713b42a1412b80f612f403c803d01de03b406e807500e601c403280270eca1dc409592df1c46360c73b81270a86137c27684f91ce6344c22e80af1a560b7c16e8e3c82571d8c3c6876500f612f403c807300e204ac23d927b1b02387c09390e71cba120403c807b097a01c46c0812725861e1c3b8803d0052006444f849b093a15ac30b886d02a5227e26f84f109e63444056886d83a209243bbc4392459120603c807b097a01c46c0812700e6387c3b287870ec600f40328029003239c404f845d0e8a34ac6ff8e3b20aa186c2b5849d02a6074469892a70a0511ee93d807900e21d8c3c6807b097a37346c0847983fa109e0938f8c83cb082c7c6412b80f612ec25e927b1cc901ee07780dd00ea304c03d812b120a0792095c07500f639bc609807b00ea01e40388d7f031a49ec735810700e6386c03284271cda082c287812b1c862f9418e8f85259e1d8a095c07b182601e403880751afe0634093812b24f639ac08384271cda082c287847901d6037421a824503a23e34609807b00ea01e401e80711afe063493d8e6b020e049c0398e1b0f1e3b843c3876902a63f442b590551bf911e603880751afe01cc70d80650756396c1948389113e3d72213c07b00ea04ac0388d7f00e6386c2e9870312ce)) (q (ReplayFast.packedGroup 6 0x11040e88d4d188649f461e871b1f9a185c3c48c0280f301c407780dd0052006425d84bd079e01e42a181331ace366c24e886d25a501e607780dd0a9212ec25e8079079e01c40998d6709fa21b438d407981de03742a484bb079e12f403880eb01ba01cc0998d751ace366c67581b324fa4b04120870b185235b420f81d11f9a35e2032c1e700e2005c095807b00f201cc112803d097612f40c883cf0786137c032927b1aea366c675870b185232a46468d7880cb0f0c07780dd0a92137c25d83cf0322040c25e807101de03ac0398065026635d427e84f3184a1c6c6cb8d79013e144c22e831d1f0a1d8c402881f099207fc10085a51b12366439585ea878712ec1e78191020612f401e807101de037403980290032150c0998d751b36127438586050c3630a46b68d79057e09347e887650ee21d54278828520da33aa112c079002e01c403782251806076411181e7029207dc45d422580de005c0388bdb025601ec03c927b026635343858c2918860f0c11281db11750f0e6a6806f00e201cc61f80290032127430d8c3d057a2352112c06f002e01c45ed812b1a9a1c2c6148c43018223a41a888d483cf005c03d80ef01ba079c23b84bb0a92306a0f3c12b25ca01c4037801700f601e407780dd094a30ec62381e7189a150c11284df09da300c625804303b2144c22e8ca90ede1e6c40284c90b4a30cc61c812903f606ea0f3c06f002e01c40398c3f025601ec03c850d1a9a042c93e8c3d0092093429b8c43063a187460181e7078630e41f681d31175187603c81d905ce4bf445d45378e2e1c6461244a5a5ca1c5c38c8071029201cc01e84bd24f604cc6cd8d7524fa35b415f8d67253e040c7e887630eca1dc42528c251af112967a6807100e635d4126831d054a12942788ceb03ce358404d81290e8913c60ec8536879f01c49618be687870f0c06e807100de019400c81e7018e030c61c84f303da04a46258c3b08ba07ec7a243c380e201bc04e809b18820f3c61c413380e2306c25d84bd1b19005e095807b078612ec25e813324f63a443858079002e052423044a783be03121e1c133002e04ac03d8079094e0f0c2d144a78292117a1e1c06f0e1649ec6484133802e04ac03c847702660f0c38584a7031622cc40e812b07861c2c00b8079094e062c0fe8127007a168c2b58f8d0f1e1e1c0ed8152894f01e400b813309e2129c45644f1802e01e4278818d115913c609583c324fa49ec385813308ee03b4039806f0986321c63a881b11063b3437f8c95057a237a253c06f031a49ec63443c3826601e41e1818d00de49ec66043c3802e22b214fc7610e4104ce00b80790266062c4564293808632ca0b5c24d25b104ce03d850d097a4b0c00b807902560524037813302d634d4602870b1852168c62e810d05264b3403d84bd02560c2c69a429380de01cc62d831d01ba00a400c849d018e181430d82df18b2012412682bd050a1ebc3d98f4d0fbe0a8c1ad8385083e0f0a0b5d2c301ba01bc014801925824ad4436816b093a1c6c30b8679018e30620b5c43108824b0c039806f0032009c38d84fd09e219dc33d8c091832302c6078c15207a1c2c330810d063a08241c4809f180e189c15e8f56826701ec00b8079024e04ac021813305264b0c0148019004e0a7c96092b510da110438d88ad094e127426f867b207a0c2c08084bd00e601bc0328c89192e05ac63b44a7820212f4039806f00ca185c30e8c89197a325c63b84e502d50a7e25e8029003234d4385889f093a185c14f84a6913f14d42a588a0852701ec0958017026612f49618293113e124445192b51a6a1c2c45048a38e361c2443688a1897a19ac69a489f852600a403c807b0256005c0998043097a4b0c0938019093a166c14f871b094e21b622292c0894f0064014849d01524b0c0378d350c3630a462c831718ba0b9c474429f8c0a026425e92c300e601bc95a8c5b1a6a186c1418c5918ba093418e82bd05ce0a143d78f4d0e8a1294152429381de00a427884d68507308c1e4416b849a0c7415e8c21094e1dcc0b890c8826712f49618ed10b461c2c3848d35256a1c6a00bc07b00f204ac149813302d60a0c2868535258606cc039806f002e0a7c6428c89013e1c2c4368c2918f521b603780730366316c0fe8189024e3e3479e8f63063e31e43d48c7f045e074c1ea8c52802f01ec03c812b052604cc0b582830a1a06cc0c4812700ca16742cf801703fa042c7c688a312ce3d8c9648f3d0f520c74119838b8eb21bfa00bced10a1a4b0c09380ef01da01bc0328c671a6a027c22e9055184a316462e8049049a043418e80171e7a20641058209238612c46358c6118de189c83f4283a4f64b0c0d9806f18d20a0c64a8c9d19810a0e0378cbb0a26027c0398c8703120e2a0b5c133005200640b5859d093505ae09992c3025613c461288a3026613cc26f816b052604ac0d9807b00f20524075806f004a0a0c6348c5d180a143469a810d10da082c1018c6b18a216e461981f7039d21b6021806f00e6316c18e80651ebe0b9c93e8c58850704cc27984df02d60a4c0c48079024e01ec039806f10da305c6048c0b0a1a0a0a44dc5b9039d21b60fe818900f2049c436416b89da05aa436c1d92002349a1c5c127050707f4141424983fa0922099d27b00f60a4c0378133186e04ac0d98c630212) (q (ReplayFast.packedGroup 6 0xfbc1ee4e5b86e2312a72ac7e710920dfc722860c9ca7017c24e4ceb99d6361a728c27714e9393e3588cec9c9b1bc43f74e4b84f228fa722c477029215ea721c37108260f62720ca171c7f173c5c74e3d821205aa71dcb3d0b9e27c271bc5cf13ad38c65c485cf142138be5c885cf143138b657285cf13d138ae2ad8e2980c201742bd4e278da20dc437486ce9923324416e4e13972e172450147598eb21bea708c37107c138361fa908e9c0b46a49104d9586863652701cd871e6237a2512c27d04f628926fbc5cd1bed32462fe8c90894312841bd4dfd8b8a2ec26fbc5c5141537ae030849e9bd31a3c36e87209bbf0dbc97c4ddb84f23ae26ecc36d07b1375e2e28af09bab17142e58b829ba717145da4dcb81ea00d416e4dc98222030a6e3c6bb0d7a194a601c1cf18060f72496c40b1259370e165916c9b7f0dc48b684050dd20ee417d83ac9b7709ec51b4db98dd20ee41d647fb8ff621ea1e6c8b3079a1cda6d9c5ef0db23ae26a5cf1510be352c1be4db18c4a188424a91409b5f4aac6904da987ce35b426781c9181216f436486cd1de60f6c311833909e6125416e81f31a3e009c90d4da78d963bca6d2c6f523c136862f8836f0dbe362c3f487e310861ae42b691a69b3309f46afcd5f1d5115be37e887d109a3c548d3856f0705347e05b81f31a3e07d26cbc2fb17e5365611184289b270fbc1ec4d91845226726c7c6e30e65363613e8d8b86de0dea604c3e71811362613e83829b0f17dc347866e9aff0f8c1b8840507b535e66bc8a030b9e2df26bcc5cb0b9a27ea6bbc059018935d63478bca9ae711cc3014d6d8ad207342de4c198d8e30626b5c51f09ad359e20b86ef0e6d35961b8917a9ac311ac29384d69807073c852492d98061cda00bc0171259357e1b792b29aab17e46a9c6f10d9d354628f85489a9f08a44e04d4d99661bf26a5c6b50ce935060ac80369a7f137428f85069a7b1bb43674d3b892644fa69cc3e902d934d639e8c649227005c4894d338c5a1892698c0f3030d34ae019802102d12dd65ba86729a4f05341be4d198a6a2dc2014c0291a31348e1a184289a431b7c1fa87229a3f08e40b44d1981de137268bc47309b9340e20b8d029a2b1cfc3994d0d8de21972682c5f70db24be2681c6ef0e7533fe37585f90cb933f613382590c4133ee36c8b75243133d61d78cf1842e04f40e74cef823e1522676d2b30dfd1ce6205873899d71b5c5ba4ce990fe1bfa65cc65f0bf232e249bc65f126d330e42f8cbf90d21a9265ec6dd256132ee2f88bf099731b943294cb5830e1662659c65b10f932be01b8379195715943674ca98aca060c8a64ca38306327e2b28146993b00841484c9986be0c5a39cc73f0e7105b6368816c992b03c41234c938d061eca648c2590c45323629a850699171a0c3f84c1f983e3aa2644cf171d51321e24a8c858512188a641c6892371320610780f698ff12542834c7b84d60e0a63cc0691ec126160a6814f130931d637386ce98df0cbc1b44c6b8de219a2634d1210ce524a600b892898cf050c01b47398e721cdc375890a98cb1b8c39b4c6384b20a42630c10720d131761028f4698b714ac8df44f1821213c2149c0fd05253166083927898af11649324c5581fe3e9a629c099249921ce1058872911b041c44642358a6a08d2628c11d21c530860228c20989b081c9234c4b8daa48a2624c51b2381311e0809092988b04848454c43866646da620c12f22fd30fe0219108987b0f9c8aa4c3b820242fa61cc325059d2206289888090ef0c9c43b486d80c221b23d7c50b0f5d1d560d887548d330cc434c469784361a5a44dc21b113530de0218ca898670cd47664c3187ea3c2a614c22120ad30760ee8ed889f7045427d4c1b823a42ea437c06910dd216e07d885a98330f8c7784bed8e7e2fb20f3c63703cd305e0279238982b086c8784c138e7a3c12608c4d909ae156c232857a981f007c01082dd01ea135a606c62b11bd302e0e485be981307242de86cd07bd301e07080e305ba00d426b4c058a620cec07b4c038d8e0f625fcc65f0b06194a5fbc25705652fce1b883ac97e309ec3054beb8dd62faa5f6c40d249d2fae205873497d3217c43486a697cf09e48b44be586620ae25efc031003a0a425eed0050006003c87d4bdb8dda42ba5ecc81f16f3003c2544b75a2421bf25b8c6ad233e1bfa4adc10511bd24be79c8082923710c48ce47dd85c21f72485c52b06761a6a46fcd7d24e5235629882210e6217aa45dc251247d22ce2ef9136846b12f411a48ad915a2dd43408b78915b1a243418b70915704641b448a987be0bc477948a3a41e1a9a450c1a320a5227e08790f890db0bc430d884f84b20a3a40ec55b0b791fbe3678ff70fbf180401b47b38dae0a7a3d7c45909c213223c4c63b24bd0bee12f8efa85ef186c030828f0cd60bdc17d87618e0a1c6a3aac11701251a6631e82b88d2f14a42dc85ea8c3b04f47cb45378de2194a252c21d08390f3e34b80f50d310f0e3448723112a1fbc427838d0d6a18c2112c23b07d61cfc22641e78d861af43648f1d06620ad20dfcfc1037d04ce3aa87b88257115c28690e50ee601ee7ba84a880f301547a540658232024a00cc62b24d1005e038806f002e04ac03d80eb01ba01cc014801903ce019403c8bdb187e30ec0d9927b10da4b041208133083e) (ReplayFast.packedGroup 6 0x25c611e844e92db1bd45f948338a9a1adc68445ab8b5620cc2488e8a906716ac419859b17a120ce3ff8e8b0dee25b44b8867717d214143a180bd19223504599914706de1b6c6c945ab979216ac3418f6909222e0c5b0853b10663ec27b4cf691f63166c5d94f698ffe2ac43418f6917061b5c37e8b611f13220c29d91e29ed325244a586770a96141429a80a9017a35048a3826b0d4a21a43e982ef06a229ba6a0c6c90bfa17ec6a0857a8b5716ac5e48dd9092236da778c27706f53a662fe85f924c116ae5e48dd90ffe16ac6dbc59b1e6d16ae2a586770a0a04546da86831de216aa6d3c61f1b4e18926dac5250a9132460508d7f22da078c648857b05b6157a2d5cdb71d3216ac6da4db78b5216bc6db4dd99ed212441f385c70d062aac78887f11e2621f47d883ef05c23c541658dd906f53da63ff8f691f121b5c1f385c71f762c841b786fb0d061b5c43e887b1f623c5475682cb06fa1c8c0a483ef0af61b341ec4fbb8dae45b416586fb1f631a0c43e887b10be3ab433985a925953e2636b854b0a6a1bf4441875b1f0b1a0c3524f698dee1d0c5f48d4d1d121a0c1a98f13a3423c425e4c7ff17623ec45e484911ed12f267898bc91ed13c4e37b874317d23da263dc14918f52f2636b86770a96141437e853511061d6c65c8bc90bf2451c7c28b2f1f7645b265cc6890d492dd6788887b1d5a16a46f447ff87ce029c3ff85290d2e17ac07882211e051ce63ff9139155a1ce43ff8b74906720cc7884be98da619dc8944b7587ce13145d286831cc219dc5ba816d16820d4c5f48b231a420fd49554be98cee0f9c0b68b41174a3bac3748be9173e17e432f8cb897d30d4c34184c517d24862730cb970b8e2df25bacba517461a0c1f386d30cee1c6c3a18b7516460dbc788887d11063c5442f875b06f619cc17086a696eb1b5c8b682cb16e9372e1658e609a133c4c2bd47ff8b361ffa428cb250b8e2c823ffd12f0e721ffc68483e710a22f447458b330db619dc2488ed706de188c6c9c26b1f11214689787390ffe342477583e70d0615642ce885117662c947ff84d909b603d407980350066061c16e85990d8e364c3f848518b3a156439c912f1dd613142e38dcb09b2136c79b8b2101e600cc36b836f030e21442cc86f11715372e2ac83e70da6131433b84911dae117c69d86230292372c1b786df1f0a21445e586f1200309741454dcb9f1e2cc2428d2190bee380c43085a710a11f963f288929a1345b468484d91b96136a7ffcf851daf1b247d64d09892219dc0148d7f22da071464880e101ea0b6c26e84710a923b5a3ffd12f07ce1ffc5588d091a9b171c5554d098da619dc800871a997332e432c852b1ffd1ffe89783e70b363422175c3e70faa1ffc211842907de088c1ec81f7059602a41754d4b8d0619bc35787229a131b4c26287430e3619dc79b84d909b63a2c74486d701ea038c295802108e211943418353018e0d9c2bd8d4b1a1205241728d4ca003166c3a14fe386e2105c1ed4fcd85963dfe1b8841707b139b62e58b8c9a3309dc6c547399a321ce46b6cba10b9a285268cd1390e7231966fe8ba08e7339b439c8fe2925b00dc1bb87ee8e731ce42ad8abb125a31945e1827d1efe39141c0492da25e285455d892d09223462496c739169a0d4c8978a15125a34662e78b8c925b156c2bd814912c235b405384d10cee24b45e68fcd006e015c68c85069ffb1d049164d97a2da10146cb4fe39f623f8c7fdcabb17862f3c7f9c27d1f4f1b5c7d34fe39cda44bc6b68f61014e13442ad84910af6052433b8961179e1b5c7e6803700ae48dc28385f90a6a2f2437d868910653f3624886770bfa3e3a632cabb179a2f0c5a6873d18ca09f41a98d6707de423c5974e6d9cda3ec27e0c46509b524b649b892c9f63166c5e64d8f8e7a363a496c73d0dc63194399841922391ce61f187390e7e24b27d7c6d70db62cda7d6c4910af619dc01486cb0bfa11cc76884dd026e03cc28f8ed7039d3e3e311826b196539b67368f8e9f4f3c4475c887d0d6a1f927c7cabb178609f41c081491efe3e1e23b845e9eff09f48d5929b0d624ada736cbb11efe3da433b8e6d09ba00d401084730516451a736c6770daa48b439f8bcf0dae124407a80e30a3e3244283916d165e3e14364857b1cda015c0614f8586de19dc8a3826b1f0d3dfe5d88f6915762d341a98677092234642838f7f015214ac26e84730c4609ac37f82ef0fa621f27bfc4910cee2ec437b86d50a0e3e1426e84730c4617247bf8f1914293e1624886770dee1b5407a80e319223dfc8a386c90bf22f242e486d91cda28527bfc0a915762d341a9826b00b20bbc92487d50e861f9c6818d8b165d32ce65986fe9ef72ec47b4c5c717193d1e1f7875889432aec5e1827d1e8e1bf40a4887d0af6213478a847709413d865c685cf14293d1e5e68d4d15f53cfe13e827b145d3cde5d985c7171d3ca61e2844c9e2f1bcc30086ce9e1709f413d8a349e0b2ecc2e48a169df72b942e38af09df30bec1ec4e7f8d921b1473f4ef183c64b3276cc4930a0d3b5e0538d3b006e119428381e30af53b461ef83db06720b72746c9e90b922bc2745cb910b8e2ed2744cb3d0b8e2d1a741cb890b8e2eb2740c27d1459352e2bd81490dfa352c43e4e7f855e1972736c3e70af605240f186fd07be21f41b692a29cc3))))) (q (q (q (ReplayFast.packedGroup 6 0x41fc0e483e700462fa439f86771f1224b4014848d016e10cc0e48dd707ce008c5f4873f0cee3e240e4892d0052123405b875d8eba1bfc43e8f150b8a29bc7788ab08ebb0dbc394c5c5164910ce2d58ba31a1a2ba205bcc891e3205fc1e44029839219dc0118029039224b433b80b70c3e18942fe828a816f072449681c107ce2fa433b86690c5a0a2c575803506ee095c20c87291a7e33fc05b84b52349008e84484331dfa0f9c842867717d216ac3ae8561247617042a484d1125241cc0118623087245740f949298cee02f463f475d8b562bbc33b83e70866421449690730c46123401183ef0eba19dc1f38433210a24b4839862321121234310866917d224b401184390812101c1f786f10cee3e241f390850b5624a488a9043096a0f7c17d8eb3174910ce0e485ab15de19dc84481c9125a357421980a30c3e123467e916d0c420f9c5758f25080e0fbc3ae85ab20d21bc432c8655096a1a72496c677004202f424a8d3e886710cc6ae8aed039216ac334892d1daf375c574492d839216ac4968aefa0fe2e8a496cd5d07ce028c2468ed70de2071449685ab03922bbc6e98dfd0b8a1a0c5378ab11bdf0d447894aef95de343637f887d1e2a2c8c1b78d4106f531561a882e895df1b342c083b495db19dc1f3862315d73ee4145837707b10f0e36f83c288670fbc0e485ab0866375c5758aed19162bba219c3ef0866072483f875d9ba6322c6fe47398eba15c2219cd0d17d2422421b843908660f5439c848d014619a43788d5d038a24b430d85ab1252415c125867703a23eec27c8f1f1a823152679c36f0db60e3262acdf31bde33cc639803b18a93eee28181e3182e3eea39cc6970e7134366868d5d838a07040e480a30bfa17ec76e8d5d20ad34368448405080e07040e480a30cee188c1458f25004e00d469f80b701ee3fac33484b51a193fae33b8db51fd613fa844c74317d1421636585fd1da141a68348ba5173e1a3c5d0507f8b8a2eca6a0caad04ee29a2011c3e707b60f7401183771a812c1636c8b04a0db0d3c21150698fe22e92812c5c5168d3eee2d18581036d36a633b8da918153e2605080a701b603a48ee4f19882e1bbc76b8bf28047028c01190708d6f1adc7ce4cfd99fa350276bc07305f6353682183d885b7009c13482db01ed24b63698dd9125a3b74039807501da1a7432e4d41a0d2415a65ac6f922be220a47ec0a3005a3b42447c11f1e311efe1948389031a04143df402981ba03bc014854909fd16ae2cd888f092e123c2d588fd0ab21bb46ec8c6b91f623dc82b48fd8b56223c2488d40911f223c7dd85ab11fa3bea47fc5f70d0219c247ec88f1a9a0f9c47f8ed711f923fe96681590b3a1bb42ac86770a96141405b854901e6179c2908cb491fb19dc8a38559111e1bb46ec8d3b0515223e2d583e718d6156c8f7912f039215ec2e985c102b205842cd85851bb2350476884d1208623fc44788fc98d7166c2d58c6b1a832bf45728afb15fe2b6c3418f891e2131ae2ac857b0cee350430f914702c231ac1bb828a9a8315642bd8161204a008c6a04c6b8ab21b4c63586ce9a8315642bd816102b217f42fd8d411dba03ac6aec5eb1ab941a607682dc9e5f0f9c6db83db1793084c0f8491387b2113c1978f2e8b5741a45e48497091e16ac1f3859d0ab21bb46ec891320ae028c82c840b20e1244e37686d301de244c39f840b17b61c6c30b906ca0e30f6c1ee80a5208541be05180a507b941b607692830d3541a620f8bc9092e123c24883e70b56167482c85590dda376482b80dd01d6473c123857903ed416606d80e5048e476282bc3e7208600dc82ac1c51da1410e1bb8379006d410604f918ea07b17f41344f298dda0f9c39f840b1e5207741ee80a51f5940be1ee83db014a1b1c7d650258cee17ec6a080a11a7d34c677584d91a621662802cc191d8d36de0f881f50222091a69fcd3f0a0935361f38371082e0f646a682dd0bfa396a6a6c41706e20f64644833b0b0e340a5e4c5ab1f762f22646c35308452f265e483e70b5635342ac857b029205842c38c89191a36da7ffc32f05b935365e483e70b561b4c2ac857b1f6205240b08c8d0af605243698fb11a9a34d479b4d4d87de102c428836f06fa3c543fe8e8908460d4c6a68ab0991b2f242d5867717d21cfc39e8abd12d6259c5988b4f06a635041b7914706fa09ac3f487d70eb60bbc75380a919192f262d58bc91f77177c8974fad8e7e102c78183dd1f1f0cec39a4bc987ce16ac2ac8f8f0b0e32245e44f8f8ab216ac1f386d31f622f2600b8bc90af605840a483e70cee3e3c7d68d4101421412644c371082e1bbc77c83b4979315ec0a48bc9191221427d8c3711a06105c3778f6987b23bfc3674f3582a63cd41174ec78e7e102c39b4e8b8b8e2ec25e4c36f10a116ae1f385ab0ab644bc0e485c10a523a2c2cd857b0b0a05246ec8ed106da0dc45e48bd119122cca447c4d1006e03b47888f0310f60fbc4474bc98b5644bc2ad81c90b8214a41f38e8b0b362f22745c4911b27119426b4bc98ba615ec2c281491bb23b441b6837117922f3459886830dbe1c84684cf0906f92f2636b8f9c8fff1a0c96545ab8ffe16ac6848e8b0b56166c2e98bc91b26324c5d94d9397921ffc2d58d091b25376636983770bfa1b3a6c9cdd91b6d3426763854a992317dc34791712371) (ReplayFast.packedGroup 6 0x2e722b8c3f50d0636ba174c5710e060ba45c68e8b0da20f9c0e4893b0dce44e42b0859f0bba178481a8eff06f22df2174c57115f61c0c6df8b2f06de2aec13e82e91bfa2e842d089c506f61fa43e38a7716d20d4403f82c885d31c0c6df857115f62aec0e48efd07ce2cbc1b7827d12c2259489c923b0bc203dc1bd84070fd20f743eb82cb05d20d4453b47038ae242246fe859b174115c62b88dbf0e06389a2b8c7030ae22ac42e2859b155915c62b887030b362ed48478dd30b8a1a0c574827d2125392e13e8e4aa11f17145a04bb595e22d1c5da827d0d06423a77cc3711df22fca2b8c7030da215c4713c59b1c4e425655885c51559389e84a85c515d2389c591509595e2389c5925093914629a2847ca6f11470d54451875e9b53214c426880310d2108c6d486a6a0cf0dbc8334dd39ba62e92845cc91175d41561f3803120a902f605e81f68e071b441f381c90dce00a481991390ac23bfc2e985dd0bc240d41b6837106f21c0c26290890e8248b42cf8b7d1dfa13d407b81f5080e05241ee82cb223e218442387e7112e0df45648c1915fd422689c83e70da215840e486e71dfe0de41b880290bc240cc7dd80e10b3e166c8424ef583920f9c2688ef52085421612385aa9a4f0dbc6934dbb84fa36ea839c54d1ca93a0613d8e809f0747dc5f84b7d89ae00842cd8b7c9e631a0c3908f830ebd36ee6dd8a908e4f41a479887268c1b11dc3064f0998623c246c54f0387ce07c46db80f104263c0a834c5f10ce140be13d8e6c8fb31f643af4effa3963b423ecc7d910a53bd60ad80bd03e93ac669d848b208539b66c58e49a3ee1d7a713c36f1c0709f45f4d2b70ebd2e46701842291ef045c0fb46e18bee1b84340829d0c6116ae0f881f3077b015c0b440b7867e492a011cbe903920ef401188f7016e16ac89c802307ce072484286d30dce167c2b085dd0d9e17041bc8b909c071d6c4004bf98bf22fe26fdc33b17b537a61aa8b709b5319fc1f78c129b4f13147584a5586a60d4452a4d4b8a5213626a0c3510d4d33f62b186ce99d71a0c7894b7596ea33aa5f4c3bd0b563b5a5c8c4d700422df60b48d5c92970d54516494980b607d241ac6831a411f9617d86dd87320f62354c3df22ca0f6a219c3530d4d0ef61de80230e7a16ac21945718e7a0f9c1b8841719123dfc6b38c131dfe164469e443397d200a457543bd804616ac2b8874117d225142d58023086615c43a08be90d52250c6df8aeb2272174c36e86e50e1a0ef43f285cb106a2aaa3f2cb231a820dbc3f28c18906b2df45908a65135a0dbc60c8277029a482c44946dd95d620d42e58b9f16461b742fb8de91c060dbc44984c510ea15342e046a98046197c2b8874117d236fc2d58aeb2272174c4a188350b962ab45cf8a6906a21aa241acaab17162c845328de906de09dc3f245718b5620d42b88945974a172c5c84571906a10cc1f39085004616ac57591390ba625142e58aab167a0d4c9568571164125162e983e70b562bac8428aad16820d4c956857116451aa63418de91c06225c27186a8928739b45d04835804610cc2d58cfd128620d46d485d30e0602de05b870517d102de33b83e71b4e12547c480b6906b17145f4894b125a374c4a480b70d0620d24a1ccfd07ce10cc2d58943128a2ab45a08ba506a61a0c6a58da90ba637ec1b892ad164537ee3418ef50d4d352e01183e70b5624b405b865f1a820d8c83983cf1bf533f601183e7086616ac5d08abb179e2d346fe83531b52174c67e92ad165d33f684285718ac2389a219c0230b560724219874117d22baa219c1c90b562bac01183e70cee07244968be90146352c2e28dfd1ba62ac44a48b470d060d4c21988350c3e1884246826b19fa15c482183d9164a0fbc847483595622d1c1a9865f0e0e0d8c1e78e488ae3028c0e4892d129210cc5588b4706a62fa43828571106a1d6c35345718dd20dc40e48949125a19dc0518e270a9a187c3108477091a15c482b814d04ae26dc1dd8f1a9a970f9c2d58aad17422d045d283530d061a9c4338ead1a422c8c1b88d4b1deb21a4433885f1d5a1c8439386af22e1352e1b885ab17420f9c5d2868303922e5c2d486a710d2219c42f8ead0ce645bc6a544538e22114a14fcae90b962b92011c0230b560a7c7b74c198d061b7c3904aed912a21fc754493b881640ba14fd06915da072477a8d7f00460f9c2e58b8d12762c8460c86db22722e442e9829ea0d32bb40e48ef50b560f9c4a28ba1183244e45d28feb8ba6324a7ddc41d1e053eb62b086ce9deb3bd401185ab1edf2e8c2e58b8e9e3314a426b4ef595da07244598aed004644e42e98ef4853f1a0c14f4ef587ce072478c85cb171a2aac5c88b3d0d060d4c96592ad11323bd45904f198b560f9c5d28aad17422d04341835325964ab444c8b231deb200c1b891430845306660c8fac9d6705fc6444e61849e1d2c3e682ce9bab09647ff4da58dda3b1a6aec1f103ea04440634d0d82fe3dba4b6c40512d931fe00f803509352bb601185ab15d73754730475d8da63692219c5fd0bf6415a014c5df2271008e0118029116610cc6eb8433004600a43ae88b320fd1d762198023005222cc1f38fe30eb910ce011802907ce3f8c21940b787ce421433b861f0c42123477a905680530f9c0118be90e7e19dc7c481c9125a00a424680b70866)) (q (ReplayFast.packedGroup 6 0x32fa115c2791145089e1f3841b03820f6a0d5c4832411064e20c8f8f07b1008e0b7802312ae25641748bc507ce064c11386cd06da0dc457b8b2b0db63e740a4857b04562e242e38bad039206ac0f881f5047a473a115c6cd1d61089e0c986d502de008c5e182e9178a255c4ac905504562eb42e38b89044e2f1c2ac8d3b16ea1f7c5e0422782de008c57b81930daa2adc1748bc507ce15646448daf16562d2c36d836f044d064e0b7802312ae25641748bc50fb22e745e385cb0b8a1b5c5c48bad0392064c366836d0b822bdc77a91fd1381064e0b78023173a17145d687d90812064a115c40905d5089e1a98f9d1d520524684416f85d205bc1b8822715f62f3455d8d99165d089e13f822708fa2a341158afe844f089c13fc47d05b617c40b7837106da389c54b86db172d089e0b7802908fa0b6c1b8837706da1b3417482270b3a1c9477d857b1a76122c635422795921b6c57888f911ea2a342f88ad30dfa21f4441888710be21d43ad88030b5a154c2aa866f223e0d4c75386850d0e0b342ce89650852042c4ce827f044e3d1223ec2e902de2bf416d8abd06e22cc423e8bd10dbe1284174816f06e22cc4366836d0be20b6c57e8abd08fa2f4413e8e55112a1c9a23ec2e902de2bf455e827d12ce25ac16d837906ee0db436680291e6e34ec01b848b0af6052424242db85b605bc1b887d508fa17c443f827d1abe1ca63948b2290ff2ab454b8dfb156111f63ea82db0fb205bc1b886cd039244b42e085d3098a0f9c23e827d1abe324c599447d952e11f455f47d595d2375c16d816f0fb22bfc3668feb22591c961b88f288b4f352c698447d9d5221f443d885f1d5a447c6e58724835711f40d544859c920dfa23ec3e70b3a41641b8837906ee1b3489781c90b8200a42f08f031f76058407680e1006e091c26880c703e505be174802307ce05bc23e86d5090a169c5e685591b5e3fea2d3c16f1e7e169c2f88dfc8c1b1b6c1b78b968b4f0ba455e847d090a102436a816f07ce15646d78bd10b4e2cc436f84a08b4f156455e827d22da0b2c53c860d0faa3152250c27d176617c41b784a11126169c60c44a18be2419a242c47d02de0ba40118485179a156425086d70db62f3c6448b2e890b121423e82eb02de1b541f388fd0ab22ed436b887f156223a45cb836f152e171c5558d3b16ea35d455c4b978ab22e5a5dac47d0ab212140b7887f157e322454b86db06de2e5e7028e451f3921fe24285f11c4e05ba242c16f05d22af413e896708fa0bac36a905507ce23f42ac860d1e6e218444a8d3b090a2f446488bcb0fbf1bc4367856f8bfe1f7a242c2e908fa05bc55e827d191239b459842eba25e177c175447d82de11f455d827d05b61f647d38bce88fb11f42f882db02de121436b878114d217142b7448588fa1f646e9447d881205bc16d87d908fa12146e9456f972e2ac413e856e890b17c436b87811e7e15bc534447d8fb2064a175c6d507ce156c0e48eff0dea1f9a0b7c16f15f509ce0e483da82df2a3473f816f04571b5c5da41939a3e1f9a0b7cafb07ce3acc36a855902de36bc57f416f9d66167473f8a8d15a623d447c8aff133a322456486db1d5221f44418885110e21fc426875b0f32200c56d835304563a9c353868712ca488423e848505d6144413984bf029205bc0c94eb38fb22bfa745c48b0af539fe1748afc9bb717c46ed4e4f90aa182a725c31f021a3caa713c27d1bfb393c75c4c898daa322268fd05507ce07242b0913907b63b442e085e10bba104c00f8027006a135c68f91a49aeb45ec78b90568fcf0f9c0e48d752271183642487e707060dec0a486b50c1a15ea6d7c40b0dda3da45ed48939126225483988749b43105c3778ef89aeb17843544c8987ce32242ac85871f6110261f388fd08112fa60c483c685b70ba401182db17891c9e89685d318310b6e17487d91b5e2f445e68abd15fa0b6c13e83711b422cc216dc2db05d236bc83f82e912d637f216dc2e91b5e41fc1748b4f0fb241545e685f115fa2af44b58bd11b5e0f9c0e48be907b60f7c7798ed116620fbc20a82cb05f6007c13385cb171e347c16d84cf0b82302c2e9852d0a621c9c73f8d749bfb0f9c204c1c907be3bcc76882fb07ce07241ef8267006a0f6c20491390ac217742e082db1dfa135a6aec6830ce106ae0e487d907ce1b341b88379225a170481985dd0bc23eec07680e1210a3bd426b80211aba031c0d581f29b5f0ba45d14be984fa36341b786df1e121f8c35c85d30a9a44b23ecc7d900462e7401489608fb31f640148be90b8a2ac25f4c7d91c4e00a46fe8dd704fa15bc3588be892273ea429f47d99c4e2e8455685f10fb22ba4489827d23f22c8a3eccba1155a389c1f38b4115d209f46d78b231efe0b2c3ec8ea29c4f00a41748aee9bf7153c5be45378d9614da6efc8050edd2156421885492271bb476385e708161cfc1f3893b03820714051916d21060dc47598dfb05ba03dc00f823d02d2244c0fb4daf8be247e2684c87f05d51f5e3eb86fe8f6b0c6c3da4bb59c9625925bec6db1bbd259637c87d79d6e1d7a381c97101ed0ba617480230e061f5c174802312c11f5e01182e907ce1f5c6df8b2b1786072449d8bc715ee1b7c341836f2272167c2e989c10e42053468449618b8a2eb2433d20110cd1f5e01182e921122eb42e287038b36) (q (ReplayFast.packedGroup 6 0x30ac5fc867f0d5621a478a8ced06c619e497782f106023dfc1df51cba3962694369899106a223144cb51cb86aa264267fc6790c4133b6461899d1322267c1b78ef1132e19e469c4bf997f2363a260c53b0d590e361c6865f0ab2168a1c6c65f138e26442fc91cb0dfe221c401887d1e2a1b4c37586cf06da0e344d684c119fe26944ce8ced23ba09ac84489b2a3bb3bc4214899706fa088c0a4916b130933fe77389971de22672260c6d323b90e362fc86d30dd61b3c1b6865f138e264437f887b0fda220c3ad881b135614ec5b88de90d4a269433f873f17da1cd44cf83ef081e1b6c925838d19fe0b0425184c0a3bb0d441aa89971dce26928e5c9ab0cf219dc4cb89ad1f630d4429d8b709a3f347c01b4e798a623ec270ac6ed0bd21cda6f6c21b1cf131de6f692a918ed37b66f682c1057e37e26f6cded05863852843c709210d472603381050636408a8e3c5812495009e01a802d004e007c1f38d4c9f9f45fc1618fcea3831b5438d4f35824e07f479a40c788b2132c9318488809f013c0634fe98a623fa28ddc5cf184146e633b8624827704dc09d85bc981b146c60651b781f602128d7c3cf0d3614c439b4a4394fa290c13e8a34960309dc13c8b00a353480c07b517f807e45fa8d3c03f01051ef616087bca34b0ae415a839f1e39467e0188162a33b00ec055518f87d607ca8c3c5290b72494a6abcd5b097a355a8c2c25f0c7a0ad27e7cfcf06b5460e37b866a9e830c7c7a0517f858602028b8c03b010545a606f80f30a89459628f8d92a2bf13142dd5149803a45228aad00b22da0f123e5c24f05c21f2a8a4c0330939451e0c58cd69e57027418d82e11e55450e4068778a283046c049513f8bf2197c310513984be0cdc1594db79b6e08440f8511d801e005414a4c8399060d549554f1988ca3c621c8c06900d60e42242c3e30b7a17042948465090a41c20b4c7d902d144062ff84b30cb13c4e36c868f0e4111ce36485bd0b8211cc78c4e4b8d0609fc3af4d058a76120c65cc6a5241e18223e7c20d0a1e4402318c50f041a392a2fbc3b704761122271c6830dae17dc78887f10f663c4c6f7887d110608341aa834b06ae217c422875b226a4864338862f0c6232e428a806d08ba0a743c28255104a34142d884e30991095612a87cf059d426e086850f1e55211e2f88843108e426c3054cc3998619ba88bc0611c4d43d62ef90f4a22b18ac737495b863a256a886c2d700453d9610780a3023e3d92884c1e3039d3f960338fe491830294050830d1181440e3218ec2a1f7082c21350f9814a0cdc07b50f18a26117425450e3825207ec0de50cd827a226a864c20b02f1430661b910b10dd306608d8c18a17f041404250bb83921b341ed50af87ce0f6a855c14f1e0d429e25d8e90a14b06340c58c6ca1431b2c36183b0a13741a413582cb061d424e13d8e4ea11f19e4498862289e3010c2784c598a1a316223cc18b08f1384e06090f29bef37dc7094c878cf6321a844c677228d308607f8c20987f03f461f4ef38cf23bca842c06b25753f2e1968fcaa10701ac9644f5d80d23d7283fc1ff220541ce08a90cc9ee701a49794bf98dca2fe2153c62b23863dcc1535067897e010404147bd8f7a1da404080070549415e0c78c59097a3b840ba8013000a43ea82ac09b257940d61af835d01ed40ce02f8ef702c9408637586950e693fee1aa8cb49fd7017c24d4fbb82963e72267c4cf0b753ec619a91b28823104420780f6993302d464c4fa78142029c2824f8f8146029c2e04f47a2c6432c27f4f4583060ec268fcc6b1a3d3cbe366914a818f043c0634f298bf6123c30f4f1b9da607da78bc6cb0d860eba784c79d0ec93c0e32686ce9dff16ec2e090f7043603da77ecb5d0b962d5a6bad0431ae905768f9815d20b135d62af8d75006d3bce2fe82870c413b7609d81f4992b038464a4eb7838e05540fa4d29806e07148384cfd8dea33f2662cf471a19317e10986a8984f331462f8d29184d39362ac8e4c9d67123c2ae857a99571bc46554eb1814602941ef4e7f8e2607da031c15b00c5389e0538e269cf308841ed4e5d98d639522a9c1c70aa539562b092268b7f40d42df4c47808e311a724c217027a061a722c031222d389e232803685a319b4168496b82fe25ac8a58dfd867a0ad26fdc52d096d375e36f91489b97134427f4d998ad2071c6cc8daf9e3217026ccc5bb0b7a135c0e38edc8387070c2de4d7582b20f9c0e2814703e2067c7974d4b8de631ac3674c73807a020a474c8e918e64a346f34d3184ee0b125dacbb51ce916162be858504b9347e37a8caa98d70dcc6354d0980b6408265fc3970d9d323e2c68c898b021b3a5cbc0e101c61a82474cb9711d131ae1ba80369833148c2a14bdd867e0ad25e7c06b26011c9e3938db6976b39e438f8e5c972f0b0c15e8c7c960b32947238af18582388a55cc6f50aca0dd4367496b8dea3c6a4b3c0c10a05255e37a86cd075923f61aa8a3e91d3383c9468c8e912b01b45ee489380be05a243fc18522991f6609c813b0d9d1f5607180f3048d1c9e10a81f08e4b158c23a46fd8e1639922aac0b503e5154e2b485bc89431bec7888b04890b101c850447da25a302c2b384d688372b2c20cc5f124390dde1658376881307242e04377898a19d2175c5f10cdd0ba613e82db99da1ad4727427f909a) (ReplayFast.packedGroup 6 0x3c7c0478cdb003e115c15a8627090205da98bc00b02e54c56104806907123e4c7bb874d1f2200441544f93801600347c95313813a09440b59275199e0b047b58c00a623339c07085110a3a33847678ce2a61f1e0c3dd8385220d4c360fe81ff261333241d28cd88b2f0484670850d0a1e165c66e52eb8232300408e8ccd0242338407c80e125d63344984930705694c2e79c8fc8a61303e408c8c010242338408e8ccd25d63344070930b19ba4c2415a530b823a333408c8c010242338407c9056a61303e408c8c010242338408e8ccd25d64b8c668530797c614342878cdd0b2a338a975c09d031e07f419182bf25e2222c97583850a1e144466b8cd919c6339c2178c28a60b06240c79303830e3322856c31b05c20b3a81dc20b040e08046648ccb199a40ec8568c00a6034b2475292ff8c7a339297ec01105494be69278cd480df01bc08c80f6a5ef07fc18f881ea5eb02741928f76a01f0c741918cd5201e334a979c2bf25df335c1ce8cd0a2fb3fdc8be52ed80e62f8c8bf8081199e00e412b8041006e3fdc66d52e999ae0e74664524fa49e335a79dcf3b0465461618c831b063a0c846698cd1230a339a972c4b919b6015487bd2b7012142b69698cd5021a0b0c01f80850ec6203c6b58ce70a5643c466f4d6b8d46335234cc1172332300496982c3007e4b52156c2ad04c2097c12b830d07ca0f64856825f04ae0f9418a867b04c23ba418682ad055e00d4018807303ee073c34c8ce1024235ac87b91a88d33097c1f28257062a19e433d82df19a6189c125850d0d32339c19392e509722fe466d469984be095c18682af0d323392973c42f19ad4b9616792a70f994b8e5f1826304c24a3a970c6a319c14b7e0328cd4a5bb110466b52d9803a3b4a96ac10701094b4e25e84b91802412c66d52d1873a335a967c51b095d4b365fb8ccea59744e4964c39919ad4b0e04e92fea583334c95ec3d519954aee2c38cc8a09b0af41608ccf18021a8c8268ce0a56f06d466b52b5821a0cac16092b3897a30328b2c4ed22c94ac62dc8eeaa55f33242cbc59719c54ab60ce8cd6a5570b0c66752a79eea12ba94fc1a519ad06769538ccd208a067409e929f19963354103820519c63364218891b18524664954c6a319cd4a9e0fd8ccb034a392294fce49199607ec1028ccd18a2336294ec0932537068466b52958c56115c28d84b0a3cb18e48f2529187da02d40fb528f8b1215fc36745958b1e165478e528d9d522cd2943cc6b229535669438d5909ce3382943c4eb09c2337a942c7731ec611e2941d1d523a20c5293fc3c9229549f679e8f7324f7004c25452799c02388c15f8ca4952f2b2454b827d165549ce4c88a570452275a934c1b52281499608d8fd4a4c728e45128a58a4ab04bc3b7879b037532c625e84b91961493e08c924d836a024a6a9c5591aa53e9e33b8fa6a4930284051918e9f4f12447d345bf81d2039405380a30b7d491e05080a50e221c4c18a4ebd8cf63af291fcf7521e13e2633b8f889d630dc47585239814a028c1b88ee89c23029405184171c2148de0ea822ea45f15e424f522981463842906c0a501464832913c0a501460f941ee520d87c60f72809d013189936c633b8db0a4171a0c6f752038cee187a498c4911262422276cc0b907ca19ec18a831705b2048476c80368e070fb438152018a0e140c23b84c522c147fe1f291ff05b235328ffc037039a41c2642c679092e3212830c31502260312794c5fd050e42225ffc6d30cf244cc1f2849101824b1c709851f17fe34fc68b855d1e521c143348549023e048437881f30626413e1eb86ce97ff124496380c107ca44bc0e4904f03e52ff62ef906097c32f845ff84bd17f91956801865484a70934129837aa3fb19ac5fa5091947e2bdc13c8a8c9e7f0184848849e9ca33cfc7288ab6a3f31ad41bd51f7839235fa381d0350e05405e80b90f0a3c713bc08a851f0a89478618e82a4a3bb005415251cb901e201a83dc4f92221401608090f109ca234a7d0c209084d3a4608e83169d1f041c8334dff84b2445a6dfca17029e2e8a4cbc6f3076922be107900686030854107900482df27140b7899f060227044c8902f1339211e1a188468dfb1b5475e416f860227044c888af138a0c044e0816f0be21d7c425883b082e1bf47bf82cb0ce219fc6098bed07911bf60b783e507c6265c4d283c906a636a20b7c16f0602270437e89c70da21cf44c8899d0e362714817899f138226444ce827b07ca36fc4cb828d06c626941a98df2985709e43af46fd933a0c044e08c2b05b505be18089c10dfa19ec4cb89c5133a380c37e867b0e321c54388830113821bac1b6836f133e05bc6b38fe31efe064c60a91cd05b933b626384db1d1d319e16c8ee88dfb319c4e386fd08ee0c044e0922f1389319e37e89ad1356150429d8ced00c2267418089c11856319a676c3010dfa2fe44d68541135614ec18089c1133a30ac1488c679c0e1c2c6ff4c2b84f626425fcc01f20f51bf618089c117f226b44d58541090614ec37e8e9097f30c044e089ad13561504241853b0cd63a42457c27b13390e3613d82da8603005c4578301071a17e433b861f092226cc9778495091a1b4c37585c5136e158445986cf04ba319a355c2971f410c064d689ab0a76472c1808b71138d0c068e589ad135614ec2a0838d1cae)))) (q (q (ReplayFast.packedGroup 6 0x332a075c7e119c203ac287864d99c621e421dc58319b903ae0758c01256e03ac86f8c00861701f466887e119c205f4194931485371f84670817d00fa334404d80cf1996085c10c8cc9262a3362075c0eb199a1f84670817d00fa334414d809b0006002c66582170432332466c818f125e439a14dcce510f2337414d8ce70c760a867b88cd685371f84670817d10f2337403e8cd100d607e48ee832b1eee1d9c04180051e7a1daa075c7e119c205f4075807d19a207e43aa8211041e084c6008cc91996462466c809b06520e248048f5d0582335c8ee8cd51866339a0bec107021610ea075c62701d630043aa8ccd10f233743f08ce100fa334407980df096e458c010846308da337c2808f4b013e468c0c4817d1992420c66c82190442332c2e18ce30b662d52075c62710f233743f08ce100fa334403581f901e603ac25b916308aa118c66f8cdb013e468c0208f771016122466b8ce50c0a0c2a075c07d19a20ca4150829b19b219343bf80ea90f301f466888791992087466c832903f2085c665809b0fc233841088ccd0216087c671806b238e300425e850d204620247bb8f7501e603c48b985daa38f21e466481a321bd45d625c909ca2e712bc624871d0c4e1a7c67350df81be024a43cc7e119c221e4666850d0216415c60080df249a335a43cc7e119c2143403e8cd10eaa083c1098c011996336408388789ef314647bc8cdca16306840494fe1a4d2335a7e5cee102e93de628e851519ce337c23587888fc303cc06f85488fbb0bc486f477f9e7202223b5c58b19911936109821d199a063c6644641a1621372240c109020a10ee666875518010606082917e81d7084c10e8219199a3de4664407d890201f460092d1087501f624080f117c601f48ee8ce719ae0e7415c864d238d01f6075848104223334081821d19b201f406f80f101021d8c3b587c90fc2060415991390496095c6698ccf0fba30e47f08cd483034b4424040eb890203c407580e517c600fc0208ccf19b6095c15a82b30de60e8c0c0917c89031dfc06f8ce50c8212027a8d2c919b1120621d8f5119ce332406f80f11f963374240862722e93f2e078888ba5c6190c15a477f9ea2339c6648c0123ba222c3bf4f51a66a037c00f808f22e6222c664477f999a084c66c821519c6083c66580f122e60acc99a838519ce3d4428e832d0f2a1dfc3dd81051f9545ce6668213041e098412f83e091174c1c600818f267a222c01f932d199d222e0c7807d1116040c0fc91730102002c8e95173a3ba019c03e81f90206222c7ec8f5519960cb410c8cd8887703c415980df22e501f606f80f108763324965807d26620acc00f929b1e954cc621d92e8a59710ec66480df01e206249988c011e96007c96882b288774b2c21d8c01266201f2965c0df01e20acc00f92cb03123d2c6009331a3ba4c1e9998ce6a59703c4159801f01be023c03e443b8876189c06f8ce50c7a190c6738cdd090219060c480928903146c06f90eb19b60e143aa8ccd01e21904670809309023364998810919ae33541db90c68c83146c22b810b09724cc42558cd9102a08641108ee123124324671443b81be03c48ba41778a36339a03ec1f901e2300403e91c5056a475415c8ccf2666334c1c282c325e6339c04e832719aa332466b81770732431c21d8ce1199a4c1c083820f23123d7203ecce51802019c0fc80df01e2189c31e86430c82339c66e851b00fa332410e8217042233646658ccd065a026c08190fd0efa336c7be92cb056644e41258cd318720b7c1a8836519a94b2e07580e517c60abc97983a3030245f4667407d99ca18f4673864319ba146c600807d1802037c07882b304ae333c1618cd506d205de6008cd705863354220842f0876333203eccdd19ce189c0fc838502ee1e5c40c84af096201f400780131eba0cb419392cb19b14cd607892ff05694cce9998ce4a3bb477499a8ccca3bb33940788be3031e332466b91dd19a20e7415c82b30c82160478e51dda67a063c664858b19ba040c0fc8067043a336419682171996026c7bb8f911eea4cfc62484b100fe477299fc62b266d4cd6108933519914cf628d851d2677337499cc58319c54cde2c58cdc9f973f2c66a5335831e333466b80f301be03c47668cd50d463ad62a48ce091170e1489c8cd3064e027407882b304ae333c00f82b901be023c600888b19ca146c3218cdc88773394600810319b207e406f80f100ce2f8c99a838517ee0acc89c82b919ae333c00f803504c6098466986270c86190431e82c30d9e33746738cd50a364bd487e876719b6469c25e8ce10ae6431c21d849b08863ad41b2533599ca30040818cd901e22f8c9998ce7065a4cc466e8643056a47546698595013a338c28e8c78a66703cc078863d0d354cc60fc832d0a363dcc63c809d265f003c66984b10c4e4752996cce51802040c078825724ba471466e86270c7a339c28d90fd2302336a7bccf7919953f3e6008cd908420c7c0818bf7199e3f3c16f82e119a6097c16e532ba2fe333a994d139013a334a993c2f106c91dfe097809b03f203c43bf5325870a0aca991c1071fc94bae1938ce70636335497f92eaa5974b2c6695321863e0cb466a8ce702421494801531f8c4e3fb298ed13919a54c6e19891d105724bcc66753198a1611642654481867a046c3aa8ccd03fa) (ReplayFast.packedGroup 6 0x14c7a841418066050425b4f51a13e048466c900307123342760c6a3212e339a43cc3d519a505060a0838500d633240678125003a00c407a80e30a1214b429385210576338c66f8ce119a2082c04f817d0712336466b8f3d03123d2c48d8c01031e33320a0c06b1992033c09281410a1214b4293852119c6337c670820b013e05f43a64141803a3d4467081411d8230020a0c14119aa3d4467080330aca12dc0358cc9024a160c671820b02f23b8443c818f199a46642a448798902189c0358cc9019e2f8c3de8cd10ca2193c0a18ce71996147482a41419ea23384012802b00a60504090886510f24c427a8d33902fa00cc25b86270aca01ac66480cf024a2f8c105850f0e9a026c7c98ccb19a2050c3284c4da20633923c9c7930109204e1608f9b0f27001c151414180d63324092803302820cc4199832f19a2336466984b70c4e48f4320c793117505060358cc9019e049401980250056014c5f180f700de03e408e8c01199a063c0fe8f5d0136332c0a181451122339204ac0cf024a00c43a68385056d01ae04a806b19ce0cec09e8341028101ae04a806b19aa04f4199832f028304fc1f0406b80d6334466b813f028200c41ce8c5b056d01ae82684810b0e338c28e864100d604f4665809b019e3ddc7ba87831e66162c66e862b25120062320c13d0c3b332c1039012812b4cdc4098ce70c8200ac0128053012a03dc07c861d19a204f4665809b019e18ac28d8c4d199a07ec88d928a989b03e43aa919925a630346004641812a050409f803317c63394320889119b91906015802500a6025407b80f91ea2336430e8cd100d604f4665809b019e0494019881319ce18ac826851b19aa01bc62181211802333467081fb204622343d0864119bd204e09f8141012a2f8c67291e50d35025604a8f5119b2014c0be8ce1189a3004082810319aa333421a8812989b05f47f08ce0833b434c66b40959ea2336404a8cd70736067204ac50901c63d4466c861d19a201ac09e8ccb0136033c00e90230f063ddc3d08f331eea403c6738c4d0a4e147c66e8ce10c56025400a8019209a33549738368812b038c42e80951801313609e8ccb0136033c284861d19a201ac81187a1024a337c62690138b0e338a807c1250a6214ac6718c4d19bd3f46012802b00a603e40be80f70a4a33827a8c13d07de04fc01883e11e0749b416e461da5a21872328c6490ca21b3a62dcbe30de21b3c454c63719c9187601882b2819f033c18c80310566033c30e8ce7065a3d423d1c4bd25ca300230ec02b063200940678033003a00c45f190430aca0ad41e5c6471e05034693682fb07c1033e0658319024a00cc00e80250056014c668832b06520c741918ce719b2335466980cf188603dc0378ccd1802410c1ea83cb199622a466791790d36338c06881410ad2332426e818f19be3f447848c4c81a32f8c8f28ce4819f33441958ce70a56337c2978cdd08ba14c467180250c3a33841918cd3063a33541948cd901a2033c0928033003a00ac82183d50796332c2d98c4d0f3e1e8c41287af19b622a4667824d0e9600fc8768c008c3b0cac67380530a4a403a252c5d30c3a3e5c66581250b16337425e84a519be404c87844a59f2e00cc1cd861d0632471c66a842f094a316c6c783c6a38f0c8462d8ce6a34708340ce839b19b145ce288851b0a2e338466e8cdf014e2192873c33501ee0da429891e8a1bf1c7466681fd070a03e406d8cd5067e014c03b818f0246335c1cc8cd9264210842008ce50fea18f43b391c5265542fe104876700d205f497a8cd30ec6002c40f832919a24bfc8ea50b58412063c804930b210705f45f18083097a337467281e7251d4026104806902fa000c0048005007e05cc66787971ec6474440c862710ba33743278ce71f7b14441968f76983701ac669809d0ec6207c66b81e199b208246648205199607fc666819d18360e5c0f083d88fbb0cbc3ee4f9b858242fa7b9c53f09be30cc7644f7182fa14d466f8d590a1614fa619c5a50bad2d563138f7119c924be1a081191f7921e619a8f9a9027067c7c5477f8efe08341008cd9199a4b9c85a477f897a05f428d806d064e0274811881f0f0a3b843b188190efe204c3158cd123a22f946678385007e021498d8cc924f64322409c09d064e146c036817d10251dfe036817d0f0a206498f464d8c4e12ba169c33106ca0b7c1b485290536337c7f788111efa193466983270cda0b4a326c52919be3fbc40c876d097a05f41789139199e00fc202808519b24bcc1968cc904122232185ccd304960b4619382d08537189c14d8cd106622f941b4836507d24a0c33c86630772335a14dc6270c56339c29883350d3505ae1948071199208241c48cd718664a64666841f031e10043fa87f71ec64c5c81140eb9ee612a203ecf331175014e32680eb18021f84670817d10f2337403e8cd103f203cc06f850f061606240298f4b199e008425b8627053605ac96f430b81d6300406f830b253a3322185c7e119c2143c0758c010eaa33340be887919ba01f4668877f0432336419483890616189c8b18cdf013e31e23bfc0eb180201f4668877f063a4be23bfcccb0fc23384287817d20a903ae07587e119c205f443c8cdd00fa334407984bf19b6339476185830c4e18ec2c58ce319ce33247bc91dd06564c5482a8cd90432)) (q (ReplayFast.packedGroup 6 0x6fe1c281868373339431d8ce6833b18ec34d4179834a061c2c0858d197d03b66da811b180203b466a8ce50a4a335c0a2817919a20b0418e8ccd090200940298be3033a189c31d86330c723374385866b0372237c25d8cdb0c36333c12682a51e9a1d8c8bf818f260a33241cb8c8883733de4671806b257506761508ce482f3038431e82b90d3e0e7486f8cc8828b047c6da414188c61e22076c52517c6048419a854519ae04848638c230cf60d92067c385074a431c66c841f1f8d025696e8ccc80fb0cc484f406f840246f2035cccd1802063c035806f19aa067406680d700e6334466b80ed01ba2f8c1c492f1199e0d941828c2480d700b4029806b066a407a016c025005a006c01780a719be33942898cdd0c764982037c07300ea334466e8c2f0a26336466f87310d2e01f2035cccd18023354035850900a603dc0378cd1019e050486f8385199a300403580d50a12014c2f580950b4a462466581bf1f910506600806b031e3f3a04acbe30129033e6668c0100de33440358be30e6201f404ac69719be144c66e864f0b2a0ad2037c06b185e3364037807da312332c06a88d50b4a06fc0ba406f8e62142402980f717c60f4c34b8cdf0a2633742c7864b24ad01ae19f834119a230bc66c40258066050466e81b91996009428485190a26338c66f85b909b900960dc8ccb00d633240678125004a00ac02982bb19c601f40378ce7223614c407b809519c24664815811b199a3354600818f0491025604a8145199902560a08cdd012a3344969802b004a01bc67382bb19c639e466a81790eaa30044ad862700d63324067806900fa107488d90790412425c66c417980de339c04a8cd10576338c012802b028a33343aa8e7918020b0466a414580fa01bc673911b0576338c20e814119ba01ac66480cf024a00740fe90571e7a4774600406f8576338c03e841d0372332c0a08cdd00d633240678125003a00940158053028a33548158ce102f233340fe9057180201bc08c85291e96337c0c4809f1e7905e603e82bb19c6051466a806b19920254668841d019e050466e862b1fa105160a08cdd012a334431582bb19c601f420e806b1992033c012802b209a327c0fe8ccd0eaa407460092b519c101f604a8cd1028233740358cc9019e051403e833719ce18ac98a8cd906660ce466a8cd3209a1a8c97d8ce10f8220648e1929519be3afc66d407d81ea025466882bb19c6050466e806b19920494064817d0902338466a8f51066a0cbc0bc8ce719a61e54315807c866f0254668806b1992033c0928341067633646698209071240620a2c09519a20aec67181b9199601ac66480cf024a16e466f809f028a0cdc673834119b208247fc4337828a06e466582bb19c616e466f85a5012a33440a08cdd00d63324067862b262a133466c866d0672334a0a2c0f50576338c0358cc9024a03240be848119c233547a88335065e05e46738cd30f1e208419b4095812a06e466581450286316a19bc1b91996050466e85a50b72220466f40958c820cc466a848100d6332419e8cd904120cdc669809d012919060dc8ccb028a00cc00e8025005600c45f182b3056a22a46a5441d804a00ac02980f902fa03dc2918ce0857700c420e8cd105760cf4992841d19a20aec19e806b1992082c0dc8ccb019e0494320874d013a21e2320c03110e50aee20e8cd10062190415d848119aa0cc4439c8730c4e0ad215dccd91156050466e812500d6332432090c90f2e20647b1841d19a2082c0dc8ccb028601a406780310e9a4bd40078cd309620cdc313914b057522ae0a08cdd024a01ac664864121921e5c40c8f63083a33441058069019e22ac3a692f5265d22ae0dc8ccb028a2f8c2408cd50662469431388728c831074668838500d605042e981b9199605140188c2d056d10760358cc90c820e2420e8cd88c83434c66a814119ba24bc673862b0c8201ac664820b019e04944398f930e99107688e8ccd21a633540a08cdd125e339c31586410ba606e4665806b1992033c0928053070a335c21783d5083a334c6c7809d17d2040c4558c0097d3082c5f48f3ca23b434c66a814119ba24bc673862b223a19060358cc9024a0cbc1998cd319b20e2432090c8a23b01ac664911d02fa21cc6708389033b067466c511d828233744978ce70c56434c66a806b1992033c7e8d31519b2335c2178faa925f434c66a806b1992082c0dc8ccb019e049402983351fa2446c79e874d125e06241c48ccd19b210d408e81c5047d446e0dc8ccb0066446a497d0d319aa0cd47e8806b1992082c06781251e7a1d340c79147071230044978cd8a1a701ac664820b019e049400e848121a630043aa8ccd223a3cf48eec1890121447604e911d19a5471e315904d193d44760dc8ccb00d6332409283d519b20e241c990c8a1a712040358cc90416050466e81b91996033c01982c1193e18ac6738ce521a6446e04f8cdf0a56073426e50d380d63324067820b19ae049479e874d0312063c1c28389199a33642188fd2993f446c88e84b0837300ac012806b037200cc00e9043193d21ce0a08cdd00d6332409280250056014c07c817d01ee3384291851f19c621cc66f509fa5920aca31fc41f1851050667281410c7e18d4019801d004a00ac0188be3195d41563218ce4a01f33648c68cd29ea301ac66480250056) (q (ReplayFast.packedGroup 6 0x338c66f8ce7050a468c1058cc8850b02743c187d10b2904ce0d08c0102660afc320413381de33840be8cd5003201d4063805319ae0a1480581330a1214b4293852f199e338c66f8ce7049a027c935832b1e660b4414a428599ae03bc670817d19aa006403a80c719ca0684600806700a6334c04e832325f63e44799829b050a03dc284852d0f06338c168d1a3248a3322142ccd3014e23641428cde8537334c04e817d0342300403383350666339c66c81e11f790a1631d816b99ce19b446e41338c663352077ccd50032033e2908548812b11ec66d4019812a00642a4409580323374063805319c2025466f80ef19a60294805900319a204cc0388cc9034230040b5888d0652033a0b5c1fd04120a6a077ccdd018e06846008ce1012a337c7f788171e6605ac1428cd1064622ec077888d055b0e149568cc8850b05ac165801900a601cc198916d235105ae04a8cdf19ba33840b58fa519a105ae16580c7034230047f788111efa0944191888d0f22335c67381e105a20ccc7e1409599ba338428681a1180212f40be8019018e019c04a813319a60da466b833319b2078495392f48267014c94c900a812b006402980a72006334466e850d02fa031c0d08c0100ce0254673833501ee01c466480ef19a63f9c38e840b02d63362077c50d034230040be80670596335c2178cd903c20e2497a8f911175025628681a1180212f40be80c700ce0094029832b012a0afc6678cd7088210bc6668cd903fe18cc6698c1b25ea3dd47c884ab10ee00241c293050105033e9738cd8812b0684600817d256500b615d8ccc8033337407a801906ca03d40d08c0100a602541b482f5060a334c66782bf19a2335c766842f199a33640168be5055a20da04ac0f506d22f8c0774019818e33740d08c0117c60254670801921721e442958cdf1fde20643b6864f007e333c18280ee8033142466e81a11802031c04a8ce102fa12f43a38d7d01ea2f8c673801919a2033c66f852919c61dfc669925906d203be6118cd6819f142466e80c70342300404a8ce1097a05f46be874719ce00646688ce5098a0b4c2994095818e142407a80ef01d233940d08c0100a603b4863901f0a3e339c1b28ce319be0fa404a8041007e336c667861b060a05b4335409585be431c04a8cd1019e333c3ee8cd30cda2162067d26b02660a1204ac45d218e068460084b1102220547be8ee10fee0c2c1c283a9019e33247e48094861720dc89c830a819f0ea406783a5065a3362142c2df24d609343dc82851efa181433582d11a720bd4669464f897a4b5214dc64f19b1031e3c98cd10c4e0a6c3c88ce70c5633748b180c719c2311476290f306c5031e14d8c6f018d1e8e9828ccc818f339414d879119ce1e4c668862b19ba189c8b18cdf0342300466980c719b63b0c07a8368818f19b429a8517008212fc6ac80c70c0a199214dc79319a2189c672829b21720d9467380f5066618ac66e8ec319b619a4332916318261e8c6708c450cee14123d1c1a1180212fc4564401a02e021214dc79319a20d743138ce50cd2100466e862b0536339c9738d35079d100667286270cd21e4c668886519c2014c8b187a30a5a10042978ce68803338c66f850b013e05f420f81a11802019c33f832b1b1e4b9c66c871f041a1e0c3dd8401053a1a0454047a380ea1e8c07b48658c4e014c0768ce70c56337429088650f4700bc25b47938c4e339419891d123aa1e4c67090c706ca0fa418a86790cc91e4e3138ce523aa334c029879319ce0a8466e81a118021dfc14d8ce28f270cc491880e917ca01cc87383ce85430cc415047558312061a3a6cf1d0569193e21a8ccc8c8333546678633865e4c9a2cac36505be0b420d0cce50b2a339c0d08cdd0f12008487b41a18b2a339c9278cd5230a3f84670817d0eaa33340d08cc903fa01a428686330312451c9338f9519b6333c25c86411eee3dd45aa858e8c8302744668cd3057a334431e91d48c671d5466681a119923f84670817d249e33548c2850d03fa18cc972927c8c67493c66a9185034233247f08ce10a1a1d5466681fd02fa003c97280ea8b2b493c66a8fe125c106860d08ce102364a720d0c1a119aa0e5e08c81a301250686012805317c6165466e8cd7034242c40c3809101c6164c1cb8021112116562ca8cdb00aa335c0d080908b2b143425c845719ae1d54666802500a606840c38f97070a336425488150fee441a2c7c50d097241920dfccdd19a20c74036817d0a121a8c673852b0a62337c671809f08ba1e8c7a4802500a608041058ccd19921d5460090f1102e2064799876d01121e4c0c481be899b0804666441d8686339c2958cdf0a62338c3d1845d013e01b40be850904ae097c6678cd306363d2481d83a98416083498442a191163392016ccd707523354192809d0672040c1c2839d054233246708c7902420cc4029850922e6400c0168ce687530c94165809d06724c34081838500e6019c012834307520b0c6728ccf261e095c28484cd0b2a020c20e8cdb00c2163a2cac50900e6009401c804119b6163e713910319be144c66e44cd8ec61fcc883441d89763de499d43a999aa4b2466c922906724c341c28481004a0dc488387f50f761d9c7b692ed0752332219cc18f25d10cde5f2811d199a048467082bb99ae0a861c2839d07320e5466490b519b1) (ReplayFast.packedGroup 6 0x419c04182a919b612f43138ec319b901c600c812119c2002466480f90342300404e800b19a605cc4368ee119b61da4833401580120a5c9494009803203e40d08c0100ce00940298009024204746708ccd002a203c04a8071260a0ce466b8cd10736162c66c8cdd03fe0ca425e8bd880e301c40398cd0812b00642cb800880eb0bc41b14071a5a2002400c81a1180201cc66883370de201c2039d337002a203c00c8009023a33340908ce101f2068460084bd0a1a312487884af19ce337c313890b19a60c8c44a8201202501c600a880f003200240908ce101c206846008be3066e189c925859319ba165c7f64015803200240d08c0117c6005466883370de2160478e883725de005641387630342300400a82bf19ca333c66b80190012048467080f901c60684600802500a62f8c2c585810b1a05e466e825d097a14348c0853f19b6137c9198f70802b0064004811d199a048467080f9034230042c5858719ba338c25e850d0402022403981890652335c2528cd880134cdc66a807519a20c740d08c01058200243b1880f1e9a01c404a81bf054a0054256409580121d8c407807119aa01d4668831d0342300400c82c11e9a009467081230a1a12a400a82a3070a411466b407180121d8c66a807519a20c740d08c01097a33840df858700e2338a004c02500a6002494f81868013335403a8cd1070a404c18e81a118020b0400c851900e60804666919925a6193c409800921aa1f02039c01901f206846008067193e06fc67084bd00e501d60128053253e4b440c34073a0f2000c32740718a32203c00c80f90342300403384af096212f40079199099a207a00cc07119ba162c0388cdd018e01cc66980a501da33840388cdd00ea0064029809501ee0cec9544095803201c466e80ed19c214bc954407381da338404a807119ba00640398cd1063a068460082c10902019c04e92c31eee189c3b3813319b6118c92f92a88267010425f92d481db03b40388cdd0a4201d40d08c01003201cc66882c10902014c099829b231a334c12886271d8a336c020828510461d9c7c8808102e23cb2142c07119ba14841288627096e11541428cdf19ce014c03a813305364634669866d012a4044265429583fa3332128c28519be339c0388cdd0a42014c03a813305364634669866d00e633441288019063a068460082c125f61ee47be82d482670a1466f809f00e23374290809500ea00640398cd1063a068460082c10902014c09992c3052a403a099c01900e6334418e8481050a337c04f81a11802019c04a8785104a339c0388cdd0a42189c25b845502650a5604a801900e6334418e81a118020b042408067004a014c14a8f57000e0e141c48f550eaa332214dccd904120834957428580e233748b1862700e601c466e8019050a336404a8cd1063a120498a876a850b01c466e8521012a01d400c807319a21204029918d19a6458c313931302d7162c063c5831992082c67140958a120254671850f1d69025621d8071812a0094029816b00e20e140638cc9030e161c0cf84cd19c5031e0b58071018e336402981fd199a335c0d992c482e30e140128053031205c4981407180e233840d08c01003212040398cd1063a0b040df80ed19ce237c25d8cdb054e337c0f0c51f08f506fe315817c812b144c28c8cdf19c601c46708523034230040df84bb012906fe0388ce1003201cc668831d034230041608481181a05f60768ce682d700640398cd1063a12040b58ce70a36471a0b5c07101da3382038c4a3003201cc668831d03423004160848100a64ad40df84bd0a1a339c46f862702d6334c052833b01ee01c466481e1113a05f20f0c209050a33620b5c07319a20684600801905820c742868481097a237c31392b519ce128c0df816b19b20d040f082851992430c051861c850b082c84b8ce283c301cc668809d0a1a068460084bd00320c74160848102fb019c83c416b80e63344128809d0a1a068460084bd00320c74160848100ce41e428681a1180212f400c807319a20c7416080c705461f047a687631f36002486a40c784120ab2039c01900e60cfc67392e100e603d42a4407380e6006424081a11802019c02980c719c23d9c66f809f02fa33740b5851308ba0b0c0768ccf19ae339c8e28f5317ee0e74190862719b23324104875282fb031c670807300a6148407b802f19ca190c865416b818e3384039805302fa338c29190f901ee334c076816a82fb031c6708019004a014c0768ce702fa0ea4100820b199a33240cf818682fb0c8422e8513013e12040d08c0100ce3ddc7ba84b10642120404f81a11802019c3c2882502671a042a084df0995031e6728019018e03be31e92a8818f222c66e80190686014c6b582b5083a48c200cccd50032031c1508cd0818f03bc6708cd5003201d40298285018e14442858ce719be0cd405380f6818f0a1466b8cd5003201d402980c719ce0cd43c880f7085e4832063ccd5018e04cc669832301de33840be81a11802019c0f0809d1eee3e4445d8385050a335c00c8075004a014c14d8cdf014e03dc1998cd90712475c664429b8266334c19180ef19c205f40d08c0100ce078404e87830fa2094433682d483c304cc66b8cd521460782142c13319a6094419181a11802335c0778ce102fa335400c806701ea142429685270a5e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x336418f932119aa338415d802c8017001406b8070800f001400c811d19aa0c7c66c831b19a60c84673831d26023342002c019000e01ac66e800b000a01cc8cc400b812a33540d08c010582002c6684005800e068404a80190246003466f8ccd00d633740048cc91802009466880050ec61e347a691630c4e4bf40ba400d801233240d085170a2a0032002cccd004a33440048cc9034230040c780950032048c66a80c7000e01ac66e80f9010200540028cdb1d8a189c7e587bc804b031c00c80e1259a002466481a11802063c04a8cd5003203e48bf87630f9203740128cd281bb031c003806b19ba4154752400b812a335400381a11802002c9554095800e0064090809519c1031e0038385018e334404a8009199200640d08c0119c246640908ccd10c63352063c38501aa0024664801901f20684600800b199e025467091990242333466a818f24ee45fa04ac06b19ba01ce287933880d7002466480190342143428d851919c24664006cce700d6338a005c2570032038415a8ce524ba18f40bb8cdc800f002c0038cd1001a01c696480091992006407c80e10342300415c8f25199e0b0c66a8ce5024204743218ce1199a415c66e400d800e3344005800919920684600800d0312063c66b8ccd0732418a006c0091992003414a800d001233241058ce3001601c40398cd50032466400c86a322f2339a012c24f21590036005800719a201c40048cc9003203e40d08c0100ce3d54002803f1eba333c1c28094800f06846008007199e093400c80f90016003401287631e9a0a8c06e87c9018e33548568cd3054a0024664807107aa42141018cca81bb001c667824d001a00943b18f4d0546002c00c80f903423004033817100e2207a012c007199e09340d08c01007e003400580091992006407c80e30102063c66b8ccd23320474099864f19aa336c66e816b1d86189c93a91971f25001e00680091992006406e81a118020094076818f199a466407787630266336c00387c11e6620640b9809d013e334c6ff8cde82e706846008019001233240c78ccd233203e49228ce30b06337425e90770c9d001e0068019001233240d08c0101da063c666919901de1d8c0998cdb00c2001c0058cd70862062415183851fa63392003c1a1180204cc66d801901ba036c012824b000e00dc327846319b903be00581a11802002466480ed001a006407c80671e9a01c440f817104063cb496040ed80160024664801901f205cc20f80ed0ed205e43d58ccd03fa08ca076c00d003203e40d08c01010203bc00180ec82f310c466b4173818e3354006800b0012332400c81a1180201c40768203041607f46658ce3199a466407787631e9a05cc66e92b519ce30a41c28f2d10f105ce00c8009199207f466691990416338c00586a303723b02077c019001233240fe8ccd2332082c67180f90342300404492d3087503b60638cd5001233240d08bcf1801031e006800b00e201ce0048cc90032047466681fd01f20684600806717f5003600580091992006407c81a11802019c16082bf19aa33946678cd7024204742178ce1199a063c0fe8071103e1d8c00680051e7901c604e809b2581003600c80f901c6037406d81a1180200945f190670106336c25e861b00c2337480a870b1d86118c2ce83c718d63932005c0091992006407c80e3034230040338cd90412003466a8121023a3384666818f001633441c492f119ca01c4667400b801a33540058cd9005b06846008f23199e00fc00c800919920474666818f0242338410480f900ce20dc89c826119a64bd43b39082801b002c0d08c01001a0b0c1608073199e095c668400d803203e40d08c0100ce00246648cd9041200347bb8f911ec600b46688389018e004491e402d80160684600802d007e333c04ac25700320384159402d801600246648cd9041206846008067003203e4006881f0ec6005466d80e1004a014c7aa9305199a2fdc04a8cce802b06846008041005900360058cd90012332400c80e101ba009404e809f000600346698cdf002a333c12c911719b601cc01687631e9a031c5fb8cd0818f0e241514073803203840d08c0105820acc668402d803203e40d08c01004a014c099808123321e8a00ac00b0012332466c81a118020b0c00a8cd10712231a00ad329001700246648cd90412006407c80dd034230040128385002a3344039809d013e002c6698cdf04be031c66d9117199e00b467091990242333466a818f01d900b6012809d19a6097c04f8cdf0032037488b8ccf00160e140048cc9034214d40168cd5024602543b1878d2479025600c80e3012903b60b98f3922fd031e039800b00060e140048cc90412006407c81a11802031c66a8121023a338466684bf031e474c04140c780e60274669800b070a002466482090032068460080c7233233340c7839302e5031e67280ef23a901ce1c280091992082400c80f901c206846008067103e3ddc3b18f75018e00b40398cd519b604cc1618ce5199e49748e28cdd0c4e163a063c01901f20684600806719c246640908ccd20fe3352039c009199208240d08c0100ce006407c881f0ec6038c06e80db004a2f8c29a802d19aa048c66b8395073e01cc66780958d32313466e407384ae45f2016c0190342300408e802c80e301c440f8f771eba1d8c7c880050022) (ReplayFast.packedGroup 6 0x1034112447185b2030466e846708e243ca66ec01707ce209401b83d51db9336e00b8c09225a0b642b34c6f823a31ba66cc457090d335e84d86a499ab17c48494cd38d0210ca668c3e72501333e28684a8999b0d346644ccb8cf21bf2664c6d90d0218ca65bc3ed018219ec18b40c98192020a658c201045d252636d86328bdf17bc3044555847a155229bc05f12910e961f1840b20de0e9211ac2351982429c74a40b78d961b1c3668659016e14da11ac235196232da65fc6850a721a92337c66f0d4932be3698dd9195d095e2fe82570c4132e6272885a994f39448484c8181463202075cd1303b2373a007d27d001e03aa64fc5b903430dc40d04c9987ca0f62336c66d1115322628584e50a7e3ea40574c798abe15ea62dccfd1a3d297636785678ad2159c01b4a35946a0d4c52e4c4d8a16408a26ad0c701ea1352624c6fb10fa217c31982e10ce1311602c8290985f06bc616c57902cd30a64318f09010106860d083e0984b07342b48146980b02946024c1b81363f6a606c50b021601bc82d466f89c219ba600cea91d5e34825fdd22b224223fa5f4c201041635a249ac93501b12a466dd8a4504f209ec5484be59cfa44547114081807a040c0c8808097c7027418d8f7689ab04842a444cd89aa13325ecc88d201a43c25ebc0c10cf634fa5eac52b09ad2f4e50885c917592f3e35892a29747084c70a4b91822e3daa4e2c10113892d562e389fa968b10947d18f1095030ad48ea8331061928660738c6b0dea3d3c94349f381f647aa4e2c4e50a163d7a4cbc5cd13d125c669690a51ad1259e365833c92b72e942e68a18927729ac2e689d8925f2d042e689f091bf28442e68b9c91bb0ca41928e0a91b32d3450a8229138923365d485cd1439231e2f3919a9177055c0af80368eff07ec3bf474d841a1d32130c37504c122ae36a8d5291530fac4b8489d813a472244ac215048d1f9e01887e691230fac64c488d8a264afa445c4e1263122060908db490ff14348ba41e78de2079a43cc2f91e1921de0d68fd490e703ec8b8486d807646da433c6f1220121962958fe690c7074c87142a183d20a82151c1dd0545216608a907a85ef096417b412b897204aa412c3e71a51205e2b08efe9027029c77a47e7803a36623eec0290fcd1f261f1893a8f8317ec74c446d88c611b42bd47bd8a421fe23bdc77b084d1e8e1f190708f27044488844a78222129a3c8c05d1e1d1dfe07e92368ed7414c2ce915c8eab0b8c8ce475380b61194279849c8e9b0cb47e3442d885a42a23a3c5b91db50cee19d91248e33443c735470b82c205642b746999ac244ea329c3430a6a1ab2320cebd00450cae19582a885ab0fac16a4269855e09a2319d1a10df518be2fc90888b2f12e42cb461d8da61c6a2f0c67b2265165e2f7862e8b2b38ac83545098cbe230a26ac6830d122f4a266cbd50d022f5a256cdd11b0a063c65344ab8cee13442468504894b1ee43b891bb2061128e1d9818689032d140a789f288f717840e1427f8d0609fc910444d90ce1a9221ec1eb087a090a18ec579063910ee02f922e88630474123441d8af2224a19ec3af07620cf43a643bf9b7a35c40c78c7c875b3c745ee43a9880a0dc48a243a588160c8e1918ec6873f011c243914301590e6e13e884d1e2a47e430543938b3e0efa1c4c50d20ad0e1e0fe822e86731cc47f4433782f2180c780924086471cfc226844b1cf21cd218ec05f1a56127a185c1010076234c7f742fb8d0641a216ac3b723b50b4e375873685a320443b284a9019a020a160c51f09a90aee28a91928573193c28688f2855b017402c81f4854f40a483a83d8854b04dc0e742a3826e083c0e742a18222031602b80c4853706b49324295909a3c54911860a850b38d470482bf198d09866bf916d080a04f48ea83b484bf124c2bd42519f060dea0f3c5ff0966194a0dfcb910d4d06e617d899683430e1c1ec417d8bd221fa0bcc0330042058a0bbc0a70a5246c2004c0091a0e33dc1708d0082e71c4438c844a82e336046a3818d194105ae36886e90e82230c6dc83af0896079c64441318bde32e2091c36f1f7503be34086a481db19e431140dd86b249d2063c3550261025623b84c51c2501f61fa906c80eb05548b540738586130a038ca170b9a2e8a035c0370abe3a2a029c115018500b633d8966804b1b2c36183ac8033143c106881e802b0d048da400d826e4422005c3eb089d00260048e3905ca37e2004c2e705c637c2003c10b218900160058385001a33440048cc9000a00640038f23199e4bac98e40078342001c00280150031002e0d08007000a0064005801599aa048c190817c8017003466880050012332400c801519b2002c66992eb199e095c03e400b802a33640068cd10016002466481a11802001c666818f003203e412f83d519963f6401c803f199e0bc4145401580320484670800d19a2002c0048cc9034230040038ccd031e001406b80d301f20cb48048ce701021d8c85f92d6801b335c0048cc9034230040038ccd031e006407c800d199e00fc002832919b20c7466a842f0646334c0058ce5002a0e147ec92bc802b1c2c1e0400d800a0ca466c831d19aa10bc191807519a5002e00281a11802002c668831d06520c8c15f8cd519b2334c6678cd7085e01d2005c007199a001406b801901b6068460080530016)) (q (ReplayFast.packedGroup 6 0x1cfc20582d2940f2e7c2e68a1293ff2dfc50385cb13fd2dfe2e685cf16fd38de5d385cd143502de36080b6963f1b2458f8dfe94c7298c5c44dd79412357c7164b819642172c5914a0993de173c5904a01970228242e58a00970317342e78b80986330c45914d879c6e29926bec05d006d31166228a689aef0fb40e2882503ea3ba40f88147016a10e492d8d7c962b2c541874d45878a0e92488c7ff0ce6174c4884cf58cf6470263cc21b18f1335e36a8eae93fb28342e389fc970b17245c24c458b9a275a618c5cd13dd2c5e3698615162d30961f691fa95d312349014331a3aa0cc24cbc99715d1302e2ef921e9673123c59c4c098ace16ea5c5cb8b0b962e7a5e4cd870ba6457a5b6c61518b50cc615a8331061d2d6637b85a2885710ac8404b398bf2125c4954b1f82b215ea58ec18307692c6e50985cf17152c5e2b986ce962b35dc1894b1398d6312a12bc6cb04ad0ebe24b8dfe84af1b0c1d88257075d2b2e19891a484af095c6fe4ac781c603cc1224ab99e022ae2147c03500420a3a54ac5590b31298e2e58b9c88f7158423d49f78b9629924f6ce81147906e61b88405004606e24f3c371080a06e66bf916d19e206e24a4c6d50ab61b3a495c6d50abe352a209c413082a03da492c3e5062924561878c450625192636486490b312446262913a8b2b156c2ca4907a3d214c45f6490386e2101467a8d7e844b0edc11248b98b9a171450647cf882e3342381c5310e051a561f78cd08d271a5434980f68b53103475f45958daa16521fcc135076109ce2b187de81bb03745b3827316ba3b6c43e8883109a217c3ad802307f217342d48aa71fe62bea1fcc9e71fe6277a06ec7cf16ba09cc76d887b1d5a220c3ad887d10be213416f8b6701ba0f8c20f83f9117219ec76e8b68917322e45ac85cf13ed22e636b8683192638143af82fb22ce0bac35386a50a1e093c1fd810d09c224943da47cf96ba09cc76d88830eb621f442f884d16ce1f3c2b58b690b531b5c3418c931c0a1d7c35282eb009a16a23e7cefd184a2da2354c0bb09390fe648189071dea1a9c3f887b30d4a0c7c08687ce84e72d745318b6e81bb27b406e8a9516723c44443880310f61fb4756887d1e2a1b6c1fa8d21186235148b38b450846147457d82011abe3c1c67981db117238f206ecb67152a07444f686db16ba09cc06e891512222b2c35483fb07f22cec7f98f1111061d6c43e884d0d06324c65d8cd712910376788887b1d5a30c4690851d07ea1fb436d8d4522ce2bec6af8ac71bae1d64679838d04ea24ac10580dc84e707241f386db1e2221f442f82730d520fbc67083dd098a0b2c88f8b3a8d533c4443d8ead22ce2cea139c87b1d5a21f442f8f1503920f9c61885d3225a302460586cd0596131413986a9223e2f240a48f0715f52b1e788887b07ea1fb443e8f150db60b6c3ac8f071bae2d1414083590b8a062c79a4a9596ba2db24f6cb5d163e2c6c58a89ed158e3c447f988830b9e2a5458983e51dea19ec4238b1c962b2c6c5ae8b1f162a2c5c89785d31dea1eca58bcb17158e3c4416d8ff31106171c1358a950eb62c4c65b8ef524292c5658d8b5d163e2c5477f8a951fe62b1a77fcb1f0dae3bd456382db0c66172c1358343196e2c4a77ac68316392d7e1f690dc94c72b8c1c68a6293f32d7c2e689f89dbb1a0c4234edb8df63c4436d8b1e9db30c4c12e8c44843f0dc410f821b01a20ed276accf107693b1636a8eba9d830f948e04ebf8dde0edc1914eb5a35e1cd241dc84b107641a2757c5590fbd3a96375856f0d9d2d765ae859b16ce33de67b8b6a9d33051c12f80369d2b27d42e78b569cc7179c07b4d0f9d2a342e68784e509c2342a687ce6309d6343a74acd111ce2139c73246538ca64b1a6cacd8b1e0e09ac0a48d949cf320cc5be4d95a2d6365465b4e6b87da15ec3a981f70faa304272ec343196d39463eb8afa99c70fb46714db7a05a0c3a62bce491b6d289e1738a268b5316a462b4bc984322f22726c21b0bbe31e660a81cf06f23da200bc01718f1301600b8c049903005c6404a5d802e29722b3c0170acd0e9600b83a498b7005c62d4caf802e32ba3c8c0170f2122ee00b88ba8f47005c3d14a19802e2862385c0170e150c8e00b832282ef005c0bb456f802e15ba3efc0170fbd38e600b8f669c6b005c88b4e27802e439a00ac017002901ae00b806a8e07005c3814e15802e47fa6a5c0171a9537fe00b913c9be3005c76c4dd1802e45526a6c0171a9936e600b90348823005c2084485802e12126dac0171cf1209600b8824902f005c40b4d75802e35d26d8c0171c4d366600b8e5c98d7005c6354813802e204a6c7c0172085361600b90709b03005c6d847ef802e1fba6bec017243535ae00b900a9ad3005c8d94d59802e4632621c0171885354e00b91189a8f005c80e4d35802e3b5268fc017203d03de00b80f6806f005c01b455f802e157a42bc85f10ad2d7668f8b5c984b48843af847704d63092696c2290851347e68f80290b8a2d822e1cd610b8534a632285989a3f17344fa4d078cf63b9a680c017018245ac9638e131eca07d267ec2cb0686485a67bcadb071a2982673c5df23d1339633d8d3899c719ec0608314908f1d6c42386a6984b4b1c7098cb7024235420bdc37902f63092670c3e72176102266fc6690c4133761f39152844b) (q (ReplayFast.packedGroup 6 0x1064096816f0db61be4443880310fa3c5457d91f513b2236495c4419804604b457d86db0df221f478a812d1a4e2e8436d86f910fa3c546c5826b08323c1c0a48606883305bc36d86f910fa3c5444388031b2a1bdc1e3812d1a4e0fcc783814907da155a1f9cba702d229aa0b7c6db0df221f478a812d14b605bc55083f19a322bea0cac677091a372a0b7c12d14b61b6c37c8883103621f478a816f15f6349c7838d8b16860524135908f126211dc59f84c3167505be52d86db0df221f478a8b5115f605a613d8d8a825b04b44cf83f3025a05a41f88a4d0dfe221c40188850f3221f478a8195069e05bc69689e4832b277454182291a5a052c0ca838287e70fc40b4812d13d6291c5498ac5029609dc65943f182d2008a0b7c6ff110e200c44187c7069e3ecc13b82c9032232ca0b4c16f02d204b437f888710060fc495c8a4c87e308a44f74195858606520b7c169025a2b1452389eb0296335458786790b9a32cc585826b0b9e0f94584862f0b5905a61f8816f025a106452686ff110e200c1f986d3164237a495c8cfd0a6a088c596892922d617e4378816888330fc40b7812d0831106e1aa8cea88330fcc20c8b2109224b1c29a8de888332ffc52543f3949a37a429d8b1887e304b41f88ac919aa2caa1f8c6ff11061d6c43e884d149e17c4727922104d611dc3188a4b083229220b7cb0d025b22d40b7812d13061b6c37c8887100621ec3f688830eb621f478a83f1133a264478381db25710fc64c088a712fe229495c896506aa37a408583f307e2106c353498784d6052449849839306173c4c385cd1345261e4d0899a916b05bc0968987116a1bdc1e383630db61be4443880310fa3c54121898d06aa34b46e28d911a3227824c6c6db0df2263443e48b5930e05bc09686f7078e2d6436d86f9110e200c43e8f15116a0d546f48d2d257236444fa8d8b1e0e14ec1358149126227ea45ac2430da61b6c37c887d1e2a1bdc9398dcf0cd2156437885f90d9e321445a91f5147d22d62ac88b5195e3bb4759498782de1b6c37c887d1e2a2b4c8fa89f088b717e4455416f88b605bc4c3498f87e63d0a0b7cb9f0db61be4441884513221b844e1816f1391262630d92c6930f116c4d249658db6362c3ac82bd19e5116e22d8b5891ef45ac306ccb718de338a2cbc0290e8644a222dc45b0dee0f1c09686db0df2221c401887d1e2a18346f480230b2e2ffc572874f8a762b6a2cbcd8b1e0e09ac0a485968c1b28fc36d86f9025a21f478a8d8b1e0e09ac0a480230c0f3acc37b83ed211e416424b857319961d0c3768dd91ae9165e1f68679211e315c9338c27044610a41a188e922720c3a261c07f0a76130a22dc6f7025a1b6c37c887d1e2a295c5698d191e0e362c0a4826b1262116c3a18ccb1539106e3428f42825b1bdc1e3812d0486106c30685970c0d183637b83c70c1a090c1c68d910c0d183612192730c0f19ac6e7441b8db61be443e8f15109a28944c4412d8dee0f1c20d812d01ba19ac01183ed0c0e01fc652809320a6489447b46078dee168c36d86f910fa3c543a78a3f0c1a398a096c12d13820e344ce412d8db61be443e8f15109a264c4c39221025a181c4c7474f8db61be4443880310fa217c78a8d9512ca290220dc6db0df221f478a884d0dee0f1c3a7841b134e0374335807f194a024c91281172521269e4d38cbb133528965a58cbb15a5106e36d86f910fa213478a874f10be29644b2841a931b1bdc2d18a3f1e2a362c783826b029224c44eb91f50b9e26324eac42906860af418791391b7926264c48a3923ea2752465c16102b237fa22dc45b1d111d469638db10059013636d86f910fa21343af922110be21ec3f68f151b1a04b4026441b8db617c43a8878108362b323a8ca53083229423a7c74f14b22a7c68c8ad48e9f1d7c329ca2524c609e454246318ca632da2d6cb1124561a045fd888305961d6c90a830e8adb18c435245578ab2232c7bd87d51822102222dc6ed0fce11ec87a85df030e3afa096cea910f61b6c1b7856c809b013489185f10db60dbc783827516fa0e4422d812d0ea21d3c3e885570b5a0bac88f8327059d398e2ac8af7173e3c1c7418bc7029239aa2f4c5e91cc539e693284bb897632924b2c9650be238141bbc26b08ee0dda6c8cd9113d133f65fd8cfd199126866af8c1f024609ac0a48931134136060ed838e9a9f286c4e591f515f5181e6af84770c0e39e22cbca111a9e2d2a20ac6810b2e03ba10fc415043d1926361864899b7481466d455587d215523aac0fb0ea9176e28785da8463042c118438982060e22463cae91b0110f637688c6835306a421e4895823e22523f3c0330fcd2dbe5ae8b6e95d317ec574455d8aba3a2a0b5c3b902d53c060338f549be3036c6f84ced8b4a33b2242cf8f09093bfe1029254857312f415c41238db6048a185c4e50615385608492f6800f080400345db8402176a118c2010461095619282549a9b489c70a49bba0de35321bbcce306ee384a465c1f703e2414c7248c27135e232c2e389ba9deb399c73784b91ced3b6e01080bf00be34fa75fcd6115293abe7888edd110539ae73590f48aef1b3c7fb85771fd515b62f88e050ada1ae271ec4b30cb910465ed85e7082130066b583d8973f1a0c6004b858dd629724fbc9f714d12dfe60a86ce93fb27f42e78b849427) (ReplayFast.packedGroup 6 0x36c07391e68013002463b88c08e6f1bbc1da85870e6d131e4de84c7136107be376857d036639fc0f783d50e6d272673f81ef07aa1cd24e1c6c90dda34a439d485786aa215a41dc83b0ebd26d612e90da935f1cfc207902090af0d4455146e1a432215c37047fb9d521fec3704017a2a2005a4d6c3510c6526a62b08d3c934f39bc7338e791de9259629d8b888bcb2fe47fb86028b2315942c88f970e6d070e2f281c28c9f25944d544ff9a7e015c02980c309fe038c68b403f807e193a2e8c0ad0ba21de2077c0ef1b4e33ea40bc817142d26966ab8c3488df458c89d846f1bf5086607882dd043125fe5bb8b5b098e2d8a10cc3d904320f7a0b2c57902c922ee4e7868313a514ce299897f186905960b288ba934739242c3881c8a0b354428249a18ac631d2027c04f1e3513660108035014e297426c44bd995a3a1c25e8e84933f418418745c38b06170a4cecea116d5205e1148b4e88eb169c23a44d38c9209ca23dc47b09a6205a4cdc447231d26666528dcf031e360a4cacf611c8233ac71748139d2e204c66349938cc21f724c7c3cf115a39f232ec6f10ade197234cc5830d31169e2d3803309b526362bc90328c6b18d494749719bc212f46ee453392e206440c78d2484e732ac1398036896b12d4299498789fe458c11a49838066127a3dfc98119823a1c72b8d5b1b361efc71949818a762992256c8ad095925fe8528c4e92cb14ec4d644d389a603da482c90518f92586030849c921b33943354909a6463f9407d8d10920b386c25e8e1e91b3150411a48bb80be127a172cde719f20b947054165806600840b248b981c203c412042f185e23752458cfdd0481001601e803b000920d60818232902712f474e47199cee329425f8e66889b1a0c22646878e321a1c96d8ca08fbb329473b84bd1cdd1a1e48284b919350ec66fe83b08c5337fc58945979f4e124458f4017802e24c22a5c5c70b9e282a00bcfa7092219dc7598d3f00b2005c79480c301c6045426e854a8a7322e45cc85c9140913462ad816f08ca1702255c5c916a910ce4eb85c914dd0fce8bd856f1a950dde5ae8ae282f732dc90b92c7005a0964052806108ca2092096c0c1039207ca026c04d025a2cba0afc2e913b904b61bb83f3009a04b40af8c3100461ca4618818907da03047c484ab02f60a241438eb7006d05ee61881d10dfe221c40188830eb632dc1a18b710d4e2c6429c853d0d0e2c3448689090852108c0ff8f4282bf013437f812d092205ec011815704d62b244f78cb30b9205248ac8b2482af3e9c498908902ae057c6ff417b9f4e124443e8f151e5205ec45d81490bf64224135838315910dde1bb804d165617c454b8e4e86ef0fcc026812d0b3a1bfc43e885f109a30c459585f11c9e0ddc910417b82f6423a1f9c04d025a16745c0404d809a0fcc57d86db0df621f478a8d8b04d60dbc7ce81490866008c7b08931174242ac50a4433825a01341f98afb0db61bec43e8f15004610cc50d90ab0b3a2e9a219c2e913c617342ce8aae87e71b6c0268afb06de3e7426883f30b2e10cc0a78ba0886701342198a148b2f0dbc36d8f9d130e357a1f9c04d15f60dbc21986db025a1bec7ce887d1e2a16742cb814f07e5165e50d86db0df621f478a8afb02d22762268c433009a04b42ce89fe8867013436d84330df621f44438f15100613446ca8afa89a301345c6812d0b3a01342e58ba0886701345a643f192621244794817b8512005a026c813025a165c02683f102f6204c3ee812d07e206242e689e1086627a20bdc59d0db61bec43d8ead10fa217c78a8835132e37dc7c48d5f1e0e09ac0a4817b174a37dc2b086770dda43d46ec84c509a2486401b8a07092a18a2026c12d009a204e01187dd825a204c2cb87dd0b3a1b4c36d86fb10fa217c78a86f7132e37dc7c485e11e0e15843a181490dda43d40bd8dd9098a134490c80371162281a3eec3f10b2e04b42ce87dd0db61bec443880310fa3c546ca8ed69027204c026812c9027165c1f886db0df6221c401887d1e2a36544098af6916b02940508314914f305c63e404d8b3a265c02688de90271bec43e885f109a204a20cc47708310fc645386db0df621f478a8ad307e22a72453c12d0b3a229c49748b18bf2321a453c12d0b2e167445387dd2049229e36d86fb10fa3c54567836f1f3a362c0a4826b11ed204e2f88e0506ee1d7a3eec5610812204c3ee4597825a165c2ce8d788b2f008c2cb8d790b3a04b22cbc12d114e167437b859715d5229e096859d114e172c14f804d1711229e14f804d173922965a085cb1679165e33c86d30b2d22162fc8b848f3325845ce4685a2460bac88f83271cc118c60708f028c5b1bdc33444338db61bec43d87ed06de0e44443880311061d6c43e87d322ae0e3c21983531d4e042c3438685131e1d62303cc1721da0c5a2d6c2cb17f5155e3419206898719dc31691b8883309ac31843f19a32295a0b7c55b1b5e2072096c12d165e04b436d86f910fa3c540b7899508320fc44cc441987ca1b6c37c887d1e2a1bdc1e3812d02de26a44ca841915f605a46a786791b1609ac443880311b2090c4ea44198db61be443d87ed10fa3c5420c8afb136a1b6c37c8887100621f478a8d950b9626ba20cc3ed11622bec6c58f0712ca05a4135814907de272c8478eb3092e209416c89ba82df)))) (q (q (ReplayFast.packedGroup 6 0x462c33586588b971cfc33e8ebb0d76449a180c073035615b418084538cfa27bc575444b8dda3452180c1ab0e7e2ff214ac90723d22fb4377840d07d21cfc91c916d06e235fc10f85a905ae30546dc8301235e0c5c38a83cb19ce27520d5c29500e606ac5e3838d14f506ae788887d109a0a540d582df083e01cc2e5844b08a609ec3af8b8c88973c44441875b10fa217c36b844b1e2221f44268a7704f6183c2418b688b972e2478888830eb62f0c2ab8b668adb0d040398e3088a73c4443d8ead11061d6c36b8a6711a2233c8b38ceb19261a0c2b6444b8be2112c702429595fe0a5457d8ae51e2221f4426922110be17c4441875b08971a0c337429580e62bda0d5c44b03560a541d2c2e9071a28da14acaff0357112c22981ab1fe628bc788887d109a09ec14a860f02923e1a1a0c3411b0d06ae229856b074a3c4444187c710fa213436b844b070a01cc54681ab147609e49048be71d7217cc2fa83511bde1a347da82c9196a0aa425f80411ac61ee20d5ca3f1e2221f442686d704f22f9c0d58eb90bda1bdc56f866b0de60d446f786ab1f69114e225829f1fe6172c7f98452889701cc225860714fd15de358857710d1181e5ca8ac31f622dba2bbcf151de1112e1d280731e2221f43e98ab70aee112c53a4577956e29045738fb115b9112e13b916d059631521d2c0730aee181c22583a48c0f01cc2bb8607157e0ba457f460780e615dc3038ff315ca15dc788887d109a3fcc0d58ada8c0f01cc2bb8ca705b62a322bbca750aee3c4443e8f15194e2bdc6c58b2a8b9728a42e58a2a8aef2c0c59a89d71585114e1c68a890b962a1a225ca2f1fe628fa1d2ca3714fe0ba45224341871a38b218ac3eb001647b422541ef9b762b8a0dbc341089d01ce039817302ba0e940db85f9190a03b424788c118d6116a0dbc15d0bf20e94076867919fe01cc37981730da60dc41f290d10aee181c02d8315062e0b5c1a18c6f06d2037c2298fe31caa105c1b8875d0de63aac73f89c9036e18f42c841b783de06da229c6f306e2434402d81f708a50e960ae83a500e617e472d493587ce36821fbc3e71efd0e960ae807302e617e436986ff10fa3c54575829f1dfa27dc72a836d114a3bc46f4853b15550d666d88c0882bb0d640b980730dee0fdc49a83ed1272057444884970dde1b4c3348cff1bfe16741d24939926a19e437b8d3306b224d433c83f702e601cc36983ed0dde0dc420b8f7f1fee43448868feb01763ad418b8c6f1cfd24d601183589197060c19e43f78dee05cc1ac8743184a008a031c0bb00c50aae155833086e70404644435980e635e41ac8373095635e403983590a960dce2ef90f51cb648d4681435982e6232c37b86ff10f63ab4441875b1d2a38ec7b08e2f132a0dcc58d8ccd197a32fc1ac83f716ea24e449a48cb8dfe220c3ad8e951c5e155c7b043a583060f241d246dd8312499a240c48115ad119e36488cb0af50eae6738aea874b1b244b34269a2da35fc8ea83aa82ff125c247862882e701cc0b9826902fe1bdc233835f044b241c11286ef1afe07046e883a484d305fc13489eb08cf008c0bf41a187d610bc22081f702b20682134c1730686250c675894482ff05cc03982690bf205fc33c83e906be03b48888315014a119c36e8bed23d2389c1b88dec88cf19e41f48315014a17e40768c8508cd05fe0bf82688dbb05cc1a1845393fe33ac500426982e601cc134817306861bdc4ca43a9876e0ea21d5ccf1075509a639f840d0dde2fb419a91ae82e701cc36981730bf209a41f586dd0cf20c5c07680bb13d6114a36ec02304d301cc0b985f90da609a433c83e9061e0c5c07691df00b6114c233c48f05b224aa229c49b08ce35921b9cf61191638ba134c17302ff1b4c03985f902fd095e1b9826882ff0dc472a89e682e705fc0b989eb004605ce03986f702e619e41f4831713b61b0c3348cfe82e71bdc039817300e605fc37a83e306e21014758916d1afe1b7476a81cd06e2396c37a8dff076a303c2c3913a82ff1bdc0398d7913e219a45ac83eb02fe08ec229825693e301cc37b89dd876e168a0b9c3e3080a3be40b986c319bd095e12b862093b745b416c867904c20f8c758840506e21b4c19889d512ae016c69941b782fe06da242c9db148a053c5364323881a1bbc191407380e6121402689dd13d719e41f586d313d527be39f8ec493d71bf49238891091e125c4f482d9061e10b44dd49e99b1e157c01b85791aed279653485c514dd224607688cb211d1216575807313ba013437b867911220fb48fd9247039234cc63f85370ace12124f1caad0b962aaa4eec02300e5267e2ef8da480e701cc6bc481b82320c5a039c0730dfe21ec756887d10be277433c804d07d21bdc6998497133e0b2c3698b8d095624447738e2e80e7282474a86f713ba38b433c8d330dfe21f4441881b1e2a11dc6c386db1b1614ec0398cb493bb361c71686ff10fa3c544ee89e10b9e2aaa4eecd1914110c0639f840b089e3b941808d5293b3102c3768da51c9a2f6a255c4ab1705275e13b8d5e855747541558db693ab3b5493646dda3aa1b723bdc20b0ef5272e11a8b5c90af215c51a400981ca029406d80e701d248c47a58008936b3fdc4da49bd962e45624d8c2631bfe039c15a49579bfe2972004c0a10011164637789570b220ed2460c0a50142) (ReplayFast.packedGroup 6 0x1be4312861d104a10e41bc49ed814e036c07489ea84772ba41f6878b047645ac09b90dc84772ba41448ef30cf208ea4f5c549005908ee3698777104901d611d8074816b1c441f680b51d224a4224cc61b09310aee01d80fb0575279e22c84e705770aec2b9cddf0159051e36486cb028d127e2b9849e93c3007c8cf49db813a42ca315c691099512be84e84af1cd218ac70c49d9948627645808f0b151d276653e8b011581275e13584c28e1b1b9438649d18e7a332a4e4c68916e52706135800892e301347e68bfa8aef26b42bb8d408f730d54706463d8f7229641a88a9e894b0a241438036800b0014041439592e231b2005c6c30d96002c78b41438d9e09740a18e348113040c044433f96e62dec3478b76816f0cfc8d283cb0c7a0e5405b435b80da027c2898f7682130424173903104520d6a15ec7110a0d093612684a5057a478223fc47f24c62b5413b8a9e935f0b6c72844cf9d62133a4d0c0a1014e140a4cad20f1855260e2ac848f092e32ba2c7c4eb1d96163a444c0ff17c5142e28584e11111259e3c6880f0a3249ec0f2493b8082020c74781031b8124e607a8ff48e0707dc38181f491c710c40788faa91a3317c93648cf803a260a465c7d519dd086610c81cf1da1224e3308dce90eb00741ba909887f305e40b18c6b07f105760ae8833892246e23e6c93102b91f2e29890268f7f386c28c8e208e1b197c38647b986aa0d4c518472585b2095a294c5630e4a166429485ea80eb2ba403a878a8f6b47546fe83d88f173bcc01b8289118d1e0637a8c6b119600da38ac6790512125c699455f8d9232142af4703841e10c22f4c6f50bd11afe36886be8df3124444846bf8e7a3af235ec375194503be37c88830eb603ba355c15700e51a162ad86d51c56400233ec061006d0ebe1d784668c23184423346218c3e18840308c5a8ce3123424a8c6a8cdf199c04792788cc7198c6fc465b87ca3f8a32cc3630cd637e20a7ca1f029e2eaa134c40504d21bcc481427f8be21a0c682409584fe0254661465387d20c8a303caad0b9a27822fbc605194d17ce4f68e8104f22a2a282c5050a810e9e2c083a68bd30dd47a245e3830a0854797914c82d70dc420283e302d5172e0bc855c8aa3490c26d454f82c214dc2bd454b9a7635d20adc3eb0476056a255c54b095514868128b40899f0dc41f9447f8c0a194a23dd1cb19b10c4e05280a10625009e16c802685e30bc42fb437981820fb48b5847b03e50d0605e804c84eb156c2f184ce817b1bfc43e80bd08fe11dc426922101ae09d41bc86d50682341c33d8faf219e32dc13591aa88ff035c05e82750682384c963851f19dd02f613a80d706f20d0437f887d109a0fac924916b017a05240ac847f08ee122c910803715f6196c13582d919c511fe06b827506821bfc43e92c71c26147c262916b029203048c7924910be07046dc9217196e0b2c135911f0cb62bea113c52119dd02f60b080bc83271cfc1f5840b044e064c76387030e6911ee09b889286f3035c1bc823b16b110be140879086f3035c13a83410182463c33d86f70c0a0de41ea9217085e47f4216437981ae09d41a080c1231e1bdc30281c9018219ec8b5918f026e0de41d2cd2b112634fa1bcd16b01820b7c20f81d10cd606240d78dcf1cbe344c0d681ff0f1600ec652415b82b602f21a0c02301ad09d6004826b05b609d2140c035193909d6004826b1ca105a6724818706f242ba0afc28d0011035e02681690682035c36a815f0cf63b9c13a86db166509d61a0815f0cf6035c36a8ee702d211ec13a85f11c0a11dc37d887d1e2a20cc43a836f166509d61a0815f0cf6035c36a8ee702d22bfa0afc0d70daa05a413a83e302be0e9213ac0d70daa05a457f83e302bf27643e440d788f6057c4cb80d70be22c8c36d87811889035e16f85f10682137c61886db06de1bec75c8e0510fa21ec140827508fe217c43a87ed2246153c2a883910e961a143e688230992035c28b82cf0ce1057e23d899702be0ba42e68aac82bf057c1b78e0313c111ee0b4834108e219ec23d86d51dce2bec51086d51dce2cdc1b78faf1f7616744e8447b95f60e3449d447195f60ba455d41699e2205a423883e911060d0433d8edc82d33c4443e8f1515f62cbc0b48a7688e33c4443d8ead11061d6c43e885f109a1b5c20f847108f617c43af8683192633ac8b38d5d0d4a0434106824f0a1e1f2c3da8cbb11c511ee2388f1110fa3c5457d8a9902d228ca238cf1110fa21347f98afb0be21d7c36b86831891114e57b89c1142247d4595440f805e11ea1d5c6d113410c061f68d0084af180412b42d58aba3a62112c4df19d906ae3768c0a803702942384009835615b4180800900460d7c37b822480172b2c1da400983561cfc180840d00e615b416a890723d22fb41f5800b115208dc6028009135e354c07b830d0cfa27bc8f84009835601cc2b68301081a1cfc45491e917da002c11b8c05120e151c16a86f70cc6002407b833f00360c340f4905318ee2d742c387be803719f44f783aa8013006c00443018356102c0d586f70ada0c0439f831506be0d74906840f0bd20b4a207c1ab0dee15b4180873f062a0d7420786ed235d103e5ed81aa860301cc0d5856d08a60c0403981ab0ada1cfc37b867d1d761afc35d86bd0b96103c39885bb1ac214ac26b869b006a)) (q (ReplayFast.packedGroup 6 0x72486e860d11a20a041568d8e80c701c41f689f700c61cf48fd894314c617c445283551b522fc414f40eda05e0a7a031c9f700e225140318a630cf203b45c0816d126e2e2c14e83c307de33844a184c50dc105b6038816d047211a41d5416d80e205b411cc49b1fd602ec66e416d8d9a119420440ed80c6298c03885bf0da21ba41f681c906e20f7c3f3847305b2255c144853701d9018e4fb807107da08e42e981c919b60ab429b875700c601c42a983ed039205b42d54239928a0a7c13d82391e62250a11cc27b0d5e1ac4128422b81760c5a0b6c7d508f901f60388aeb212a148409686bf07da1e646e9807d07de0fd4394837107b2319416582fb10c2212476b8cbb13c901f66e9807115d604b43cc83ed018219ec63292011dba14d44008e4b084609ac72e407180e208e4139895a80e305b411588df01ae01c46bc8d6d00fa24bc6728607188a26546a0407d8472256c0b68c311a4201f430383e51af208e44ad816d1862348403e86070cf608ac46f8d6d108e225a03ec899100608e44ad816d186201f4622422b847635e433b86d304563ff4038422b8472256c11582738d0635b2115cd790cee08e44ad816d186209cc6fb8d6d04f2265c6af8f1104d621f4311885f0d9217e41158a0684f337dc6bc823912b605b4618827907de1b7c24684951a9a181c4d68c4484f305b4618823912b61b7c13991671ad909ce0b68aed186108ee0b6823b125e31140b68c31132e08e44ad83f51af219dc3dc8c83064508e64cb8c4502da30c411c88df205e35b211ccd790da619dc13c871b04e61b4c6fb8d790cee05b413c871b052601c43718238864709ac89f8a068527107c026427982da1cfc39e823b809a01c211cc7130bbe0f32115cbc91e2505b60b68071045608e413c8c44847305b4038822b140e1b6437d88830eb621f411d82391af2265c14986070736237c7c4835f064624ba149c16d132e01c414988df071a3112149c16d00e208ac5038d790da6341c4978379076508ae0b68071188a0a4c11588de852737dc36985f906e2395211dc16d13ba08ea13cc95b140e138c6b6423b925e0de40b68071047237dc6bc8c450476237c36986771f120a4c38d874304f20eec24683a4877705b44cb86ef1af23e2433b86d300e208e46fb86230776181c2bb867f06e23f8c5bf8d0287771b4c1438c8706e2221213cc27900e10ece6648d6c874b12546cc42938bf209e66b68cc9140d08ee0b6807104570e344cb416d847235e4368816d11be311411588c3125e0d5411d873d0e3619ec2fb8278847708ac461816d12b63114497823b11bd09e614683631bf108ae0b688df188a1b4411c8d7904f21c1c1dc871b132e24bc33d8d6d19760d54303822b1b521a0c4ad4279852605ac622860706a205b446f827906c60a346f9429382da237c62286d1047235e433d8ce50e3624bc39e895b047735b434188a304f6265a0b6cc450da237dc11c8d790cee1c6c39e895b02da24bc7c4823b15d20e945038c8307de265c1b883db052607343c58606874b19dc37486d1126e17e43388fac84771b4411c8d790cee1d8211cc997047208ea1bcc355188908e611c8a0704e63114149c277069e35e426f835f10d221ac43887d31e2a1f1440182ef07060b248368fb3032207fc149435f99a635b211cc23904e70f8c4974239847208ee1f286068473311416f823b11be0a3411c8997071a01c413b834f05be107c379839b0f861ff46988423052e0fbc5f983bb02ce26141b18d2e84731bcc11d8239140508ee1b887171bee17e472a4239932e237c1c68071069e0e6c3e187fd1a62108c696829707de26cc1dd8bf2838f1b4c33c913282b731ac1d941558032416a096c6d31d7a05548b583ed21ba04dc03a812d19c6485c144828709aa1d42096c15b02aa45ac1f690dd026e028c369812d094a12340e1ce1307ae490a096c15522d60fb486e8137014604b44968dff074a03b2096c3ed02aa04b20adc15522d60fb486e813701461b4c36286c70d86321c0ad88c70e021f7c334415b82aa45ac1f690dd026e028c2528ae90e021b0c64386c70d8a01d436987431d4a19a20aac07501820fb433c81c3258e2684246815503ea18340e284a482ab056c33c81c3258e12344d0815504e5070e0e181c702b63e2406083ed0f1605540e281f4838f01d40ad8f890386183406083ed0c36129475b8bd68387056c11c80c10cf21234282415b80ea03041f686d31f121f541bc815b208e0d7c26e823b125215a4779878b0ace071c2a981c303ea1cac2188247027218c490b4569a58e01d430d860c847701d47c488950aa608ea1afc0c10cf200d40198021091a1d44447850482b701d4369815b0e8619020adc0750faa0de41af8ae902b50de6016811f13d5056e7c4827300ea1f540ad84dc86bf01d467789890c1909ce03a823b894a18320adc07501820fb436981c70ad2154c0fa8895042a04e437392c708621b3c30a8cb680eb01d40ad861b1c264b1c28f8cef0cf234e40ad89ed05120a1c03a861b0c261b4c70983ed21ba4b1c28f86690476485c1eb827284770d7c2a4415b93da0fb433c8ce3196e1be411d916b21ba04dc1bc815b1bfe188c1d2c48d05b200da1bcd16b07da437409b80c10cf207241d2423b8cf21b4c867407593da0fb433c8ef315d21e2c03a823b003a) (q (ReplayFast.packedGroup 6 0x264076876f0ee201f471283210efa001c0b6407d8232383c036806f1c3e143408b8dbd021e33e404c80ed0ede385470b807d0672388203ec1171b7a080403e411f80de387c07184df09ca364c70e40ed80aa042426f84e51c3a1194076849b0af234da084cc21186e379c69b81ad1f2901f602a810f19f2026408b8dbd0232383c0378e1f0a1a01b407c807d1c3a11949338189035a068c69b8d7103b2049c07687730ede1dd47b18e150f5621bc0f28e17045a0e1431f8e2081db03b4278861b1bcd01f60378e1f0a1a01b436e810f19f201bc70f84e5022e36f408c8e0f01f201f46f3804518420b9c3ba8f5f0f560d34119407d9f2a186c33585a11e7d01be07c8bef0242045408f811b1c1e33e46de8c7d013200ec033810900de060404189f31bce064c578807d1c36484c11c82f70ee2382c8b2831b1c3a144c3be407d80fa38940908e0f023631f408a8cf9021201bc4f98af101c603840ce406f821201f4712811b023e36f408a8cf90242383c07c80e301c21d8c3b287670ee201bc0c982671a6e0a4c14f819d1c450a7e63e80670076026490987bf0af2017c70a88891c46385c70582ad1bce0a7c81842ad8932186c26f884f05be02ba149cc7d0076160c909805f1c46150426f8c21015e379c16f82e30c36213c70541258676382a037c11f1b7a064c09282931c3a01bc147429381f20484707811519f2047c6de811b00fa3894084819304ce34dc09287650ee2038c06d8bef08d6458c3c481a70afe192c582813913161e442ce8de714be1734818406f823e36f40c980f90242383c08a8cf9023631f408487690f561d8c033806f063e0c6c70b8e0b052608b414fc1d5053b0f546d1429382420d3470742678ed21eac0ec822e824b386c3b487ab0ec61e34084807d1c4a047c6de81211c1e03e413385130f7e38742c38d7106223e346d181250d2e226c39881d12036385a133c763101e12a484e90f108aa386470e84ed17a9042608d8c7d00ce045467c803b0132047c6de81211c1e037c06d8bef03120efc0c880631a6e04d42c585870b02163470d87bf1c42080414981090ec61d9c4078e15111242742548e171c16386422a83a704ce017c01b4293823631f408f8dbd077e06240c88d370b1604d40fdc41d24250426033811b024203e406d808511d21e4422a834b1e9101f608d8c7d022a33e401d811f01f201f40848e210526484c0fd80830477161c1df41fb8526386c28d81091c4204847078321023631f4033811519f2026408f8dbd01f21d8c11d881f03f6368a149c109051f160c710410980fa048470783210cfe046c63e8067022a33e401d8099023e36f407c851d0402314c3be881f1eea1d9c3b887a504e6484c1478f01021234dc0ec8c3f069e08b2084c11f1b7a080408a8cf90132046c63e851d01f20484707832100fa38640338c530ece19fc7ba827324260a3c08480db17de01742c58d710afe1624124825d024a00dc2358e1d21fe0b7c790428f8236047c13cc58b077d09ce63e8873077e162c2578e1a84771d943b8876300fa38640908e0f0642046c63e8067022a33e401d8099023e36f407c823b1c2a207c70b81fd1ae209cc2738e1d219a07443aa825084e702bc171825187aa382a11dc51b0a2e386c9588e1c8473018401d8af10c3603b414782df015e30fc26f8d370af21262084c09918fa019c40f87db0efa1dc401d8e0f11d2379c0848f0080fb047c6de807d032708040b6c1fd1c4205ae2c38d7080fb01f470d851b0242383c190867f023631f4033811519f200ec04c811f1b7a03e406f8c530efa1d9c3b8816b1e0202040c483bf00c634dc0c1841c82d7046c63e811519f2047c6de81211c1e036c57888e90c36018407680330cba1992076c49d0876137c04acc371a6d01f60908e0f0642046c63e811519f200ec04c811f1b7a03e407180db17de118c0d385830b1615fc7108d71077e14741008f01049223a4092825d0cf901c663e8e1f120a12fc7618e1880c736f463e83bf0322417469b402d8be2030490085350129006e038801b05be008a00dc0ed005a2bbc00d807100fa018c03a82390f3100b603e80630cf6006c038802d1a0e441436086bb032500b603881c90b7e01c403e806300360fac86e8555226e00b41ae82d7242d00b60bb8d47005903b603e801b0e821b44320807080fb006c4f1816b170201c41f5807d0e8247ec531894301da27da0b5c16b00fb3dbc575807123ee02f45c08a6300e609ac6af829e803701c400d807d1ede2bac0b6823b10f63ab43e78cd1128a0fbc4a186d722cd08ee37f8f6e82db01f400d804d1edd01f600d806302da01f41a08b31169e2bbc0b6807107da072461e8afd179a43740a48e6d04463c1c1358f15196e1ff4691407d8036018c0b6823b169e01f457e423b8036018c0b6867b00e20fb491c89af04d632dc11d82510392334486e923b1885094603883ed1ba63abc632423b80e21f3c11cced7071a27920b6c071025a2d2c5e2816d00e204b43cc83ed03921f3c66890dd178e0fbc1118b4482db01c4096804d178901f67b78aef00e20fb40e48c3d19a243740a483ef044610943fe8f15070609ec53c401b8036018e0118070803701f4368807107da018c09686bf0b7e072461e816d21ba1ba41b8860d07be0a045ef82ad00361e420b6c12d07da) (ReplayFast.packedGroup 6 0x42470b829d11a90a7e17b853e8213045c6de81191c1e026470a876f02110a760378e1f09d6143403680710b4a0a746d185b917b2387214ec04700de387c27581171b7a04647078edf063e0ce470b407d85320464707806f1c3e01ec70d86a31c4a01f4711429984e633e40378e1f00f6386c001807101c6037c07080db17de31f414c8dbd1ad20a74711803f054e386414f861b1c3a2d742f585a517b10a9e6de806f1c3e143403880f9054e21b417e82d585aa1dca17ec0db01c603846b48e0f06a2216a17bc82b05ab3dd443f42a78eda20bc29f403f9c1e379c01f8fb718410a7e23280610c3637ac21d8b5d093e127434b85870b0a0b5214ec4df000609cc67c806f1c3e139470e84eb1e32386214ccc7d00de04ec70f42799b46461c70e427380de387c001807b1c36043c63e81111b7a04ee2c383891ae101ee2c1800380de387c710850f00e2000c70d807b19f209cc6de8117023a31f4707803b012a3874272826706e60d146304095822e31f401d811d1c1e02540378e1f0a1e01c407c813b0a7e318441488e90ee2216c16f82e3024904ee0378e1f01c6137c275813a84e70264036806f1c3e143c03880f901c609cc00388270a7e137c27284eb02763872139c09500de387c2878071047231f408c8e0f063e0c6c70b8e0b04e620ac4148f750ee209e48788e1c84f301bc70f80f901c20a4c6108de7224a0b7c1ea827901610a4e26f84eb17aa119470c427380e201bc70f80f901c62fbc29f84df09ca388c1498e1c847308040378e1f0a1e01c407c80e3034e20ac420853f09be13942758e1d1c3230cc92941a780ee088c038806f1c3e3dd43b3887303120efc0c88d37026a21fc099c41d1c310256036806f1c3e143c03880f91c4a08e4707811d1b7a025470e845d09ca14fc606882b105204cc410862a812b389411c8e0f0232047403680950472383c08e8dbd040201bc70f850f00e203e4071868b0d1a163c70c81331056210429f85d909be1694929413380e23dd4967409598fa36f4100809900de387c287807101f2001c7bb8763104e3dd4439853f0322137c69b827300be15e48ad407b8006386c71080951c42387422e81111b7a08040898e0f00da01bc70f850f00e203e40998e0b00f62f8a099ce1d0226043c0378e1f01c204cc01f82f9224900fe63e88e9007e379a099c45d00de387c287807111e502560898e0f00de387c287807101f202543b1876d101e20bc099853f0d46115426f8bd51c4902560888dbd0402044c707806d00de387c287807101f2038c5f780950a7e1a8c26f8e231c4a0a4c7058be3034e3dd40994293a46a2f54485863909b1069e07184570277364c70c413380e201bc70f850f095102560888dbd00da01bc70f850f00e220ac4138f75012a2de400340958226383c0878c7d00de387c0718bef063e0c8418d8e171c4a382c04a84d7180e48d422a84d905fa21743968627054d02560898e0f0636382c1908e25021e31f403781331c3d000e0378e1f1c42143c00180951c3a11ac09d8cf9021e044c63e8e0f06420c6c14c8e251c1620ac5ea8767026702e4279833b1c3223a4099413b9c42000c04a8e1d00de387c287813b0ee61de43b3882f0532383c08e8119034e31f209dce210006025470e846b01b60a4c63e8119022e383c6de8321063638947058bd509be3bac6108c371bce34dc09d82591af90a4e04a8e1d00de387c287829d1c1e0474149429d88d601c419082991c4a20ac5ea876709be21b41a2885a8527025470e80d300de387c287807101f2069c3b1876d107a20bc7b9427983aa368a0d3c07700e2069a04ac06f1c3e143c0388293105620a43b3880b10421dc404a8e0f0226047408c8cf918fa069e13c8872812b01c40378e1f17de0c7c190831b1c2e3894705829f19f213946108de704b20a7470c814100c20ab463e8117034e02546de429d8f5e16cc14e41a781c6036c2318037096e069c32287d8855b2bc4436429f821e31f47118e2500e201bc70f81411c320104270813308b2222c24482c310750a4e038806f1c3e03e429f84e509c233e470c81131c1e0c84149400380de387c710850f01da33e40878113022231f470780030d460a647128e231c3a05042858e18800731f46de806f1c3e01c407c827900050a66038806f1c3e03e429f84df0531000e033882b104e1d9c003800301050a66764806f1c3e2fbc3518e251c4618ec91a89a9172d03b60378e1f1c42143c03880f90132162c6b88069041603b2149ce250282388a133cc7d0076019c707809900de387c287807101f213941b9853f05c6209c7058c1b0032368c1ea8e1681db207c06c88270b4a14fc26f84e501d906760a081819c1e05b63518e2480e301c471140ed9d923872038c16d00de387c07180ed028218ec2c5858300e2458c6b88e210232043c08b8d0b053201a47078cf91b7a04243b7883d000e176c18d871d2052382a076c16d01f2038c5f78e25030238840ce8e191d86118c31a858b1ae201a410580ed04ce383c089811d19f236f41df87a71a6e017c06d8d8e84cf389411cc06f0d46387a076c06f1c3e144407c8119021e045c7078cf91b7a0c8404c8f5b01d906760378e1f097e31f408c81938d46383a0c0c58302db01bc70f80f9120a386c08c810f022e01b428684b91c1e33e46de8e191c46))))) (q (q (q (ReplayFast.packedGroup 6 0x43c427388d280df026410b813500ce000420e80111c3242744088f75008b1dc47bb8c47063238e470f400786e2001a008c135083a01dc2c59212800f001c67c8077044608ec7108201032234dc1df813502060624031905f1c92162c0788da31c361efc0ea81fb0266003e70b803b0132019c000909d10223dd43b88f7701560c7c16f83651c1d001e03b82230476388410081911a6e0efc09a810300ce062402b8045043a085c6d1858b1dda1efc70d809b1c2e03c402b80a103a2000c132803708aa001c2548f751eee0c7c70782f305b9001e482921309f245a2001ce1b0136382c46e8c5d25ea1e0c00980111eea1f4461c84a905be241468492128003036c06f80030d8e02546de800119f2043c63e800703a2003c0c4819100c634dc02b83f8801f000467c810f18fa044c707800f1c4202546de806f1c3e01c407c807d00f6382a03ec0670402143c44e8be30f561d9c1198355011101ee0008cf9021e31f403381131c1e003c71080951b7a08040378e1f0a1e000c36586c70d9a03e45f7904f07a2368c70b809b08423d02003c00119f2044c707810f18fa003c71080951b7a08040378e1f0a1e01c407c80070f521eac3b3889d1c16388c03d893b234e020c70c8de70072186c17c884e80f7000c0008cf9021e025406f804583120dc40314007800233e403e81131c1e043c0078e21012a36f4100806f1c3e000c07c80df046208bc21081891c2e0e840314001801e388404a8dbd040201bc70f850f00e203e404c80ed0a7e20a4413882d0ee21eac03d8231045e02b40c48001008a00ec0038de718fa3bbc7078347016101ee0578d37012a36f406980df03a2075403d40ed80de387c275811f1c3102be0378e1f001e388404a8dbd0a1e01c407c804303b20a7470c811f122602b204ac00f1c42038c06f80e11aa6047467c8e0f01da34dc04a879f015e04246d1820703ae04a40dd40af812a1dcc06f80e101c6354c67c811718fa00ec069806f1c3e03e48728cb9015e386470e84df24a502560768d3701be03840718d5319f2045c63e800f1c4201c47ba876710e606346b8858b1c3643c404a40ed81be03840718d5319f2045c63e803b023a034c0078e2100061b1c366807100de387c06d8bef02720a8c6d1820701da044412d879108aa04fc58282910516181430d82df1c3213ac8729143091104fe00180df01c2038c6a98cf90132045c63e803b023a383c0378e1f001e3884287807112120c7c18d8e1707a2382a088c0df01c2038c6a98cf90132045c63e803b023a383c0378e1f001e3884287807101f223a46f3886d12120b9c3b283210ee2389465c80af05263872076c11d1c1e037c07080e31aa633e408b8c7d00e201bc70f805d00be23a46f38e1910da0b9c7db90e481a7003c00186cd0b4a16f40378e1f001e3884287800301be0f4c70b83d706e2083470580d319f2043c089811118fa383c6de889d08421eac41a818900c5034e00183d31c2e0f5c46e8e0b001e3884106806f1c3e143c07c80d31c1e047408c8dbd18fa019c07692f5034e386a069c00301a607441eb8e0b013a0f4c70b88dd001e388410680f906860b8c09f8c7d022e36f414c842103b208cc69b818900a23bb209fc06f1c3e003c710850f00061b2c36386cd00e203e45f7807700ce00ec99189c51ebe23a470e84eb0286386209dc58b1ae1034e09d8dbd023a045c1398cf9001e388409f80d301da099c70d8095812a387209fc0f900de387c038800f1c42143c1398cf9027636f408b8c7d023a383c2eb803b108220fc3b3877110da0d44055413b80de387c0078e210a1e000c07c80df0446080411c8e17027e35c42eb884110623d8c3d68479045e34dc09d83be853b13ac4898c468473003c710820100de387c111827319f203e414c822f04621084707811918fa0efc2c582391c350a660078e21040201bc70f850f0f4a20f42ec871d0e3e43bc712427380de387c0078e210a1e000c07c80df022604447078dbd040201f409f8e17084208c43d2883d0bad04fe09f82010742061c2eb818910621eb4117407d80de387c0078e21022236f40898e0f021e31f403880f901c635c41df83870f521e943b38967127601f470d86a31c323b0c31d8e24827706b4912410980061b2c36386cd17de0b8c09d400f80de387c0078e1904e6042463e8e8f0ec6203c43f816c84e709cc084c16d001e3864087810919f109ce2c3800f1c3201bc70f8c7d0b06386c43f88110ee2010422b82b901c6037c07083bf1aa633e427582fc801f01bc70f800f0a1a05b62c18e1a8277413c705407d98fa01c4439808919f2044c582400f800601bc70f807d0b06161c70d8d710276003c63e8c591dc20c441e98da2801f04ec70d807101f2038c0708119022e383c6de81fd001e0c848bb8e24827706249338189000631f40c68d370272107203ece1701b6038c070807d1b7a35a4707831f027633e408b8c7d0076019c04c800300e203e42c185871c3635c4104800f0f0a3f940c6881911d234dc878825b027238d470e407d9c2e01c407c81ff00fa31f408c8e0f063e160c2c38e1b1ae21b74007407d80de01f470f413b80de387c087811118fa36f403ec5830276386a03dc2a51b45000e001807b1c3609cc67c829900fa3864084c06f1c3e0464707816d00da01bc70f850d09d6) (ReplayFast.packedGroup 6 0x89c70d921319b220343b68873010633e408290e11c1d003670c829b18fa00040068dbc8023117428988f310e50036006800f819e484a006c1030082000c04187630eca1e343d88cd9090e386c009858b02ea35c2001c0031b7a00040c4800d1c3e003c3f08240801f000c6de800d1c3e062446585411c46008c03a890c801b00340c49053001e386c0018dbd000206240088241042235c41078da30136084c70b81f91dca090c45c850d00da003429a8bef18fa2414083818d1a6e0a8479390d91a0e383c351831f1c4a3ddc34f8f750c9900460078e1b0a1a01b40068535000636f40c4800117de07440f481df1a6e368c094801118fa2414083818d007a35c4108824700c6011470c84570b0e38840378e170952026c4088f750f3a3ddc7de81bd063238942d98d530a563872037c189007a1ddc62884390b1a160415c8b0511d2016430c830920d5018e10385871c41011620f8c7d020e026c5f780450eee433c70b8e0f18ba0c7c7059323160a23a430d8878808b016c0008ff109fa379c8e7836b05fe383c4748f2b1c1500467ac800c801f00340c49053001a14d40018dbd0312000463e800f002234dc0f49037008a11ac2938241041e46fa030c057032d01167939039054100460088c7c801f00340018dbd001e34dc008c18d0275003e0c481e91859003667c80031b7a01841078da300c601146b8800f1c3231f40c68d370af204bc1098e17002203940068069020206240b381d1046e31746378e0a80c7003c70c8189000201e2030c011000636f40c484310022000c6de8447008a35c45f780010312003c70c926718fa063469b90b71c2e08240348cf9020209040e881dd1d76368c09780611c42143c62e8e0b05ea008a030c101013200042c18e1b0a1a3174705832f180a05dc7128e1d065a3d6c8ca4045808a00440018dbd042206247248187006600740008c5102d21e8c11f404599f2003c70c8011008a018c0e88d370086040404c8535000636f40c4800100f231f4033858b0b0e386c4828e210f7e401470e80a708ca01bc85b8e1702b6083446e8061103e0b948c8406f8dea01bc1ea8bf280df0f9c0fa4063800636f41088189000225b411f4045801e38640c48044802300040c4800f1c3201e429a80631ae2004401fc58b1209004601f81d119f200040c4800f1c3201e463e803b1c1e00446f388e920623edc96a4011807e074467c80010312003c70c807918fa00ec707810100c2004470e846500e20ab43b287710eaa01bc055407180c2186c146849d18c6485a008c0031b7a018c6b88211007e074467c80010312003c70c807918fa383c08084e5232a00443b986a3160a3dd4712861b0282199470d86271fdd018e01f81d1000206240078e1900f231f40018dbd031a34dc0f580631c4501be70582df1f71018e0ce8c7d19f214d470d890500c610ec33284650c4e0c2c70e40639c1e33e430d86171bce23a418b8a26807f00040c4800f1c3201e463e8e0f19f21a8c7128e230282386c0318d71031a34dc4c6816509be186c01f4063800636f40c4800104220902022c1350839004601d92d50eca1dc408080ad03a20902007c1890002003c25f809318f9003e67c80031b7a003c008804501ce42dc9068faa808b000c6de800d18fa019c080809903122fbc85b8e17008a0b7c872877111c6111c21f8063200e07e4037877c80c7000c6de843f088e0b7c872876f1c2e00345f7823700c601be46e82f50e35018e70b81010132062440f8209040a35c46d1813d1c920dc425140458312000c6de90b71c2e003463e806702020264000804503a2311c3b7880506ca3f7c18c832f066a207c00c8e0b1c4a08241028e210cda35c46d18e1d027a327c72440458312000c6de8001116100460078c7d19f2383c022880b001e31f47078cf9008a13ac23b85350022029c2808926808b13ac3b9885b18421a8c16f82e31bce049471240119c1e31f427580471eea1d9c43682ad11d2004469b804510fe386c5f786a31c4a1e2422a85630b121224302842e808b00cc3518e250f1221fc70d4011831a35c443f858b1c35003e0c4800101250036288850f1c4a36d47104003831200040018c7d001a35c40c58fd51a6d00360018c7d0312003470f800100f238642c58f9500ca386c8298de71c1e33e4173812a801b000c63e81892281001e8298cf88007088c03b83bf0b16001c03b8223047638840c88d37077e04d408181891c3600346d180110006059c2b58579103a3864909804108ae058c0bc805719f207544f3839f09d6387426f82c11c3d000e10e81d101e2388410081350206107403b92131c32385c6d187bf1c36019c5f785810b1a003c67c8003239a3c0a008c00d00ee088c11d87bf1c36001c0c88d37077e04d4081818900022fbc03186f50b02323c0088cf90142015c3ef8dff077a10742cd8e192426010484e88190eda0214217866e8023368c3df8e1b1c42080408181d5007604d404d8067000210740088e19213a279c4088f75008a3872006c077044608ec3df80071c4208040c88d37077e04d408180670312000405182171c92128c0068cf9013201bc0e88cf107aa16942098e0b01b2175c19388091c4a20b4824852b1c3e241470e84e50a7d003605181e3001a104c91d80c480df386c09a803b00de387420e80111c32)) (q (ReplayFast.packedGroup 6 0x48fc1ad4063801e001470e80070a2a080404f806d00261df2025c8a1015d011e08188a6801f032c0068d3700e2386402580051c3a000c0078d7100c631f42c58e1b2426011a031c00f1ae2018c1cb8e0e80c7000418f831b0642385c7058e25014a4122007c0051c3a003469b8479001e31f40588062801f3b843b480cb001a34dc0388e190096000c0008077001e020a038c0070402003469b800300e201f46b884791ec63b843d4876901120c64065822d083e3c7c63e807b01010226003807d1ae2003469b8127000a387428a8201013e000c79e82490206383c8768c7c80fb001470e80070a2a08045f78f1f18fa040c03e8da3042e388c2c580951c36169422e8cf101120d6c7ba84b10c4e19a438286410a8102562c58e1b1e3e01f46d18095000a387478f8c7d0206019c00385150402027c3be8821111a029e26f8540812b085c044c0a300020c6407b85251c4a0cb419382511c2d01f663e8103001a34dc0338071000a387400385150402027c00185b31852218c3d0879b20461e9418c822d083e01ee1a490c71c1d01c60068d3703a2076442c8cf8800f38842c1800700e200ec031890480e33884037c0011d9d018e60b8cf8800f001c710403b801a34dc0ec803e802703f408188a719f1001e2c18e1b000a38740068d370b0e43c40378d70800b001401d828e800b001c67c80051b7a003469b81d9007e004c70c804b0006025426f80ab18fa484c038403b800a36f40038cf9001a34dc0ec803f0a3e000400c878f0ee202242a14007800a36f40538e210402018c2778e1f000a36f40538e21000e01ec70d810b09ea004c70c800317de01f40e88233083e00ec00c87630f2e3a3c4188c7d0bb61edc829871d07ca167c81f40a780f605b203ec0051b7a042c0018007045d01ee03184ef1c3e004c70c84b90a1a00146de810b09be0a7a031c0951c3e00146de80131c32003469b80630b06161c70d8d710a1a12e484e806f9dc611e2031c0051b7a025470f810b002638640018e210402001c11781d1113e31f4747803b0ec5001e01d87a4800b00040028cf9000e147c2778546800f387c0098e19000600ec3b18e8f18fa06c4003403b80263864407878d10fe018c70d4007800e00160028015800201ea002c0a90132003469b8003000231f407d801503ae368c002852708d6160c2c58c811c4235c418c812704163cf428e8e250f12388a002cc7d002638640068d370006386c90980050ec6203c3c6909d01aa1efc213816a802b31f407d800d1a6e004c70c804b0006000401f851f002a484c8088070802b00fc0068d370026386402587bd0b06137c710803b0159004e00a801319f1011e80b8082807f387c080800d1a6e010c001803f18fa011c70e84e5232a01c43b989051ec6018e2c180191c41011e0098046807f011c70f800d1a6e412c9338dbd034635c401f81010086018a023ce1f1c32000c61d8c7d00de011c70d406f85aa311a031c4e508f2442c05640478202003469b80430006160c2c58e211ae20064093878f0ee21e1c62380ad02a6386426f856b00aa41f201fc0131c3900ee3b98f630033003469b80030b1601f200ac4f3000645742ce91e3008d004e232800d1a6e000c009803f0b06162c7108d710416109c3c78ee10ee21da44398c7d00aa412c9338dbd0b3a1cbc61b40138026387c27680948027004c63e806f0b3a499a009c10100c6386c286800d1a6e010c0018c5901061e843b18765101e1dc42548013018a35c42c38e21003236f400a8da3040e075c92880ad0b4a137c7e04019801a34dc0ec803a802b386c03181010006003469b8043010614343b1880f0952004c0628d71042e161c710806d0132029c00080d30a5603dc00a83190032385a069ce1b0006003469b80430202020c3b1806d013238940698e17065a0062069d0b7032503160018c591dc2029c0068d3700020e247d081e51b7a385c71081771a6a0ccc0c0406fa2ba33e403184651c36143400080551e96126c26f800d1a6e000c82581a31b7a35c461b81fd00de1dba031c4650a6a003469b890500aa1dac82592670b3a126c67c8dbd0346137c61b92851ae100fe2c180011c4200fc8758062807f000401f8ec90b4a03140f08e1e818b003469b80030a1e162c3bd8d70807f149c00084df09da13cc70f8cf90202143c0628d7121d600fa062c099001a34dc0018001024e082c79e842706321e3c6408771186e36f2031cc7d0b06003469b803d0006368c06284df09da13cc70f803f19f204046b881d700c602b2062d1371d9102c60068d3708f21e3c3b884e9186d02ae0068d3709de022467c87730ee2026407e8f630162368c055858b015d02c600183111ae2068c8a040ab801a34dc0558587015f11e46b840ab9c3601b40068d370006000471087bf04021df421383191ae2085c71c40958a3e00042a24089801a34dc26f84ef186e33e203ed0fb1ae101ee0d8809280f33a3c7eb850a807703ec001887300761da471087ab196101c643980fb217901be407878d0952004c7c6403b8216000c01d88730eca1da43b887ab015a46543bf84df04f1018e8858310801b003400d40478c9e387a022c87f008e13ac23d400d8b3a003470f85791c32011400189aa808b000425f887718f900362a084df0ad6000c14d857918fa3864020859d001a) (q (ReplayFast.packedGroup 6 0xa72043c14b142d020e844807281031cfc916407d8e7e4a5a03dc59b003501e60778afa80ef0a2462d4071898e273a037c37113a9019e57d868f160d018e07380e90d410166248866680971b4c6aa40498b0e43a2023c59d0b9500b6341867b005900fe6b782c31af500f61f182d7080e0f7201dc12d0045006602b813703c6058a00ac6c90c2a15ea009c28d00260054653801905d219641a9835114710066653801500260a341b1803b007e062401e8df30cc637e41e083851c9e2dc435785f5036a46ac319801918e100fe0098015194e00ec1468363079237cc01ec35505b62a1201dc2db144500663138511020e43f47478df50ec6190c7a6832b1bc9005631e8363002a0f2400c40158c7a0d8c00a80198cd6391a00ac1890c7a004c37f88871006005423f842906c60f041c2866b035e06940da8d431af6325c43781031ec61ea40ed8386802b18f414686588027215c14689d90cb100466a5924a801f31dc1d6800d9cb2331c1618e08800f1044225400581ca086c0a380368007038419a86548003001c71080051c32004463e800f0006000400c8ee10ed23a3c0678e1e800f160c0074005801a34dc0088c7d00ce003c0038dbd000a387404f80030002388c0a08e250a2e004c70f81070b06162c7108d710032049c105878f1ec641047de89db0ee20c641908e171c16383c21a836105be0bcc65c8cf880270004067800e8023001c00a8dbc801f001c6de800f007600440cd9140802300ec00981d1000e36f40078211001a34dc0008bef18fa00f40089213033e3e2c0a28d9d083e3894023803f19f2012426f84f7015a161c0fa87770ede38847248e170fe60e143a640498a8200ea023c0fb19f200fe27c85408023003469b803d0076004c0e880051c3a386c22e806d000e36f404f800317de004487882d119f220643c381df0eda368c0438c73025204143a481511c1e09b48398de700b213ea01dc03b0026001c6de81d1007e33e40f681df120a1d5c769403b8026001c6de81d1007e33e470f800f008e041c01d4047800a387470d90f110321db400980071b7a074401f8cf9001e003469b800318e600ee0458c7c8027001c6de800f042200040cf8240801f004c007800d1a6e35c409380051c3a386c22e851300da001c6de809f00761e3c4108771111a132c2d280471c4216cc6d1804903a2077c67c8043015a03fc05987491c1e0b7c12582cd1ffe382a024c0071b7a083c96c81ce808f386c0028e1d08ba144c6b8800f008e12c401d878f104222342d287950f761dc431380071b7a000410a8049180a382c031804b212e385c0378da3039e007401983e3137501be192841f0c4e080c1ff871d079d018e0e8806f00c6368a037c1d1000e36f40068d370146077c6da8cf91c1e010c07f80ac80c7000c62040499c36001470e845d0a2635c40078047096200ec3c78821099622343ca87bb0026000471292110d221a3c7b58de7009216bc6d1404b800e36f410a80010489012603680051c3a027c0068d37024e11740248749000e36f410a800107aa385c104804b048a003469b80490f0e1dc40038dbd000607440ef815119f209c4059404b883e0ffa01dc0051c3a386c6b8800f08ba144c009800d1a6e049c036809f000600040f283111f4238846d18e171ed6379c024803b0996208c3a5824f04a100ee00080a31a6a001401d4047801a34dc09380051c3a117428980030002204440a88211dc2132c0f283111f4238846d18e17014634d401dc3d52421004e6b88e1b000a38740068d37000631f401e803b002643c201dc00d1a6e31f401e800f1ae2049c0028e1d1c361174289806d000e36f404f8003120a0514712806f1c42082c0f2908d0f1e1e5c12588211032132c25892110d223cf408280fb1c1e33e41798ffe8027205440c8ee10eda0324213400f9ae2003c0538e1e801f137c0028e1d000e36f400084e509c233e470c805b0f26473c25381d11b46003c083904b18f9003e101800d1a6e049c70d80071b7a001470e800f0f1e3d8c3ce835b037a0c642d98e21042a354c2988e2506420c9c70782f31c15003e101800d1a6e000c2134007801e00ec67c800700ce229a003c007001e387c08580051c3a1454100809f001a34dc00180471eee1df47a18f7d03a2074c6d1801300c601c2009c00f0026386470f810b000a387400385150402027c0068d370006118c0258071a54235c2025c001001e00ec67c80131c32016c06182df014204f467880371a9a0f5412582cf1c15011e0238d710096162c031c00f007633e470d806311422412031c0051c3a11747ba800f199e387a025c00f007633e40098e1900b602840038e1f021608042e98005001a34dc00180010f5208bc11981d103a60d340618da31c1e0bcc181813d19e20d6493885ba808f0c6400780071c3e042c10080030002011c707804b1ec61ea479d404b801a11e469b4047801a34dc0938007001e387c085820100060d3411987a91ec60792009c00f007633e470f80051c3a000c03c88a6801f01c470c8007000a38740068d37001e33e42738c370ee61dc47b180630032386a007c00f00e2001c10080051c3a003469b80471c36004c1ad80771ec6012c9094047801e001470e80070a2a080404f858b003235c47708069008e408a03bc00f000e08040028e1d0026) (ReplayFast.packedGroup 6 0x19a07fca79235a12144d24067850a03fc5e58bd100ce1a3c0a789a481ff46b44d2838b090103ee5308285067e46b44fc40f181da15940c18375003a00ac01886f51e9603c4368859b21a221d4073804b01f6071c3848c270fba26aa07dc367010a0ad463b40f1803a3d2c0c183c901e1022e0c1837500621bd4045927e81ef205c4e340f19cee32946c18dcf071239ba077c56506ea19442f440ed985e03b205cc67b062e245405c8d5881db0dd4018802b0066159400e843b0da6012c3c040e78da619c45b64027804e008a06fc6790ac61594252822b006d036e27b854081ab156c8ac87530b810336074856f0f9500fe01f8c4e810b090c5309273072901d63af8afa80d301d42a08e931d3a12fc03440759d26021474e84eb16ad01162d1845f008a01a69128cc6808b168c2b58e93010a3a7426f80451d2e162c6cf80690b12160c22f89ab031e378c73e80cd0a0e347415e85010cf619dc04c873308d6149c8df8b6703ba22bc60e8e591c120b9c0f78aa713be01d455440cd83523c9c0f48cf5088a090a022c457008a21fc68e881120a61ec46638041090d021674985a30ad626ac2a084df08be4994663804101aa3a5c66c80cd1016203407c8121022a1dcc3b68e591a3a216c1a8808481ab168c22f9265198e162c6cf818f044e378a066c04109be3364403880b101e1dcc84e90f1019a146474d8e9f09de161c68e8d9f015a063c0e890371bc5034e37785df0ac243d46b38371082e340c485870f0e2632647b440759e221a0c67588830fe21ecc18f85cf0eb601d435240cf84d605244988072819720cc3178668808b12e402240c98426178a063c5f91361031636a846e81671b342c840ab8afe170a03cc59d003501de096807280eb04342878154808f2f7c0e7400395f623ec0018081008e01dc57e83b90ca62bfc341807515ee17c403c80cb15c901e6001808100ee339457e407780ea2bdc023808100060fa437b80cf0cf63abc57f8bed0cfe1bfc423888280eb011c1c28003083e23d447c86d300f217e43798509147e2bf48b68d7f059601d405591e915fe1a0c67587f10f663c441ab834b041a21f444183fd10be1d6c3fb8673189a1a9203ac047000645b404082d906e201e42848afd0bf21b4c47d807500ee05ca03cc0810cf2000c03c8d3915f901e657c80470006370c5fd4047947e006c03c8afd15921fec57c80d515ee3aa443d8ead0bf21b6c369808100060fa447d8715010602cc57283f1118a2bfc02386830e4612941f781371b0902ce06a8af7010201e457e8ac915b63aa4441875b0da6000c2ab88c515fd01e600d808101aa2bdc33c800307d21d048e0400380062bdc57d80c9018e2b4a001c07915f22bec5698a3f06aa02cc57f8ceb15fa197c37285f90d06032457288fb0e9e150472b8e9d1f8a24e4001869c816701e457c80d30e7a036c0628af7147e034c57d80c915ca2b4c1aa8da90165036e57d80c915a6036c0638af681b723ec040867900f22be4069913f050e24dc59c801a81a703245728ad315fa1bfc51f888306aa1d6c3a786ac8193020433d80c901a62bf439e8ec10035034e00d80db0192034c57b807915f2020447d80df1d1a26bc13580e58ab609d436a83e50cb63dfc6b281cd03960b5c6f880f681bf1bfc441875b10fa213457d922108321f5a06dc0d315ee035603d834115f9034e06a804d01a50356569807915f2020451f83550cf6035457e80db126d035606a86fe81932b4c57f80c9159228fc1aa857115f5032657f8afb0d06020433d8ad300f22be447d80c919d61a9c0df8afd10d20fbc368885f07ca0dc41ec82cb05b241a46ae8af70bda197c31040c991fa2b4a03cc07b15fa0134313807b00f22bf4250887b1d5a21f442f8aff01020f941b88c9115f501e604080df15ee19e40648ae500f62bf436c801b092201e2064c0df15ee2b6c569853b01ca2bf451f835515b614ec04086ad10e2200c00d89d10191039656986d91ff628fa06fc0df1086220c03d922b15f9037e56d801b0b3617bc57e86d92456220c422875b082a2bea040c08101a701ec57e4081951a037c57c808115ee2bec5fd8cc905c236ca040c0df15f21b645468afb01022b4c37d88830eb6334a040c0e50cee1b4c04080d281cb008c71640d381be2be436c8a8d15fe1a2406940df81be2bdc1a086f701be0394057801281cb037c51f8a8d15ee2bfc36b8ddb15f5037e57d80df15fe2a349058a3e81bf008c37585f900363a34342808281b7124400d404795fe1b5c56d86fb11061d6c0238ae50aae2bea023caff0dae1bec441875b025a2bec34186a50a6a06540238ed681ab23ec2fc88830eb6006c3568c85010614d456d82870a7624ac5728195025a3a32069c9ad147d033e57e80d315fe3c4443e884d019d034e30288fb081a1cfc5f691e91c5a0024135828d1b662be406a830501a503561f5873f1152113c10a869281a73b1400d40cf95ca2bf456d84831382183a063cae5019e2b9433f868315fe034c0598c1310a60fbc0638a3e81a72b9457e85f115b6215490e40cf8be2032e6828ada819316846c892b9147d03161c9870c81671c7430285f1243a0dda058c6d3118902be50985df037102ae60a904e8153101403740a788263002052c9391f8a04848638d6b1c8502561aa84c081170f241d840898202)))) (q (q (ReplayFast.packedGroup 6 0x542cd8371001a156436a80050cf6312c8bd857b01b617b424e847700aa0f246a48e77194a2674327818d0dfe360c43e858b109a1f743048b66800b166c006846107ca22d40058371002a1bd42ac86d5000a0c5c02d917b0fde127465b8010800b0f9445a86d500321c6c00582f304ae00543a9805b0226414c0228371001a166c37a85590daa312c8bd87ef093a060c27c80c1008200fc01580050b06400c32b402b86e2312c324802a807f00fc25a40418c8a191c02040198ab200341f288b5008a002c1b880150b361b544928c4b22f61c6c00c87430cb6105c3a389c31a06060c0c292351be21a4a00cc32f003200ac32883c924ce0da409087430fba2d72015c6f50cae162c06390a08033191432380190e8605f4349865b21ea02d40e740258d5215ea00cc6f503061af41ea83b4801700542cd8667001a00542cd83710dea0f942ac86d5003219ec22f825f0aba022c6258ab919ea180c8e68263124a0c3c67184f900562d740058041184610dc0124041879249e4042400b9896156436a80c5096e162c07a80f30016300a015c0190cf60f942ac86d50dea00342ae801506e2312c30191cd061e098c2cd802b0b160a0c850402b803219ec006845f0aba0f942ac825f01160dc400a859b0dea1b546258603239a249418784f905061f7200cc00d002a0dc437a85590daa312c2f2857a801b00542cd83710dea156436a80410cf6312c00c802b1e3a0124330860300423fdc2a0867b244a2a045ee89cb046a0dac456800d14c10126015801906e20104625867b002a166c2ac86d522f618dc72992250a8208d45b38a61009200244ce8ae104f6381a024c0410cf60dc42a0859b0056312c31b88c10e160f242b6806480570064020867b002a166c1b885590daa00ac8bd8e530a820124022865721de3f5411a8a6118ee0cd41b4800901e10126020867b002a15641b886d522f6150472980190b36489433589ca80570064020867b002a166c330802b0a8248942bc89ca80570054020859b0cf60064330802b244a31dc530831d11b100ae00a80410b3619ec00c8661060e1504912802b079e19841e4831d0012133402b402b8fba03b200cc6d50ab21bd41b880150082312c024802b05fe00647744049a1ae3c7432886028057156437a8371008219ec62586d521ae162c34c804907ca42841da802b0c0247344f084b7061a03d407180f303420da202bc0691a3900ae202802b02b212aa024c1610955010600a859b06e21bd42ac86d50082012400f80211cb6180c02b865121420ed420283c880af01241f28057062e249416b816100be010445a859b0dea2a5410f8d1f0a0e018a024c04107ca22d400a859b06e21bd42ac86d5011615e4625804900c23c7401b8603026e0ac431b86510c921c6c033914b24de0a0c187406787321cac4d38743135610e44cc40638ada3902030c0410dea0dc41da8c4b21420f9436a90870e3501261b88c4b00820f9436a80350bfe1c6c02490a10dea0dc41f280fe80930f941b88c4b0bfe00d419840418af20104022818307ca22d4024817902c6166c030856d0a820192030c3e500ae0c5c0c28183116a0dc476d923b1be2029a024c3711896060c00a86f50ab21b541ce8f9700de326402491cd0b16490c6b9865717aa03944324041808a060c1f288b5002a166c1b886f50ab21b540b0858b0b0e018c0808c4b07e61bf40208925062e47343da828301720f54012404187ca022c70980610032019c73789a71b5a399c6528e731cf6373c5b38041020625fc2d98401071a2b62033c08b0a82272c11a83cf0e8622b4611806682030dc437a86d5020203042a84101830600541f285590daa249472d84cf05b235ca031c16119b5011600a859b0cd500562ce80450cf20f9445a8015030605fc031401587ca19e41b88c4b0b3a011400a85fd0ab2012c37a91fb01ff0cc4063d0870769018e2cd8d32808b0dc46258615002a15642cd83e500c601142bd40638c2a19e436a846705060c4a022c0151f2a166c1e48371189618543098559009619e437a83e50daa0664141842b01620ed41e791c523aa038407a8549162a261c4568044802b1b5437a83710ab2012c19e8183189619e41f280630af6005445a817e80c71b5437a83710ab2012c19e8183189617f44b585fb0cf2166c1f286690e2a1e0406387c1005644144af806317c901c687a80711ce103ee018843081e32f345e88b8f16d609fc5e240ef8cd61c62076c661131d0326224874281730f9417981f313360324218408ba0a6206c7a54065933a39da018c00900ca26742a08e07198238cc6ad8e77057e11044c881911bc100ae01b905902c5002e216800a8023166c00e802b006616741218bdf03060dd42ac86d50dea022c1e480ef143217a48a58ca9002218dc018856d01ee373a018c22117be00c41f280b919ea179c3a140e781da1af410d803f039a17aa033c00d1026298201fc0ed03060dd400e80310dea0e1407a80e30bba14c4296852300ce107c4618405120645b41d482610b460b747728f4b08b6371c5ef91490bc214cc22189ab1322003425e8395134a0cb40ff83fd0fea3d8c7d0803e80cf03b42f385230a5a14c407180f50ba615941ba801d005600c456380f10b3a167c77b88cf01ce012c047859d06ea00c415a8d0d07de03ec07f8c770686) (q (ReplayFast.packedGroup 6 0xd404b837107ee1f3c490897105b22464891895d0b8a247c48b855f0eb900fe37f8034807b013401a4037800e006a01ac07b12d100ce13b88c88063026404e9131124100be344868112f500ae008801a804b1bdc009401985d2000a008c00b07ca15642ce8019002215ec0fa80c100561bc40178c570e4e16640188463004900be01586f107ca00442ac857b23e600bc2fc8982805f00641f2801103e208dc01586f103ea03042ce85590af6166c003800b004a452406a846d030e2a547cc866b03cd00ae2ce859b00160f14015801907ca00440fa80c10b3a15642a7857b008a07c42cd800b0daa00bc33c85410cd23bcc86782b7160a29844c889810fba162c0b8402f8022156400c83e503ea0304012846d0b3a153c2bd80450b36001c2a0899301d900ae2ac80110af600641f281f5018213442cd800b009a3cda008c5790032004433d8b5f111e00ca008c1590b3615641f280190a9e001c0058035133a00ac6c2801107de25e44be8037121d00ae2cd8035133a15042bc83e50b3a00642ac854f00560564003800b007a00bc1e78669099a3a72017c02f0de215bc2598474807b02ac01e83c70d0e2daa01ec555007a103a01ac5410032002c0268555007a00fc2078efb0a8200fc00c8041215e0fbc01a40418016013437f887d1e2a05241b689c106fd00fe2bc81590ab20f9400c854f0b3a002c36a816f007d00d601a800700161bfc43e8f150af200bc02486790081012602680bd178d01060ac81490b3615641f280190a9e2244233861f04d619a41bf836d19ad00d62ce800b009a006401e85410af205642cd855907ca153c36a91ad0fe2174c33f9137007e00bc01a86791122119c30f866917ee1bc471e4035801616742cd83e5003215642a7802b0af2013405e803516cd00fe02680bd0aaa0f946c2801109b602848ec8777123619e4687893c806f1b7c2264035878a03ba019c0c10a0a4b1a015c08d1e96043c0f940198b3600ac051801902c205642b78007001622ac051816102b215bc378859d1c9207240e08d8f096615e4294402b80321674912802b0066009c00c81dd0b3a002c7248007006e00d2019c027003207740f1800707ca1504019921719ea0f540644037805619a40138718806b0f3c25689aa806704842a0867b0a0900ae2bc8018804f167400583c4803315642bd801908c60084019859d0016392400386d5004e1bc454a821b039217ac07a924b0199009e02080190aba15041f2859d0ab215ec0108045091e00d401584770b36002c72480070cc200dc024823d03be009c1ae803f1d9a0acc3378980804f009c18b40498a8214cc327803e808b412c7a5810f03ed01062ac857b0032123c140403796ce03745bd89c9133a04c45e54027861a1c4402040198056028c1f285590daa0714013867b1a7603048b5806b219e0062013c1c50056028c1f285590daa011405d8025006e19e425282d9004e10b41874045838200ac2cd859d00160f9436a81f7008a111c86790b723f60c14013866b106e03ea022c1c501460f942ac8045062e006471484a5052101162cd802b0ab215ec00587110cf21274714830d00830f5418a402b8ab215ec2cd859d0016028c00383e5078e013401581c9038200c4020849d004a38a438181f7061a1f5464a87f907aa17ac4ce869d00922ed44e940418b3a0f942ac867b0182152c38180188063166c0038743199500ae2cd804d0aba072479b40298b3a268c0d540078b36001a004ced9061d001e376800b0052013400385df1d8d001e014800b000e01341f2873f19ea12aa003c3e5001600a4026873f19ea00240058029009a1cfc1f28ccb19ea27bc182807d0682013411e895906821bfc441875b01ba0134003867f12ca1a92014c02b005200ac2ce81d10dda002c1f2855900820f1c01887d5119601144ce85a700e239c44bf80550af6399415182a1011a11646d58d111a1e328434382bb0b0639d202ac5790093315c8258170808b19ec0608503258e122c26e4031806200ac02280490dda156436a854122d62d7c90b8cb702b21e4424581c2809300ac0228541024219ec060916b0af21412022c02b1e6e45ac2bc92c68083167400586d50162341c2a0899d007f19ac1e28e76806300ac2ce83e50daa00bc07491ef126641648ec895112f247cc67780b11a0e394c75089751282120c112402b8b3a00ac376800b1a8900ae00583c7048603dc015800b078e090c07b8031007e172c051824301ee363c02081cd1e09010636a85591a7a335c6ff8892807f156400e8021005619ec24980bf0a0e38a46f88504806322cc782402b8a8226746e640199f7e0c5a008c0371b1e319a002c59d000a00541b886f50ab21b5462589b5066e117a005c6d50dea00142ac825d002a38a414840058b3a1564006857b000a0114005800d0b360dc42ac86d524ce004400c800907962fb44ce802b0a820e7473b402b8a82356c6608d9b1d3a063445d4019801600441578045000a0f941b8800d0ab21b5433d825f0aba341c45a8037030600ac00c80c101ce134a015c371080a452a008c00b008a001431380150b360f941b8800d0dea156436a8867002219ec12f88b5005617a43f7402b87ca19ec45a86f508562c743f7401998460c5a008c009093a016c2a0899d006238cc7038e57049a346a002c0450016) (ReplayFast.packedGroup 6 0x2a9400b814900660e0a01acd5f019e307a019c27714c100c62ce89c680430004026400f810e000a000c0010162008c00086ed0e7e102c39a8ec70da60f8c4cf8c790f910006000802300360044000c99f00022fb405e873f001e0fa401c4001806a460c01080010ada00c45c8828124be25844e540318a4a1fe2000c021001e460c5ae873f0cf600c42208881134200045d1843d1b7100c60108145001e0fa433d83130dee00c42d480468063003c01a80310a5e458c7619038806300848c18b5d0dee00040d983c480431cfc4cf800f07d2008401a869b120e0192010c335036d003e007899f00c5003e01a9183133e1bbc8f48bed0cfe3844033802100621c5c0199141051a15f400784328067103448383b7008100c68f4840d0e7e16a4019844e80431034483803523061bdc39f815f00a20084034846b1d8600c4280406996ba00041db85cb0b4501465ae9183006a241c37b84b700020edc034809124ce0144230406996ba460c4838035096e1bdc00083b702be38445f691e9081a1cfc5f089cb0afa168c05b849318d61cda000c0010fb9019e5f68335081a1bbc01a873f1d69019605e8039807227f201ac99f006a018e05e8bd2806b267c8f486eb015e087c01a829480c315ec75989e880b70574308808280b3016c2fc837124721b4c02c8c5a80930434287804880b70a1c39240598512321c039405791d600644ac40559c5618a2029c685003500be01780d8809300bc3c140478016168a022ce67097639ba020ccef089100fe4db8229168d00f65cc85cd141900e667a8538806b011c6bf401f94aa252c54d400d96ca29cc03d8bbf001a2ee41c68af4801b01ec5df86ff10fa3c54006801f04d6362c57a401f801a29cc03d8bbf0dfe21f478a807315ea346455a812d141e17348fa8b9b02ae26fa006c07b177e2ca400f803500e619dc01c8a0f0b9a2e6c041815d0f9a055c02c85fb001a13fa01cc07b177e00d4039801f177629cc37f88830eb604b455a8f811a8100d600f8bbb165201ec5df803522da16b45de403594e601ec5df86ff11061f1c1358035137e01fc1648355169100d6539826b003e2eec594803916920d5401a4039876e45b420282f104d100d6539807b177e1bfc44187c7058a0a5c59483710db2331200fcb29003e2bd453989bf00fe1bcc03d8bbf0dfe220c3e3803504d60b24163829706e21d741a1895306aa0d445a48ab507c60a1c06f80a8806b17e403d8bbf0dfe21f4039808309862e6c23b814d0e722f3c35b401f96521bcc313807b177e00d41db801f00e61aac5cd85cd141e04b46cb403596922bd4539835500f62efc37f88871006220c3e3887d1e2a4ae47cf81ff006a09ac13b80730d562ad45cd812d0b9a283a01ac2c504a60ca420184510551007e1db890322da1014178401d80e624b42cb8082800300d401c801d022e373c08c8e4701c6038460b8d1317ea02447ca9225003e00847008d49096e13c43138773049a3d8c00084790566360c1d185930ca100e600e8117023639dc60b8d131cde143401a922524ce35247338ef501d6022201ac01d0312045c6e780f9182e344c0d181ad1b0635240fe87a6803b007473d808f00a235240498c171a26068c0d88d8317d2373c07e81890f4d007601c8093182e023c028803d003a2fd401a8e770362306473f8640807b35240d880ea803b007401cc5831cdd007604790eb1cce00e400e8093182e344c22b81b11b9e03f401e8dad0436073c44d85a51ce6144c2738573099100f60178c171a26024c047801f21d6399c0288d49006a39dc0d88dcf01fa115c7b58e01007204a40d18c191b06137c86080ad070a1dbc77f87451cbe462c0004035805e43ac733845700da023c0288d491ed6380401c8093182e344c2758c4709721dcc530880b0912068c6c1826f024e1d2a019c8b91a8d00c66e480530186444c089844e805f00bc01a8963008a448a017c0350066107c026803f008225cc4bd8f1110fa1f4c017803111da00f40058946805f01244ae8035008200cc01f897b0dae00bc319835511b5012601a804112e601cc49f8033083e013401f897b1e2221f41b887d30da6025c37985f9006223b4144828714ba171c4a74041806a0104022cce910c1010601f80350066027c04c809d008a25dc33a86af0d6a238437d887d110e1f4c78a8803226223bc480837d25720dec0ed826b00ee22fa01fc03f12ba00d404e8bfb12c500fe01f887d10be20e401a8033083e0134377809b013e027403c805512e60dc420b9135003619fc33a80490e761acc020894c80ab00d4019841f009a01541b8875d00ae0dc47f180d10e2602ca02bc0350066107c02683710eba015c2a6809710721f4c04d809f0132027402d85d30b6e16d489888e70036017e16c855e80b700d4019841f009a217c681867f226a258a02bc3711efe0fdc1f08713182a0b4a02ac0350066107c20b804c809300fc43e885f006a00cc20f804d0dde027c04e855b12921d742f6867512e501062e985b4806700d437f803310fa258c42f809f013a19cc47f913512ba19fc4b7873f17d500f62e6803b117900ce478803d11ca026404e803f10fa1f4c01982ec807b010445b803d0b9a002c48b4045806a027c04e8c691e21010604f809d007e21f442f8041124619cc4904041807e21f442f83ed007a))) (q (ReplayFast.packedGroup 6 0x1c8200cc0070022000413e875f10a61fac6c440038006006c005801901a600a200cc0090036002c01b801d0032000200ec6eb00a618ba00cc037001a002c00380110be209f430588530fd600b41c1400180022f12007c001001d005e00089c68027000453c401180022bf2006c0011579002e0008f0480130004720400780022f32002c0011661000e5e880018002001400180090015001600d800500161bdc0118027000d0016005801b0002005400d8005000200ec00d91ef001600047228f2100a90016005801b000a002c00d800300020dc48b683e31afe101413487e519e20ed436180650105002e01a801a80130dc42fc8059008606e2003c00307d60004011837100961ed44b64003809a000400180150035000e003801b0006008c25540078036013400086f71f121244261845f0dea15647908e450089000e0008003006a1bd4342801d0075000e00a80348003000400c8bc7000e000c00c8bc324162ada003c001000e004400480191199001e0088019000e38dc004c00b0079001e00880190006001c50883e9007a3c4443d8ead000633ac00c84e317820d0c43e885f0de617242e7800d1712006c33d89110ab60b2c004401180060064009841f002e1b5c788888310f61d6c756803d070a008c8fb800d002225543ff8ceb1f0a459c2ea834b003d004600c85c500222e9a00bc00100322f1a009c6f70026005c02686ff110e200c43e8f15000200640018021001a00c45a98b03257217141118ba922d605640124031800600c400c8afb08362b52018c0030002005c010804d0dfe21f478a8031004a2f7c0e2860d16bd00c600080170cf6000c01080c111ee0a0469f80111bd5009633d83ed02923b6c1c1826b009e32dc16c80a50ea1008602680250dfe21ec75688830eb6006436b802100622d42012c6ff110e200c00c8b530d2a3e7a00bc6ff11061d6c00080190006005c5ca8b53012a00ca00bc0030032005c010800d0836171c5c940218dae01341aa86950eb1005e36b804d0dfe21ec75688830eb60e1400c800316a224746758f8522ce1ffc1a5820d003d001e00c8bc308362d2a000c01b002e1bdc00080070025005e00d8007002e006c012803b00421bbc34284aa802f006c012803b00421bbc00b805d000e156401c403b8dee032c2b640258042006c00086f70049007600e80730c5e47bc02d402586e2105c70890af038a0ebc02092a51269000e00d803b004a000c0128d8680071bfc43e8f150dee19dc2488017000631ec699403b803229d2018d1671f0a00fc67540258046235c00c8a7500061bfc43e8f15025a01cc135828705120e0c0a480490035006600d801900160d0200cc025017a1bfc43d8ead10fa217c42683850002107c00c84710be21d7c54886d70d06324c17d916705d6174c1068255098a1ae42a685b10b760032016c081005a003c0188dbe805b00b40a480010036008437f80570ab64564377887d110e11dc2ca884d100615b4245825f18d600ec2f68609156e28446c08b4a805b0524028801b004245648f780170dde00b44de807280a305240408a171b7e005c71f402b8056008a027c3e51c8636da025c67907ca0dc414382d9207a45b415540498abe19e4030912a807300e4800400980720022022c0390f21010e01c8e54807700e43674035808600d42ce8f94806b00ec01a804304d6375a01dc59d006a010c01e86f7006619dc24885cb002e41442ba83c5009619a47a38044806b00442ce8003007a00d401d8033007a010c02683eb04d61bdc65981490a82117c42884970c361a6402783c50fb900ee01d803c808700f4039801b0c5e18b4419403d809a01e400080bd008621f478a803d0046114a021cf11251900f601e8001017a000c03c80431e2221f478a845280872cd450e8123139900f603c86f70022168a016c48f092e31aa006c07b0019007e1fe87bb00910036006802b007900360068013005a00340288b61003e00f45d9801b0ad61bfc43e88830eb60744356853b0a7a2ac478a87d305de0e0c02185d080a32ecc01e826b00bd00b65d9803d005a09ac028805f803a006a028c051176500b65d9800d009a1bfc443880310fa1f4c01e83e706e22b445458ea322de3232006cbb300be00040068063005a28b47f98a3c805b2ecc02f8001001a00f40168a7080c72ecc02f80bd0002003436b803d0066018c0168afb04f60e048b691ab02920b5c23b848306022e1a016c6ff10fa21343af802d1381018e000800d0dfe21f442686050be61d7c031807480bf2eb402f80230079017e01e812d17062ecc000800d1e22220c3ad8bb10aae00ca01fc34307de14d40bd40258c0a009201ec07b007a00fc0268f04807f00fc03d8f04807f006c0058ab1007a282c00d86ff110e200c5a3838f0b3a00fa01ec03d00f63c1400086ff001a21f443d885f1d5a017c1b883e30372422c5d8406584b2391410c406395663fcc5db405f941601ec01e8f050dfe000400685cf170619ec1f4888306e245b45d882cb17f63b745d7801b08b62f4a028ca8b00322bca01ec07b1e0a006c01e8b25006a3a3201ec0d7164e2bcc506803d183e052c2ce89b8808300e41f283710dde3dfc02f86ce80731b5400d403380f62b6c5b58cf716ce006c01a803300162c62019ccf716ce006c5b586ff10fa3c5456d80231d2a) (q (ReplayFast.packedGroup 2 0x5400687e90eb63504009400f8d060dbc36f8f070fd21f8c3ad8ead0fda32fc7c286a70e461c841c8853d063e0fec01740018006002400d800b000200440038079002e003c23b915902920064006867b008e0f940028edd0fd23c1a007c6830be218248b0884b10a613140078ead0fd644ec1be85d30d62) (ReplayFast.packedGroup 1 0x7b0056000400d80090016156c8a781490922004400189d70705000e000800b0012006c00380030d06156c2d28033229e0524008800f000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37314 : (runProg 6 (evenMask 217) (s37314,get4 s37314 0) p37314).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1.H1 := by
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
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
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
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
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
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
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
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
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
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
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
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
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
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
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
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
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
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
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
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
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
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
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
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
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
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
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3973 := (m.poolC true [11, 13] [2] 0 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4143 := (m.poolC true [19, 35] [4] 0 0 (by decide))
  have Z4145 := (m.poolC true [19, 37] [2] 0 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4189 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4341 := (m.poolC true [26, 47] [2] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4525 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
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
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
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
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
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
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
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
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h48 h52 h56 h64 h84 h90 h93 h100 h107 h108 h112 h117 h120
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u29 := (R u93 Z1447 93)
  have u43 := (R u107 Z2189 107)
  have u44 := (R u108 Z2242 108)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s37314 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3617,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u7 Z714 7),Z5011,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1578,Z6713,Z1578,Z1578⟩,⟨(R u121 Z2548 121),(R (R Z7529 u28 28) u52 52),(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨Z162,Z3861,Z162,Z162⟩,⟨Z884,(R (R Z5189 u84 84) u117 117),Z884,Z884⟩,⟨Z1723,Z6810,Z1723,Z1723⟩,⟨(R u56 Z2826 56),Z7776,(R u56 Z2826 56),(R u56 Z2826 56)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4311 u90 90),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1113,(R Z5406 u90 90),Z1113,Z1113⟩,⟨(R Z1972 u110 110),(R Z6980 u52 52),(R Z1972 u110 110),(R Z1972 u110 110)⟩,Z3102⟩,⟨⟨Z531,(R Z4735 u90 90),Z531,Z531⟩,⟨(R (R Z1313 u30 30) u58 58),Z5716,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R u108 (R u107 Z2219 107) 108),(R Z7252 u28 28),(R u108 (R u107 Z2219 107) 108),(R u108 (R u107 Z2219 107) 108)⟩,Z3386⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3663,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u71 Z751 71),(R Z5053 u117 117),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1614,Z6734,Z1614,Z1614⟩,⟨Z2608,(R Z7594 u28 28),Z2608,Z2608⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3931,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z935,(R Z5243 u117 117),Z935,Z935⟩,⟨(R Z1764 u100 100),(R Z6843 u28 28),(R Z1764 u100 100),(R Z1764 u100 100)⟩,(R Z2877 u117 117)⟩,⟨⟨(R u71 Z370 71),(R Z4455 u117 117),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u7 Z1139 7),(R (R Z5457 u48 48) u112 112),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2010 71),Z7046,(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R (R Z3232 u61 61) u64 64)⟩,⟨⟨Z580,Z4827,Z580,Z580⟩,⟨Z1379,(R (R (R Z5770 u48 48) u112 112) u117 117),Z1379,Z1379⟩,⟨(R u108 Z2284 108),Z7300,(R u108 Z2284 108),(R u108 Z2284 108)⟩,Z3446⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3753,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z806 u112 112),(R (R Z5082 u84 84) u90 90),(R Z806 u112 112),(R Z806 u112 112)⟩,⟨Z1649,Z6752,Z1649,Z1649⟩,⟨Z2648,Z7668,Z2648,Z2648⟩⟩,⟨⟨Z293,(R Z4124 u84 84),Z293,Z293⟩,⟨Z976,Z5301,Z976,Z976⟩,⟨(R (R Z1843 u44 44) u52 52),(R Z6876 u52 52),(R (R Z1843 u44 44) u52 52),(R (R Z1843 u44 44) u52 52)⟩,(R u121 Z2953 121)⟩,⟨⟨(R u65 Z428 65),Z4548,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u71 Z1175 71),(R (R Z5610 u48 48) u112 112),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R (R (R Z2077 u100 100) u112 112) u120 120),Z7123,(R (R (R Z2077 u100 100) u112 112) u120 120),(R (R (R Z2077 u100 100) u112 112) u120 120)⟩,(R u126 Z3303 126)⟩,⟨⟨(R u93 Z628 93),(R (R Z4883 u48 48) u112 112),(R u93 Z628 93),(R u93 Z628 93)⟩,⟨(R (R Z1442 u84 84) u90 90),(R (R Z5838 u48 48) u112 112),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R (R Z2346 u110 110) u125 125),Z7418,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3506⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3805,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u65 Z851 65),(R (R (R (R Z5131 u48 48) u84 84) u100 100) u112 112),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u1 Z1675 1),Z6784,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R (R Z2713 u100 100) u120 120),(R Z7741 u28 28),(R (R Z2713 u100 100) u120 120),(R (R Z2713 u100 100) u120 120)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4187 u84 84),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1077,(R (R Z5361 u90 90) u100 100),Z1077,Z1077⟩,⟨Z1925,Z6896,Z1925,Z1925⟩,(R u57 Z3033 57)⟩,⟨⟨Z484,(R (R (R Z4658 u48 48) u112 112) u117 117),Z484,Z484⟩,⟨(R Z1229 u84 84),(R (R (R Z5680 u48 48) u100 100) u112 112),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z7183,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,Z3341⟩,⟨⟨Z681,(R (R Z4930 u48 48) u112 112),Z681,Z681⟩,⟨(R (R u93 Z1499 93) u125 125),(R Z6022 u52 52),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u107 Z2440 107),(R Z7481 u52 52),(R u107 Z2440 107),(R u107 Z2440 107)⟩,Z3550⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3633,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u7 Z722 7),Z5020,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u93 Z1582 93),Z6718,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),(R Z7566 u52 52),(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩⟩,⟨⟨Z166,Z3866,Z166,Z166⟩,⟨Z909,(R Z5198 u90 90),Z909,Z909⟩,⟨Z1735,(R Z6816 u52 52),Z1735,Z1735⟩,⟨(R u56 Z2830 56),Z7798,(R u56 Z2830 56),(R u56 Z2830 56)⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4341 u48 48) u112 112),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1119,Z5432,Z1119,Z1119⟩,⟨Z1977,Z6991,Z1977,Z1977⟩,(R u108 Z3116 108)⟩,⟨⟨Z546,(R Z4755 u84 84),Z546,Z546⟩,⟨Z1358,(R (R Z5732 u48 48) u112 112),Z1358,Z1358⟩,⟨(R u108 (R u107 Z2223 107) 108),Z7260,(R u108 (R u107 Z2223 107) 108),(R u108 (R u107 Z2223 107) 108)⟩,Z3415⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3690,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z770,(R Z5062 u84 84),Z770,Z770⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z6739,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2629,Z7605,Z2629,Z2629⟩⟩,⟨⟨Z247,(R Z3978 u84 84),Z247,Z247⟩,⟨Z943,(R Z5256 u100 100),Z943,Z943⟩,⟨(R Z1787 u43 43),Z6849,(R Z1787 u43 43),(R Z1787 u43 43)⟩,(R (R u56 (R Z2902 u54 54) 56) u64 64)⟩,⟨⟨(R u1 Z392 1),(R Z4474 u100 100),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u7 Z1146 7),Z5487,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u71 Z2018 71),(R Z7072 u28 28),(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3246⟩,⟨⟨Z584,(R Z4834 u117 117),Z584,Z584⟩,⟨Z1387,Z5778,Z1387,Z1387⟩,⟨(R u46 Z2297 46),(R Z7355 u28 28),(R u46 Z2297 46),(R u46 Z2297 46)⟩,Z3471⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3763,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z810 u112 112),(R (R Z5090 u84 84) u100 100),(R Z810 u112 112),(R Z810 u112 112)⟩,⟨Z1653,Z6757,Z1653,Z1653⟩,⟨Z2655,(R Z7696 u28 28),Z2655,Z2655⟩⟩,⟨⟨(R u7 Z304 7),(R Z4139 u84 84),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R (R Z996 u28 28) u52 52),(R (R (R Z5320 u48 48) u90 90) u112 112),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨Z1893,Z6884,Z1893,Z1893⟩,(R u121 Z2961 121)⟩,⟨⟨Z440,(R (R Z4622 u48 48) u112 112),Z440,Z440⟩,⟨Z1187,Z5631,Z1187,Z1187⟩,⟨(R (R (R Z2081 u100 100) u112 112) u120 120),(R (R Z7135 u28 28) u52 52),(R (R (R Z2081 u100 100) u112 112) u120 120),(R (R (R Z2081 u100 100) u112 112) u120 120)⟩,Z3319⟩,⟨⟨(R u93 Z635 93),(R (R Z4888 u48 48) u112 112),(R u93 Z635 93),(R u93 Z635 93)⟩,⟨(R (R Z1446 u84 84) u90 90),(R (R (R Z5843 u48 48) u112 112) u117 117),(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨(R u62 (R u46 Z2358 46) 62),Z7439,(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,Z3517⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3827,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z859,(R (R (R Z5150 u48 48) u84 84) u112 112),Z859,Z859⟩,⟨(R u65 Z1695 65),Z6788,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R (R Z2717 u84 84) u100 100) u120 120),(R Z7747 u28 28),(R (R (R Z2717 u84 84) u100 100) u120 120),(R (R (R Z2717 u84 84) u100 100) u120 120)⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4226 u48 48) u112 112),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R Z1098 u30 30) u54 54),(R (R (R Z5375 u48 48) u90 90) u112 112),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u46 Z1933 46),Z6910,(R u46 Z1933 46),(R u46 Z1933 46)⟩,(R u121 Z3048 121)⟩,⟨⟨(R Z490 u90 90),(R (R Z4667 u48 48) u112 112),(R Z490 u90 90),(R Z490 u90 90)⟩,⟨(R (R Z1233 u84 84) u120 120),(R (R (R (R Z5689 u48 48) u100 100) u112 112) u117 117),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R u121 Z2128 121),(R Z7200 u52 52),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3355⟩,⟨⟨Z689,(R (R (R Z4945 u48 48) u90 90) u112 112),Z689,Z689⟩,⟨(R u126 Z1541 126),Z6206,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u107 Z2446 107),Z7494,(R u107 Z2446 107),(R u107 Z2446 107)⟩,Z3568⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3644,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u71 Z736 71),(R (R Z5036 u48 48) u112 112),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1589,Z6723,Z1589,Z1589⟩,⟨Z2589,Z7581,Z2589,Z2589⟩⟩,⟨⟨(R (R Z191 u84 84) u100 100),Z3881,(R (R Z191 u84 84) u100 100),(R (R Z191 u84 84) u100 100)⟩,⟨(R (R Z914 u84 84) u90 90),(R Z5207 u90 90),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1755,Z6831,Z1755,Z1755⟩,⟨Z2838,(R Z7810 u52 52),Z2838,Z2838⟩⟩,⟨⟨(R u71 Z362 71),(R Z4421 u100 100),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1125,Z5438,Z1125,Z1125⟩,⟨(R u7 Z1987 7),(R Z6996 u28 28),(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u126 Z3201 126)⟩,⟨⟨Z557,(R (R (R Z4761 u48 48) u84 84) u112 112),Z557,Z557⟩,⟨(R Z1365 u28 28),(R (R Z5737 u48 48) u112 112),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u107 Z2228 107),Z7273,(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z3425⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3703,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z782 u48 48),(R Z5067 u84 84),(R Z782 u48 48),(R Z782 u48 48)⟩,⟨Z1638,Z6743,Z1638,Z1638⟩,⟨(R Z2635 u52 52),(R Z7616 u52 52),(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨Z271,(R Z4036 u117 117),Z271,Z271⟩,⟨Z961,(R (R Z5285 u48 48) u112 112),Z961,Z961⟩,⟨(R Z1791 u43 43),(R Z6861 u52 52),(R Z1791 u43 43),(R Z1791 u43 43)⟩,(R u57 Z2941 57)⟩,⟨⟨(R u1 Z401 1),(R Z4494 u100 100),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u71 Z1161 71),(R (R Z5492 u48 48) u112 112),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u71 Z2023 71),Z7088,(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3257⟩,⟨⟨(R u108 Z590 108),Z4857,(R u108 Z590 108),(R u108 Z590 108)⟩,⟨Z1391,(R (R (R Z5819 u48 48) u112 112) u117 117),Z1391,Z1391⟩,⟨Z2306,Z7377,Z2306,Z2306⟩,Z3489⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3780,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u1 Z823 1),(R (R Z5115 u84 84) u100 100),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1657,Z6764,Z1657,Z1657⟩,⟨Z2659,Z7712,Z2659,Z2659⟩⟩,⟨⟨(R u7 Z312 7),(R Z4147 u84 84),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z1046,(R Z5344 u90 90),Z1046,Z1046⟩,⟨Z1902,Z6888,Z1902,Z1902⟩,(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨Z461,Z4644,Z461,Z461⟩,⟨(R u56 Z1195 56),(R Z5639 u117 117),(R u56 Z1195 56),(R u56 Z1195 56)⟩,⟨(R u57 Z2093 57),Z7147,(R u57 Z2093 57),(R u57 Z2093 57)⟩,Z3325⟩,⟨⟨Z652,(R Z4900 u117 117),Z652,Z652⟩,⟨(R u93 Z1484 93),(R (R Z5852 u48 48) u112 112),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R (R u46 Z2370 46) u48 48),(R Z7452 u28 28),(R (R u46 Z2370 46) u48 48),(R (R u46 Z2370 46) u48 48)⟩,Z3524⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3832,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z869,(R (R Z5168 u84 84) u117 117),Z869,Z869⟩,⟨(R u65 Z1703 65),Z6795,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z7754 u28 28),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4263 u90 90),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1103,(R (R (R Z5390 u48 48) u90 90) u112 112),Z1103,Z1103⟩,⟨Z1956,Z6941,Z1956,Z1956⟩,(R u121 (R u107 Z3058 107) 121)⟩,⟨⟨Z499,(R (R Z4672 u48 48) u112 112),Z499,Z499⟩,⟨(R u121 (R u93 Z1274 93) 121),(R (R Z5698 u100 100) u117 117),(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨(R (R Z2160 u44 44) u58 58),(R Z7217 u28 28),(R (R Z2160 u44 44) u58 58),(R (R Z2160 u44 44) u58 58)⟩,Z3373⟩,⟨⟨(R Z701 u110 110),(R (R Z4984 u48 48) u112 112),(R Z701 u110 110),(R Z701 u110 110)⟩,⟨Z1558,Z6422,Z1558,Z1558⟩,⟨(R u57 Z2512 57),(R Z7510 u52 52),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3579⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3651,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u71 Z745 71),(R (R Z5041 u48 48) u112 112),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u93 Z1594 93),(R Z6729 u52 52),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨Z2599,(R Z7589 u28 28),Z2599,Z2599⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3886,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z919,(R Z5218 u117 117),Z919,Z919⟩,⟨(R Z1759 u100 100),(R Z6839 u28 28),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R (R Z2873 u117 117) u120 120),Z7841,(R (R Z2873 u117 117) u120 120),(R (R Z2873 u117 117) u120 120)⟩⟩,⟨⟨(R u71 Z366 71),Z4439,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1129,(R (R (R Z5447 u48 48) u100 100) u112 112),Z1129,Z1129⟩,⟨(R u7 Z1995 7),(R Z7020 u52 52),(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u126 Z3208 126)⟩,⟨⟨Z575,(R Z4780 u117 117),Z575,Z575⟩,⟨Z1372,Z5762,Z1372,Z1372⟩,⟨(R u107 Z2241 107),Z7284,(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z3437⟩⟩,⟨⟨⟨Z35,Z3735,Z35,Z35⟩,⟨Z795,(R (R Z5075 u84 84) u90 90),Z795,Z795⟩,⟨Z1642,Z6748,Z1642,Z1642⟩,⟨Z2644,(R Z7641 u52 52),Z2644,Z2644⟩⟩,⟨⟨Z289,(R Z4075 u100 100),Z289,Z289⟩,⟨(R Z968 u84 84),(R (R Z5293 u48 48) u112 112),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1819,Z6868,Z1819,Z1819⟩,(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨⟨(R u65 Z421 65),(R (R Z4527 u48 48) u112 112),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u71 Z1169 71),(R (R (R Z5591 u48 48) u100 100) u112 112),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u56 Z2036 56),Z7100,(R u56 Z2036 56),(R u56 Z2036 56)⟩,(R Z3261 u125 125)⟩,⟨⟨Z599,Z4877,Z599,Z599⟩,⟨Z1427,Z5827,Z1427,Z1427⟩,⟨Z2336,Z7404,Z2336,Z2336⟩,Z3500⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3787,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u65 Z843 65),(R Z5121 u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u1 Z1666 1),Z6779,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2663,(R Z7732 u52 52),Z2663,Z2663⟩⟩,⟨⟨(R u7 Z317 7),(R Z4172 u84 84),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u93 Z1054 93),(R (R Z5355 u90 90) u100 100),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨(R Z1921 u117 117),Z6892,(R Z1921 u117 117),(R Z1921 u117 117)⟩,(R u57 Z3020 57)⟩,⟨⟨Z473,(R (R Z4652 u48 48) u112 112),Z473,Z473⟩,⟨(R u56 Z1202 56),(R (R Z5659 u100 100) u117 117),(R u56 Z1202 56),(R u56 Z1202 56)⟩,⟨(R u121 (R u107 Z2112 107) 121),Z7158,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,Z3333⟩,⟨⟨Z663,(R (R Z4917 u84 84) u117 117),Z663,Z663⟩,⟨(R (R u93 Z1495 93) u125 125),Z5958,(R (R u93 Z1495 93) u125 125),(R (R u93 Z1495 93) u125 125)⟩,⟨(R Z2425 u48 48),Z7468,(R Z2425 u48 48),(R Z2425 u48 48)⟩,Z3534⟩⟩,⟨⟨⟨Z156,Z3854,Z156,Z156⟩,⟨Z877,(R (R (R Z5176 u48 48) u84 84) u112 112),Z877,Z877⟩,⟨Z1713,Z6806,Z1713,Z1713⟩,⟨(R u126 Z2816 126),(R Z7762 u28 28),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z334,(R (R (R Z4287 u48 48) u90 90) u112 112),Z334,Z334⟩,⟨Z1108,(R (R (R Z5398 u48 48) u90 90) u112 112),Z1108,Z1108⟩,⟨Z1963,(R Z6961 u28 28),Z1963,Z1963⟩,(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64)⟩,⟨⟨(R Z519 u43 43),(R Z4716 u117 117),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R u121 (R u93 Z1280 93) 121),(R (R Z5704 u100 100) u117 117),(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨(R u108 Z2177 108),Z7243,(R u108 Z2177 108),(R u108 Z2177 108)⟩,Z3380⟩,⟨⟨Z705,(R Z5001 u100 100),Z705,Z705⟩,⟨Z1571,Z6610,Z1571,Z1571⟩,⟨(R u121 Z2535 121),(R Z7520 u52 52),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3611⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3619,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u7 Z716 7),(R (R Z5014 u48 48) u112 112),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1579 u29 29),Z6714,(R Z1579 u29 29),(R Z1579 u29 29)⟩,⟨(R Z2556 u117 117),Z7532,(R Z2556 u117 117),(R Z2556 u117 117)⟩⟩,⟨⟨Z163,Z3862,Z163,Z163⟩,⟨Z885,(R Z5193 u90 90),Z885,Z885⟩,⟨Z1724,Z6811,Z1724,Z1724⟩,⟨(R u56 Z2827 56),Z7777,(R u56 Z2827 56),(R u56 Z2827 56)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4321 u100 100),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1114,(R Z5407 u90 90),Z1114,Z1114⟩,⟨(R Z1974 u110 110),(R Z6982 u28 28),(R Z1974 u110 110),(R Z1974 u110 110)⟩,(R u108 Z3107 108)⟩,⟨⟨(R u107 Z535 107),Z4738,(R u107 Z535 107),(R u107 Z535 107)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R Z5725 u48 48) u112 112),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u108 (R u107 Z2220 107) 108),(R (R Z7255 u28 28) u52 52),(R u108 (R u107 Z2220 107) 108),(R u108 (R u107 Z2220 107) 108)⟩,Z3388⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3665,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z758,(R (R Z5057 u84 84) u90 90),Z758,Z758⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z6735,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2611,(R (R Z7595 u28 28) u52 52),Z2611,Z2611⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z3947 u48 48) u112 112),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z938,Z5245,Z938,Z938⟩,⟨Z1765,(R Z6845 u28 28),Z1765,Z1765⟩,(R u56 Z2888 56)⟩,⟨⟨Z386,Z4467,Z386,Z386⟩,⟨(R u7 Z1141 7),(R (R Z5466 u48 48) u112 112),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2012 71),Z7048,(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R (R Z3233 u61 61) u64 64)⟩,⟨⟨(R u108 Z581 108),Z4828,(R u108 Z581 108),(R u108 Z581 108)⟩,⟨Z1381,(R (R Z5772 u48 48) u112 112),Z1381,Z1381⟩,⟨(R (R u108 (R Z2294 u100 100) 108) u112 112),(R Z7322 u28 28),(R (R u108 (R Z2294 u100 100) 108) u112 112),(R (R u108 (R Z2294 u100 100) 108) u112 112)⟩,Z3449⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3754,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z807 u112 112),(R (R Z5086 u84 84) u90 90),(R Z807 u112 112),(R Z807 u112 112)⟩,⟨Z1650,Z6753,Z1650,Z1650⟩,⟨Z2649,(R Z7690 u28 28),Z2649,Z2649⟩⟩,⟨⟨Z294,(R (R Z4126 u84 84) u90 90),Z294,Z294⟩,⟨Z982,Z5302,Z982,Z982⟩,⟨(R (R Z1844 u44 44) u52 52),Z6877,(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,(R u121 Z2955 121)⟩,⟨⟨(R u65 Z430 65),(R (R Z4562 u48 48) u112 112),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1182,(R Z5613 u117 117),Z1182,Z1182⟩,⟨(R (R Z2078 u100 100) u112 112),(R Z7126 u52 52),(R (R Z2078 u100 100) u112 112),(R (R Z2078 u100 100) u112 112)⟩,(R (R Z3315 u112 112) u120 120)⟩,⟨⟨Z629,(R (R Z4884 u48 48) u112 112),Z629,Z629⟩,⟨(R Z1443 u90 90),(R (R (R Z5839 u48 48) u112 112) u117 117),(R Z1443 u90 90),(R Z1443 u90 90)⟩,⟨(R Z2347 u125 125),Z7427,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3509⟩⟩,⟨⟨⟨Z87,Z3806,Z87,Z87⟩,⟨(R u65 Z853 65),(R (R Z5137 u84 84) u100 100),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u65 Z1689 65),Z6785,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R Z2714 u84 84) u120 120),(R Z7742 u28 28),(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4189 u90 90),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1079,(R (R Z5362 u90 90) u100 100),Z1079,Z1079⟩,⟨(R u46 Z1926 46),Z6898,(R u46 Z1926 46),(R u46 Z1926 46)⟩,(R u121 Z3045 121)⟩,⟨⟨(R Z487 u90 90),(R (R (R Z4659 u48 48) u112 112) u117 117),(R Z487 u90 90),(R Z487 u90 90)⟩,⟨(R (R Z1230 u84 84) u120 120),(R Z5685 u100 100),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z7192 u28 28),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,Z3351⟩,⟨⟨Z683,(R Z4933 u117 117),Z683,Z683⟩,⟨(R u126 (R u93 Z1530 93) 126),Z6030,(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨Z2441,(R Z7488 u52 52),Z2441,Z2441⟩,Z3563⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3635,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u7 Z723 7),(R (R Z5029 u48 48) u112 112),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u93 Z1583 93),Z6720,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),(R Z7568 u28 28),(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R Z188 u84 84),Z3868,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z5200 u90 90),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1743,(R Z6819 u28 28),Z1743,Z1743⟩,⟨(R u56 Z2832 56),Z7800,(R u56 Z2832 56),(R u56 Z2832 56)⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4342 u48 48) u112 112),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1121,Z5433,Z1121,Z1121⟩,⟨(R u7 Z1981 7),(R Z6993 u28 28),(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u108 Z3117 108)⟩,⟨⟨Z547,(R (R Z4756 u84 84) u100 100),Z547,Z547⟩,⟨Z1361,(R (R Z5733 u48 48) u112 112),Z1361,Z1361⟩,⟨(R u108 (R u107 Z2224 107) 108),Z7265,(R u108 (R u107 Z2224 107) 108),(R u108 (R u107 Z2224 107) 108)⟩,Z3418⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3691,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z775,(R Z5063 u84 84),Z775,Z775⟩,⟨Z1633,Z6740,Z1633,Z1633⟩,⟨Z2632,Z7607,Z2632,Z2632⟩⟩,⟨⟨Z268,Z4006,Z268,Z268⟩,⟨Z954,(R (R Z5261 u48 48) u112 112),Z954,Z954⟩,⟨Z1788,Z6851,Z1788,Z1788⟩,(R (R u56 (R Z2903 u52 52) 56) u64 64)⟩,⟨⟨(R u1 Z395 1),(R Z4483 u100 100),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u7 Z1148 7),(R (R Z5488 u48 48) u112 112),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u71 Z2019 71),Z7075,(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3247⟩,⟨⟨(R u108 Z585 108),(R (R (R Z4842 u48 48) u100 100) u112 112),(R u108 Z585 108),(R u108 Z585 108)⟩,⟨Z1388,(R Z5784 u117 117),Z1388,Z1388⟩,⟨(R u46 Z2299 46),(R Z7357 u28 28),(R u46 Z2299 46),(R u46 Z2299 46)⟩,Z3472⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3775,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z811,(R Z5091 u84 84),Z811,Z811⟩,⟨Z1654,Z6758,Z1654,Z1654⟩,⟨Z2656,Z7698,Z2656,Z2656⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z4142 u84 84) u100 100),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1023,(R (R Z5340 u90 90) u100 100),Z1023,Z1023⟩,⟨Z1894,Z6885,Z1894,Z1894⟩,(R u121 Z2962 121)⟩,⟨⟨Z452,(R (R Z4624 u48 48) u112 112),Z452,Z452⟩,⟨(R u56 Z1189 56),(R (R Z5632 u48 48) u112 112),(R u56 Z1189 56),(R u56 Z1189 56)⟩,⟨(R (R (R Z2082 u100 100) u112 112) u120 120),Z7138,(R (R (R Z2082 u100 100) u112 112) u120 120),(R (R (R Z2082 u100 100) u112 112) u120 120)⟩,Z3321⟩,⟨⟨(R u93 Z641 93),(R Z4890 u117 117),(R u93 Z641 93),(R u93 Z641 93)⟩,⟨(R u93 Z1475 93),(R (R Z5845 u48 48) u112 112),(R u93 Z1475 93),(R u93 Z1475 93)⟩,⟨(R u62 (R u46 Z2365 46) 62),(R Z7446 u28 28),(R u62 (R u46 Z2365 46) 62),(R u62 (R u46 Z2365 46) 62)⟩,Z3519⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3828,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z864,(R (R Z5153 u84 84) u117 117),Z864,Z864⟩,⟨(R u65 Z1698 65),Z6790,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R (R Z2718 u84 84) u100 100) u120 120),(R Z7749 u28 28),(R (R (R Z2718 u84 84) u100 100) u120 120),(R (R (R Z2718 u84 84) u100 100) u120 120)⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4228 u48 48) u112 112),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R Z1100 u30 30) u54 54),(R (R Z5378 u90 90) u117 117),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z1937,Z6912,Z1937,Z1937⟩,(R u121 Z3055 121)⟩,⟨⟨(R Z491 u90 90),(R (R Z4668 u48 48) u112 112),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R (R Z1234 u84 84) u120 120),(R (R (R Z5691 u48 48) u100 100) u112 112),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨Z2136,Z7208,Z2136,Z2136⟩,Z3357⟩,⟨⟨Z690,Z4953,Z690,Z690⟩,⟨(R u126 Z1542 126),Z6266,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R Z2451 u112 112),Z7496,(R Z2451 u112 112),(R Z2451 u112 112)⟩,Z3570⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3645,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u71 Z739 71),(R (R Z5037 u48 48) u112 112),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u93 Z1590 93),Z6724,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2590,Z7583,Z2590,Z2590⟩⟩,⟨⟨(R (R Z192 u84 84) u100 100),Z3882,(R (R Z192 u84 84) u100 100),(R (R Z192 u84 84) u100 100)⟩,⟨(R Z915 u90 90),Z5209,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1756,Z6832,Z1756,Z1756⟩,⟨Z2868,(R Z7817 u52 52),Z2868,Z2868⟩⟩,⟨⟨(R u71 Z363 71),(R Z4422 u100 100),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1126,(R Z5443 u100 100),Z1126,Z1126⟩,⟨(R u7 Z1990 7),(R (R Z6999 u28 28) u52 52),(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u126 Z3203 126)⟩,⟨⟨(R (R Z570 u28 28) u44 44),(R Z4762 u84 84),(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,⟨Z1368,(R Z5739 u117 117),Z1368,Z1368⟩,⟨(R u107 Z2230 107),Z7275,(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z3427⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3708,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z783 u48 48),(R (R Z5069 u84 84) u117 117),(R Z783 u48 48),(R Z783 u48 48)⟩,⟨Z1639,Z6745,Z1639,Z1639⟩,⟨Z2640,(R Z7625 u52 52),Z2640,Z2640⟩⟩,⟨⟨Z272,Z4042,Z272,Z272⟩,⟨(R Z964 u84 84),(R Z5288 u117 117),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u107 Z1805 107),Z6862,(R u107 Z1805 107),(R u107 Z1805 107)⟩,(R u57 Z2945 57)⟩,⟨⟨(R u1 Z402 1),(R Z4508 u100 100),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u71 Z1163 71),(R (R Z5493 u48 48) u112 112),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2024,Z7090,Z2024,Z2024⟩,(R Z3258 u125 125)⟩,⟨⟨(R u108 Z591 108),(R (R Z4861 u48 48) u112 112),(R u108 Z591 108),(R u108 Z591 108)⟩,⟨Z1392,(R (R Z5821 u48 48) u112 112),Z1392,Z1392⟩,⟨Z2310,Z7378,Z2310,Z2310⟩,Z3491⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3783,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u1 Z825 1),(R Z5116 u84 84),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1658,Z6766,Z1658,Z1658⟩,⟨Z2660,Z7713,Z2660,Z2660⟩⟩,⟨⟨(R u7 Z314 7),(R Z4150 u84 84),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R Z1047 u29 29),(R (R (R Z5345 u48 48) u90 90) u112 112),(R Z1047 u29 29),(R Z1047 u29 29)⟩,⟨Z1908,Z6889,Z1908,Z1908⟩,(R u126 (R u121 Z2996 121) 126)⟩,⟨⟨Z462,Z4648,Z462,Z462⟩,⟨(R u56 Z1197 56),Z5642,(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R u57 Z2100 57),Z7152,(R u57 Z2100 57),(R u57 Z2100 57)⟩,Z3326⟩,⟨⟨Z653,Z4903,Z653,Z653⟩,⟨(R u93 Z1485 93),(R Z5864 u117 117),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2401,Z7454,Z2401,Z2401⟩,Z3528⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3833,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z871,(R Z5171 u84 84),Z871,Z871⟩,⟨(R u65 Z1704 65),(R Z6796 u28 28),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2743 u54 54) u61 61),(R (R Z7757 u28 28) u52 52),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4266 u90 90) u100 100),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1105,(R Z5391 u90 90),Z1105,Z1105⟩,⟨Z1957,(R Z6949 u28 28),Z1957,Z1957⟩,(R u121 Z3059 121)⟩,⟨⟨Z514,(R Z4679 u117 117),Z514,Z514⟩,⟨(R u121 Z1276 121),(R Z5700 u100 100),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u108 Z2164 108),Z7220,(R u108 Z2164 108),(R u108 Z2164 108)⟩,Z3375⟩,⟨⟨(R Z702 u110 110),Z4990,(R Z702 u110 110),(R Z702 u110 110)⟩,⟨Z1559,(R Z6550 u28 28),Z1559,Z1559⟩,⟨(R u57 Z2515 57),(R Z7512 u28 28),(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3606⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3656,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u71 Z746 71),(R Z5043 u117 117),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u93 Z1595 93),Z6731,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨Z2602,(R Z7590 u28 28),Z2602,Z2602⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3895,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z924,Z5239,Z924,Z924⟩,⟨(R Z1760 u100 100),(R Z6840 u28 28),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R (R Z2874 u117 117) u120 120),(R Z7842 u52 52),(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z4442 u48 48) u112 112),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u7 Z1132 7),(R Z5448 u100 100),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1996 7),(R Z7029 u52 52),(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u126 (R (R Z3210 u110 110) u125 125) 126)⟩,⟨⟨Z577,(R Z4786 u90 90),Z577,Z577⟩,⟨Z1373,Z5767,Z1373,Z1373⟩,⟨(R u108 (R u107 Z2271 107) 108),(R Z7285 u52 52),(R u108 (R u107 Z2271 107) 108),(R u108 (R u107 Z2271 107) 108)⟩,Z3441⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3749,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z796,(R (R Z5077 u84 84) u90 90),Z796,Z796⟩,⟨Z1643,Z6749,Z1643,Z1643⟩,⟨Z2645,(R Z7647 u28 28),Z2645,Z2645⟩⟩,⟨⟨Z290,(R (R Z4094 u48 48) u112 112),Z290,Z290⟩,⟨Z969,(R (R (R Z5294 u48 48) u112 112) u117 117),Z969,Z969⟩,⟨Z1822,Z6869,Z1822,Z1822⟩,(R u121 Z2949 121)⟩,⟨⟨(R u65 Z422 65),(R (R Z4528 u48 48) u112 112),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u71 Z1171 71),(R (R Z5594 u100 100) u117 117),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u56 Z2042 56),Z7102,(R u56 Z2042 56),(R u56 Z2042 56)⟩,(R Z3263 u125 125)⟩,⟨⟨(R Z620 u29 29),(R Z4879 u117 117),(R Z620 u29 29),(R Z620 u29 29)⟩,⟨Z1430,Z5831,Z1430,Z1430⟩,⟨(R (R Z2342 u110 110) u125 125),Z7406,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3501⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3789,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u65 Z845 65),(R (R Z5123 u84 84) u117 117),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u1 Z1668 1),Z6780,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2664,(R Z7734 u28 28),Z2664,Z2664⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4175 u84 84) u117 117),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u93 Z1060 93),(R (R (R (R Z5356 u48 48) u90 90) u100 100) u112 112),(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨(R Z1922 u117 117),Z6893,(R Z1922 u117 117),(R Z1922 u117 117)⟩,(R u57 Z3022 57)⟩,⟨⟨Z477,(R (R Z4654 u48 48) u112 112),Z477,Z477⟩,⟨Z1203,(R Z5661 u100 100),Z1203,Z1203⟩,⟨(R u121 Z2115 121),(R Z7165 u52 52),(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3335⟩,⟨⟨(R u46 Z665 46),(R Z4920 u84 84),(R u46 Z665 46),(R u46 Z665 46)⟩,⟨(R (R u93 Z1496 93) u125 125),Z5962,(R (R u93 Z1496 93) u125 125),(R (R u93 Z1496 93) u125 125)⟩,⟨(R (R Z2426 u43 43) u48 48),Z7469,(R (R Z2426 u43 43) u48 48),(R (R Z2426 u43 43) u48 48)⟩,Z3545⟩⟩,⟨⟨⟨Z159,Z3858,Z159,Z159⟩,⟨Z879,(R (R (R Z5177 u48 48) u84 84) u112 112),Z879,Z879⟩,⟨Z1714,Z6807,Z1714,Z1714⟩,⟨(R u126 Z2818 126),(R (R Z7766 u28 28) u52 52),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u7 Z335 7),(R (R (R Z4288 u48 48) u90 90) u112 112),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1109,(R (R (R (R Z5399 u48 48) u90 90) u112 112) u117 117),Z1109,Z1109⟩,⟨Z1966,Z6964,Z1966,Z1966⟩,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩,⟨⟨(R u107 Z523 107),(R Z4719 u117 117),(R u107 Z523 107),(R u107 Z523 107)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z5707 u100 100),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R Z2187 u110 110),(R Z7246 u52 52),(R Z2187 u110 110),(R Z2187 u110 110)⟩,Z3382⟩,⟨⟨(R u7 Z707 7),(R (R Z5005 u48 48) u112 112),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1572,Z6634,Z1572,Z1572⟩,⟨(R u121 Z2541 121),Z7521,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3620,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u7 Z719 7),Z5015,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u93 Z1580 93),Z6716,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2560,Z7547,Z2560,Z2560⟩⟩,⟨⟨Z164,Z3863,Z164,Z164⟩,⟨Z887,(R Z5195 u90 90),Z887,Z887⟩,⟨Z1728,Z6812,Z1728,Z1728⟩,⟨(R u56 Z2828 56),(R Z7780 u52 52),(R u56 Z2828 56),(R u56 Z2828 56)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4322 u100 100),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1115,(R Z5411 u90 90),Z1115,Z1115⟩,⟨(R Z1975 u110 110),Z6985,(R Z1975 u110 110),(R Z1975 u110 110)⟩,(R u108 Z3114 108)⟩,⟨⟨(R u107 Z538 107),(R (R Z4744 u48 48) u112 112),(R u107 Z538 107),(R u107 Z538 107)⟩,⟨Z1341,Z5726,Z1341,Z1341⟩,⟨(R u108 (R u107 Z2221 107) 108),(R Z7256 u28 28),(R u108 (R u107 Z2221 107) 108),(R u108 (R u107 Z2221 107) 108)⟩,Z3390⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3670,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z761,(R Z5060 u84 84),Z761,Z761⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z6737,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2612,(R Z7596 u28 28),Z2612,Z2612⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3973,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z940,(R (R (R Z5251 u48 48) u100 100) u112 112),Z940,Z940⟩,⟨Z1768,(R (R Z6846 u28 28) u52 52),Z1768,Z1768⟩,(R (R u56 (R (R Z2899 u52 52) u54 54) 56) u64 64)⟩,⟨⟨Z387,(R Z4469 u100 100),Z387,Z387⟩,⟨(R u7 Z1143 7),(R (R Z5481 u48 48) u112 112),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u71 Z2013 71),(R Z7051 u52 52),(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R (R Z3234 u61 61) u64 64)⟩,⟨⟨(R u108 Z582 108),(R (R Z4831 u48 48) u112 112),(R u108 Z582 108),(R u108 Z582 108)⟩,⟨Z1384,(R (R Z5773 u48 48) u112 112),Z1384,Z1384⟩,⟨Z2295,Z7325,Z2295,Z2295⟩,Z3469⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3756,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z808 u112 112),(R (R Z5087 u84 84) u90 90),(R Z808 u112 112),(R Z808 u112 112)⟩,⟨Z1651,(R Z6754 u28 28),Z1651,Z1651⟩,⟨Z2651,(R Z7692 u28 28),Z2651,Z2651⟩⟩,⟨⟨Z295,(R Z4130 u84 84),Z295,Z295⟩,⟨(R (R Z992 u28 28) u52 52),(R Z5314 u90 90),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨Z1871,(R Z6881 u52 52),Z1871,Z1871⟩,(R u121 Z2956 121)⟩,⟨⟨(R u65 Z431 65),(R (R Z4564 u48 48) u112 112),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1183,Z5616,Z1183,Z1183⟩,⟨(R (R Z2079 u100 100) u120 120),(R Z7130 u28 28),(R (R Z2079 u100 100) u120 120),(R (R Z2079 u100 100) u120 120)⟩,Z3317⟩,⟨⟨(R u93 Z631 93),(R (R (R Z4885 u48 48) u112 112) u117 117),(R u93 Z631 93),(R u93 Z631 93)⟩,⟨(R (R Z1444 u84 84) u90 90),(R (R Z5841 u48 48) u112 112),(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨(R u62 (R u46 Z2354 46) 62),(R Z7434 u28 28),(R u62 (R u46 Z2354 46) 62),(R u62 (R u46 Z2354 46) 62)⟩,Z3510⟩⟩,⟨⟨⟨Z88,Z3823,Z88,Z88⟩,⟨(R u65 Z854 65),(R (R (R Z5141 u48 48) u84 84) u112 112),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u65 Z1692 65),Z6786,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R (R Z2715 u84 84) u100 100) u120 120),(R Z7743 u28 28),(R (R (R Z2715 u84 84) u100 100) u120 120),(R (R (R Z2715 u84 84) u100 100) u120 120)⟩⟩,⟨⟨(R u71 Z324 71),Z4203,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1082,(R (R (R Z5366 u48 48) u90 90) u112 112),Z1082,Z1082⟩,⟨Z1928,(R Z6899 u52 52),Z1928,Z1928⟩,(R u121 Z3046 121)⟩,⟨⟨Z488,(R (R (R Z4660 u48 48) u112 112) u117 117),Z488,Z488⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z5686 u100 100),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z7195,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,Z3352⟩,⟨⟨Z684,(R Z4937 u90 90),Z684,Z684⟩,⟨(R u126 (R u93 Z1535 93) 126),Z6074,(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨Z2443,Z7490,Z2443,Z2443⟩,Z3564⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3641,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u7 Z725 7),Z5030,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1586,(R Z6721 u28 28),Z1586,Z1586⟩,⟨(R (R Z2585 u54 54) u58 58),Z7571,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩⟩,⟨⟨(R Z189 u100 100),Z3875,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R (R Z912 u84 84) u90 90),(R (R (R Z5201 u48 48) u90 90) u112 112),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1744,Z6822,Z1744,Z1744⟩,⟨(R u56 Z2834 56),(R Z7801 u52 52),(R u56 Z2834 56),(R u56 Z2834 56)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4343 u48 48) u112 112),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1123,(R (R Z5436 u48 48) u112 112),Z1123,Z1123⟩,⟨(R u7 Z1984 7),(R Z6994 u28 28),(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z3119⟩,⟨⟨Z548,(R Z4757 u84 84),Z548,Z548⟩,⟨(R Z1363 u28 28),(R (R (R Z5734 u48 48) u112 112) u117 117),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u108 (R u107 Z2225 107) 108),Z7267,(R u108 (R u107 Z2225 107) 108),(R u108 (R u107 Z2225 107) 108)⟩,Z3422⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3692,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z779,(R Z5065 u84 84),Z779,Z779⟩,⟨Z1634,Z6741,Z1634,Z1634⟩,⟨Z2633,Z7612,Z2633,Z2633⟩⟩,⟨⟨Z269,(R (R Z4022 u48 48) u112 112),Z269,Z269⟩,⟨Z956,(R (R Z5270 u48 48) u112 112),Z956,Z956⟩,⟨(R Z1789 u43 43),(R Z6854 u52 52),(R Z1789 u43 43),(R Z1789 u43 43)⟩,(R (R u56 (R (R Z2904 u52 52) u54 54) 56) u64 64)⟩,⟨⟨(R u1 Z396 1),(R (R (R Z4486 u48 48) u100 100) u112 112),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u7 Z1149 7),(R (R Z5489 u48 48) u112 112),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u71 Z2021 71),(R Z7080 u52 52),(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3255⟩,⟨⟨(R u108 Z587 108),(R (R Z4852 u48 48) u112 112),(R u108 Z587 108),(R u108 Z587 108)⟩,⟨Z1389,(R (R Z5817 u48 48) u112 112),Z1389,Z1389⟩,⟨(R u46 Z2300 46),(R (R Z7360 u28 28) u52 52),(R u46 Z2300 46),(R u46 Z2300 46)⟩,Z3475⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3776,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u1 Z814 1),(R (R (R Z5095 u48 48) u84 84) u112 112),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1655,Z6759,Z1655,Z1655⟩,⟨Z2657,Z7705,Z2657,Z2657⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4143 u84 84) u100 100),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1030,(R Z5341 u90 90),Z1030,Z1030⟩,⟨Z1897,Z6886,Z1897,Z1897⟩,(R u121 Z2963 121)⟩,⟨⟨Z456,Z4627,Z456,Z456⟩,⟨(R u56 Z1191 56),(R (R (R Z5634 u48 48) u112 112) u117 117),(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨Z2083,(R Z7143 u52 52),Z2083,Z2083⟩,Z3322⟩,⟨⟨(R u93 Z644 93),Z4893,(R u93 Z644 93),(R u93 Z644 93)⟩,⟨(R u93 Z1476 93),(R (R (R Z5848 u48 48) u112 112) u117 117),(R u93 Z1476 93),(R u93 Z1476 93)⟩,⟨(R u62 (R u46 Z2367 46) 62),(R Z7448 u28 28),(R u62 (R u46 Z2367 46) 62),(R u62 (R u46 Z2367 46) 62)⟩,Z3521⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3829,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z866,(R Z5156 u84 84),Z866,Z866⟩,⟨(R u65 Z1700 65),(R Z6791 u52 52),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2735,(R Z7751 u28 28),Z2735,Z2735⟩⟩,⟨⟨(R u71 Z328 71),(R Z4239 u117 117),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5380 u90 90),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1951,Z6925,Z1951,Z1951⟩,(R u121 (R u107 Z3056 107) 121)⟩,⟨⟨(R Z492 u90 90),(R (R Z4670 u48 48) u112 112),(R Z492 u90 90),(R Z492 u90 90)⟩,⟨Z1235,(R (R (R Z5692 u48 48) u100 100) u112 112),Z1235,Z1235⟩,⟨(R u46 Z2141 46),Z7210,(R u46 Z2141 46),(R u46 Z2141 46)⟩,Z3359⟩,⟨⟨Z692,(R Z4954 u100 100),Z692,Z692⟩,⟨(R u126 Z1546 126),Z6322,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2507,(R Z7499 u52 52),Z2507,Z2507⟩,Z3572⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3647,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u71 Z740 71),(R (R (R Z5038 u48 48) u112 112) u117 117),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u93 Z1591 93),Z6725,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2596,(R Z7586 u52 52),Z2596,Z2596⟩⟩,⟨⟨(R (R Z193 u84 84) u100 100),Z3883,(R (R Z193 u84 84) u100 100),(R (R Z193 u84 84) u100 100)⟩,⟨(R (R Z916 u84 84) u90 90),(R Z5210 u100 100),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1757,Z6834,Z1757,Z1757⟩,⟨Z2869,(R Z7825 u52 52),Z2869,Z2869⟩⟩,⟨⟨(R u71 Z364 71),(R Z4423 u100 100),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1127,(R Z5444 u100 100),Z1127,Z1127⟩,⟨(R u7 Z1992 7),Z7011,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u126 Z3204 126)⟩,⟨⟨(R (R Z572 u28 28) u44 44),(R (R Z4764 u84 84) u117 117),(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨Z1369,Z5742,Z1369,Z1369⟩,⟨(R u107 Z2232 107),(R Z7276 u52 52),(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z3428⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3712,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z784 u48 48),(R Z5071 u84 84),(R Z784 u48 48),(R Z784 u48 48)⟩,⟨Z1640,(R Z6746 u52 52),Z1640,Z1640⟩,⟨Z2642,(R Z7632 u52 52),Z2642,Z2642⟩⟩,⟨⟨Z287,(R Z4052 u84 84),Z287,Z287⟩,⟨(R Z966 u84 84),Z5291,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u107 Z1808 107),Z6864,(R u107 Z1808 107),(R u107 Z1808 107)⟩,(R u57 Z2946 57)⟩,⟨⟨(R u65 Z415 65),(R (R Z4525 u48 48) u112 112),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u71 Z1165 71),Z5498,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2030,(R Z7093 u52 52),Z2030,Z2030⟩,(R Z3259 u125 125)⟩,⟨⟨(R u108 Z592 108),(R Z4864 u117 117),(R u108 Z592 108),(R u108 Z592 108)⟩,⟨Z1393,(R (R Z5822 u48 48) u112 112),Z1393,Z1393⟩,⟨(R Z2321 u61 61),Z7387,(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3495⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3784,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u1 Z828 1),(R Z5119 u84 84),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1659,(R Z6769 u28 28),Z1659,Z1659⟩,⟨Z2661,(R Z7716 u52 52),Z2661,Z2661⟩⟩,⟨⟨(R u7 Z315 7),(R (R (R Z4162 u48 48) u84 84) u112 112),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R Z1049 u29 29),(R Z5346 u90 90),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨Z1919,Z6890,Z1919,Z1919⟩,(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨Z467,(R (R Z4649 u48 48) u112 112),Z467,Z467⟩,⟨(R u56 Z1200 56),(R Z5655 u100 100),(R u56 Z1200 56),(R u56 Z1200 56)⟩,⟨(R u57 Z2102 57),Z7153,(R u57 Z2102 57),(R u57 Z2102 57)⟩,Z3327⟩,⟨⟨Z654,(R Z4908 u84 84),Z654,Z654⟩,⟨(R u93 Z1487 93),Z5868,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2417,Z7461,Z2417,Z2417⟩,Z3530⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3835,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z873,(R (R (R Z5172 u48 48) u84 84) u112 112),Z873,Z873⟩,⟨Z1706,Z6801,Z1706,Z1706⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z7760 u28 28),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z332 71),(R (R (R Z4285 u48 48) u90 90) u112 112),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1106,(R Z5396 u90 90),Z1106,Z1106⟩,⟨Z1960,Z6954,Z1960,Z1960⟩,(R u121 (R u107 Z3060 107) 121)⟩,⟨⟨(R Z515 u43 43),Z4688,(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R u121 Z1277 121),(R Z5701 u100 100),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u108 Z2166 108),Z7222,(R u108 Z2166 108),(R u108 Z2166 108)⟩,Z3376⟩,⟨⟨(R Z703 u110 110),(R (R (R Z4995 u48 48) u100 100) u112 112),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨Z1560,(R (R Z6562 u28 28) u52 52),Z1560,Z1560⟩,⟨(R u57 Z2516 57),Z7515,(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z3609⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3658,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u71 Z748 71),Z5046,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1604,Z6732,Z1604,Z1604⟩,⟨Z2605,(R Z7591 u28 28),Z2605,Z2605⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z3903 u84 84),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z926,(R (R Z5240 u48 48) u112 112),Z926,Z926⟩,⟨(R Z1761 u100 100),(R Z6841 u28 28),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R (R Z2875 u117 117) u120 120),(R Z7848 u52 52),(R (R Z2875 u117 117) u120 120),(R (R Z2875 u117 117) u120 120)⟩⟩,⟨⟨(R u71 Z368 71),Z4445,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u7 Z1135 7),(R (R Z5450 u100 100) u117 117),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1997 7),(R Z7036 u52 52),(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3211⟩,⟨⟨Z578,(R (R (R Z4792 u48 48) u90 90) u112 112),Z578,Z578⟩,⟨Z1375,(R (R Z5768 u48 48) u112 112),Z1375,Z1375⟩,⟨(R u108 (R u107 Z2272 107) 108),(R Z7290 u52 52),(R u108 (R u107 Z2272 107) 108),(R u108 (R u107 Z2272 107) 108)⟩,Z3443⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3750,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z798,(R (R Z5080 u84 84) u90 90),Z798,Z798⟩,⟨Z1644,Z6750,Z1644,Z1644⟩,⟨Z2646,(R (R Z7650 u28 28) u52 52),Z2646,Z2646⟩⟩,⟨⟨Z291,(R Z4107 u117 117),Z291,Z291⟩,⟨Z971,(R (R Z5296 u48 48) u112 112),Z971,Z971⟩,⟨Z1825,(R Z6872 u52 52),Z1825,Z1825⟩,(R u121 Z2951 121)⟩,⟨⟨(R u65 Z424 65),Z4532,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u71 Z1172 71),(R (R Z5601 u48 48) u112 112),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u56 Z2049 56),(R Z7105 u52 52),(R u56 Z2049 56),(R u56 Z2049 56)⟩,(R u126 Z3291 126)⟩,⟨⟨Z621,Z4881,Z621,Z621⟩,⟨Z1439,(R Z5834 u117 117),Z1439,Z1439⟩,⟨(R (R Z2344 u110 110) u125 125),(R Z7413 u28 28),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3503⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3801,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u65 Z847 65),(R Z5125 u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u1 Z1672 1),Z6782,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2665,(R Z7736 u28 28),Z2665,Z2665⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4176 u84 84) u117 117),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z1072 u117 117),(R (R Z5357 u90 90) u100 100),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R Z1923 u117 117),Z6894,(R Z1923 u117 117),(R Z1923 u117 117)⟩,(R u57 Z3029 57)⟩,⟨⟨Z479,(R (R Z4655 u48 48) u112 112),Z479,Z479⟩,⟨Z1210,(R (R (R Z5665 u48 48) u100 100) u112 112),Z1210,Z1210⟩,⟨(R u121 Z2117 121),(R Z7170 u52 52),(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3337⟩,⟨⟨Z679,Z4922,Z679,Z679⟩,⟨(R (R u93 Z1497 93) u125 125),(R Z5990 u28 28),(R (R u93 Z1497 93) u125 125),(R (R u93 Z1497 93) u125 125)⟩,⟨(R u107 Z2438 107),(R Z7472 u52 52),(R u107 Z2438 107),(R u107 Z2438 107)⟩,Z3546⟩⟩,⟨⟨⟨Z160,Z3859,Z160,Z160⟩,⟨Z882,(R Z5181 u84 84),Z882,Z882⟩,⟨Z1715,(R Z6808 u28 28),Z1715,Z1715⟩,⟨(R (R Z2821 u117 117) u120 120),(R (R Z7768 u28 28) u52 52),(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4306 u90 90),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1110,(R (R (R Z5401 u48 48) u90 90) u112 112),Z1110,Z1110⟩,⟨Z1969,Z6965,Z1969,Z1969⟩,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩,⟨⟨(R u107 Z526 107),Z4732,(R u107 Z526 107),(R u107 Z526 107)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R Z5710 u48 48) u112 112),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u108 (R u107 Z2216 107) 108),(R Z7249 u28 28),(R u108 (R u107 Z2216 107) 108),(R u108 (R u107 Z2216 107) 108)⟩,Z3384⟩,⟨⟨(R u7 Z710 7),Z5006,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1574 u29 29),(R Z6646 u52 52),(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨(R u121 Z2542 121),(R Z7524 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3632,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u7 Z720 7),(R Z5017 u117 117),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u93 Z1581 93),Z6717,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2570,(R Z7559 u52 52),Z2570,Z2570⟩⟩,⟨⟨Z165,Z3864,Z165,Z165⟩,⟨Z897,(R Z5197 u90 90),Z897,Z897⟩,⟨Z1734,Z6813,Z1734,Z1734⟩,⟨(R u56 Z2829 56),(R Z7789 u52 52),(R u56 Z2829 56),(R u56 Z2829 56)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4323 u100 100),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1118,(R Z5417 u90 90),Z1118,Z1118⟩,⟨(R Z1976 u110 110),(R Z6990 u52 52),(R Z1976 u110 110),(R Z1976 u110 110)⟩,Z3115⟩,⟨⟨Z540,(R (R Z4752 u84 84) u90 90),Z540,Z540⟩,⟨Z1355,(R Z5728 u117 117),Z1355,Z1355⟩,⟨(R u108 (R u107 Z2222 107) 108),Z7258,(R u108 (R u107 Z2222 107) 108),(R u108 (R u107 Z2222 107) 108)⟩,Z3413⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3689,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z764,(R (R Z5061 u84 84) u100 100),Z764,Z764⟩,⟨(R (R Z1631 u28 28) u64 64),(R Z6738 u28 28),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨Z2613,Z7598,Z2613,Z2613⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3975,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z942,(R (R Z5254 u100 100) u117 117),Z942,Z942⟩,⟨Z1771,(R Z6847 u28 28),Z1771,Z1771⟩,(R (R u56 (R (R Z2900 u52 52) u54 54) 56) u64 64)⟩,⟨⟨(R u1 Z389 1),(R Z4472 u100 100),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u7 Z1145 7),Z5482,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u71 Z2016 71),Z7061,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R (R Z3235 u61 61) u64 64)⟩,⟨⟨Z583,Z4832,Z583,Z583⟩,⟨Z1386,(R Z5775 u117 117),Z1386,Z1386⟩,⟨(R u46 Z2296 46),Z7346,(R u46 Z2296 46),(R u46 Z2296 46)⟩,Z3470⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3757,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z809 u112 112),(R Z5089 u84 84),(R Z809 u112 112),(R Z809 u112 112)⟩,⟨Z1652,Z6756,Z1652,Z1652⟩,⟨Z2652,(R (R Z7695 u28 28) u52 52),Z2652,Z2652⟩⟩,⟨⟨Z296,(R Z4131 u84 84),Z296,Z296⟩,⟨(R (R Z994 u28 28) u52 52),(R (R Z5315 u90 90) u100 100),(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨Z1879,(R Z6883 u52 52),Z1879,Z1879⟩,(R u121 Z2957 121)⟩,⟨⟨Z436,(R Z4575 u117 117),Z436,Z436⟩,⟨Z1184,(R (R Z5625 u48 48) u112 112),Z1184,Z1184⟩,⟨(R (R Z2080 u112 112) u120 120),(R Z7132 u28 28),(R (R Z2080 u112 112) u120 120),(R (R Z2080 u112 112) u120 120)⟩,Z3318⟩,⟨⟨Z632,(R (R Z4887 u48 48) u112 112),Z632,Z632⟩,⟨(R Z1445 u84 84),(R (R Z5842 u48 48) u112 112),(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨(R u62 (R u46 Z2356 46) 62),Z7437,(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,Z3512⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3826,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u65 Z856 65),(R (R Z5144 u84 84) u117 117),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u65 Z1694 65),Z6787,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2716 u84 84) u100 100),(R (R Z7746 u28 28) u52 52),(R (R Z2716 u84 84) u100 100),(R (R Z2716 u84 84) u100 100)⟩⟩,⟨⟨(R u71 Z325 71),Z4223,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1088,(R Z5367 u90 90),Z1088,Z1088⟩,⟨Z1931,Z6900,Z1931,Z1931⟩,(R u121 (R u107 Z3047 107) 121)⟩,⟨⟨(R Z489 u90 90),(R (R Z4666 u48 48) u112 112),(R Z489 u90 90),(R Z489 u90 90)⟩,⟨(R Z1232 u120 120),(R (R (R Z5687 u48 48) u100 100) u112 112),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R u121 Z2126 121),Z7197,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3353⟩,⟨⟨Z686,(R (R Z4940 u90 90) u100 100),Z686,Z686⟩,⟨(R u126 (R u93 Z1536 93) 126),Z6202,(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,⟨(R u107 Z2444 107),(R Z7491 u28 28),(R u107 Z2444 107),(R u107 Z2444 107)⟩,Z3566⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3642,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u71 Z733 71),Z5035,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1588,Z6722,Z1588,Z1588⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),(R Z7578 u28 28),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R (R Z190 u84 84) u100 100),Z3880,(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨(R Z913 u84 84),(R Z5206 u90 90),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1746,(R Z6829 u28 28),Z1746,Z1746⟩,⟨Z2836,Z7803,Z2836,Z2836⟩⟩,⟨⟨(R u71 Z361 71),Z4364,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1124,Z5437,Z1124,Z1124⟩,⟨(R u7 Z1986 7),(R Z6995 u28 28),(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u126 Z3200 126)⟩,⟨⟨Z551,(R Z4758 u84 84),Z551,Z551⟩,⟨(R Z1364 u28 28),(R (R Z5736 u48 48) u112 112),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u107 Z2226 107),Z7272,(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z3424⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3696,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z780 u48 48),(R (R (R Z5066 u48 48) u84 84) u112 112),(R Z780 u48 48),(R Z780 u48 48)⟩,⟨Z1637,Z6742,Z1637,Z1637⟩,⟨(R Z2634 u52 52),Z7613,(R Z2634 u52 52),(R Z2634 u52 52)⟩⟩,⟨⟨Z270,(R (R Z4024 u48 48) u112 112),Z270,Z270⟩,⟨Z958,(R Z5273 u117 117),Z958,Z958⟩,⟨(R Z1790 u43 43),Z6858,(R Z1790 u43 43),(R Z1790 u43 43)⟩,(R u57 Z2939 57)⟩,⟨⟨(R u1 Z398 1),(R Z4490 u100 100),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u71 Z1158 71),(R (R (R Z5490 u48 48) u112 112) u117 117),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u71 Z2022 71),Z7084,(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3256⟩,⟨⟨(R u108 Z588 108),(R Z4855 u117 117),(R u108 Z588 108),(R u108 Z588 108)⟩,⟨Z1390,(R (R Z5818 u48 48) u112 112),Z1390,Z1390⟩,⟨(R u46 Z2304 46),Z7370,(R u46 Z2304 46),(R u46 Z2304 46)⟩,Z3488⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3778,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u1 Z817 1),(R Z5096 u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1656,(R Z6762 u52 52),Z1656,Z1656⟩,⟨Z2658,Z7707,Z2658,Z2658⟩⟩,⟨⟨(R u7 Z309 7),(R Z4145 u84 84),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R Z1044 u29 29),(R Z5342 u90 90),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨Z1899,Z6887,Z1899,Z1899⟩,(R (R u121 Z2964 121) u125 125)⟩,⟨⟨Z459,(R Z4635 u117 117),Z459,Z459⟩,⟨Z1193,(R (R Z5636 u48 48) u112 112),Z1193,Z1193⟩,⟨(R u57 Z2089 57),Z7145,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3323⟩,⟨⟨Z647,(R Z4899 u117 117),Z647,Z647⟩,⟨(R u93 Z1481 93),(R (R (R Z5849 u48 48) u112 112) u117 117),(R u93 Z1481 93),(R u93 Z1481 93)⟩,⟨(R u62 (R u46 Z2368 46) 62),(R (R Z7451 u28 28) u52 52),(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩,Z3522⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3830,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z868,(R (R (R Z5165 u48 48) u84 84) u112 112),Z868,Z868⟩,⟨(R u65 Z1701 65),Z6792,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R Z2740 u54 54) u61 61),(R (R Z7752 u28 28) u52 52),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z329 71),Z4251,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z5381 u90 90),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z1954,Z6939,Z1954,Z1954⟩,(R u121 Z3057 121)⟩,⟨⟨Z496,(R (R Z4671 u48 48) u112 112),Z496,Z496⟩,⟨(R u57 Z1239 57),(R Z5697 u100 100),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u46 Z2154 46),(R Z7213 u52 52),(R u46 Z2154 46),(R u46 Z2154 46)⟩,Z3372⟩,⟨⟨(R Z700 u110 110),(R (R Z4959 u48 48) u112 112),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨Z1553,(R Z6410 u28 28),Z1553,Z1553⟩,⟨(R u57 Z2509 57),(R Z7502 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3575⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3649,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u71 Z742 71),(R (R Z5040 u48 48) u112 112),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u93 Z1592 93),Z6726,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨Z2598,(R Z7588 u28 28),Z2598,Z2598⟩⟩,⟨⟨Z194,Z3884,Z194,Z194⟩,⟨Z917,(R (R Z5215 u48 48) u112 112),Z917,Z917⟩,⟨Z1758,(R Z6837 u52 52),Z1758,Z1758⟩,⟨(R (R Z2872 u117 117) u120 120),(R Z7832 u52 52),(R (R Z2872 u117 117) u120 120),(R (R Z2872 u117 117) u120 120)⟩⟩,⟨⟨(R u71 Z365 71),Z4431,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1128,(R Z5446 u100 100),Z1128,Z1128⟩,⟨(R u7 Z1993 7),Z7017,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u126 Z3206 126)⟩,⟨⟨Z573,(R (R Z4777 u48 48) u112 112),Z573,Z573⟩,⟨Z1370,(R (R Z5761 u48 48) u112 112),Z1370,Z1370⟩,⟨(R u107 Z2233 107),Z7278,(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3430⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3713,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z787,(R Z5072 u84 84),Z787,Z787⟩,⟨Z1641,Z6747,Z1641,Z1641⟩,⟨Z2643,Z7636,Z2643,Z2643⟩⟩,⟨⟨Z288,Z4071,Z288,Z288⟩,⟨(R Z967 u84 84),(R (R Z5292 u48 48) u112 112),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R Z1814 u100 100),(R Z6867 u52 52),(R Z1814 u100 100),(R Z1814 u100 100)⟩,(R u57 Z2947 57)⟩,⟨⟨(R u65 Z418 65),(R (R Z4526 u48 48) u112 112),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u71 Z1167 71),(R Z5505 u117 117),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2031,(R Z7097 u28 28),Z2031,Z2031⟩,(R Z3260 u125 125)⟩,⟨⟨Z593,(R (R Z4876 u48 48) u112 112),Z593,Z593⟩,⟨Z1426,(R Z5824 u117 117),Z1426,Z1426⟩,⟨Z2334,Z7396,Z2334,Z2334⟩,Z3498⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3786,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u65 Z840 65),(R (R (R Z5120 u48 48) u84 84) u112 112),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u1 Z1663 1),Z6772,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2662,(R Z7725 u52 52),Z2662,Z2662⟩⟩,⟨⟨(R u7 Z316 7),(R (R (R Z4164 u48 48) u84 84) u112 112),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u93 Z1051 93),(R Z5351 u90 90),(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨(R Z1920 u117 117),(R Z6891 u28 28),(R Z1920 u117 117),(R Z1920 u117 117)⟩,(R u57 Z3019 57)⟩,⟨⟨Z470,(R (R Z4650 u48 48) u112 112),Z470,Z470⟩,⟨(R u56 Z1201 56),(R (R (R Z5656 u48 48) u100 100) u112 112),(R u56 Z1201 56),(R u56 Z1201 56)⟩,⟨(R Z2105 u43 43),(R Z7156 u52 52),(R Z2105 u43 43),(R Z2105 u43 43)⟩,Z3328⟩,⟨⟨Z657,(R (R (R Z4914 u48 48) u84 84) u112 112),Z657,Z657⟩,⟨(R u93 Z1490 93),(R Z5871 u117 117),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R (R Z2423 u43 43) u48 48),Z7463,(R (R Z2423 u43 43) u48 48),(R (R Z2423 u43 43) u48 48)⟩,Z3531⟩⟩,⟨⟨⟨Z141,Z3837,Z141,Z141⟩,⟨Z875,(R (R (R (R Z5174 u48 48) u84 84) u112 112) u117 117),Z875,Z875⟩,⟨Z1712,(R Z6804 u52 52),Z1712,Z1712⟩,⟨(R u126 Z2815 126),(R (R Z7761 u28 28) u52 52),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u71 Z333 71),(R (R (R Z4286 u48 48) u90 90) u112 112),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1107,(R (R (R Z5397 u48 48) u90 90) u112 112),Z1107,Z1107⟩,⟨Z1962,(R Z6957 u52 52),Z1962,Z1962⟩,Z3071⟩,⟨⟨(R Z518 u43 43),Z4691,(R Z518 u43 43),(R Z518 u43 43)⟩,⟨(R u121 (R u93 Z1279 93) 121),(R (R Z5703 u100 100) u117 117),(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨Z2171,Z7241,Z2171,Z2171⟩,Z3378⟩,⟨⟨(R Z704 u110 110),(R (R Z4998 u100 100) u117 117),(R Z704 u110 110),(R Z704 u110 110)⟩,⟨Z1563,Z6602,Z1563,Z1563⟩,⟨(R u57 Z2518 57),Z7517,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3610⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3661,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u71 Z749 71),(R Z5052 u117 117),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1606,Z6733,Z1606,Z1606⟩,⟨Z2607,(R Z7592 u28 28),Z2607,Z2607⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3915,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z932,Z5241,Z932,Z932⟩,⟨(R Z1762 u100 100),(R Z6842 u28 28),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R Z2876 u120 120),(R Z7852 u52 52),(R Z2876 u120 120),(R Z2876 u120 120)⟩⟩,⟨⟨(R u71 Z369 71),Z4447,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u7 Z1137 7),(R Z5453 u100 100),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u71 Z2007 71),(R Z7043 u28 28),(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z3231⟩,⟨⟨(R u108 Z579 108),(R (R Z4806 u48 48) u112 112),(R u108 Z579 108),(R u108 Z579 108)⟩,⟨Z1376,(R (R Z5769 u48 48) u112 112),Z1376,Z1376⟩,⟨(R u108 (R u107 Z2278 107) 108),(R Z7292 u52 52),(R u108 (R u107 Z2278 107) 108),(R u108 (R u107 Z2278 107) 108)⟩,Z3445⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3752,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z805,(R (R (R (R Z5081 u48 48) u84 84) u90 90) u112 112),Z805,Z805⟩,⟨Z1646,Z6751,Z1646,Z1646⟩,⟨Z2647,Z7667,Z2647,Z2647⟩⟩,⟨⟨Z292,Z4119,Z292,Z292⟩,⟨Z973,(R (R Z5297 u48 48) u112 112),Z973,Z973⟩,⟨Z1831,Z6875,Z1831,Z1831⟩,(R u121 Z2952 121)⟩,⟨⟨(R u65 Z427 65),(R Z4539 u117 117),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u71 Z1174 71),(R Z5604 u117 117),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2052 u48 48),Z7121,(R Z2052 u48 48),(R Z2052 u48 48)⟩,(R u126 Z3294 126)⟩,⟨⟨(R Z625 u29 29),Z4882,(R Z625 u29 29),(R Z625 u29 29)⟩,⟨(R (R Z1441 u84 84) u90 90),Z5837,(R (R Z1441 u84 84) u90 90),(R (R Z1441 u84 84) u90 90)⟩,⟨(R (R Z2345 u110 110) u125 125),Z7416,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3505⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3803,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u65 Z849 65),(R (R Z5128 u84 84) u100 100),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u1 Z1674 1),(R Z6783 u28 28),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2694,(R (R Z7739 u28 28) u52 52),Z2694,Z2694⟩⟩,⟨⟨(R u71 Z320 71),(R Z4182 u84 84),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1076,(R (R Z5358 u90 90) u100 100),Z1076,Z1076⟩,⟨Z1924,Z6895,Z1924,Z1924⟩,(R u57 Z3031 57)⟩,⟨⟨Z481,(R (R Z4656 u48 48) u112 112),Z481,Z481⟩,⟨Z1222,(R Z5671 u100 100),Z1222,Z1222⟩,⟨(R u121 Z2119 121),Z7181,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3339⟩,⟨⟨Z680,(R Z4925 u100 100),Z680,Z680⟩,⟨(R (R u93 Z1498 93) u125 125),Z6010,(R (R u93 Z1498 93) u125 125),(R (R u93 Z1498 93) u125 125)⟩,⟨(R u107 Z2439 107),Z7474,(R u107 Z2439 107),(R u107 Z2439 107)⟩,Z3547⟩⟩,⟨⟨⟨Z161,Z3860,Z161,Z161⟩,⟨Z883,(R Z5182 u84 84),Z883,Z883⟩,⟨Z1720,Z6809,Z1720,Z1720⟩,⟨Z2825,Z7769,Z2825,Z2825⟩⟩,⟨⟨(R u7 Z337 7),(R Z4310 u90 90),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1112,(R (R (R Z5402 u48 48) u90 90) u112 112),Z1112,Z1112⟩,⟨(R Z1971 u110 110),Z6966,(R Z1971 u110 110),(R Z1971 u110 110)⟩,(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64)⟩,⟨⟨(R u107 Z529 107),(R Z4733 u84 84),(R u107 Z529 107),(R u107 Z529 107)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5713 u117 117),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u108 (R u107 Z2217 107) 108),(R Z7250 u28 28),(R u108 (R u107 Z2217 107) 108),(R u108 (R u107 Z2217 107) 108)⟩,Z3385⟩,⟨⟨(R u7 Z713 7),(R Z5008 u117 117),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1577 u29 29),(R Z6682 u52 52),(R Z1577 u29 29),(R Z1577 u29 29)⟩,⟨(R u121 Z2547 121),(R Z7526 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3616⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37314 ok37314)
